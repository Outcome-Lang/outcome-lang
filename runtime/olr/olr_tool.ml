(* olr_tool PROG.olc TICKS [REL...]: runs a compiled program on the ticks in
   TICKS, one s-expression per tick, (FACT...) with each fact (name v...) in
   Olart's encoding (ints as (i N), strings as #LEN:bytes, ...) and without
   its tick id, which this adds. Prints each tick's facts of the relations
   named (all outputs when none are), and how long the tick took. *)

module C = Oc_core

let read_file f = In_channel.with_open_bin f In_channel.input_all

(* Diagnostics only: allocated bytes and heap capacity are not live memory
   or process RSS. Keep collection outside the timed tick when enabled. *)
let gc_profile = Sys.getenv_opt "OLR_GC_PROFILE" = Some "1"
let report_gc tick = function
  | None -> ()
  | Some before ->
      let after = Gc.quick_stat () in
      let allocated s = s.Gc.minor_words +. s.Gc.major_words -. s.Gc.promoted_words in
      Printf.eprintf "tick gc %d: %.3f MiB allocated, %.3f MiB promoted, %d minor, %d major, %.3f MiB heap capacity\n%!"
        tick ((allocated after -. allocated before) *. float_of_int (Sys.word_size / 8) /. 1048576.)
        ((after.Gc.promoted_words -. before.Gc.promoted_words) *. float_of_int (Sys.word_size / 8) /. 1048576.)
        (after.Gc.minor_collections - before.Gc.minor_collections)
        (after.Gc.major_collections - before.Gc.major_collections)
        (float_of_int after.Gc.heap_words *. float_of_int (Sys.word_size / 8) /. 1048576.)

let rec show (v : C.value) =
  match v with
  | C.VUnit -> "()"
  | C.VBool b -> string_of_bool b
  | C.VInt z -> Z.to_string z
  | C.VStr s ->
      (* as UTF-8, with only quotes, backslashes and control characters escaped *)
      let b = Buffer.create (String.length s + 2) in
      Buffer.add_char b '"';
      String.iter
        (fun c ->
          match c with
          | '"' -> Buffer.add_string b "\\\""
          | '\\' -> Buffer.add_string b "\\\\"
          | '\n' -> Buffer.add_string b "\\n"
          | c when Char.code c < 32 -> Buffer.add_string b (Printf.sprintf "\\x%02x" (Char.code c))
          | c -> Buffer.add_char b c)
        s;
      Buffer.add_char b '"';
      Buffer.contents b
  | C.VPair (a, b) -> "(" ^ show a ^ ", " ^ show b ^ ")"
  | C.VInl a -> "inl " ^ show a
  | C.VInr a -> "inr " ^ show a
  | C.VNil -> "[]"
  | C.VCons _ ->
      let rec items = function C.VCons (x, r) -> show x :: items r | _ -> [] in
      "[" ^ String.concat ", " (items v) ^ "]"

(* olr_tool page APP.olapp [STATE.olstate] [VIEWER]: the app's page as the
   renderer's first tick (its stylesheet and its node, text and attr facts as
   pnode, ptext and pattr), from the app's state (or its initial facts) *)
let page_tick app_file state_file viewer =
  let app = Olart.decode_app (read_file app_file) in
  let c = app.Olart.client in
  let st =
    match state_file with
    | None -> C.add_facts c.Olart.init []
    | Some f -> (
        match Olart.of_string (read_file f) with
        | Olart.L [ Olart.A "ol-state-2"; _; Olart.L facts ] | Olart.L [ Olart.A "ol-state-1"; Olart.L facts ] ->
            let decls = c.Olart.prog.C.decls in
            C.add_facts
              (List.filter
                 (fun ((r, _) as f) ->
                   List.exists (fun (d : C.reldecl) -> d.C.rname = r && d.C.rrole = C.State) decls && C.db_okb decls [ f ])
                 (List.filter_map (fun x -> try Some (Olart.sx_fact x) with Olart.Bad _ -> None) facts))
              []
        | _ -> failwith "unreadable state")
  in
  let declared n = List.mem_assoc n c.Olart.inputs in
  let r = C.VInt (Z.of_int 1000) in
  let i n = C.VInt (Z.of_int n) and s x = C.VStr x in
  let f n vs = if declared n then [ (Olart.intern n, r :: vs) ] else [] in
  let inputs =
    f "tick" [] @ f "now" [ i 1000 ] @ f "host" [ s "windows"; s "C:/Users/user"; s "cmd.exe" ] @ f "tz" [ i 0 ]
    @ f "viewer" [ i viewer ]
  in
  match C.tick 100_000 c.Olart.prog st inputs with
  | None -> failwith "out of fuel"
  | Some (_, out) ->
      let css =
        let b = Buffer.create 4096 and p = app.Olart.page in
        let low = String.lowercase_ascii p in
        let rec go i =
          match Str.search_forward (Str.regexp_string "<style") low i with
          | j -> (
              let open_end = String.index_from low j '>' + 1 in
              match Str.search_forward (Str.regexp_string "</style") low open_end with
              | k -> Buffer.add_string b (String.sub p open_end (k - open_end)); Buffer.add_char b '\n'; go k
              | exception Not_found -> ())
          | exception Not_found -> ()
        in
        go 0; Buffer.contents b
      in
      let sx (name, vs) = Olart.to_string (Olart.L (Olart.A name :: List.map Olart.value_sx vs)) in
      let facts =
        ("sheet", [ C.VStr css ])
        :: List.filter_map
             (fun ((r, vs) : C.fact) ->
               match r with
               | "node" -> Some ("pnode", vs)
               | "text" -> Some ("ptext", vs)
               | "attr" -> Some ("pattr", vs)
               | _ -> None)
             out
      in
      print_string ("(" ^ String.concat "\n" (List.map sx facts) ^ ")\n")

let () =
  (* as ol-desktop --native runs olr *)
  Gc.set { (Gc.get ()) with Gc.space_overhead = 400 };
  match Array.to_list Sys.argv with
  | _ :: "page" :: app :: rest ->
      let state = match rest with f :: _ when f <> "-" -> Some f | _ -> None in
      let viewer = match rest with _ :: v :: _ -> int_of_string v | _ -> 0 in
      page_tick app state viewer
  | _ :: prog :: ticks :: rels ->
      let a = Olart.decode (read_file prog) in
      (* OLR_SIZES=1: every view is an output too, and each tick prints how
         many facts each relation has *)
      let sizes = Sys.getenv_opt "OLR_SIZES" <> None in
      let a =
        if not sizes then a
        else
          { a with Olart.prog =
              { a.Olart.prog with C.decls =
                  List.map (fun (d : C.reldecl) -> if d.C.rrole = C.Derived then { d with C.rrole = C.Output } else d)
                    a.Olart.prog.C.decls } }
      in
      let st = ref a.Olart.init in
      let ist = ref None in
      let fast = ref None in
      (* OLR_GEN=1 (with OL_GEN=1): the generated code (GirGen.genc: olr
         printed as OCaml, gen_olr.ml), its state carried in its own tables;
         OLR_GEN=h: those tables updated in place (genh) *)
      let gen = Sys.getenv_opt "OLR_GEN" in
      let require_native = Sys.getenv_opt "OLR_GEN_REQUIRE_NATIVE" = Some "1" in
      if require_native && gen = None then failwith "OLR_GEN_REQUIRE_NATIVE needs OLR_GEN";
      let gtabs = ref None in
      let gk =
        match gen with
        | None -> None
        | Some m -> (
            let t0 = Unix.gettimeofday () in
            let k = if m = "h" then C.genh_checked 100_000 a.Olart.prog else C.genc 100_000 a.Olart.prog in
            Printf.eprintf "gen: %s (%.0f ms)
%!" (if k = None then "not covered" else "ok") ((Unix.gettimeofday () -. t0) *. 1000.);
            match k with
            | Some k ->
                if require_native then
                  List.iter (fun (kind, program) ->
                    if Gir_hook.find kind (Obj.repr program) = None then
                      failwith "generated renderer has no matching native registration")
                    [Gir_hook.Load, k.C.gk_load; Gir_hook.Step, k.C.gk_step; Gir_hook.Dump, k.C.gk_dump];
                (match C.genc_load k a.Olart.init with Some t -> gtabs := Some t; Some k
                 | None -> if require_native then failwith "native renderer load bailed";
                           prerr_endline "gen: load bailed"; None)
            | None -> if require_native then failwith "native generator does not cover this renderer"; None)
      in
      let ticks = match Olart.of_string ("(" ^ read_file ticks ^ ")") with Olart.L l -> l | _ -> [] in
      List.iteri
        (fun i t ->
          let facts = match t with Olart.L l -> List.map (function Olart.L (Olart.A r :: vs) -> (r, List.map Olart.sx_value vs) | f -> Olart.sx_fact f) l | _ -> [] in
          let rid = C.VInt (Z.of_int (i + 1)) in
          let inputs = List.map (fun (r, vs) -> (Olart.intern r, rid :: vs)) facts in
          (* OLR_PROFILE=1: each stratum timed on its own (run_strata, the
             plain evaluation, which tick's indexed one agrees with) *)
          if Sys.getenv_opt "OLR_PROFILE" <> None then begin
            let d0 = C.add_facts inputs !st in
            let cur = ref (d0, C.build_rmap d0) in
            let times =
              List.map
                (fun s ->
                  let t = Unix.gettimeofday () in
                  (match C.run_strata_p 100_000 [ s ] (fst !cur) [] (snd !cur) with
                   | Some r -> cur := r
                   | None -> ());
                  ((Unix.gettimeofday () -. t) *. 1000., String.concat "," (List.sort_uniq compare (C.heads s))))
                a.Olart.prog.C.strata
            in
            List.iter (fun (ms, h) -> if ms >= 0.5 then Printf.printf "  %6.1f ms  %s
" ms h)
              (List.sort compare times |> List.rev)
          end;
          (* OLR_FAST=1: the fast evaluator (Olfast.Fast) instead; OLR_FASTCHK=1:
             both, and where their outputs differ *)
          let fast_on = Sys.getenv_opt "OLR_FAST" <> None || Sys.getenv_opt "OLR_FASTCHK" <> None in
          let fast_out =
            if not fast_on then None
            else begin
              let fe = match !fast with Some fe -> fe | None -> let fe = Olfast.Fast.create a.Olart.prog a.Olart.init in fast := Some fe; fe in
              let t0 = Unix.gettimeofday () in
              let out = Olfast.Fast.tick fe inputs in
              if Sys.getenv_opt "OLR_FASTDBG" <> None && i < 1 then
                List.iter (fun (k, n) -> Printf.printf "  size %s %d
" k n) (Olfast.Fast.sizes fe);
              Some (out, (Unix.gettimeofday () -. t0) *. 1000.)
            end
          in
          let gen_out =
            match (gk, !gtabs) with
            | Some k, Some tabs ->
                let gc0 = if gc_profile then Some (Gc.quick_stat ()) else None in
                let t0 = Unix.gettimeofday () in
                let r = C.genc_tick k tabs inputs in
                let ms = (Unix.gettimeofday () -. t0) *. 1000. in
                report_gc (i + 1) gc0;
                (match r with
                 | Some (((tabs', _), _), out) -> gtabs := Some tabs'; Some (out, ms)
                 | None -> if require_native then failwith "native renderer tick bailed"; prerr_endline "gen bailed"; None)
            | _ -> None
          in
          let fast_out = match gen_out with Some _ -> gen_out | None -> fast_out in
          match fast_out with
          | Some (out, ms) when Sys.getenv_opt "OLR_FASTCHK" = None ->
              Printf.printf "tick %d: %.1f ms, %d outputs, %d state facts\n" (i + 1) ms (List.length out) 0;
              List.iter
                (fun ((r, vs) : C.fact) ->
                  if rels = [] || List.mem r rels then Printf.printf "  %s(%s)\n" r (String.concat ", " (List.map show vs)))
                out
          | _ ->
          let gc0 = if gc_profile then Some (Gc.quick_stat ()) else None in
          let t0 = Unix.gettimeofday () in
          let result =
            if Sys.getenv_opt "OLR_INCR" = None then C.tick 100_000 a.Olart.prog !st inputs
            else begin
              (* the incremental tick (IncrState.ist_tick, proved equal to tick) *)
              let i = match !ist with Some i -> i | None -> C.ist_new 100_000 a.Olart.prog !st in
              match C.ist_tick i inputs with
              | Some (((i', st'), _), out) -> ist := Some i'; Some (st', out)
              | None -> None
            end
          in
          match result with
          | None -> Printf.printf "tick %d: out of fuel\n" (i + 1)
          | Some (st', out) ->
              let ms = (Unix.gettimeofday () -. t0) *. 1000. in
              report_gc (i + 1) gc0;
              st := st';
              if sizes then begin
                let h = Hashtbl.create 64 in
                List.iter (fun ((r, _) : C.fact) -> Hashtbl.replace h r (1 + Option.value ~default:0 (Hashtbl.find_opt h r))) out;
                let l = List.sort (fun (_, a) (_, b) -> compare b a) (Hashtbl.fold (fun r n l -> (r, n) :: l) h []) in
                List.iter (fun (r, n) -> Printf.printf "  #%s %d
" r n) l
              end;
              Printf.printf "tick %d: %.1f ms, %d outputs, %d state facts\n" (i + 1) ms (List.length out)
                (List.length st');
              (match fast_out with
               | Some (fout, fms) ->
                   let sh ((r, vs) : C.fact) = r ^ "(" ^ String.concat ", " (List.map show vs) ^ ")" in
                   let a = List.map sh out and b = List.map sh fout in
                   if a = b then Printf.printf "  fast agrees (%.1f ms)\n" fms
                   else begin
                     let hb = Hashtbl.create 64 and ha = Hashtbl.create 64 in
                     List.iter (fun x -> Hashtbl.replace hb x ()) b;
                     List.iter (fun x -> Hashtbl.replace ha x ()) a;
                     let missing = List.filter (fun x -> not (Hashtbl.mem hb x)) a in
                     let extra = List.filter (fun x -> not (Hashtbl.mem ha x)) b in
                     Printf.printf "  FAST DIFFERS (%.1f ms): %d missing, %d extra%s\n" fms (List.length missing) (List.length extra)
                       (if missing = [] && extra = [] then " (order)" else "");
                     List.iteri (fun i x -> if i < 8 then Printf.printf "    - %s\n" x) missing;
                     List.iteri (fun i x -> if i < 8 then Printf.printf "    + %s\n" x) extra
                   end
               | None -> ());
              List.iter
                (fun ((r, vs) : C.fact) ->
                  if rels = [] || List.mem r rels then
                    Printf.printf "  %s(%s)\n" r (String.concat ", " (List.map show vs)))
                out;
              List.iter
                (fun ((r, vs) : C.fact) ->
                  if List.mem ("state:" ^ r) rels then
                    Printf.printf "  state %s(%s)\n" r (String.concat ", " (List.map show vs)))
                st')
        ticks
  | _ -> prerr_endline "usage: olr_tool PROG.olc TICKS [REL...]"; exit 2
