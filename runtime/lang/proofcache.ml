(* The proof cache: the oracle of theories/Cache.v.

   Every proof the compiler needs is an obligation ([C.oblig]) carrying the
   slice of the program it reads; Cache.v proves an obligation's result
   depends only on that slice. This module remembers results: within one
   compile (so the compiler's own per-item proofs and the verified whole-
   program checks share work), and from one compile to the next, in a file
   beside the program, keyed by a hash of the checker's build and the
   obligation.

   The trusted part is small: an obligation is recorded as holding only when
   the verified checker said so ([C.ob_ok], or a check Cache.v proves
   equivalent), in this run or an earlier run of the same build. Failures are
   remembered too, with the step budget they failed under: a remembered
   failure can only make the compiler try less, never accept more.
   `--fresh` (or OL_NO_CACHE=1) proves everything again. Sandboxed compiles
   never read or write proof files, which may come from the untrusted program. *)

module C = Oc_core

(* holds, or failed with a step budget (and whether it ran out of steps: a
   bigger budget may still prove it) *)
type res = Holds | Fails of int * bool

let memo : (Digest.t, res) Hashtbl.t = Hashtbl.create 1024

(* what the current program used, to save *)
let used : (Digest.t, unit) Hashtbl.t = Hashtbl.create 1024
let from_disk : (Digest.t, unit) Hashtbl.t = Hashtbl.create 1024
let hits = ref 0
let proved = ref 0
let path : string option ref = ref None
let disabled = Sys.getenv_opt "OL_NO_CACHE" <> None

let build_id = lazy (try Digest.to_hex (Digest.file Sys.executable_name) with _ -> "unknown-build")

(* Avoid concatenating [build_id] onto a large marshaled obligation buffer. *)
let key (o : C.oblig) : Digest.t =
  Digest.string (Lazy.force build_id ^ Digest.string (Marshal.to_string o [ Marshal.No_sharing ]))

let note k =
  if Hashtbl.mem from_disk k && not (Hashtbl.mem used k) then incr hits;
  Hashtbl.replace used k ()

let remember k r =
  if not (Hashtbl.mem memo k) || Hashtbl.find memo k <> r then incr proved;
  Hashtbl.replace memo k r;
  Hashtbl.replace used k ()

(* what is known of [o] under the current budget *)
let known (o : C.oblig) : (Digest.t * res option) =
  let k = key o in
  match Hashtbl.find_opt memo k with
  | Some Holds -> note k; (k, Some Holds)
  | Some (Fails (b, gave)) when b >= !Ol_budget.steps || not gave -> note k; (k, Some (Fails (b, gave)))
  | _ -> (k, None)

(* OL_CACHE_TRACE=FILE: one line per obligation asked of the oracle, hit or
   miss, with a short hash of each part of its slice (to see which part of a
   missed obligation changed between two compiles) *)
let trace_oc = match Sys.getenv_opt "OL_CACHE_TRACE" with Some f -> Some (open_out f) | None -> None
let h x = String.sub (Digest.to_hex (Digest.string (Marshal.to_string x [ Marshal.No_sharing ]))) 0 8
let trace (o : C.oblig) hit =
  match trace_oc with
  | None -> ()
  | Some oc -> (
      match o with
      | C.OPair (d, i, k, defs, ks, r1, r2) ->
          Printf.fprintf oc "%s pair %s %s r1=%s r2=%s D=%s I=%s K=%s defs=%s(%d) ks=%s\n%!"
            (if hit then "hit" else "miss") r1.C.head
            (h (r1, r2)) (h r1) (h r2) (h d) (h i) (h k) (h defs) (List.length defs) (h ks)
      | C.OProp (d, i, r, pr) ->
          Printf.fprintf oc "%s prop %s %s r=%s D=%s I=%s pr=%s\n%!" (if hit then "hit" else "miss") r.C.head
            (h (r, pr)) (h r) (h d) (h i) (h pr)
      | C.OAns _ -> Printf.fprintf oc "%s ans %s\n%!" (if hit then "hit" else "miss") (h o))

(* The oracle: what an obligation comes out to, checking it with the
   verified checker unless it is known. *)
let oracle (o : C.oblig) : bool option =
  let kn = known o in
  if trace_oc <> None then trace o (snd kn <> None);
  match kn with
  | _, Some Holds -> Some true
  | _, Some (Fails _) -> Some false
  | k, None ->
      let b = C.ob_ok o in
      remember k (if b then Holds else Fails (!Ol_budget.steps, true));
      Some b

let holds o = oracle o = Some true

(* Proves the obligations not known yet, in parallel (Par.map), and
   remembers what the verified checker said of each, so the compiler's own
   checks, one after another, then find them known. Building each
   obligation and its key is parallel too; only the cache is touched on the
   calling domain. An obligation not computed before [deadline] is left
   unknown (checked later, as before). Keep only a bounded batch of built
   obligations live: a large generated UI can have hundreds of thousands of
   rule pairs, each carrying a slice of the program. *)
let prefetch ?deadline (os : (unit -> C.oblig) list) =
  let seen = Hashtbl.create 64 in
  let batch arr =
    let built = Par.map ?deadline (fun mk -> let o = mk () in (key o, o)) arr in
    let todo =
      Array.of_list
        (List.filter_map
           (function
             | Some (k, o) when not (Hashtbl.mem seen k) -> (
                 Hashtbl.replace seen k ();
                 match Hashtbl.find_opt memo k with
                 | Some Holds -> None
                 | Some (Fails (b, gave)) when b >= !Ol_budget.steps || not gave -> None
                 | _ -> Some (k, o))
             | _ -> None)
           (Array.to_list built))
    in
    let res = Par.map ?deadline (fun (_, o) -> C.ob_ok o) todo in
    Array.iteri
      (fun i (k, _) ->
        match res.(i) with
        | Some b -> remember k (if b then Holds else Fails (!Ol_budget.steps, true))
        | None -> ())
      todo
  in
  let rec take n acc rest =
    match (n, rest) with
    | 0, _ | _, [] -> (Array.of_list (List.rev acc), rest)
    | _, x :: xs -> take (n - 1) (x :: acc) xs
  in
  let rec loop = function
    | [] -> ()
    | _ when Option.fold ~none:false ~some:(fun t -> Unix.gettimeofday () > t) deadline -> ()
    | rest ->
        let arr, rest = take 128 [] rest in
        batch arr;
        loop rest
  in
  match os with [] | [ _ ] -> () | _ -> loop os

(* Known to hold, without checking it. *)
let known_true (o : C.oblig) = snd (known o) = Some Holds

(* Known to fail under the current budget: [Some gave_up]. *)
let known_failure (o : C.oblig) = match snd (known o) with Some (Fails (_, gave)) -> Some gave | _ -> None

(* Records what a verified check said of [o]: [Holds] only for an obligation
   a verified theorem says holds because a verified check just succeeded
   (Cache.prop_ob_ok). *)
let record (o : C.oblig) (r : res) = remember (key o) r

let header () = "ol proof cache 2 " ^ Lazy.force build_id

(* What this compile used and what the verified checker said of each: the
   proofs an admission artifact keeps (runtime/bin/admitted.ml). *)
let snapshot () : (Digest.t * res) list =
  Hashtbl.fold (fun k () acc -> match Hashtbl.find_opt memo k with Some r -> (k, r) :: acc | None -> acc) used []

(* Set while loading an admission artifact: the results its admission
   compile recorded, from the operator-owned artifact (never from a file
   beside the program), installed by [start] even in a sandbox. The keys
   include this build's identity, so another build's results never match. *)
let admitted : (Digest.t * res) list option ref = ref None

(* Starts the cache for the program in [file]: [fresh] skips what earlier
   compiles found on disk. [sandbox] also discards in-memory results from
   earlier compiles (which may have come from disk) and disables proof files.
   Only proofs checked during this compile may then be reused. *)
let start ?(sandbox = false) ~fresh (file : string) =
  if sandbox then Hashtbl.reset memo;
  Hashtbl.reset used;
  Hashtbl.reset from_disk;
  hits := 0;
  proved := 0;
  Option.iter (List.iter (fun (k, r) -> Hashtbl.replace memo k r; Hashtbl.replace from_disk k ())) !admitted;
  if disabled || sandbox then path := None
  else begin
    let dir = Filename.concat (Filename.dirname file) ".ol-cache" in
    let p = Filename.concat dir (Filename.basename file ^ ".proofs") in
    path := Some p;
    if (not fresh) && Sys.file_exists p then
      try
        let ic = open_in_bin p in
        Fun.protect ~finally:(fun () -> close_in ic) (fun () ->
            if input_line ic = header () then
              try
                while true do
                  let line = input_line ic in
                  match String.split_on_char ' ' line with
                  | [ h ] -> (
                      match Digest.from_hex h with
                      | k ->
                          if not (Hashtbl.mem memo k) then Hashtbl.replace memo k Holds;
                          Hashtbl.replace from_disk k ()
                      | exception Invalid_argument _ -> ())
                  | [ h; b; g ] -> (
                      match (Digest.from_hex h, int_of_string_opt b) with
                      | k, Some b ->
                          if not (Hashtbl.mem memo k) then Hashtbl.replace memo k (Fails (b, g = "1"));
                          Hashtbl.replace from_disk k ()
                      | _, None -> ()
                      | exception Invalid_argument _ -> ())
                  | _ -> ()
                done
              with End_of_file -> ())
      with Sys_error _ | End_of_file -> ()
  end

(* Saves what this program used. *)
let finish () =
  match !path with
  | None -> ()
  | Some p -> (
      try
        let dir = Filename.dirname p in
        if not (Sys.file_exists dir) then Sys.mkdir dir 0o755;
        let tmp = p ^ ".tmp" in
        let oc = open_out_bin tmp in
        output_string oc (header () ^ "\n");
        Hashtbl.iter
          (fun k () ->
            match Hashtbl.find_opt memo k with
            | Some Holds -> output_string oc (Digest.to_hex k ^ "\n")
            | Some (Fails (b, g)) -> Printf.fprintf oc "%s %d %d\n" (Digest.to_hex k) b (if g then 1 else 0)
            | None -> ())
          used;
        close_out oc;
        Sys.rename tmp p
      with Sys_error _ -> ())

let stats () = (!hits, !proved)
