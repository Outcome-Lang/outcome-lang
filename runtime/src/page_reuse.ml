(* Answers a request from an earlier one's outputs when no tick in between
   changed the state (theories/Reuse.v; opt-in: OL_REUSE=1).

   Proved ([tick_reuse]): if a tick on inputs [i] left the state as it was,
   the tick on the same inputs under another request id leaves it too, and
   its outputs are the first one's with the ids swapped, provided
   [reuse_prog_ok] (once per program) and [reuse_req_ok] (once per kind of
   request: [reuse_req_ok_ren]) hold. Which columns hold ids ([plan]), which
   relations stay empty ([empty]) and which inputs do not matter ([unused])
   are hints; a wrong one is refused by those checks.

   TRUSTED: that the state is still the one the outputs were kept for. The
   server keeps that ([Server.commit_step]): outputs are kept for one
   [Cur.t], and follow it only through steps that add and delete nothing. *)
open Oc_core

type 'sp saved = { a : Big_int_Z.big_int; ins : db; (* outside [u] *) out : db; sp : 'sp (* its step *) }

type 'sp kind =
  | Once (* seen once: the check waits for a second request *)
  | Refused
  | Takes of { u : rel list; mutable saved : 'sp saved option }

(* A hash of the whole request: the default one stops after the first few
   values, which most requests for a page share. *)
module Kinds = Hashtbl.Make (struct
  type t = db
  let equal (a : db) b = compare a b = 0
  let hash (i : db) = Hashtbl.hash_param 256 1024 i
end)

type 'sp t = {
  p : prog;
  rc : (rel * int) list;
  ok : bool;
  kinds : 'sp kind Kinds.t; (* by the request, its id 0 and [fresh] left out *)
  mutable bytes : int; (* of text in what is kept *)
}

let max_kinds = 4096
let max_bytes = 64 * 1024 * 1024

(* Every kind of request seen is remembered, also the ones that are never
   answered from here: a client chooses them, so a larger one than this is
   not, and [max_kinds] of them take at most 64 MiB. *)
let max_request = 16 * 1024

let size (o : db) =
  List.fold_left (fun n (_, vs) -> List.fold_left (fun n v -> match v with VStr s -> n + String.length s | _ -> n) (n + 64) vs) 64 o

(* Every int first column of an input is taken for a request's id. A column
   of a view or an output holds ids when every rule puts a variable there
   that some atom of its body has in such a column: the greatest set of
   columns that agrees with that. *)
let plan (p : prog) : 'sp t =
  let rc = Hashtbl.create 64 and headed = Hashtbl.create 64 in
  let rules = List.concat p.strata in
  List.iter (fun r -> Hashtbl.replace headed r.head ()) rules;
  List.iter (fun d ->
    match d.rrole with
    | Input -> (match d.rcols with TInt :: _ -> Hashtbl.replace rc (d.rname, 0) () | _ -> ())
    | State -> ()
    | _ -> if Hashtbl.mem headed d.rname then List.iteri (fun j t -> if t = TInt then Hashtbl.replace rc (d.rname, j) ()) d.rcols) p.decls;
  let more = ref true in
  while !more do
    more := false;
    List.iter (fun r ->
      let ids = List.concat_map (function
        | LPos (x, ps) -> List.concat (List.mapi (fun j -> function PVar v when Hashtbl.mem rc (x, j) -> [ v ] | _ -> []) ps)
        | _ -> []) r.body in
      List.iteri (fun j e ->
        if Hashtbl.mem rc (r.head, j) && not (match e with EVar v -> List.mem v ids | _ -> false)
        then (Hashtbl.remove rc (r.head, j); more := true)) r.head_args;
      if r.ragg <> None then Hashtbl.remove rc (r.head, List.length r.head_args)) rules
  done;
  let rc = List.sort compare (Hashtbl.fold (fun k () l -> k :: l) rc []) in
  { p; rc; ok = reuse_prog_ok p rc; kinds = Kinds.create 64; bytes = 0 }

(* the relations that stay empty on inputs [i]: every rule that derives them is dead *)
let empty t u (i : db) =
  List.fold_left (fun n rs ->
    let hs = List.sort_uniq compare (List.map (fun r -> r.head) rs) in
    let more = ref true and n = ref n in
    while !more do
      more := false;
      List.iter (fun h ->
        if not (List.mem h !n) && List.for_all (fun r -> r.head <> h || reuse_dead t.p.decls t.rc u !n i r) rs
        then (n := h :: !n; more := true)) hs
    done; !n) [] t.p.strata

(* inputs that differ from one request to the next whatever is asked; those
   that only dead rules read do not matter *)
let fresh = [ "time"; "random" ]

let unused t (i : db) =
  let n = empty t fresh i in
  let live = List.filter (fun r -> not (reuse_dead t.p.decls t.rc fresh n i r)) (List.concat t.p.strata @ t.p.next_rules) in
  let read x = List.exists (fun r -> List.exists (function LPos (y, _) | LNeg (y, _) -> x = y | _ -> false) r.body) live in
  List.filter (fun x -> List.exists (fun d -> d.rname = x && d.rrole = Input) t.p.decls && not (read x)) fresh

let request t i : 'sp kind =
  let u = unused t i in
  if reuse_req_ok t.p t.rc u (empty t u i) i then Takes { u; saved = None } else Refused

(* the request's id; none for one that is not to be remembered *)
let id_of (i : db) = match i with (_, VInt a :: _) :: _ when size i <= max_request -> Some a | _ -> None
let key t a (i : db) = List.map (reuse_ren t.rc a Big_int_Z.zero_big_int) (reuse_outside fresh i)

(* the state changed: what was kept is no longer the answer *)
let clear t =
  if t.bytes > 0 then begin
    Kinds.iter (fun _ k -> match k with Takes k -> k.saved <- None | _ -> ()) t.kinds;
    t.bytes <- 0
  end

(* the outputs of a tick on [i], if they are kept, with the step they came with *)
let find t (i : db) =
  if not t.ok then None else
  match id_of i with
  | None -> None
  | Some b -> (
      match Kinds.find_opt t.kinds (key t b i) with
      | Some (Takes { u; saved = Some s }) when reuse_outside u i = List.map (reuse_ren t.rc s.a b) s.ins ->
          Some (s.sp, reuse_outs t.rc s.a b s.out)
      | _ -> None)

(* a tick on [i] left the state as it was and gave [out] *)
let keep t (i : db) sp (out : db) =
  if t.ok then
    match id_of i with
    | None -> ()
    | Some a -> (
        let k = key t a i in
        let save u set =
          let n = size out + size i in
          if n <= max_bytes / 4 then begin
            if t.bytes + n > max_bytes then clear t;
            t.bytes <- t.bytes + n;
            set (Some { a; ins = reuse_outside u i; out; sp })
          end in
        match Kinds.find_opt t.kinds k with
        | None ->
            if Kinds.length t.kinds >= max_kinds then (Kinds.reset t.kinds; t.bytes <- 0);
            Kinds.replace t.kinds k Once
        | Some Once ->
            let q = request t i in
            Kinds.replace t.kinds k q;
            (match q with Takes r -> save r.u (fun s -> r.saved <- s) | _ -> ())
        | Some (Takes r) -> if r.saved = None then save r.u (fun s -> r.saved <- s)
        | Some Refused -> ())
