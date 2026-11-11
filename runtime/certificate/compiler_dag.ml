(* Canonical, acyclic DATA graph. References are backwards, constructor arity
   is bounded, and expanded value size is bounded as well as wire size. Hash
   tables are indexes only: equality always compares complete keys. *)
open Olart
module S = Cert_codec
let fail s = raise (Bad s)
type node = { tag : string; payload : string; refs : int list; weight : int }
type t = {
  nodes : (int, node) Hashtbl.t;
  index : (string * string * int list, int) Hashtbl.t;
  mutable length : int;
  mutable frozen : bool;
}
let max_nodes = 150_000
let max_value_weight = 4_000_000
let create () = { nodes = Hashtbl.create 4096; index = Hashtbl.create 4096; length = 0; frozen = false }
let get p i = match Hashtbl.find_opt p.nodes i with Some n -> n | None -> fail "invalid compiler node reference"
let nat_text n = if n < 0 || n > 1_000_000 then fail "compiler integer limit" else string_of_int n
let parse_nat s = let n = S.nat (A s) in if string_of_int n <> s then fail "noncanonical compiler integer"; n
let parse_bool = function "true" -> true | "false" -> false | _ -> fail "compiler boolean"
let parse_byte s = if String.length s <> 1 then fail "compiler byte" else s.[0]
let parse_big s =
  if String.length s > 4096 then fail "compiler big integer limit";
  let z = try Big_int_Z.big_int_of_string s with _ -> fail "compiler big integer" in
  if Big_int_Z.string_of_big_int z <> s then fail "noncanonical compiler big integer"; z
let intern p tag payload refs =
  let key = tag, payload, refs in
  match Hashtbl.find_opt p.index key with
  | Some i -> i
  | None ->
      if p.frozen then fail "translation certificate is missing a required value";
      if p.length >= max_nodes then fail "compiler node limit";
      if String.length tag > 80 || List.length refs > 16 then fail "compiler constructor limit";
      let weight = List.fold_left (fun w i ->
        if i < 0 || i >= p.length then fail "compiler graph must be acyclic";
        min (max_value_weight + 1) (w + (get p i).weight)) (1 + String.length payload) refs in
      if weight > max_value_weight then fail "expanded compiler value limit";
      let i = p.length in p.length <- i + 1;
      Hashtbl.add p.nodes i {tag;payload;refs;weight}; Hashtbl.add p.index key i; i
let iter f p = for i = 0 to p.length - 1 do f i (get p i) done
let to_sx p =
  L (List.init p.length (fun i -> let n = get p i in
    L [S n.tag; S n.payload; S.seq S.num n.refs]))
let of_sx = function
  | L nodes ->
      if List.length nodes > max_nodes then fail "compiler node limit";
      let p = create () in
      List.iteri (fun i -> function
        | L [S tag; S payload; refs] ->
            if intern p tag payload (S.list S.nat refs) <> i then fail "duplicate compiler node"
        | _ -> fail "malformed compiler node") nodes;
      p.frozen <- true; p
  | _ -> fail "expected compiler graph"
