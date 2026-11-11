(* Conservative local allocation for the mixed desktop compiler. Parameters
   retain their indices. Locals with disjoint lifetimes share a slot of the
   same type. Reads not dominated by a write keep their initial zero alive;
   loop-carried values stay live across the entire loop. *)
open Oc_core
module Ints = Set.Make(Int)
type label = { loop:bool; exits:Ints.t list ref }
let merge states = match states with
  | [] -> None | s::rest -> Some (List.fold_left Ints.inter s rest)
let paths = function None -> [] | Some s -> [s]

let reads_before_write code =
  let reads = ref Ints.empty in
  let branch labels depth state =
    match List.nth_opt labels depth with
    | Some label when not label.loop -> label.exits := state :: !(label.exits)
    | _ -> () in
  let rec sequence labels state = function
    | [] -> state
    | _ when state = None -> None
    | instruction::rest ->
        let assigned = Option.get state in
        let next = match instruction with
          | ILocalGet k ->
              if not (Ints.mem k assigned) then reads := Ints.add k !reads;
              state
          | ILocalSet k | ILocalTee k -> Some (Ints.add k assigned)
          | IBlock (_,body) -> block labels assigned [body]
          | IIf0 (_,yes,no) -> block labels assigned [yes;no]
          | ILoop (_,body) ->
              (* Back edges cannot establish a write for the first iteration. *)
              let label = {loop=true;exits=ref []} in
              sequence (label::labels) state body
          | IBr depth -> branch labels depth assigned; None
          | IBrIf depth -> branch labels depth assigned; state
          | IReturn | IUnreachable -> None
          | _ -> state in
        sequence labels next rest
  and block labels assigned bodies =
    let label = {loop=false;exits=ref []} in
    let ends = List.concat_map (fun body -> paths (sequence (label::labels) (Some assigned) body)) bodies in
    merge (ends @ !(label.exits)) in
  ignore (sequence [{loop=true;exits=ref []}] (Some Ints.empty) code);
  !reads

module Active = Set.Make(struct
  type t = int * int * int
  let compare = compare
end)

let compact ?(threshold=256) f =
  if List.length f.fn_locals <= threshold then f else
  let parameter_count = List.length f.fn_params in
  let types = Array.of_list (f.fn_params @ f.fn_locals) in
  let first = Array.make (Array.length types) max_int in
  let last = Array.make (Array.length types) (-1) in
  let position = ref 0 in
  let touch k = first.(k) <- min first.(k) !position; last.(k) <- max last.(k) !position in
  let rec walk body = List.iter (fun instruction ->
    incr position;
    match instruction with
    | ILocalGet k | ILocalSet k | ILocalTee k -> touch k
    | IBlock (_,body) -> walk body
    | IIf0 (_,yes,no) -> walk yes; walk no
    | ILoop (_,body) ->
        let start = !position in
        walk body;
        let carried = reads_before_write body in
        Ints.iter (fun k -> first.(k) <- min first.(k) start; last.(k) <- max last.(k) !position) carried
    | _ -> ()) body in
  walk f.fn_body;
  Ints.iter (fun k -> first.(k) <- 0) (reads_before_write f.fn_body);
  let locals = List.init (Array.length types - parameter_count) (fun k -> k+parameter_count)
    |> List.filter (fun k -> last.(k) >= 0)
    |> List.sort (fun a b -> let c = compare first.(a) first.(b) in if c=0 then compare a b else c) in
  let mapping = Array.init (Array.length types) Fun.id in
  let active = ref Active.empty and free32 = ref [] and free64 = ref [] in
  let slots = ref [] and next = ref parameter_count in
  List.iter (fun k ->
    let rec release () = match Active.min_elt_opt !active with
      | Some (end_,old,slot) as entry when end_ < first.(k) ->
          active := Active.remove (Option.get entry) !active;
          let free = if types.(old)=I32 then free32 else free64 in
          free := slot :: !free; release ()
      | _ -> () in
    release ();
    let free = if types.(k)=I32 then free32 else free64 in
    let slot = match !free with
      | slot::rest -> free := rest; slot
      | [] -> let slot = !next in incr next; slots := types.(k) :: !slots; slot in
    mapping.(k) <- slot;
    active := Active.add (last.(k),k,slot) !active) locals;
  let rec rewrite = function
    | ILocalGet k -> ILocalGet mapping.(k)
    | ILocalSet k -> ILocalSet mapping.(k)
    | ILocalTee k -> ILocalTee mapping.(k)
    | IBlock (bt,xs) -> IBlock (bt,List.map rewrite xs)
    | ILoop (bt,xs) -> ILoop (bt,List.map rewrite xs)
    | IIf0 (bt,a,b) -> IIf0 (bt,List.map rewrite a,List.map rewrite b)
    | i -> i in
  {f with fn_locals=List.rev !slots;fn_body=List.map rewrite f.fn_body}
