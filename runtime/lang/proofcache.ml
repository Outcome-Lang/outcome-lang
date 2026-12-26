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
   never read or write proof files, which may come from the untrusted program.

   A source tree can come from anyone, with a proof file in it. So one is
   believed only if this user's ol wrote it: its last line is an HMAC-SHA256 of
   the rest under a key kept outside the tree ([mac_key]). A file without the
   right one is proved again and replaced; it is never an error. With no key to
   be had, nothing is read from disk or written there. *)

module C = Oc_core

(* holds, or failed with a step budget (and whether it ran out of steps: a
   bigger budget may still prove it) *)
type res = Holds | Fails of int * bool

(* an obligation's key: a SHA-256, in hex *)
type key = string

let memo : (key, res) Hashtbl.t = Hashtbl.create 1024

(* what the current program used, to save *)
let used : (key, unit) Hashtbl.t = Hashtbl.create 1024
let from_disk : (key, unit) Hashtbl.t = Hashtbl.create 1024
let hits = ref 0
let proved = ref 0
let path : string option ref = ref None
let disabled = Sys.getenv_opt "OL_NO_CACHE" <> None

(* This build of the checker. One that cannot read its own executable has no
   name to share with another run: its results stay in this process. *)
(* what [build] is when another process of this same executable has worked it out *)
let known_build : string option ref = ref None
let build = lazy (if !known_build <> None then !known_build else
  try Some (Olcrypto.sha256_hex (In_channel.with_open_bin Sys.executable_name In_channel.input_all)) with _ -> None)
let build_id = lazy (Option.value ~default:"this-process" (Lazy.force build))

(* Avoid concatenating [build_id] onto a large marshaled obligation buffer. *)
let key (o : C.oblig) : key =
  Olcrypto.sha256_hex (Lazy.force build_id ^ Olcrypto.sha256_hex (Marshal.to_string o [ Marshal.No_sharing ]))

let is_key s = String.length s = 64 && String.for_all (function '0' .. '9' | 'a' .. 'f' -> true | _ -> false) s

(* Writes [path] whole or not at all, through a new file of this process's own:
   what is at [path] is replaced, and a link someone left there, or at the name
   of the new file, is never written through. *)
let replace_file ?(perm = 0o644) path contents =
  let tmp = Printf.sprintf "%s.%d.tmp" path (Unix.getpid ()) in
  (try Sys.remove tmp with Sys_error _ -> ());
  try
    let oc = open_out_gen [ Open_wronly; Open_creat; Open_excl; Open_binary ] perm tmp in
    Fun.protect ~finally:(fun () -> close_out_noerr oc) (fun () -> output_string oc contents; flush oc);
    Sys.rename tmp path
  with e -> (try Sys.remove tmp with Sys_error _ -> ()); raise e

(* The system's random bytes. [ol] sets its own source, for systems without
   /dev/urandom. *)
let random_bytes : (int -> string) ref =
  ref (fun n -> In_channel.with_open_bin "/dev/urandom" (fun ic -> really_input_string ic n))

(* Where the key is kept: OL_CACHE_KEY_FILE, or ol/proofcache.key in the user's
   configuration directory. *)
let key_file () =
  let dir var sub = match Sys.getenv_opt var with
    | Some d when d <> "" && not (Filename.is_relative d) -> Some (List.fold_left Filename.concat d sub)
    | _ -> None in
  match Sys.getenv_opt "OL_CACHE_KEY_FILE" with
  | Some f when f <> "" -> Some f
  | _ -> List.find_map (fun (var, sub) -> dir var (sub @ [ "ol"; "proofcache.key" ]))
           [ ("XDG_CONFIG_HOME", []); ("HOME", [ ".config" ]); ("APPDATA", []) ]

(* The key proof files are signed with, made the first time. None when there is
   none to be had. *)
let mac_key : string option Lazy.t = lazy (
  let long k = if String.length k >= 32 then Some k else None in
  match (Sys.getenv_opt "OL_CACHE_KEY", key_file ()) with
  | Some k, _ when k <> "" -> long k
  | _, None -> None
  | _, Some f -> (
      let read () = long (String.trim (In_channel.with_open_bin f In_channel.input_all)) in
      let rec make_dir d =
        if not (Sys.file_exists d) then begin make_dir (Filename.dirname d); Sys.mkdir d 0o700 end in
      try
        if Sys.file_exists f then read ()
        else begin
          make_dir (Filename.dirname f);
          let raw = !random_bytes 32 in
          let k = String.concat "" (List.init 32 (fun i -> Printf.sprintf "%02x" (Char.code raw.[i]))) in
          replace_file ~perm:0o600 f (k ^ "\n");
          (* the key of whoever came last, if two made one at once *)
          read ()
        end
      with Sys_error _ | End_of_file | Failure _ | Invalid_argument _ -> None))

let mac contents = Option.map (fun k -> Olcrypto.hmac_hex k contents) (Lazy.force mac_key)

(* The signed part of a proof file, if this user's ol wrote it *)
let verified text =
  match String.rindex_from_opt text (String.length text - 2) '\n' with
  | exception Invalid_argument _ -> None
  | None -> None
  | Some i -> (
      let body = String.sub text 0 (i + 1) in
      match mac body with
      | Some m when String.sub text (i + 1) (String.length text - i - 1) = "mac " ^ m ^ "\n" -> Some body
      | _ -> None)

let note k =
  if Hashtbl.mem from_disk k && not (Hashtbl.mem used k) then incr hits;
  Hashtbl.replace used k ()

let remember k r =
  if not (Hashtbl.mem memo k) || Hashtbl.find memo k <> r then incr proved;
  Hashtbl.replace memo k r;
  Hashtbl.replace used k ()

(* what is known of [o] under the current budget *)
let known (o : C.oblig) : (key * res option) =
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

let header () = "ol proof cache 3 " ^ Lazy.force build_id

(* What this compile used and what the verified checker said of each: the
   proofs an admission artifact keeps (runtime/bin/admitted.ml). *)
let snapshot () : (key * res) list =
  Hashtbl.fold (fun k () acc -> match Hashtbl.find_opt memo k with Some r -> (k, r) :: acc | None -> acc) used []

(* Set while loading an admission artifact: the results its admission
   compile recorded, from the operator-owned artifact (never from a file
   beside the program), installed by [start] even in a sandbox. The keys
   include this build's identity, so another build's results never match. *)
let admitted : (key * res) list option ref = ref None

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
  if disabled || sandbox || Lazy.force build = None || Lazy.force mac_key = None then path := None
  else begin
    let dir = Filename.concat (Filename.dirname file) ".ol-cache" in
    let p = Filename.concat dir (Filename.basename file ^ ".proofs") in
    path := Some p;
    if (not fresh) && Sys.file_exists p then
      try
        match Option.map (String.split_on_char '\n') (verified (In_channel.with_open_bin p In_channel.input_all)) with
        | Some (first :: entries) when first = header () ->
            let add k r =
              if not (Hashtbl.mem memo k) then Hashtbl.replace memo k r;
              Hashtbl.replace from_disk k ()
            in
            List.iter
              (fun line ->
                match String.split_on_char ' ' line with
                | [ k ] when is_key k -> add k Holds
                | [ k; b; g ] when is_key k -> Option.iter (fun b -> add k (Fails (b, g = "1"))) (int_of_string_opt b)
                | _ -> ())
              entries
        | _ -> ()
      with Sys_error _ | End_of_file -> ()
  end

(* Saves what this program used, signed. *)
let finish () =
  match !path with
  | None -> ()
  | Some p -> (
      try
        let dir = Filename.dirname p in
        if not (Sys.file_exists dir) then Sys.mkdir dir 0o755;
        let b = Buffer.create 65536 in
        Buffer.add_string b (header () ^ "\n");
        Hashtbl.iter
          (fun k () ->
            match Hashtbl.find_opt memo k with
            | Some Holds -> Buffer.add_string b (k ^ "\n")
            | Some (Fails (n, g)) -> Printf.bprintf b "%s %d %d\n" k n (if g then 1 else 0)
            | None -> ())
          used;
        let body = Buffer.contents b in
        Option.iter (fun m -> replace_file p (body ^ "mac " ^ m ^ "\n")) (mac body)
      with Sys_error _ -> ())

let stats () = (!hits, !proved)
