(* The trusted Wasm host treats a module, and a cache file, as hostile:
   - native code is read back only from a cache it accepts (owner, mode)
     and only after its digest holds; a damaged or planted file is removed
     and the module compiled again;
   - an instance has a memory limit (never none), one memory, no table,
     and a deadline; without the epoch timer nothing runs at all;
   - only the Wasm features the compiler emits validate;
   - a module is measured before Cranelift compiles it;
   - a decode of an instance's output is bounded.
   Skipped without wasmtime (ol-dev:par). *)

module C = Oc_core

let fail fmt = Printf.ksprintf (fun s -> prerr_endline ("wasm_limits: " ^ s); exit 1) fmt
let ok = function Ok x -> x | Error e -> fail "unexpected error: %s" e
let is_error = function Ok _ -> false | Error _ -> true

let header = "\x00asm\x01\x00\x00\x00"

(* (memory (export "memory") 1)
   (func (export "loop") (loop (br 0)))
   (func (export "f") (result i32) (i32.const 7)) *)
let plain =
  header
  ^ "\x01\x08\x02\x60\x00\x00\x60\x00\x01\x7f"
  ^ "\x03\x03\x02\x00\x01"
  ^ "\x05\x03\x01\x00\x01"
  ^ "\x07\x15\x03\x06memory\x02\x00\x04loop\x00\x00\x01f\x00\x01"
  ^ "\x0a\x0e\x02\x07\x00\x03\x40\x0c\x00\x0b\x0b\x04\x00\x41\x07\x0b"

(* (table 1 funcref): valid MVP, but a store holds no table *)
let with_table = header ^ "\x04\x04\x01\x70\x00\x01"

(* two memories: the multi-memory proposal, which is off *)
let two_memories = header ^ "\x05\x05\x02\x00\x01\x00\x01"

let read_file path = In_channel.with_open_bin path In_channel.input_all
let write_file path s = Out_channel.with_open_bin path (fun oc -> output_string oc s)

(* Windows: who may do what with a path this test made *)
let icacls path args =
  if Sys.command (Filename.quote_command "icacls" ~stdout:Filename.null (path :: args)) <> 0 then fail "icacls failed"

let temp_dir () =
  let d = Filename.temp_file "ol_wasm_limits_" "" in
  Sys.remove d;
  Unix.mkdir d 0o700;
  (* the temporary directory itself may let others in, and what is made there with it *)
  if Sys.win32 then icacls d [ "/inheritance:r"; "/grant:r"; Sys.getenv "USERNAME" ^ ":(OI)(CI)F" ];
  d

let rec remove_tree path =
  if Sys.is_directory path then begin
    Array.iter (fun n -> remove_tree (Filename.concat path n)) (Sys.readdir path);
    Unix.rmdir path
  end
  else Sys.remove path

let artifacts dir = List.filter (fun n -> Filename.check_suffix n ".cwasm") (Array.to_list (Sys.readdir dir))
let leftovers dir = List.filter (fun n -> Filename.check_suffix n ".tmp") (Array.to_list (Sys.readdir dir))

let runs m =
  let i = ok (Wasmrt.instantiate ~max_memory:(1 lsl 20) ~timeout_ms:1000 m) in
  let f = ok (Wasmrt.func i "f" ":i") in
  if Wasmrt.call f [||] <> Some 7 then fail "the module does not compute 7"

(* the cache is given to the checks only when its ownership rule is in
   force here (POSIX, and the operator did not waive it) *)
let ownership_checked = Sys.unix && Sys.getenv_opt "OL_WASM_CACHE_SHARED" <> Some "1"

let cache_checks () =
  let dir = temp_dir () in
  Fun.protect ~finally:(fun () -> remove_tree dir) (fun () ->
    runs (ok (Wasmrt.compile ~cache_dir:dir plain));
    let name = match artifacts dir with [ n ] -> n | l -> fail "%d artifacts after one compile" (List.length l) in
    let path = Filename.concat dir name in
    let good = read_file path in
    if leftovers dir <> [] then fail "a temporary file was left behind";
    runs (ok (Wasmrt.compile ~cache_dir:dir plain));
    if read_file path <> good then fail "a hit rewrote the artifact";
    (* what stands in the file is never run unless its digest holds: each
       damaged file is replaced by the same good one, and the module runs *)
    let damaged what bytes =
      write_file path bytes;
      runs (ok (Wasmrt.compile ~cache_dir:dir plain));
      if read_file path <> good then fail "%s: the artifact was not made again" what
    in
    let flip at = String.mapi (fun k c -> if k = at then Char.chr (Char.code c lxor 0x40) else c) good in
    damaged "a flipped byte of the code" (flip (String.length good - 100));
    damaged "a flipped byte of the digest" (flip 20);
    damaged "a truncated file" (String.sub good 0 (String.length good / 2));
    damaged "an empty file" "";
    damaged "bytes with no header" (String.make 4096 '\xcc');
    (* a native artifact without the cache's header (what earlier versions
       wrote, and what someone would plant) is not handed to wasmtime *)
    let hlen = String.index_from good (String.index good '\n' + 1) '\n' + 1 in
    damaged "a bare native artifact" (String.sub good hlen (String.length good - hlen));
    (* Cache itself *)
    if not (Wasmrt.Cache.write dir "x.bin" "payload") then fail "Cache.write failed";
    if Wasmrt.Cache.read ~limit:100 dir "x.bin" <> Some "payload" then fail "Cache.read lost the payload";
    if Wasmrt.Cache.read ~limit:3 dir "x.bin" <> None then fail "Cache.read ignored its limit";
    if Wasmrt.Cache.read ~limit:100 dir "absent.bin" <> None then fail "Cache.read made up a file";
    (* one over the limit was removed: again, for the checks of who may write it *)
    if not (Wasmrt.Cache.write dir "x.bin" "payload") then fail "Cache.write failed";
    if Sys.win32 && Sys.getenv_opt "OL_WASM_CACHE_SHARED" <> Some "1" then begin
      (* the same by access lists: Everyone (S-1-1-0) may read, and nothing more *)
      let everyone what rights = icacls what [ "/grant:r"; "*S-1-1-0:" ^ rights ] in
      everyone dir "(RX)";
      if Wasmrt.Cache.read ~limit:100 dir "x.bin" <> Some "payload" then fail "a directory others may only read was refused";
      everyone dir "(M)";
      if Wasmrt.Cache.read ~limit:100 dir "x.bin" <> None then fail "a cache directory everyone can write was read";
      if Wasmrt.Cache.write dir "z.bin" "payload" then fail "a cache directory everyone can write was written";
      icacls dir [ "/remove"; "*S-1-1-0" ];
      let file = Filename.concat dir "x.bin" in
      everyone file "(M)";
      if Wasmrt.Cache.read ~limit:100 dir "x.bin" <> None then fail "a file everyone can write was read";
      icacls file [ "/remove"; "*S-1-1-0" ];
      if Wasmrt.Cache.read ~limit:100 dir "x.bin" <> Some "payload" then fail "a private file was refused"
    end;
    if ownership_checked then begin
      (* a file someone else could have written is not read (and not
         removed: it is not ours to remove) *)
      Unix.chmod path 0o666;
      runs (ok (Wasmrt.compile ~cache_dir:dir plain));
      Unix.chmod path 0o644;
      ignore (Wasmrt.Cache.write dir "y.bin" "payload");
      Unix.chmod (Filename.concat dir "y.bin") 0o666;
      if Wasmrt.Cache.read ~limit:100 dir "y.bin" <> None then fail "a world-writable file was read";
      Unix.chmod (Filename.concat dir "y.bin") 0o644;
      (* nor is anything in a directory others can write *)
      Unix.chmod dir 0o777;
      if Wasmrt.Cache.read ~limit:100 dir "x.bin" <> None then fail "a world-writable cache directory was read";
      if Wasmrt.Cache.write dir "z.bin" "payload" then fail "a world-writable cache directory was written";
      write_file path (String.make 4096 '\xcc');
      runs (ok (Wasmrt.compile ~cache_dir:dir plain));
      if read_file path <> String.make 4096 '\xcc' then fail "a refused cache directory was written";
      Unix.chmod dir 0o700;
      if Wasmrt.Cache.read ~limit:100 dir "x.bin" <> Some "payload" then fail "a private file was refused";
      (* a link in place of the directory *)
      let link = dir ^ ".link" in
      (try Unix.symlink dir link with Unix.Unix_error _ -> ());
      if Sys.file_exists link then begin
        let got = Wasmrt.Cache.read ~limit:100 link "x.bin" in
        Sys.remove link;
        if got <> None then fail "a cache directory was followed through a link"
      end
    end)

let limit_checks () =
  let m = ok (Wasmrt.compile plain) in
  if not (is_error (Wasmrt.instantiate ~max_memory:0 m)) then fail "an instance without a memory limit was made";
  if not (is_error (Wasmrt.instantiate ~max_memory:(-1) m)) then fail "a negative memory limit was accepted";
  (* one page asked for, less allowed *)
  if not (is_error (Wasmrt.instantiate ~max_memory:1024 m)) then fail "the memory limit does not bind";
  let i = ok (Wasmrt.instantiate ~max_memory:(1 lsl 20) ~timeout_ms:50 m) in
  let loop = ok (Wasmrt.func i "loop" ":") in
  let t0 = Unix.gettimeofday () in
  if Wasmrt.call loop [||] <> None then fail "an endless loop returned";
  if Unix.gettimeofday () -. t0 > 5. then fail "the deadline came late";
  if not (is_error (Result.bind (Wasmrt.compile with_table) (fun m -> Wasmrt.instantiate m)))
  then fail "a module with a table was instantiated";
  if not (is_error (Wasmrt.compile two_memories)) then fail "a module with two memories validated"

(* a header that names the same long string for thousands of rows: the
   decode stops at its budget instead of copying it thousands of times *)
let decode_checks () =
  let m = ok (Wasmrt.compile plain) in
  let i = ok (Wasmrt.instantiate ~max_memory:(1 lsl 20) m) in
  let schemas = [ [ C.TStr ] ] in
  let long = String.make 20000 'x' in
  let facts = [ [ [ C.VStr long ] ] ] in
  let base = 30000 in
  if Wasmio.write_rels i schemas facts base = None then fail "write_rels refused";
  if Wasmio.read_rels i schemas base <> Some facts then fail "read_rels (write_rels x) <> x";
  let word at =
    match Wasmrt.read i at 4 with
    | Some s -> Char.code s.[0] lor (Char.code s.[1] lsl 8) lor (Char.code s.[2] lsl 16) lor (Char.code s.[3] lsl 24)
    | None -> fail "memory read refused" in
  let rows = word base and count = word (base + 4) in
  if count <> 1 then fail "the image's header is not (pointer, count)";
  let p = word rows and len = word (rows + 4) in
  if len <> String.length long then fail "the image's row is not (pointer, length)";
  let le x = String.init 4 (fun k -> Char.chr ((x lsr (8 * k)) land 255)) in
  let n = 3000 in
  let table = String.concat "" (List.init n (fun _ -> le p ^ le len)) in
  if not (Wasmrt.write i 2048 table && Wasmrt.write i 1024 (le 2048 ^ le n)) then fail "memory write refused";
  if Wasmio.read_rels i schemas 1024 <> None then fail "a decode read 60 MB out of a 64 KiB memory";
  if Wasmio.read_rels ~budget:1000 i schemas base <> None then fail "a decode ignored its budget";
  (* the honest image still reads *)
  if Wasmio.read_rels i schemas base <> Some facts then fail "the honest image no longer reads"

(* what Cranelift is given is measured first: [n] bytes of nop in one
   function, or in functions of one page each *)
let leb n =
  let rec go n = if n < 128 then String.make 1 (Char.chr n) else String.make 1 (Char.chr (n land 127 lor 128)) ^ go (n lsr 7) in
  go n
let section id body = String.make 1 (Char.chr id) ^ leb (String.length body) ^ body
let nops ~functions n =
  let body = let code = "\x00" ^ String.make n '\x01' ^ "\x0b" in leb (String.length code) ^ code in
  header ^ section 1 "\x01\x60\x00\x00"
  ^ section 3 (leb functions ^ String.make functions '\x00')
  ^ section 10 (leb functions ^ String.concat "" (List.init functions (fun _ -> body)))

let size_checks () =
  let refused what want m =
    match Wasmrt.compile m with
    | Ok _ -> fail "%s was compiled" what
    | Error e -> if not (String.starts_with ~prefix:want e) then fail "%s: another refusal: %s" what e in
  if Wasmrt.sizes plain <> (String.length plain, 7) then fail "the largest function of a small module";
  ignore (ok (Wasmrt.compile (nops ~functions:3 100)));
  if snd (Wasmrt.sizes (nops ~functions:3 100)) <> 102 then fail "a function's size";
  let limits () =
    let { Wasmrt.module_bytes; function_bytes } = !Wasmrt.size_limits in
    refused "a function past the limit" "one function" (nops ~functions:1 function_bytes);
    refused "a module past the limit" "the program's Wasm module" (nops ~functions:(module_bytes / 1000000 + 1) 1000000) in
  limits ();
  let a_mebibyte = nops ~functions:1 (1 lsl 20) in
  ignore (ok (Wasmrt.compile a_mebibyte));
  Wasmrt.(with_size_limits sandbox_sizes) (fun () ->
    refused "a function past the sandbox's limit" "one function" a_mebibyte;
    limits ());
  ignore (ok (Wasmrt.compile a_mebibyte));
  (* lengths that lie are wasmtime's to refuse, and never read past the end *)
  List.iter (fun cut -> if not (is_error (Wasmrt.compile (String.sub plain 0 cut))) then fail "a module cut at %d validated" cut)
    [ 9; 40; String.length plain - 1 ];
  refused "a section longer than the module" "compile:" (header ^ "\x0a\xff\xff\xff\xff\x0f")

(* one function, its type given, using something past what the compiler emits *)
let feature_checks () =
  let one ty body = header ^ section 1 ("\x01\x60" ^ ty) ^ section 3 "\x01\x00" ^ section 5 "\x01\x00\x01"
    ^ section 10 ("\x01" ^ leb (String.length body + 2) ^ "\x00" ^ body ^ "\x0b") in
  (* memory.fill (bulk memory) and a function of two results (multi-value) stay on *)
  ignore (ok (Wasmrt.compile (one "\x00\x00" "\x41\x00\x41\x00\x41\x00\xfc\x0b\x00")));
  ignore (ok (Wasmrt.compile (one "\x00\x02\x7f\x7f" "\x41\x01\x41\x02")));
  let off what m = if not (is_error (Wasmrt.compile m)) then fail "%s is on" what in
  off "simd" (one "\x00\x00" "\x41\x00\xfd\x0f\x1a");
  off "threads" (one "\x00\x00" "\xfe\x03\x00");
  off "tail calls" (one "\x00\x00" "\x12\x00");
  off "reference types" (one "\x00\x00" "\xd0\x70\x1a");
  off "exceptions" (one "\x00\x00" "\x1f\x40\x00\x0b");
  off "wide arithmetic" (one "\x00\x02\x7e\x7e" "\x42\x01\x42\x01\xfc\x15");
  off "memory64" (header ^ section 5 "\x01\x04\x01");
  off "shared memory" (header ^ section 5 "\x01\x03\x01\x01");
  off "custom page sizes" (header ^ section 5 "\x01\x08\x01\x00");
  off "gc types" (header ^ section 1 "\x01\x5f\x00");
  off "typed function references" (header ^ section 1 "\x02\x60\x00\x00\x60\x01\x64\x00\x00");
  off "a component" "\x00asm\x0d\x00\x01\x00"

(* a relation of many small rows, all naming the same few bytes: paid for
   before any row is made, by the prepared decoder as by the general one *)
let row_checks () =
  let m = ok (Wasmrt.compile plain) in
  let i = ok (Wasmrt.instantiate ~max_memory:(1 lsl 20) m) in
  let schemas = [ [ C.TInt ] ] in
  let facts = [ List.init 1000 (fun k -> [ C.VInt (Big_int_Z.big_int_of_int k) ]) ] in
  if Wasmio.write_rels i schemas facts 1024 = None then fail "write_rels refused";
  let c = Wasmio.prepare schemas in
  let view = Wasmrt.view i in
  if Wasmio.decode c view 1024 <> Some facts then fail "decode (write x) <> x";
  let cost = 8 + 1000 * (8 + Wasmio.row_cost) in
  if Wasmio.decode ~budget:cost c view 1024 <> Some facts then fail "a decode within its budget was refused";
  if Wasmio.decode ~budget:(cost - 1) c view 1024 <> None then fail "decode ignored its budget";
  if Wasmio.decode_reusing ~budget:(cost - 1) (Wasmio.reuse ()) c view 1024 <> None then fail "decode_reusing ignored its budget";
  let nested = Wasmio.prepare [ [ C.TList C.TInt ] ] in
  if Wasmio.decode ~budget:100 nested view 1024 <> None then fail "the structured decoder ignored its budget"

(* registering a program again replaces its binding: the instance the old
   one held is dropped, not kept behind it *)
let register_checks () =
  let ir = Obj.repr "a program" in
  Gir_hook.with_context (Gir_hook.context ()) (fun () ->
    let held = Weak.create 1 in
    let first = ref (Bytes.make 100 'x') in
    Weak.set held 0 (Some !first);
    (let b = !first in Gir_hook.register Gir_hook.Step ir (fun _ -> Obj.repr b));
    first := Bytes.empty;
    for _ = 1 to 3 do Gir_hook.register Gir_hook.Step ir (fun x -> x) done;
    Gir_hook.register Gir_hook.Load ir (fun x -> x);
    Gc.full_major ();
    if Weak.check held 0 then fail "a replaced registration is still held";
    if Gir_hook.lookup Gir_hook.Step ir = None || Gir_hook.lookup Gir_hook.Load ir = None then fail "a registration was lost")

(* run in a child process, with the environment the parent chose *)
(* (func (export "count") (param i32) (result i32)
     (loop (br_if 0 (local.tee 0 (i32.sub (local.get 0) (i32.const 1))))) (local.get 0)) *)
let counting =
  header ^ "\x01\x06\x01\x60\x01\x7f\x01\x7f" ^ "\x03\x02\x01\x00"
  ^ "\x07\x09\x01\x05count\x00\x00"
  ^ "\x0a\x12\x01\x10\x00\x03\x40\x20\x00\x41\x01\x6b\x22\x00\x0d\x00\x0b\x20\x00\x0b"

(* Calls that compute for a fifth of their time limit, on a processor that eight
   other processes want too: they wait for longer than the limit, and finish. *)
let contended () =
  let m = ok (Wasmrt.compile counting) in
  let count i = ok (Wasmrt.func i "count" "i:i") in
  let free = ok (Wasmrt.instantiate ~timeout_ms:0 m) in
  let cost n = let t = Sys.time () in
    if Wasmrt.call (count free) [| n |] <> Some 0 then fail "count"; Sys.time () -. t in
  let rec size n = if cost n >= 0.05 || n > 1 lsl 29 then n else size (2 * n) in
  let n = size (1 lsl 20) in
  let n = int_of_float (float_of_int n *. 0.05 /. Float.max 0.001 (cost n)) in
  let i = ok (Wasmrt.instantiate ~timeout_ms:250 m) in
  let waited = ref 0. in
  for _ = 1 to 6 do
    let t = Unix.gettimeofday () in
    if Wasmrt.call (count i) [| n |] <> Some 0 then
      fail "a call was stopped for the time other processes had the processor: %s" (Wasmrt.last_error ());
    waited := Float.max !waited (Unix.gettimeofday () -. t)
  done;
  Printf.printf "wasm_limits: a call of 50 ms took %.0f ms on a shared processor, limit 250\n%!" (!waited *. 1000.);
  (* what does not end still does not get more than its own time *)
  let t = Sys.time () in
  if Wasmrt.call (count i) [| 0 |] <> None then fail "2^32 steps in 250 ms";
  if Sys.time () -. t > 1.25 then fail "a call computed for %.2f s, limit 0.25" (Sys.time () -. t)

let contended_check () =
  match In_channel.with_open_bin "/proc/self/status" In_channel.input_all with
  | exception Sys_error _ -> ()
  | status ->
      let field = "Cpus_allowed_list:" in
      let line = List.find (String.starts_with ~prefix:field) (String.split_on_char '\n' status) in
      let list = String.trim (String.sub line (String.length field) (String.length line - String.length field)) in
      let cpu = List.hd (String.split_on_char ',' (List.hd (String.split_on_char '-' list))) in
      let run what =
        Unix.create_process "taskset" [| "taskset"; "-c"; cpu; Sys.executable_name; what |] Unix.stdin Unix.stdout Unix.stderr in
      if Sys.command "command -v taskset >/dev/null" = 0 then begin
        let others = List.init 8 (fun _ -> run "busy") in
        let status = snd (Unix.waitpid [] (run "contended")) in
        List.iter (fun p -> Unix.kill p Sys.sigkill; ignore (Unix.waitpid [] p)) others;
        if status <> Unix.WEXITED 0 then fail "the contended check failed"
      end

let child what =
  match what with
  | "contended" -> contended ()
  | "busy" -> let t = Unix.gettimeofday () in while Unix.gettimeofday () -. t < 60. do () done
  | "no-ticker" ->
      (* OL_WASM_FAULT_TICKER=1: the epoch timer does not start, so there
         is no engine: every entry point refuses, every time *)
      for _ = 1 to 2 do
        if not (is_error (Wasmrt.compile plain)) then fail "a module was compiled with no epoch timer"
      done
  | "bad-memory" | "bad-timeout" ->
      let m = ok (Wasmrt.compile plain) in
      if not (is_error (Wasmrt.instantiate m)) then fail "a mistyped limit was read as the default";
      (* a limit given by the caller does not depend on the mistyped one *)
      if what = "bad-memory" && is_error (Wasmrt.instantiate ~max_memory:(1 lsl 20) ~timeout_ms:1000 m)
      then fail "an explicit limit was refused"
  | _ -> fail "unknown child %s" what

let in_child what env =
  let env = Array.append (Unix.environment ()) env in
  let pid = Unix.create_process_env Sys.executable_name [| Sys.executable_name; what |] env Unix.stdin Unix.stdout Unix.stderr in
  match Unix.waitpid [] pid with
  | _, Unix.WEXITED 0 -> ()
  | _ -> fail "the %s check failed" what

let () =
  if not Wasmrt.available then print_endline "wasm_limits: skipped (no wasmtime)"
  else if Array.length Sys.argv > 1 then child Sys.argv.(1)
  else begin
    cache_checks ();
    limit_checks ();
    decode_checks ();
    row_checks ();
    size_checks ();
    feature_checks ();
    register_checks ();
    contended_check ();
    in_child "no-ticker" [| "OL_WASM_FAULT_TICKER=1" |];
    in_child "bad-memory" [| "OL_WASM_MAX_MEMORY=lots" |];
    in_child "bad-memory" [| "OL_WASM_MAX_MEMORY=0" |];
    in_child "bad-timeout" [| "OL_WASM_TIMEOUT_MS=soon" |];
    print_endline "wasm_limits: ok"
  end
