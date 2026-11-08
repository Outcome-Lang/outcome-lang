(** OCaml bindings to wasmtime (TRUSTED, research_notes/wasm_backend.md,
    "Trusted surface"): compile a Wasm module, instantiate it, call its
    exported functions, read and write its linear memory. A trap is a bail:
    calls return [None]. Built without wasmtime (outside the ol-dev:wasmrt
    image), [available] is false and every operation fails. *)

type modl
(** A compiled module. *)

type inst
(** An instance of a module, in a store of its own, with its exported
    memory "memory" if it has one. *)

type func
(** An exported function of an instance, its type checked. *)

val available : bool
(** Built against wasmtime. *)

val version : string
(** wasmtime's version ("none" without it). *)

val last_error : unit -> string
(** The message of the last operation that failed (an error or a trap). *)

val compile : ?cache_dir:string -> string -> (modl, string) result
(** [compile ?cache_dir bytes]: validates and compiles a Wasm binary
    (Cranelift, opt-level speed). With [cache_dir], the native code is kept
    in [cache_dir/<digest>.cwasm], keyed by a digest of wasmtime's version and
    the bytes, and reused by later calls with the same bytes (a file that
    fails to load is compiled again and replaced). *)

val instantiate : ?max_memory:int -> ?timeout_ms:int -> modl -> (inst, string) result
(** A new instance of the module (no imports), in a store whose linear
    memory may grow to at most [max_memory] bytes (memory.grow past it
    returns -1; default OL_WASM_MAX_MEMORY, else 1 GiB; <= 0: unlimited),
    and whose calls trap (a bail: [None]) after about [timeout_ms]
    milliseconds (epoch interruption, 10 ms granularity; default
    OL_WASM_TIMEOUT_MS, else 5000; <= 0: no limit). *)

val set_timeout : inst -> int -> unit
(** Changes the instance's per-call time limit (milliseconds, <= 0: none). *)

type view = (char, Bigarray.int8_unsigned_elt, Bigarray.c_layout) Bigarray.Array1.t

val view : inst -> view
(** The instance's memory itself, not a copy (empty without a memory).
    Valid only until the next call into the instance (memory.grow may move
    it) and while the instance lives: read it at once. *)

val func : inst -> string -> string -> (func, string) result
(** [func i name sig]: the export [name], which must be a function of type
    [sig]: parameter kinds, a colon, the result kind (at most one), each
    ['i'] for i32 or ['I'] for i64: ["i:"] is (i32) -> (), [":i"] is () -> i32. *)

val call : func -> int array -> int option
(** Calls the function with as many arguments as it has parameters (an i32
    parameter takes the argument's low 32 bits; an i32 result is
    sign-extended). [Some r] ([Some 0] for no result), or [None] if it
    trapped, failed, or returned an i64 outside OCaml's int range. *)

val mem_size : inst -> int
(** The memory's size in bytes (0 without a memory). *)

val get_byte : inst -> int -> int
(** The byte at an address, or -1 outside memory. *)

val read : inst -> int -> int -> string option
(** [read i pos len]: a copy of bytes [pos, pos+len), [None] if any is outside memory. *)

val write : inst -> int -> string -> bool
(** [write i pos s]: writes [s] at [pos]; false (nothing written) if it would not fit. *)
