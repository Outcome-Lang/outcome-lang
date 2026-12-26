(** OCaml bindings to wasmtime (TRUSTED, docs/archive/research/wasm_backend.md,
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
    (Cranelift, opt-level speed; only the MVP, bulk memory and multi-value
    are accepted). With [cache_dir], the native code is kept in
    [cache_dir/<digest>.cwasm], keyed by a digest of wasmtime's version and
    the bytes, and reused by later calls with the same bytes. Native code
    is only read back through {!Cache}: from a directory no one else can
    write, whole, with its digest checked; a file that fails is removed and
    the module compiled again. The OCaml runtime lock is released while
    Cranelift runs. *)

val compile_file : ?cache_dir:string -> string -> (modl, string) result
(** Like [compile], reading a portable Wasm file. Cache hits stream its
    digest and read the checked native image once. *)

(** Files this process may read back as its own earlier work: the comment
    in wasmrt.ml says exactly what is and is not checked. *)
module Cache : sig
  val read : limit:int -> string -> string -> string option
  (** [read ~limit dir name]: the payload [write] stored, when [dir] and
      the file are [trusted], the payload is at most [limit] bytes and its
      SHA-256 holds. A damaged file is removed. *)

  val trusted : string -> (Unix.file_kind, string) result
  (** The directory or file (not a link) at a path belongs to this user or
      root and no one else can write it: its mode on POSIX, its access list
      on Windows. [Error why] otherwise. OL_WASM_CACHE_SHARED=1: the operator
      answers for it, and only what is there is looked at. *)

  val write : string -> string -> string -> bool
  (** [write dir name payload]: stores it ([dir] made with mode 0700 when
      missing) through an exclusive temporary file, fsync and rename; false
      when the cache cannot be used or written (never an exception). *)
end

val sizes : string -> int * int
(** A module's bytes and its largest function's. [compile] refuses more than
    the limits in force before Cranelift sees it. *)

type size_limits = { module_bytes : int; function_bytes : int }

val size_limits : size_limits ref
(** 128 MiB, and 8 MiB for one function. *)

val sandbox_sizes : size_limits
(** 16 MiB, and 1 MiB for one function: what an untrusted program gets. *)

val with_size_limits : size_limits -> (unit -> 'a) -> 'a

val compile_channel : ?cache_dir:string -> in_channel -> (modl, string) result
(** Compile from the start of an open, seekable module, including on cache misses. *)

val instantiate : ?max_memory:int -> ?timeout_ms:int -> modl -> (inst, string) result
(** A new instance of the module (no imports), in a store whose linear
    memory may grow to at most [max_memory] bytes (memory.grow past it
    returns -1; default OL_WASM_MAX_MEMORY, else 1 GiB), which holds that
    one instance, one memory and no table, and whose calls trap (a bail:
    [None]) after about [timeout_ms] milliseconds of their thread's CPU time,
    and at ten times that of wall time (epoch interruption, 10 ms
    granularity; default OL_WASM_TIMEOUT_MS, else 5000; <= 0: no limit). There is no unlimited memory: [max_memory <= 0], or an
    OL_WASM_MAX_MEMORY / OL_WASM_TIMEOUT_MS that is not such a number, is an
    [Error]. So is an engine whose epoch timer could not be started.
    The instance belongs to the domain that made it: used from another
    domain, every operation fails (a bail) instead of racing. *)

val free_instance : inst -> unit
(** Immediately releases the instance's wasmtime store and linear memory
    without waiting for GC finalization. Safe to call more than once. *)

val set_timeout : inst -> int -> unit
(** Changes the instance's per-call time limit (milliseconds, <= 0: none). *)

type view = (char, Bigarray.int8_unsigned_elt, Bigarray.c_layout) Bigarray.Array1.t

val view : inst -> view
(** The instance's memory itself, not a copy (empty without a memory).
    Valid only until the next call into the instance (memory.grow may move
    it) and while the instance lives: read it at once, or check it with
    [view_ok] before each use, and never keep it (or a closure over it)
    longer than the instance. *)

val func : inst -> string -> string -> (func, string) result
(** [func i name sig]: the export [name], which must be a function of type
    [sig]: parameter kinds, a colon, the result kind (at most one), each
    ['i'] for i32 or ['I'] for i64: ["i:"] is (i32) -> (), [":i"] is () -> i32. *)

val call : func -> int array -> int option
(** Calls the function with as many arguments as it has parameters (an i32
    parameter takes the argument's low 32 bits; an i32 result is
    sign-extended). [Some r] ([Some 0] for no result), or [None] if it
    trapped, failed, or returned an i64 outside OCaml's int range. *)

val call_u32 : func -> int array -> int option
(** [call] for a function whose i32 result is an address or a size: the
    result unsigned (0 .. 2^32-1). *)

val mem_size : inst -> int
(** The memory's size in bytes (0 without a memory). *)

val get_byte : inst -> int -> int
(** The byte at an address, or -1 outside memory. *)

val read : inst -> int -> int -> string option
(** [read i pos len]: a copy of bytes [pos, pos+len), [None] if any is outside memory. *)

val write : inst -> int -> string -> bool
(** [write i pos s]: writes [s] at [pos]; false (nothing written) if it would not fit. *)

(** {2 The carried step's fast path (no OCaml allocation)} *)

val call1_i32 : func -> int -> int
(** [call1_i32 f x] for a function of type (i32) -> i32 (any other gives
    -1): its result as an unsigned 32-bit value, or -1 if it trapped or
    failed (a bail, as [call]'s [None]). *)

type glob
(** An exported mutable i32 global of an instance. *)

val global : inst -> string -> (glob, string) result
(** The export [name], which must be a mutable i32 global. *)

val global_get : inst -> glob -> int
(** Its value, unsigned (0 .. 2^32-1); -1 if the instance was freed. *)

val global_set : inst -> glob -> int -> bool
(** Sets it to the int's low 32 bits; false if that failed. *)

val step_fast : inst -> glob -> glob -> func -> view -> int array -> int -> int -> int
(** Fused carried-step call (no OCaml allocation): sets [hp] to [new_hp],
    calls [step arg], writes [ctop] into [out.(0)] and whether [view] still
    matches linear memory (0 or 1) into [out.(1)], and returns the unsigned
    32-bit step result (or -1 on trap/error). *)

val mem_reserve : inst -> int -> bool
(** [mem_reserve i top]: the memory holds at least [top] bytes, grown by
    whole pages if needed (as the modules' [alloc] grows it); false if
    [top] is 2^32 or more or the memory cannot grow that far. *)

val mem_sum32 : inst -> int -> int -> int -> int array -> int
(** [mem_sum32 i pos count stride offs]: the sum of the little-endian u32
    words at [pos + r * stride + o] for [r < count] and [o] in [offs], read
    in place; -1 if any lies outside memory. *)

val view_ok : inst -> view -> bool
(** The view still is the memory (no memory.grow since it was taken): it
    may be used again instead of a new [view]. *)

val view_blit : view -> int -> string -> bool
(** [view_blit v pos s]: writes [s] at [pos] of any byte view; false
    (nothing written) if it would not fit. *)

val view_sub : view -> int -> int -> string
(** [view_sub v pos len]: a copy of [pos, pos+len) of a byte view (""
    when out of range: callers check the range first). *)

val view_eq : view -> int -> string -> bool
(** [view_eq v pos s]: whether the bytes at [pos] of a byte view are
    [s]'s (false when [s] would not fit there). *)
