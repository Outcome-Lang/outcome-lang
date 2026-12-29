(** * Extraction of the verified core to OCaml.

    What runs is the code that was proved: the checkers ([wf_prog], the
    property, key, answer, liveness and flow checks, and their cached forms
    from [Cache.v]), one reaction ([tick]) and the ways of running it that are
    proved to compute the same thing (the incremental tick through its carried
    state, [IncrState.ist_tick], on relation ids once a tick has run ([IdMap]);
    parallel and partition-local ticks,
    [Parallel.v], [Partition.v], [PLocal.v]), the outcome monitors, the
    platform's input facts and wire format, and replication ([share_all],
    [conn_sync] and the rest of [Replica.v] and [Share.v]). The list at the
    end of this file is the whole interface.

    [itick], [iplan_of], [pst_init] and [pst_db] are extracted for the bench
    and test tools ([runtime/bench/incrcheck.ml], [incrprobe.ml], [fzprof.ml],
    [suite.ml]) only: called
    directly, they bypass the checks [ist_tick] makes before an incremental
    tick (a well-formed program, a sorted, well-typed state, well-typed
    inputs), which [IncrProof.itick_spec] assumes. The server goes through
    [ist_new], [ist_with] and [ist_tick].

    Integers map to exact arbitrary-precision integers (Zarith, via the
    standard library's [ExtrOcamlZBigInt]); there is no mapping onto machine
    ints, so arithmetic keeps its proved meaning and cannot overflow; strings
    map to native OCaml strings via the standard library's
    [ExtrOcamlNativeString]; [nat] maps to machine ints. [nat] is used for
    fuel, step budgets, lengths, list positions, and small digit values
    ([Protocol.digit_of], [Platform.hexv]: at most 15), none of which come
    near [max_int]. A number that a program or a client writes is compared as
    an integer before it becomes a [nat] ([Protocol.dec_len], [TopK.win_read],
    [CostPlan.glen], [Bound.zbound]). Behind that, the two conversions fail
    instead of wrapping: [PosDef.Pos.to_nat] (and so [Z.to_nat] and [N.to_nat]) runs
    as Zarith's conversion, which raises [Failure] for a number that is no
    machine int, and [N.of_nat] raises [Invalid_argument] for a negative one;
    [runtime/test/long_numbers.ml] checks both, at the boundary too.

    Trusted realizations beyond the standard library's: [str_cmp] (proved a
    strict total order in [Order.v], as lexicographic comparison of character
    codes with prefixes first) runs as OCaml's native string comparison, which
    is the same order. [runtime/test/str_cmp_agrees.ml] checks the two agree.
    [ceq] (character equality via bytes) runs as [Char.equal];
    [runtime/test/ceq_agrees.ml] checks it against [N_of_ascii] on all pairs.
    [fact_cmp] runs as [fact_cmp_def] after a physical equality test: a fact
    compared with itself (the same object) is [Eq] ([fact_cmp_refl]);
    [runtime/test/fact_cmp_agrees.ml] checks the two agree.
    [str_rewrite] (character-wise rewriting, defined over character lists) runs
    as a buffer loop; it is used by [escape] and by the [lower] and [upper]
    built-ins; [runtime/test/escape_agrees.ml] checks [escape] against the
    list-based [escape_ref] on random strings. The byte-string built-ins
    ([Expr.str_slice], [str_slice_chars], [str_byte], [str_of_byte], [str_find], [str_splits],
    [str_repeat], defined on byte lists) run as OCaml string operations;
    [runtime/test/bytes_agrees.ml] checks each against its list-based
    definition ([slice_l], [cslice_l], [byte_l], [of_byte_l], [find_l], [split_l],
    [repeat_l]). [Props.refute_fuel], a
    constant in Rocq, runs as a mutable budget (see its realization below). *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt ExtrOcamlZBigInt ExtrOcamlNativeString.
From Stdlib Require Import ZArith String List.
From OC Require Import Types Crypto Order Expr Cost Bound DbSize TickLimit Rules Outcomes Props Surface Protocol Json Platform Replica Temporal Static Answers Cache Live Flow Parallel Share Partition PLocal Incr IncrState Carried Keep Plan Grid GridPlan IvmTick CostRule CostStratum CostNext CostIncr CostAnalysis CostCheck Gir GirGen GirSkip GirSkipW GirIndex GirOrder GirDelta GirDeltaOrder GirDeltaPage GirServer WasmCodec.
From OC Require WasmSubEncode GirWasm GirWasmBench GirFuse GirFuseGroup GirFuseView GirFuseRespProg GirFuseFold GirFuseTab GirFuseLines GirFuseReach GirRetain WasmLib WasmGroupV WasmGroupFold WasmTabFold WasmClosure GirWasmEntry GirWasmKeepView GirWasmReclaim WasmAppendFast WasmTabFoldDense WasmAppendP WasmTabFoldP WasmGroupFoldP.
From OC Require ShowKey GirFuseCount WasmClosure2 ByteTable BoundedIter StackFrame WasmLocalFrame.
From OC Require ArtifactTranslation.
From OC Require Codec.
From OC Require Symbols SymbolsGir SymbolsDelta.
From OC Require GirWasmEndToEndW GirWasmSkipWFused.
From OC Require GirDeltaAgg.
From OC Require GirDeltaExtrema.
From OC Require Demand GirLookup GirSimp Reuse CostRoute WasmCost GirWasmBound.

Extraction Language OCaml.
(* nat is already a nonnegative machine int under ExtrOcamlNatInt. The
   default recursive conversion increments once per unit, making generated
   page IDs (millions) stall cost analysis. This exact conversion allocates
   the corresponding binary natural directly. *)
Extract Constant N.of_nat =>
  "(fun n -> if n < 0 then invalid_arg ""N.of_nat: a machine integer overflowed"" else Big_int_Z.big_int_of_int n)".
(* The other way, one bit at a time by definition (quadratic in a long
   number), and without a check it would wrap past max_int. *)
Extract Constant PosDef.Pos.to_nat => "Big_int_Z.int_of_big_int".
(* These Nat aliases are not all covered by ExtrOcamlNatInt. Their unary
   definitions otherwise recurse once per unit of a bound. Comparison must
   also avoid computing S n, which can overflow at the machine boundary. *)
Extract Inlined Constant Nat.max => "Stdlib.max".
Extract Inlined Constant Nat.min => "Stdlib.min".
Extract Inlined Constant Nat.ltb => "(fun (a : int) b -> a < b)".
Extract Constant Bound.simpl_limit => "32767".
Extraction NoInline ready_rows.
Extraction NoInline SparseIndex.snapshot_rows.
(* Pure, closure-local compiler sharing; no global cache or application data. *)
Extract Constant GirWasm.memo_body =>
  "(fun f -> let cache = Hashtbl.create 4 in fun key ->
     match Hashtbl.find_opt cache key with
     | Some value -> value
     | None -> let value = f key in Hashtbl.add cache key value; value)".

(* Pure cost-analysis tables depend only on the immutable plan, keys and
   column limits. A single-entry cache avoids rebuilding them for every rule
   and column. No application facts enter these caches. Differential fixtures
   compare the results with tab_upto/dtab_upto across changed contexts. *)
(* These realizations preserve the exact immutable expression, including
   unchanged nodes. Each memo belongs to one substitution context. *)
Extract Constant Bound.memo_eb =>
  "(fun eb -> let previous = ref None in fun n g ->
     match !previous with Some (m,h,v) when n = m && (g == h || g = h) -> v
     | _ -> let v = eb n g in previous := Some (n,g,v); v)".
Extract Constant Bound.bsubst =>
  "(fun i q ->
     let module H = Hashtbl.Make(struct type t = bexp let equal a b = a == b let hash = Hashtbl.hash end) in
     let memo = H.create 64 in
     let rec go p = match H.find_opt memo p with Some v -> v | None ->
       let v = match p with
         | BC _ -> p | BV j -> if i = j then q else p
         | BAdd(a,b) -> let x = go a and y = go b in if x == a && y == b then p else BAdd(x,y)
         | BMul(a,b) -> let x = go a and y = go b in if x == a && y == b then p else BMul(x,y)
         | BMax(a,b) -> let x = go a and y = go b in if x == a && y == b then p else BMax(x,y)
         | BW a -> let x = go a in if x == a then p else BW x
         | BDiv16 a -> let x = go a in if x == a then p else BDiv16 x
         | BShowC a -> let x = go a in if x == a then p else BShowC x in
       H.add memo p v; v in go)".
Extract Constant Bound.msubst =>
  "(fun n f ->
     let module H = Hashtbl.Make(struct type t = bexp let equal a b = a == b let hash = Hashtbl.hash end) in
     let memo = H.create 64 and count = List.length f in
     let rec go p = match H.find_opt memo p with Some v -> v | None ->
       let v = match p with
         | BC _ -> p | BV i -> if n <= i && i - n < count then List.nth f (i-n) else p
         | BAdd(a,b) -> let x = go a and y = go b in if x == a && y == b then p else BAdd(x,y)
         | BMul(a,b) -> let x = go a and y = go b in if x == a && y == b then p else BMul(x,y)
         | BMax(a,b) -> let x = go a and y = go b in if x == a && y == b then p else BMax(x,y)
         | BW a -> let x = go a in if x == a then p else BW x
         | BDiv16 a -> let x = go a in if x == a then p else BDiv16 x
         | BShowC a -> let x = go a in if x == a then p else BShowC x in
       H.add memo p v; v in go)".
Extract Constant Bound.bexp_eq_dec =>
  "(fun a b ->
     let module H = Hashtbl.Make(struct type t = bexp * bexp
       let equal (a,b) (c,d) = a == c && b == d let hash = Hashtbl.hash end) in
     let memo = H.create 32 in
     let rec eq a b = a == b || match H.find_opt memo (a,b) with Some v -> v | None ->
       let v = match a,b with
         | BC x,BC y | BV x,BV y -> x = y
         | BAdd(a,b),BAdd(c,d) | BMul(a,b),BMul(c,d) | BMax(a,b),BMax(c,d) -> eq a c && eq b d
         | BW a,BW b | BDiv16 a,BDiv16 b | BShowC a,BShowC b -> eq a b | _ -> false in
       H.add memo (a,b) v; v in eq a b)".
Extract Constant Bound.bmax_has =>
  "(fun a root ->
     let module H = Hashtbl.Make(struct type t = bexp let equal a b = a == b let hash = Hashtbl.hash end) in
     let memo = H.create 32 in
     let rec go b = match H.find_opt memo b with Some v -> v | None ->
       let v = if bexp_eq_dec a b then true else match a,b with
         | BC 0,_ -> true | BC x,BC y -> x <= y
         | _,BMax(l,r) -> go l || go r | _ -> false in
       H.add memo b v; v in go root)".
Extract Constant Bound.bsimpl =>
  "(fun root ->
     let module H = Hashtbl.Make(struct type t = bexp let equal a b = a == b let hash = Hashtbl.hash end) in
     let memo = H.create 64 in
     let rec go p = match H.find_opt memo p with Some v -> v | None ->
       let v = match p with BC _ | BV _ -> p
         | BAdd(a,b) -> badd_s (go a) (go b)
         | BMul(a,b) -> bmul_s (go a) (go b)
         | BMax(a,b) -> bmax_s (go a) (go b)
         | BW a -> bword_s (go a)
         | BDiv16 a -> bdiv16_s (go a)
         | BShowC a -> bshowc_s (go a) in
       H.add memo p v; v in go root)".
(* Nat.log2's unary implementation is unsuitable for machine-sized naturals.
   This computes exactly S ((log2 k + 1) / 64), including k = 0. *)
Extract Constant Bound.wds =>
  "(fun k -> let rec log2 n bits = if n <= 1 then bits else log2 (n lsr 1) (bits + 1) in
     1 + (log2 k 0 + 1) / 64)".

(* Reuse each rule's fallback cardinality across its columns. The cache is
   local to a stratum and only demanded for non-copy columns. *)
Extract Constant CostAnalysis.tab_upto =>
  "(fun cp keys lims ->
     let rec go table = function [] -> table | sp::rest ->
       let columns = tcol cp lims table in
       let rules = List.map (fun r ->
         let copied = copy_of r in
         let heads = lazy (match lgamma columns (an_n cp) [] r.body with
           | None -> None | Some g -> ebounds (an_n cp) g r.head_args) in
         let aggregate = lazy (racol (an_ct cp) (an_sz cp) (an_kz cp keys) columns
           (an_A cp) (an_L cp) (an_MC cp) (an_n cp) r) in
         r,(fun k -> if k < List.length r.head_args then
           match copied with Some(x,_) -> columns x k | None ->
             (match Lazy.force heads with Some hs -> (match List.nth_opt hs k with Some(s,_) -> s | None -> SL(BC 0)) | None -> SL(BC 0))
           else if k = List.length r.head_args && r.ragg <> None then Lazy.force aggregate
           else SL(an_sz cp r.head))) sp.sp_rules in
       let rows = List.map (fun h ->
         let own = List.filter (fun (r,_) -> String.equal r.head h) rules in
         h,List.init (an_A cp) (fun k -> joinl (SL(an_sz cp h)) (List.map (fun (_,col) -> col k) own))) sp.sp_heads in
       go (rows @ table) rest in go)".

Extract Constant CostAnalysis.dtab_upto =>
  "(fun cp keys lims ->
     let rec go table = function [] -> table | sp::rest ->
       let domain = tdom cp table in
       let rules = List.map (fun r -> r,lazy (
         snd (fst (rbd (rbound (an_ct cp) (an_sz cp) (an_kz cp keys)
           (an_cs cp keys lims) domain (an_A cp) (an_L cp) (an_MC cp) (an_n cp) (an_lg cp) r))))) sp.sp_rules in
       let rows = List.map (fun h ->
         let own = List.filter (fun (r,_) -> String.equal r.head h) rules in
         h,List.init (an_A cp) (fun k -> sumb (List.map (fun (r,count) ->
           match csrc r k with Some(x,j) -> domain x j | None -> Lazy.force count) own))) sp.sp_heads in
       go (rows @ table) rest in go)".

Extract Constant CostAnalysis.an_tab =>
  "(let cache = ref None in fun cp keys lims ->
     match !cache with
     | Some (p,k,l,t) when p == cp && k = keys && l = lims -> t
     | _ -> let t = tab_upto cp keys lims [] (List.map fst cp.cp_strata) in
            cache := Some (cp,keys,lims,t); t)".
Extract Constant CostAnalysis.an_deptab =>
  "(let cache = ref None in fun cp keys ->
     match !cache with
     | Some (p,k,t) when p == cp && k = keys -> t
     | _ -> let t = dep_keys_upto cp keys [] (List.map fst cp.cp_strata) in
            cache := Some (cp,keys,t); t)".
Extract Constant CostAnalysis.an_dm =>
  "(let cache = ref None in fun cp keys lims ->
     let t = match !cache with
       | Some (p,k,l,t) when p == cp && k = keys && l = lims -> t
       | _ -> let t = dtab_upto cp keys lims [] (List.map fst cp.cp_strata) in
              cache := Some (cp,keys,lims,t); t in
     fun r k -> tdom cp t r k)".

(* A rule's bound is requested for counts, row sizes, sort constraints and
   total work. Reuse the same result within one immutable plan/limits/key
   context. Retained closures keep their own table; changing context cannot
   alter them. A hard entry cap prevents retention across arbitrary probes. *)
Extract Constant CostAnalysis.an_rbl =>
  "(let module H = Hashtbl.Make(struct type t = bexp * rule
       let equal (a,r) (b,s) = r == s && bexp_eq_dec a b let hash = Hashtbl.hash end) in
     let previous = ref None in fun cp keys lims ->
       let memo = match !previous with
         | Some(p,k,l,m) when p == cp && k = keys && l = lims -> m
         | _ -> let m = H.create 128 in previous := Some(cp,keys,lims,m); m in
       fun lg r -> match H.find_opt memo (lg,r) with Some v -> v | None ->
         let v = rbd (rbound (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims)
           (an_dm cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) lg r) in
         if H.length memo >= 1024 then H.clear memo;
         H.replace memo (lg,r) v; v)".
Extract Constant CostAnalysis.an_nb =>
  "(let module H = Hashtbl.Make(struct type t = nplan
       let equal a b = a == b let hash = Hashtbl.hash end) in
     let previous = ref None in fun cp keys lims ->
       let memo = match !previous with
         | Some(p,k,l,m) when p == cp && k = keys && l = lims -> m
         | _ -> let m = H.create 32 in previous := Some(cp,keys,lims,m); m in
       fun np -> match H.find_opt memo np with Some v -> v | None ->
         let v = nbd (dbound (an_ct cp) (an_sz cp) (an_kz cp keys) (an_cs cp keys lims)
           (an_dm cp keys lims) (an_A cp) (an_L cp) (an_MC cp) (an_n cp) (an_lg cp) np) in
         if H.length memo >= 256 then H.clear memo;
         H.replace memo np v; v)".

(* A bound is a shared expression DAG. Evaluate each physical node once per
   immutable symbol environment. No cache survives that evaluation closure. *)
Extract Constant TickLimit.bevalN =>
  "(fun sg ->
     let module H = Hashtbl.Make(struct type t = bexp let equal a b = a == b let hash = Hashtbl.hash end) in
     let cache = H.create 128 in
     let rec eval b = match H.find_opt cache b with
       | Some v -> v
       | None -> let v = match b with
           | BC k -> N.of_nat k | BV i -> sg i
           | BAdd (p,q) -> N.add (eval p) (eval q)
           | BMul (p,q) -> N.mul (eval p) (eval q)
           | BMax (p,q) -> N.max (eval p) (eval q)
           | BW p -> wdsN (eval p)
           | BDiv16 p -> N.div (eval p) (N.of_nat 16)
           | BShowC p -> show_costN (eval p) in H.add cache b v; v in eval)".

(* Same functions as the standard library's "(=)" realizations, specialized to
   strings; a physically equal pair (the common case: relation names are
   shared) is answered without calling into the runtime. *)
Extract Inlined Constant String.eqb => "(fun (a : string) b -> a == b || String.equal a b)".
Extract Inlined Constant String.string_dec => "String.equal".

(* Character equality: [ceq] compares bytes; it is plain char equality. *)
Extract Inlined Constant ceq => "Char.equal".

Extract Inlined Constant str_cmp =>
  "(fun (a : string) b -> if a == b then Eq else let c = compare a b in if c < 0 then Lt else if c > 0 then Gt else Eq)".

(* Character-wise string rewriting (used by [escape], [lower] and [upper])
   through a buffer: one pass, no intermediate lists.
   [runtime/test/escape_agrees.ml] checks it on [escape]. *)
Extract Constant str_rewrite =>
  "(fun f s -> let b = Buffer.create (String.length s + 16) in
     String.iter (fun c -> match f c with None -> Buffer.add_char b c | Some t -> Buffer.add_string b t) s;
     Buffer.contents b)".

(* Splitting on a character and percent-decoding, for the platform's input
   facts ([Platform.v]); [runtime/test/platform_agrees.ml] checks both against
   their list-based definitions. *)
Extract Constant fact_cmp => "(fun f g -> if f == g then Eq else fact_cmp_def f g)".
(* Exact equality of immutable row lists, with the same identity shortcut as
   fact_cmp. The fallback remains the extracted structural equality; tested
   against it on shared, copied, changed, malformed and duplicate rows. *)
Extract Constant SecondaryIndex.secondary_same => "(fun a b -> a == b || facts_eqb a b)".
Extract Constant str_split => "(fun c s -> String.split_on_char c s)".
Extract Constant url_dec =>
  "(fun plus s ->
     let n = String.length s in
     let b = Buffer.create n in
     let hex c = match c with
       | '0'..'9' -> Char.code c - 48 | 'a'..'f' -> Char.code c - 87 | 'A'..'F' -> Char.code c - 55
       | _ -> -1 in
     let i = ref 0 in
     while !i < n do
       (match s.[!i] with
        | '+' when plus -> Buffer.add_char b ' '
        | '%' when !i + 2 < n && hex s.[!i + 1] >= 0 && hex s.[!i + 2] >= 0 ->
            Buffer.add_char b (Char.chr (16 * hex s.[!i + 1] + hex s.[!i + 2])); i := !i + 2
        | c -> Buffer.add_char b c);
       incr i
     done;
     Buffer.contents b)".

(* The byte-string built-ins ([Expr.v]: [slice], [byte], [from_byte],
   [find], [split], [repeat]) as OCaml's own string operations, instead of
   the definitions' byte lists. Integer arguments are exact (Zarith), so they
   are compared as big integers before any becomes an OCaml int; every int
   computed is at most the string's length. [repeat] raises Out_of_memory
   when its result could not be an OCaml string at all (the definition's
   value has more than [Sys.max_string_length] bytes).
   [runtime/test/bytes_agrees.ml] checks each against its definition. *)
Extract Constant str_slice =>
  "(fun s i n ->
     let lo = Big_int_Z.max_big_int i Big_int_Z.zero_big_int in
     let hi = Big_int_Z.min_big_int (Big_int_Z.add_big_int i n) (Big_int_Z.big_int_of_int (String.length s)) in
     if Big_int_Z.lt_big_int lo hi then
       let lo = Big_int_Z.int_of_big_int lo in String.sub s lo (Big_int_Z.int_of_big_int hi - lo)
     else """")".
(* By characters: the byte offsets of character [max i 0] and of character
   [i + n] (or the end), found by scanning the bytes that begin one. *)
Extract Constant str_slice_chars =>
  "(fun s i n ->
     let len = String.length s in
     let lo_t = Big_int_Z.max_big_int i Big_int_Z.zero_big_int in
     let hi_t = Big_int_Z.add_big_int i n in
     let lim = Big_int_Z.big_int_of_int (len + 1) in
     if Big_int_Z.le_big_int hi_t lo_t || Big_int_Z.le_big_int lim lo_t then """" else
     let lo_k = Big_int_Z.int_of_big_int lo_t in
     let hi_k = if Big_int_Z.lt_big_int hi_t lim then Big_int_Z.int_of_big_int hi_t else len + 1 in
     let cont c = let b = Char.code c in b >= 128 && b <= 191 in
     let rec start k j cnt =
       if j >= len then len
       else if cont (String.get s j) then start k (j + 1) cnt
       else if cnt = k then j else start k (j + 1) (cnt + 1) in
     let lo = start lo_k 0 0 in
     let hi = start (hi_k - lo_k) lo 0 in
     String.sub s lo (hi - lo))".
Extract Constant str_byte =>
  "(fun s i ->
     if Big_int_Z.sign_big_int i >= 0 && Big_int_Z.lt_big_int i (Big_int_Z.big_int_of_int (String.length s))
     then Big_int_Z.big_int_of_int (Char.code (String.get s (Big_int_Z.int_of_big_int i)))
     else Big_int_Z.big_int_of_int (-1))".
Extract Constant str_of_byte =>
  "(fun n ->
     if Big_int_Z.sign_big_int n >= 0 && Big_int_Z.le_big_int n (Big_int_Z.big_int_of_int 255)
     then String.make 1 (Char.chr (Big_int_Z.int_of_big_int n)) else """")".
Extract Constant str_find =>
  "(fun s sub from ->
     let n = String.length s and m = String.length sub in
     let start =
       if Big_int_Z.sign_big_int from <= 0 then 0
       else if Big_int_Z.le_big_int from (Big_int_Z.big_int_of_int n) then Big_int_Z.int_of_big_int from
       else n + 1 in
     let rec at i j = j >= m || (String.get s (i + j) = String.get sub j && at i (j + 1)) in
     let rec go i = if i + m > n then -1 else if at i 0 then i else go (i + 1) in
     Big_int_Z.big_int_of_int (go start))".
Extract Constant str_splits =>
  "(fun s sep ->
     let n = String.length s and m = String.length sep in
     if m = 0 then [s] else
     let rec at i j = j >= m || (String.get s (i + j) = String.get sep j && at i (j + 1)) in
     let rec go start i acc =
       if i + m > n then List.rev (String.sub s start (n - start) :: acc)
       else if at i 0 then go (i + m) (i + m) (String.sub s start (i - start) :: acc)
       else go start (i + 1) acc in
     go 0 0 [])".
Extract Constant str_repeat =>
  "(fun s n ->
     let m = String.length s in
     if m = 0 || Big_int_Z.sign_big_int n <= 0 then """"
     else if not (Big_int_Z.is_int_big_int n) || Big_int_Z.int_of_big_int n > Sys.max_string_length / m then raise Out_of_memory
     else begin
       let k = Big_int_Z.int_of_big_int n in
       let b = Bytes.create (k * m) in
       for j = 0 to k - 1 do Bytes.blit_string s 0 b (j * m) m done;
       Bytes.unsafe_to_string b
     end)".

(* The standard library's list functions as OCaml's own. They are the same
   functions; the definitions, extracted as they are, recurse once per
   element and overflow a browser's stack (ol.js, whose compiled plans of a
   page program map over lists of thousands of literals), where OCaml's
   map, append, filter, concat and concat_map are tail-recursive modulo
   cons (OCaml >= 5.1) and fold_right is a fold_left over the reversed list.
   [runtime/test/platform_agrees.ml] checks them against the definitions. *)
Extract Inlined Constant List.map => "List.map".
Extract Inlined Constant List.app => "List.append".
Extract Inlined Constant List.filter => "List.filter".
Extract Inlined Constant List.concat => "List.concat".
Extract Inlined Constant List.flat_map => "List.concat_map".
Extract Inlined Constant List.fold_right => "(fun f a l -> List.fold_left (fun acc x -> f x acc) a (List.rev l))".

(* A JSON string's bytes ([Json.pstr]) read in a loop: the definition recurses
   once per character and overflows a Worker isolate's stack on a model's
   reply of a few thousand characters. The same function: the same escapes,
   the same refusals (a lone surrogate, an unknown escape, a control
   character), building the bytes in a buffer; [runtime/test/json_agrees.ml]
   checks it against Python on strings up to thousands of characters. *)
Extract Constant pstr =>
  "(fun l ->
     let buf = Buffer.create 64 in
     let add = List.iter (Buffer.add_char buf) in
     let z = Big_int_Z.big_int_of_int in
     let between lo cp hi = Big_int_Z.le_big_int (z lo) cp && Big_int_Z.le_big_int cp (z hi) in
     let high cp = between 55296 cp 56319 and low cp = between 56320 cp 57343 in
     let rec go = function
       | [] -> None
       | c :: r ->
         if Char.equal c '""' then Some (List.init (Buffer.length buf) (Buffer.nth buf), r)
         else if Char.code c = 92 then
           (match r with
            | [] -> None
            | e :: r1 ->
              (match simple_esc e with
               | Some b -> Buffer.add_char buf b; go r1
               | None ->
                 if Char.equal e 'u' then
                   (match r1 with
                    | h1 :: h2 :: h3 :: h4 :: r2 ->
                      (match hex4 h1 h2 h3 h4 with
                       | Some cp ->
                         if high cp then
                           (match r2 with
                            | b1 :: b2 :: k1 :: k2 :: k3 :: k4 :: r3 ->
                              if Char.code b1 = 92 && Char.equal b2 'u' then
                                (match hex4 k1 k2 k3 k4 with
                                 | Some lo ->
                                   if low lo then begin
                                     add (utf8_of (Big_int_Z.add_big_int (z 65536)
                                       (Big_int_Z.add_big_int (Big_int_Z.mult_big_int (Big_int_Z.sub_big_int cp (z 55296)) (z 1024))
                                          (Big_int_Z.sub_big_int lo (z 56320)))));
                                     go r3
                                   end else None
                                 | None -> None)
                              else None
                            | _ -> None)
                         else if low cp then None
                         else (add (utf8_of cp); go r2)
                       | None -> None)
                    | _ -> None)
                 else None))
         else if Char.code c < 32 then None
         else (Buffer.add_char buf c; go r)
     in
     go l)".

(* String length and the conversion of a length to an integer, as OCaml's
   own operations instead of the definitions' unary recursion (which would
   take time quadratic in the length, and stack linear in it). Strings are
   byte strings and nat is extracted to int, so these are the same functions;
   [runtime/test/platform_agrees.ml] checks them on random strings. *)
Extract Inlined Constant String.length => "String.length".
Extract Inlined Constant Z.of_nat => "Big_int_Z.big_int_of_int".
Extract Constant digit_of => "(fun c -> if c >= '0' && c <= '9' then Some (Char.code c - 48) else None)".

(* Codec: one byte and a run of bytes of a string, as OCaml's bounds-checked
   [String.get] and [String.sub] ([Codec.cd_str_at], [Codec.cd_str_sub]: Rocq's
   [String.get] and [substring], which walk the string). The [_ref] copies
   keep the definitions; [runtime/test/codec_checks.ml] compares the two on
   random strings and positions, in and out of range. *)
Extract Inlined Constant Codec.cd_str_at =>
  "(fun i s -> if 0 <= i && i < String.length s then Some (String.get s i) else None)".
Extract Inlined Constant Codec.cd_str_sub =>
  "(fun i n s -> let l = String.length s in if i < 0 || n <= 0 || i >= l then """" else String.sub s i (min n (l - i)))".

(* UTF-8 ([Expr.utf8_valid], [Expr.char_count]) as OCaml's own string
   functions; [runtime/test/platform_agrees.ml] checks both against the
   list-based definitions on random byte strings. *)
Extract Constant utf8_valid => "String.is_valid_utf_8".

(* [chars_val] builds a list value one byte at a time. The direct recursive
   extraction overflows JavaScript's stack on long text (including posts on
   a cold server start). Preserve byte order with a tail-recursive fold. *)
Extract Constant chars_val =>
  "(fun l -> List.fold_left (fun acc c -> VCons (VStr (String.make 1 c), acc)) VNil (List.rev l))".
Extract Constant strs_val =>
  "(fun l -> List.fold_left (fun acc s -> VCons (VStr s, acc)) VNil (List.rev l))".
Extract Constant strs_of =>
  "(fun v -> let rec go acc = function
     | VNil -> Some (List.rev acc)
     | VCons (VStr s, t) -> go (s :: acc) t
     | _ -> None in go [] v)".
(* Tail-recursive list/value conversions and value sorting so browser/Worker
   ticks with 16k+ facts or collected elements never overflow the JS stack. *)
Extract Constant Order.list_to_value =>
  "(fun l -> List.fold_left (fun acc v -> VCons (v, acc)) VNil (List.rev l))".
Extract Constant Rules.elems =>
  "(fun v -> let rec go acc = function VCons (h, t) -> go (h :: acc) t | _ -> List.rev acc in go [] v)".
Extract Constant Order.canon =>
  "(fun l -> if vsorted_b l then l else List.sort_uniq (fun a b -> match value_cmp a b with Lt -> -1 | Eq -> 0 | Gt -> 1) l)".
Extract Constant char_count =>
  "(fun s -> let n = ref 0 in String.iter (fun c -> let b = Char.code c in if b < 128 || b > 191 then incr n) s; !n)".

(* The checker's step budget, read when it runs so that [ol --check-budget N]
   can change it. Every soundness theorem holds for any budget (refute_sound
   is for all fuel), so this realization cannot make the checker unsound.
   It does mean the extracted checks are not one fixed function: the compiler
   lowers the budget while it searches for inferred lemmas, and the budget can
   differ between compiles. So a result remembered in the proof cache may
   have been computed at another budget than [refute_fuel]; [Cache.cache_ok]
   as stated (agreement with [ob_ok] at [refute_fuel]) is then not literally
   what the runtime's cache satisfies, though every cached [true] is still
   sound (see the header of [theories/Cache.v]). *)
Extract Inlined Constant refute_fuel => "(Ol_budget.fuel ())".

(* The artifact path uses the UNCACHED checkers. Every candidate in RFCheck is
   checked by refutation_ok, whose soundness is proved for arbitrary evidence.
   Missing/malformed evidence cannot invoke refute_go. Ordinary compilation
   keeps RFSearch. Ordinals route candidates, never assert truth. Decode/token
   helpers are exported before use. *)
(* Untrusted LIA solver (Simplex + Chvatal-Gomory cuts + branch-and-bound):
   produces compact [lia_cert] evidence verified in linear time by [lia_cert_ok].
   Soundness does not depend on this solver. *)
Extract Constant Props.lia_oracle =>
  "(fun vars cs ->
     let nvars = List.length vars in
     let var_idx t =
       let rec go i = function
         | [] -> -1
         | u :: us -> if tm_eqb t u then i else go (i + 1) us
       in go 0 vars
     in
     let indexed = List.map (fun (ts, c) ->
       (List.filter_map (fun (t, k) -> let i = var_idx t in if i >= 0 then Some (i, k) else None) ts, c)) cs in
     let rec conv = function
       | Ol_lia_solver.Farkas ws -> LCFarkas ws
       | Ol_lia_solver.Cut (ws, d, next) -> LCCut (ws, d, conv next)
       | Ol_lia_solver.Split (v, b, l, r) -> LCSplit (v, b, conv l, conv r)
     in
     match Ol_lia_solver.solve nvars indexed with
     | Ol_lia_solver.Unsat cert -> LiaUnsat (conv cert)
     | Ol_lia_solver.Sat -> LiaSat
     | Ol_lia_solver.Unknown -> LiaUnknown)".

Extract Constant refutation_mode_for =>
  "(fun _ _ -> match Ol_proof_hints.next () with
     | Ol_proof_hints.Search -> RFSearch
     | Ol_proof_hints.Record -> RFRecord
     | Ol_proof_hints.Check None -> RFCheck []
     | Ol_proof_hints.Check (Some tokens) -> RFCheck
         (match read_refutation 4096 tokens with
            | Some (p, []) -> [p] | _ -> []))".
Extract Constant record_refutation =>
  "(fun _ _ p -> Ol_proof_hints.record (refutation_tokens p []); p)".

(* SHA-256, HMAC-SHA256 and PBKDF2-HMAC-SHA256 ([Crypto.v]) as the Int32
   OCaml of runtime/crypto/olcrypto.ml, which runs the same natively and in
   ol.js. The definitions, extracted as they are ([*_ref]), are what
   [runtime/test/crypto_agrees.ml] checks the realization against, with the
   published test vectors. *)
Extract Constant sha256_hex => "Olcrypto.sha256_hex".
Extract Constant hmac_hex => "Olcrypto.hmac_hex".
Extract Constant pbkdf2_hex => "(fun p s c -> Olcrypto.pbkdf2_hex p s (Big_int_Z.int_of_big_int c))".
(* The costed expression evaluator ([Cost.eval_b], for tests): its budget's
   plumbing inlined, so that it runs as direct matches with no closure per
   step. *)
Extraction Inline spend rbind.
(* Whether incremental ticks maintain non-recursive strata instead of
   recomputing them ([IvmTick.stratum_ivm]). Both give the same map
   ([IvmTick.stratum_ivm_eq] holds for either value), so any boolean is
   sound; off unless OL_IVM=1. *)
Extract Constant ivm_enabled => "(Sys.getenv_opt ""OL_IVM"" = Some ""1"")".

(* The generated program of a tick ([GirGen.ir_exec], defined as
   [ir_exec_ref], the GIR semantics): when a compiled module printed from
   this very program is linked ([runtime/gen/gir_hook.ml] holds the modules
   by the program they were printed from, compared structurally), it runs
   instead. TRUSTED (opt-in, OL_GEN only): the printed module computes
   [ir_exec_ref] of its program, or raises [Bail], which gives [None]
   (docs/archive/research/codegen.md lists what the printer and its runtime
   assume). *)
Extract Constant ir_exec =>
  "(fun p ins -> match Gir_hook.find Gir_hook.Exec (Obj.repr p) with Some f -> (Obj.obj (f (Obj.repr ins))) | None -> ir_exec_ref p ins)".

(* The carried-state programs ([GirGen.genc]: step, load, dump), the same
   way. TRUSTED as [ir_exec], and in one more way: the carried tables
   ([ctabs]) a compiled load or step returns are that module's own OCaml
   arrays (each wrapped with Gir_hook's mark), not [gv] values. Where a
   list of tables came from is checked at each call (Gir_hook.step, dump):
   wrapped tables go only to the compiled step and dump, [gv] tables only to
   the GIR semantics, and a mixed list gives [None]. *)
Extract Constant ir_step =>
  "(fun p ins tabs -> Obj.obj (Gir_hook.step (Obj.repr p) (Obj.repr ins) (Obj.magic tabs) (fun () -> Obj.repr (ir_step_ref p ins tabs))))".
Extract Constant ir_load =>
  "(fun p ins -> Obj.obj (Gir_hook.load (Obj.repr p) (Obj.repr ins) (fun () -> Obj.repr (ir_load_ref p ins))))".
Extract Constant ir_dump =>
  "(fun p tabs -> Obj.obj (Gir_hook.dump (Obj.repr p) (Obj.magic tabs) (fun () -> Obj.repr (ir_dump_ref p tabs))))".

(* Retagging carried tables ([GirServer.retag]: each table its slot's
   [GRef]) changes only the model's values: a printed module's tables are
   its vectors either way (a [GA] and a [GRef] table are the same vector).
   TRUSTED as the carried tables above: native tables are kept as they
   are, [gv] tables are retagged. *)
Extract Constant retag =>
  "(fun t -> if Gir_hook.carried (Obj.magic t) = Gir_hook.Native_tabs then t else retag_ref t)".

(* Keep integer constants as top-level values, built once. *)
Extraction NoInline z_1 z_2 z_3 z_4 z_5 z_6 z_7 z_8 z_9 z_ten dec_bound z62 n64 fuel64 k_show1 k_show k16 grid_cell_limit.
Extraction NoInline big_fuel short_digits big_base big_unit.

(* The Wasm backend's host codec ([WasmCodec]: facts to and from a module's
   memory; runtime/wasmrt/wasmio.ml). [encode_rels_s] and [decode_rels] are
   extracted as proved (over character lists, for the agreement test);
   the host calls [encode_rels_n] and [decode_rels_n], which are defined as
   them and realized here as byte loops. TRUSTED (docs/archive/research/
   wasm_backend.md, trusted surface): they compute the same layout as
   WasmCodec.v (the same refusals: a column type other than int, bool, str,
   unit; a row of the wrong length or wrong value types; an int outside
   GIR's range, which is OCaml's int; an address or count reaching 2^32);
   runtime/test/wasm_codec_agrees.ml checks both against the extracted
   definitions on random facts and memories. Linear in the image's size. *)
Extract Constant encode_rels_n =>
  "(fun schemas facts base ->
     let exception No in
     let flat t = match t with TInt | TBool | TStr | TUnit -> true | _ -> false in
     let al t = match t with TInt -> 8 | TBool | TStr -> 4 | _ -> 1 in
     let sz t = match t with TInt | TStr -> 8 | TBool -> 4 | _ -> 0 in
     let up k o = (o + k - 1) / k * k in
     (* each column with its offset in the row, and the row's size *)
     let layout ts =
       let rec go off = function [] -> ([], off) | t :: ts -> let o = up (al t) off in let (l, e) = go (o + sz t) ts in ((t, o) :: l, e) in
       let (l, e) = go 0 ts in (l, up 8 e) in
     let lim = 1 lsl 32 in
     try
       let nrel = List.length schemas in
       if List.length facts <> nrel then raise No;
       let lays = List.map layout schemas in
       (* the image's size (exact for facts the encoder accepts), so it is
          written into one zeroed buffer: padding is never written *)
       let rec strlen ts vs acc =
         match ts, vs with
         | TStr :: ts, VStr s :: vs -> strlen ts vs (acc + String.length s)
         | _ :: ts, _ :: vs -> strlen ts vs acc
         | _ -> acc in
       let total =
         List.fold_left2 (fun tot ts ((_, rs), rows) ->
             tot + up 8 (List.fold_left (fun acc vs -> strlen ts vs (acc + rs)) 0 rows))
           (8 * nrel) schemas (List.combine lays facts) in
       let buf = Bytes.make total (Char.chr 0) in
       let pos = ref (8 * nrel) in
       let sp = ref 0 in
       let rec cols row cs vs =
         match cs, vs with
         | [], [] -> ()
         | (t, o) :: cs, v :: vs ->
             let at = row + o in
             (match t, v with
              | TInt, VInt z ->
                  if Big_int_Z.is_int_big_int z then Bytes.set_int64_le buf at (Int64.of_int (Big_int_Z.int_of_big_int z))
                  else raise No
              | TBool, VBool b -> if b then Bytes.unsafe_set buf at (Char.chr 1)
              | TStr, VStr s ->
                  let m = String.length s in
                  if !sp + m >= lim then raise No;
                  Bytes.set_int32_le buf at (Int32.of_int !sp);
                  Bytes.set_int32_le buf (at + 4) (Int32.of_int m);
                  Bytes.blit_string s 0 buf (!sp - base) m;
                  sp := !sp + m
              | TUnit, VUnit -> ()
              | _ -> raise No);
             cols row cs vs
         | _ -> raise No in
       List.iteri (fun k (ts, ((cs, rs), rows)) ->
         if not (List.for_all flat ts) then raise No;
         let start = !pos in
         let a = base + start in
         let n = List.length rows in
         if rs = 0 && n > 1 then raise No;
         sp := a + n * rs;
         List.iteri (fun r vs -> cols (start + r * rs) cs vs) rows;
         pos := start + up 8 (!sp - a);
         if base + !pos >= lim || n >= lim then raise No;
         Bytes.set_int32_le buf (8 * k) (Int32.of_int a);
         Bytes.set_int32_le buf (8 * k + 4) (Int32.of_int n))
         (List.combine schemas (List.combine lays facts));
       if !pos <> total then raise No;
       Some (Bytes.unsafe_to_string buf)
     with No -> None)".
Extract Constant decode_rels_n =>
  "(fun _getb getw gets schemas h ->
     let exception No in
     let flat t = match t with TInt | TBool | TStr | TUnit -> true | _ -> false in
     let al t = match t with TInt -> 8 | TBool | TStr -> 4 | _ -> 1 in
     let sz t = match t with TInt | TStr -> 8 | TBool -> 4 | _ -> 0 in
     let up k o = (o + k - 1) / k * k in
     let layout ts =
       let rec go off = function [] -> ([], off) | t :: ts -> let o = up (al t) off in let (l, e) = go (o + sz t) ts in ((t, o) :: l, e) in
       let (l, e) = go 0 ts in (l, up 8 e) in
     let u32 a = let v = getw a in if v < 1 lsl 32 then v else raise No in
     let field t a =
       match t with
       | TInt ->
           let lo = u32 a in let hi = u32 (a + 4) in
           let v = Int64.logor (Int64.of_int lo) (Int64.shift_left (Int64.of_int hi) 32) in
           if Int64.compare v (Int64.of_int min_int) >= 0 && Int64.compare v (Int64.of_int max_int) <= 0
           then VInt (Big_int_Z.big_int_of_int (Int64.to_int v)) else raise No
       | TBool -> let u = u32 a in if u = 0 then VBool false else if u = 1 then VBool true else raise No
       | TStr ->
           let p = u32 a in let n = u32 (a + 4) in
           if n = 0 then VStr """" else (match gets p n with Some s -> VStr s | None -> raise No)
       | TUnit -> VUnit
       | _ -> raise No in
     let rows ts p c =
       if not (List.for_all flat ts) then raise No;
       let (cs, rs) = layout ts in
       if rs = 0 && c > 1 then raise No;
       let rec cols a = function [] -> [] | (t, o) :: cs -> let v = field t (a + o) in v :: cols a cs in
       let rec go r acc = if r = c then List.rev acc else go (r + 1) (cols (p + r * rs) cs :: acc) in
       go 0 [] in
     let rec rels ss h =
       match ss with
       | [] -> []
       | ts :: ss' -> let p = u32 h in let c = u32 (h + 4) in let r = rows ts p c in r :: rels ss' (h + 8) in
     try Some (rels schemas h) with No -> None)".
(* The Wasm backend's compiler ([GirWasm.compile_tick]: a GIR tick program
   to a WasmSub module, proved in [GirWasmProof]) and the binary encoder
   ([WasmSubEncode.encode], TRUSTED, checked by wasm-tools validate and the
   differential test runtime/test/wasmsub_agrees.ml) are extracted as they
   are. [GirWasmBench.bench_lib] is an UNPROVED primitives library for
   benchmarks only (OL_GEN_KIND=w, opt-in), until WasmPrims lands. *)
Extraction "runtime/core/oc_core.ml"
  Bound.badd_s Bound.bmul_s Bound.bmax_s Bound.bword_s Bound.bdiv16_s Bound.bshowc_s Bound.wds
  Bound.memo_eb Bound.bsimpl Bound.bexp_eq_dec Bound.bsubst Bound.msubst
  CostAnalysis.hcol CostAnalysis.hdom
  CostAnalysis.nbd
  wdsN show_costN
  wf_prog tick eval_b within db_fits dsize amax nmax zwords zwords_def ebound vsize rule_bound rule_poly prog_bounded rules_of rule_vars rule_exprs fvs key_check answers_check value_cmp show_int escape escape_ref typeof check_rule
  show_int_ref parse_int parse_int_ref big_val big_val_ref dec_len dec_len_ref zbound CostPlan.glen TopK.win_read TopK.enum_win
  generative chars_cmp
  refutation_tokens read_refutation lia_cert_ok
  ArtifactTranslation.carried_artifact_translation_string
  CompilerCertificate.check_compiler_row
  CompilerCertificate.check_carried_compiler
  WasmCertificateBytes.wasm_bytes_match
  props_ok prop_wf rule_props_ok prove_prop check_body inv_check db_okb
  inputs_of input_contracts_ok platform_props_for split_ref url_dec_ref str_split url_dec no_input_props
  encode decode wire_ty platform_names digit_of_ref
  sha256_hex_ref hmac_hex_ref pbkdf2_hex_ref pw_iterations
  snapshot_texts sync_texts scoped apply_text apply_set replica_set FactSet.empty FactSet.elements add_name del_name import_rule wire_ok mkRule
  rel_prep conn_scope conn_sync rows_of sorted_b share_all
  next_ok next_wf
  key_rules_ok key_pair derived_keys_ok state_keys_ok platform_keys role_of answer_ok answers_ok answer_case
  gave_up
  ob_ok prop_ob pair_ob ans_ob props_ok_c next_ok_c key_rules_ok_c derived_keys_ok_c state_keys_ok_c answers_ok_c
  lcheck live_ok entails trc trcs_all src_map persist_goals start_kn gamma tm_bnd typed
  flow_check rule_flow flow_ok inputs_ok init_ok sink_ok lits_ok src_plab
  step after commit_count db_eqb keep_rule alt_ok unfold_rules
  tick_local rule_local body_var blocked live resolve part_of dirty part_restrict step_d proj_head
  ByteTable.pack_bytes BoundedIter.iter_template StackFrame.counter_index
  StackFrame.frame_get StackFrame.frame_put StackFrame.frame_for StackFrame.recent_get StackFrame.split_get
  WasmLocalFrame.local_code
  tr_sprop tr_cols sxtr seval
  utf8_valid utf8_bytes char_count char_count_l
  str_slice str_slice_chars cslice_l str_byte str_of_byte str_find str_splits str_repeat slice_l byte_l of_byte_l find_l split_l repeat_l
  json_get json_get_at jget json_paths shape_val shape_ty tuple_ty tuple_val list_val jparse json_enc simple_esc hex4 utf8_of
  Codec.cd_bytes Codec.cd_decode Codec.cd_string_reader Codec.cd_str_at_ref Codec.cd_str_sub_ref
  Codec.value_to_cd Codec.value_of_cd Codec.ty_to_cd Codec.ty_of_cd Codec.tys_to_cd Codec.tys_of_cd
  Codec.schemas_to_cd Codec.schemas_of_cd Codec.fact_to_cd Codec.fact_of_cd Codec.db_to_cd Codec.db_of_cd
  Codec.prog_to_cd Codec.prog_of_cd Codec.props_to_cd Codec.props_of_cd Codec.schema_to_cd Codec.schema_of_cd
  Codec.event_to_cd Codec.event_of_cd
  pl_tick quiet_part quiet_glob globals_of tick_d canon prep crels
  itick iplan_of pst_init pst_db ist_new ist_new_secondary GirServer.gst_new_config ist_with ist_tick ist_prog GirRetain.retain_prog
  cst_new cst_set cst_tick cst_db cst_prog cst_fuel cst_rows cst_carried GirServer.ist_after share_step snap_step msgs_for key_step answers_rows
  citick cplan_of plan_out compile_rule exec cbody fact_cmp_def
  grid_plan_out grid_rexec grid_prepare grid_exec grid_lookup grid_axis grid_cell
  CostAnalysis.dep_keys_upto
  CostAnalysis.tab_upto CostAnalysis.tcol CostAnalysis.dtab_upto CostAnalysis.tdom
  fast_path an_ok sandbox_symbols sandbox_ok sandbox_W inputs_okb commit_okb state_okb input_keys
  CostRoute.infer_route_cases CostRoute.full_cases CostRoute.case_prog CostRoute.case_prog_for CostRoute.case_W CostRoute.routed_ok CostRoute.routed_W CostRoute.pick_case CostRoute.matches_case
  GirWasmBound.db_wasm_bytes GirWasmBound.rel_row_wasm_bytes GirWasmBound.wasm_state_bytes GirWasmBound.wasm_input_bytes GirWasmBound.wasm_derived_bytes GirWasmBound.wasm_peak_bytes GirWasmBound.wasm_pages_needed GirWasmBound.wasm_instr_budget GirWasmBound.case_wasm_peak GirWasmBound.case_wasm_instrs GirWasmBound.routed_wasm_peak_bytes GirWasmBound.routed_wasm_instrs
  an_scbs an_nb an_rb an_TB an_srules bevalN
  ist_tick_c fast_path_c citick_go_ivm_c after_c stratum_c stratum_mp plan_out_c rm_clear rm_add rm_index next_one_c
  gen gen_run gen_tick ir_exec_ref run_prog geval
  genc genc_load genc_dump genc_tick ir_step_ref ir_load_ref ir_dump_ref genh genh_checked genh_st_checked
  genm GirSkipW.genw GirSkipW.genw_sts GirIndex.genwx GirIndex.genwx_sts GirIndex.ix_prog GirIndex.ix_strip GirIndex.genwx_by GirIndex.ix_prog_by GirOrder.genwo GirOrder.genwo_sts GirOrder.genwo_by GirOrder.ord_prog GirDelta.gend GirDelta.gend_sts GirDelta.gendx GirDelta.gendx_sts GirDeltaOrder.gendo GirDeltaOrder.gendo_sts GirDeltaOrder.gendo_prog GirDeltaOrder.iord_prog GirDeltaAgg.genda GirDeltaAgg.genda_sts GirDeltaAgg.gendak GirDeltaAgg.gendak_sts GirDeltaAgg.genda_prog GirDeltaAgg.saggs GirDeltaPage.gendko GirDeltaPage.gendko_sts GirDeltaPage.gendk_sts GirDeltaPage.gendko_pages gst_new gst_new_with gst_set gst_tick gst_tick_compiled retag_ref
  Symbols.sym_cols Symbols.sym_prog Symbols.rnf Symbols.scol Symbols.pack Symbols.str_cols Symbols.rule_bad Symbols.rule_ok SymbolsGir.gens SymbolsGir.gens_by SymbolsGir.gens_input_order SymbolsGir.orp SymbolsDelta.gends_by
  GirWasmEndToEndW.wasm_compile_w GirWasmSkipWFused.wasm_compile_wf GirWasmSkipWFused.genwxf_checked GirWasmSkipWFused.fshape_ok GirWasmSkipWFused.fuse_gc
  ShowKey.key_prog_checked ShowKey.key_prog GirFuseCount.fuse_count GirFuseCount.fuse_lines_count GirFuseCount.count_prog WasmClosure2.f_closure2
  encode_facts_s encode_rels_s decode_facts decode_rels row_layout encode_rels_n decode_rels_n
  GirWasm.compile_tick GirWasm.compile_carried GirWasm.compile_value GirWasm.prim_rt GirWasm.mk_prim_lib GirWasm.entry_index WasmSubEncode.encode GirWasmBench.bench_lib GirFuse.fuse_prog GirFuseGroup.fuse_all GirFuseView.fuse_view GirFuseRespProg.fuse_resp GirFuseFold.fuse_fold GirFuseTab.fuse_tab GirFuseLines.fuse_lines GirFuseReach.fuse_reach WasmLib.mixed_lib WasmLib.proved_lib WasmLib.proved_lib_st GirWasmEntry.wasm_compile GirWasmEntry.wasm_compile_st GirWasmKeepView.compile_carried_v GirWasmReclaim.add_reclaim GirWasmReclaim.reclaim_name WasmGroupV.f_groupv WasmGroupFold.f_groupfold WasmTabFold.f_tabfold WasmClosure.f_closure WasmAppendFast.f_append_fast WasmTabFoldDense.f_tabfold_dense WasmAppendP.f_append_p WasmTabFoldP.f_tabfold_p WasmGroupFoldP.f_gfold_p
  GirDeltaExtrema.gen_extreme GirDeltaExtrema.extreme_sts GirDeltaExtrema.extreme_prog GirDeltaExtrema.extreme_stores
  GirDeltaPage.gendk_with GirDeltaPage.access_key_types GirDeltaPage.kwindow_table
  Demand.dm_ok Demand.dm_prog Demand.dm_facts_ok GirSimp.simp_prog GirLookup.lk_step
  Reuse.reuse_prog_ok Reuse.reuse_req_ok Reuse.reuse_outs Reuse.reuse_ren Reuse.reuse_outside Reuse.reuse_dead.
