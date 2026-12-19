(** Mechanically copied defining equations. The generator is untrusted;
    CompilerEquationsProof proves refinement and agreement with the originals. *)
From Stdlib Require Import List String Bool ZArith NArith.
From OC Require Import Types Expr Rules Safety Plan Gir GirFacts GirGen WasmSub GirWasm.
Import ListNotations.
Local Notation length := List.length.
Local Notation seq := List.seq.
Local Notation cexp := Plan.cexp.
Local Open Scope N_scope.
Local Open Scope nat_scope.
Local Notation "'do' x <- a ; b" := (GirGen.obind a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).
Definition expr_oracle := nat -> (nat -> nat) -> ctree -> option ge.
Definition rule_oracle := cctx -> rule -> option ge.
Definition wasm_oracle := list (gty * nat) -> list (gty * nat) -> ge -> GirWasm.cst ->
  option (gty * list instr * GirWasm.cst).

Definition cert_cg_expr (call : expr_oracle)  (ns : nat) (pos : nat -> nat) (e : ctree) : option ge :=
  match e with
  | CVar i => Some (if Nat.ltb i ns then XVar (pos i) else XBail)
  | CNone => Some XBail
  | CConst v => match enc v with Some g => Some (XConst g) | None => None end
  | CUn o a => do a' <- call ns pos a; Some (XPrim (PUn o) [a'])
  | CBin o a b =>
      do a' <- call ns pos a; do b' <- call ns pos b;
      Some (if is_arith o then
              match as_arith a', as_arith b' with
              | None, None => XPrim (PBin o) [a'; b']
              | _, _ => XPrim (PArith (CBin o (fst (arith_part a')) (tshift (length (snd (arith_part a'))) (fst (arith_part b')))))
                              (snd (arith_part a') ++ snd (arith_part b'))
              end
            else XPrim (PBin o) [a'; b'])
  | CPair a b => do a' <- call ns pos a; do b' <- call ns pos b; Some (XTup [a'; b'])
  | CFst a => do a' <- call ns pos a; Some (XProj 2 0 a')
  | CSnd a => do a' <- call ns pos a; Some (XProj 2 1 a')
  | CInl a => do a' <- call ns pos a; Some (XInl a')
  | CInr a => do a' <- call ns pos a; Some (XInr a')
  | CCase a l r =>
      do a' <- call ns pos a; do l' <- call (S ns) (lift pos) l; do r' <- call (S ns) (lift pos) r;
      Some (XCase a' l' r')
  | CIf c a b => do c' <- call ns pos c; do a' <- call ns pos a; do b' <- call ns pos b; Some (XIf c' a' b')
  | CLet a b => do a' <- call ns pos a; do b' <- call (S ns) (lift pos) b; Some (XLet a' b')
  | CNil => Some XNil
  | CCons h t => do h' <- call ns pos h; do t' <- call ns pos t; Some (XCons h' t')
  | CFold l i b =>
      do l' <- call ns pos l; do i' <- call ns pos i; do b' <- call (S (S ns)) (lift (lift pos)) b;
      Some (XFoldR l' i' b')
  end.

Definition cert_cg_ce (call : expr_oracle)  (ns : nat) (pos : nat -> nat) (e : cexpr) : option ge := call ns pos (ce_t e).

Fixpoint cert_cg_plan (call : expr_oracle)  (C : cctx) (ns : nat) (p : gplan) (hd : nat -> option ge) : option ge :=
  match p with
  | [] => hd ns
  | GScan r ks os :: p' =>
      do T <- tabof C r; do ts <- tyof C r;
      if negb (Nat.eqb (length os) (length ts)) then None else
      do rest <- (cert_cg_plan call) C (ns + nbinds os) p' hd;
      do body <- cg_cols (length ts) 0 0 ns 4 os (fun nb => XVar (nb + 2))
                   (fun nb => XWith (XVar (nb + 2) :: map XVar (seq 0 nb) ++ map (fun j => XVar (nb + 4 + j)) (seq 0 ns)) rest);
      do kx <- key_code ns ks;
      Some (XRange (fst (cand_range T (length ts) kx)) (snd (cand_range T (length ts) kx)) (XVar 0)
              (XLet (XPrim PGet [XGlob T; XVar 0]) body))
  | GNot r ks os :: p' =>
      do T <- tabof C r; do ts <- tyof C r;
      if negb (Nat.eqb (length os) (length ts)) then None else
      do rest <- (cert_cg_plan call) C ns p' hd;
      do test <- cg_cols (length ts) 0 0 ns 4 os (fun nb => XVar (nb + 2)) (fun _ => XConst (GB true));
      do kx <- key_code ns ks;
      Some (XIf (XRange (fst (cand_range T (length ts) kx)) (snd (cand_range T (length ts) kx)) (XConst (GB false))
                   (XLet (XPrim PGet [XGlob T; XVar 0]) test))
                (XVar 0) rest)
  | GLet e :: p' =>
      do e' <- (cert_cg_ce call) ns S e; do rest <- (cert_cg_plan call) C (S ns) p' hd;
      Some (XWith (XVar 0 :: e' :: map (fun j => XVar (S j)) (seq 0 ns)) rest)
  | GIf e :: p' =>
      do e' <- (cert_cg_ce call) ns S e; do rest <- (cert_cg_plan call) C ns p' hd; Some (XIf e' rest (XVar 0))
  | GIn e :: p' =>
      do e' <- (cert_cg_ce call) ns S e; do rest <- (cert_cg_plan call) C (S ns) p' hd;
      Some (XFoldR e' (XVar 0) (XWith (XVar 1 :: XVar 0 :: map (fun j => XVar (j + 3)) (seq 0 ns)) rest))
  end.

Definition cert_cg_rule (call : expr_oracle)  (C : cctx) (r : rule) : option ge :=
  let (p, cx) := gbody sel0 [] (body r) in
  do ts <- tyof C (head r);
  match ragg r with
  | None =>
      if negb (Nat.eqb (length (head_args r)) (length ts)) then None else
      (cert_cg_plan call) C 0 p (fun ns =>
        do args <- all_some (map ((cert_cg_ce call) ns S) (map (cexp cx) (head_args r)));
        Some (XCons (XTup args) (XVar 0)))
  | Some e =>
      let nk := length (head_args r) in
      if negb (Nat.eqb (S nk) (length ts)) then None else
      do pc <- (cert_cg_plan call) C 0 p (fun ns =>
        do ks <- all_some (map ((cert_cg_ce call) ns S) (map (cexp cx) (head_args r)));
        do v <- (cert_cg_ce call) ns S (cexp cx e);
        Some (XCons (XTup [XTup ks; v]) (XVar 0)));
      Some (XFoldR (rows_of_groups nk (group_code (XPrim (PSortPairs (firstn nk ts) (elem_ty (last ts TUnit)))
                                                    [XWith [XNil] pc])))
                   (XVar 0) (XCons (XVar 0) (XVar 1)))
  end.

Fixpoint cert_cg_merge (call : rule_oracle)  (ctx : rule -> cctx) (ts : list ty) (rs : list rule) (base : ge) : option ge :=
  match rs with
  | [] => Some base
  | r :: rs' =>
      do c <- call (ctx r) r;
      (cert_cg_merge call) ctx ts rs' (XPrim (PMergeRows ts) [base; XPrim (PSortRows ts) [XWith [XNil] c]])
  end.

Definition cert_cg_head (call : rule_oracle)  (C : cctx) (rs : list rule) (h : rel) (base : ge) : option ge :=
  do ts <- tyof C h;
  do m <- (cert_cg_merge call) (fun _ => C) ts (rules_of rs h) base;
  Some (XPrim PArr [typed_empty_rows ts m]).

Fixpoint cert_cg_heads (call : rule_oracle)  (C0 : cctx) (rs : list rule) (hs : list rel) (s : gstate) : option gstate :=
  match hs with
  | [] => Some s
  | h :: hs' =>
      do T <- tabof C0 h;
      do d <- (cert_cg_head call) C0 rs h (XPrim PToList [XGlob T]);
      (cert_cg_heads call) C0 rs hs' (mk_gstate (gs_defs s ++ [d]) (S (gs_ng s)) (set_tab (gs_ctx s) h (gs_ng s)))
  end.

Fixpoint cert_sn_news (call : rule_oracle)  (Cl Cn : cctx) (rs : list rule) (hs : list rel) (tots : list nat) (first : bool) : option (list ge) :=
  match hs, tots with
  | [], [] => Some []
  | h :: hs', T :: tots' =>
      do ts <- tyof Cn h;
      let rh := filter (fun r => first || negb (body_frozen rs r)) (rules_of rs h) in
      do outs <- (cert_cg_merge call) (fun r => if first then Cn else if linear rs r then Cl else Cn) ts rh XNil;
      do rest <- (cert_sn_news call) Cl Cn rs hs' tots' first;
      Some (XPrim (PMinusRows ts) [outs; XPrim PToList [XGlob T]] :: rest)
  | _, _ => None
  end.

Definition cert_cg_rec (call : rule_oracle)  (fuel : nat) (rs : list rule) (hs : list rel) (s : gstate) : option gstate :=
  let k := length hs in
  let ng := gs_ng s in
  let C := gs_ctx s in
  do tabs <- all_some (map (tabof C) hs);
  do tss <- all_some (map (tyof C) hs);
  do news1 <- (cert_sn_news call) C C rs hs tabs true;
  let round1 := lets news1 (round_tup k tss tabs) in

  let tots := seq (S ng) k in
  let dels := seq (S ng + k) k in
  do news <- (cert_sn_news call) (own_ctx C hs dels) (own_ctx C hs tots) rs hs tots false;
  let body := xglets (k + k) (k + k) (lets news (round_tup k tss tots)) in
  let loop := XWhile (XConst (GI (Z.of_nat (fuel - 1)))) (XGlob ng) (XProj (S (k + k)) 0 (XVar 0)) body in
  let s2 := add_def (add_def s round1) loop in
  Some (fold_left (fun st (hi : rel * nat) =>
          mk_gstate (gs_defs st ++ [XProj (S (k + k)) (S (snd hi)) (XGlob (S ng))]) (S (gs_ng st))
                    (set_tab (gs_ctx st) (fst hi) (gs_ng st)))
        (combine hs (seq 0 k)) s2).

Definition cert_cg_stratum (call : rule_oracle)  (fuel : nat) (s : gstate) (rs : list rule) : option gstate :=
  let hs := dedup_rels (map head rs) in
  if reads_own rs then (cert_cg_rec call) fuel rs hs s else (cert_cg_heads call) (gs_ctx s) rs hs s.

Fixpoint cert_cg_strata (call : rule_oracle)  (fuel : nat) (s : gstate) (ss : list (list rule)) : option gstate :=
  match ss with
  | [] => Some s
  | rs :: ss' => do s' <- (cert_cg_stratum call) fuel s rs; (cert_cg_strata call) fuel s' ss'
  end.

Fixpoint cert_cg_next (call : rule_oracle)  (C : cctx) (rs : list rule) (hs : list rel) (s : gstate) (acc : list (nat * list ty))
    : option (gstate * list (nat * list ty)) :=
  match hs with
  | [] => Some (s, acc)
  | h :: hs' =>
      do ts <- tyof C h; do d <- (cert_cg_head call) C rs h XNil;
      (cert_cg_next call) C rs hs' (add_def s d) (acc ++ [(gs_ng s, ts)])
  end.

Definition cert_gen (call : rule_oracle)  (fuel : nat) (p : prog) : option gcode :=
  let D := decls p in
  let R := rsort (map rname D) in
  if negb (wf_prog p && rstrict R && Nat.ltb 0 fuel) then None else
  let n := length R in
  do tys <- all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) R);
  let C0 := mk_cctx (combine R (seq n n)) tys in
  let encs := map (fun ir => match lookup tys (fst ir) with
                             | Some ts => XPrim PArr [XFoldR (XGlob (snd ir)) XNil (XCons (XPrim (PRowEnc ts) [XVar 0]) (XVar 1))]
                             | None => XBail
                             end) (combine R (seq 0 n)) in
  let s0 := mk_gstate encs (n + n) C0 in
  do s1 <- (cert_cg_strata call) fuel s0 (strata p);
  let outs := filter (fun r => match grole_of D r with Some Output => true | _ => false end) R in
  let states := filter (fun r => match grole_of D r with Some State => true | _ => false end) R in
  do s2n <- (cert_cg_next call) (gs_ctx s1) (next_rules p) states s1 [];
  let (s2, nexts) := s2n in
  do outt <- all_some (map (fun r => match tabof (gs_ctx s2) r, lookup tys r with
                                     | Some T, Some ts => Some (T, ts) | _, _ => None end) outs);
  Some (mk_gcode (mk_gprog (gs_defs s2) (XTup (map (fun tt => dec_table (fst tt) (snd tt)) (outt ++ nexts))))
                 R outs states).

Fixpoint cert_cgh_next (call : rule_oracle)  (C : cctx) (rs : list rule) (hs : list (rel * (nat * nat))) (s : gstate)
    (acc : list (ge * (ge * ge))) : option (gstate * list (ge * (ge * ge))) :=
  match hs with
  | [] => Some (s, acc)
  | (h, (c, i)) :: hs' =>
      do ts <- tyof C h;
      let rh := rules_of rs h in
      if existsb (copy_n (length ts)) rh then
        do da <- (cert_cg_merge call) (fun _ => C) ts (filter (fun r => negb (copy_n (length ts) r)) rh) XNil;
        let gI := gs_ng s in
        let s1 := add_def s (not_in c ts (XPrim (PMergeRows ts) [enc_rows i ts; da])) in
        (cert_cgh_next call) C rs hs' s1
          (acc ++ [(XPrim (PInsRows ts) [XGlob c; XGlob gI], (dec_rows (XGlob gI) ts, XNil))])
      else
        do d <- (cert_cg_head call) C rs h XNil;
        let gN := gs_ng s in
        (cert_cgh_next call) C rs hs' (add_def s d)
          (acc ++ [(XGlob gN, (dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob gN]; XPrim PToList [XGlob c]]) ts,
                               dec_rows (XPrim (PMinusRows ts) [XPrim PToList [XGlob c]; XPrim PToList [XGlob gN]]) ts))])
  end.

Definition cert_genh (call : rule_oracle)  (fuel : nat) (p : prog) : option gcodec :=
  let D := decls p in
  let R := rsort (map rname D) in
  if negb (wf_prog p && rstrict R && Nat.ltb 0 fuel) then None else
  let n := length R in
  do tys <- all_some (map (fun r => option_map (fun ts => (r, ts)) (cols D r)) R);
  let outs := filter (fun r => match grole_of D r with Some Output => true | _ => false end) R in
  let states := filter (fun r => match grole_of D r with Some State => true | _ => false end) R in
  let k := length states in
  do stys <- all_some (map (lookup tys) states);
  let cidx := combine states (seq n k) in
  let ridx := combine R (seq 0 n) in
  do sins <- all_some (map (lookup ridx) states);
  let C0 := mk_cctx (combine R (seq (n + k) n)) tys in
  let encs := map (fun ir => match lookup tys (fst ir) with
                             | Some ts =>
                                 match lookup cidx (fst ir) with
                                 | Some c => XMatchL (XGlob (snd ir)) (XGlob c)
                                               (XPrim PArr [XPrim (PMergeRows ts) [XPrim PToList [XGlob c]; enc_rows (snd ir) ts]])
                                 | None => XPrim PArr [enc_rows (snd ir) ts]
                                 end
                             | None => XBail
                             end) ridx in
  let s0 := mk_gstate encs (n + k + n) C0 in
  do s1 <- (cert_cg_strata call) fuel s0 (strata p);
  do s2n <- (cert_cgh_next call) (gs_ctx s1) (next_rules p) (combine states (combine (seq n k) sins)) s1 [];
  let (s2, nexts) := s2n in
  do outt <- all_some (map (fun r => match tabof (gs_ctx s2) r, lookup tys r with
                                     | Some T, Some ts => Some (T, ts) | _, _ => None end) outs);
  let step := mk_gprog (gs_defs s2)
                (XTup (map (fun tt => dec_table (fst tt) (snd tt)) outt
                       ++ map (fun x => fst (snd x)) nexts ++ map (fun x => snd (snd x)) nexts
                       ++ map fst nexts)) in
  let load := mk_gprog (map (fun jt => XPrim PArr [enc_rows (fst jt) (snd jt)]) (combine (seq 0 k) stys))
                       (XTup (map XGlob (seq k k))) in
  let dump := mk_gprog [] (XTup (map (fun jt => dec_table (fst jt) (snd jt)) (combine (seq 0 k) stys))) in
  Some (mk_gcodec step load dump R outs states).

Definition cert_genh_checked (call : rule_oracle)  (fuel : nat) (p : prog) : option gcodec :=
  match (cert_genh call) fuel p with
  | Some g => if refree_prog (gk_step g) && frame_ok (gk_step g) (length (gk_rels g)) (length (gk_states g))
              then Some g else None
  | None => None
  end.

Local Notation "'do' ' p <- a ; b" := (match a with Some p => b | None => None end)
  (at level 200, p pattern, a at level 100, b at level 200).
Local Open Scope N_scope.

Section CertLocal.
Variable call : wasm_oracle.
Variables Gs Rs : list (gty * nat).
Fixpoint cert_cexps (es : list ge) (c : cst) : option (list gty * list instr * cst) :=
    match es with
    | [] => Some ([], [], c)
    | e :: es' =>
        do '(t, code, c1) <- call Gs Rs e c;
        do '(ts, codes, c2) <- cert_cexps es' c1;
        Some (t :: ts, code ++ codes, c2)
    end.
Fixpoint cert_chain (e : ge) (c : cst) {struct e} : option (list nat * list instr * cst) :=
        match e with
        | XPrim (PBin OConcat) [x; y] =>
            do '(kx, cx, c1) <- cert_chain x c;
            do '(ky, cy, c2) <- cert_chain y c1;
            Some (kx ++ ky, cx ++ cy, c2)
        | _ =>
            do '(t, code, c1) <- call Gs Rs e c;
            if gty_eqb t YS then
              let (k, c2) := fresh YS c1 in Some ([k], code ++ set_vars k 2, c2)
            else if gty_eqb t YBot then

              let (k, c2) := fresh YS c1 in Some ([k], code ++ [IUnreachable], c2)
            else None
        end.
End CertLocal.
Definition cert_cexp (L : prim_lib) (db : N) (call : wasm_oracle)  (Gs Rs : list (gty * nat)) (e : ge) (c : cst) : option (gty * list instr * cst) :=
  let cexps := cert_cexps call Gs Rs in
  match e with
  | XVar i => do '(t, k) <- nth_error Rs i; Some (t, get_vars k (nflat t), c)
  | XGlob i => do '(t, k) <- nth_error Gs i; Some (t, get_vars k (nflat t), c)
  | XConst g => (cconst db) g c
  | XLet a b =>
      do '(ta, ca, c1) <- call Gs Rs a c;
      let (k, c2) := fresh ta c1 in
      do '(tb, cb, c3) <- call Gs ((ta, k) :: Rs) b c2;
      Some (tb, ca ++ set_vars k (nflat ta) ++ cb, c3)
  | XWith es b =>
      do '(ts, codes, c1) <- cexps es c;
      let (ks, c2) := fresh_many ts c1 in
      do '(tb, cb, c3) <- call Gs (combine ts ks) b c2;
      Some (tb, codes ++ set_all ts ks ++ cb, c3)
  | XIf e0 a b =>
      do '(tc, cc, c1) <- call Gs Rs e0 c;
      if gty_eqb tc YBot then Some (YBot, cc ++ [IUnreachable], c1) else
      do '(ta, ca, c2) <- call Gs Rs a c1;
      do '(tb, cb, c3) <- call Gs Rs b c2;
      do 't <- jc ta tb;
      let (k, c4) := fresh t c3 in
      if sub tc YB then
        Some (t, cc ++ [IIf None (ca ++ coerce ta t k ++ set_vars k (nflat t))
                                 (cb ++ coerce tb t k ++ set_vars k (nflat t))] ++ get_vars k (nflat t), c4)
      else None
  | XTup es =>
      do '(ts, codes, c1) <- cexps es c;
      let (mk, c2) := mk_record ts c1 in
      Some (YT ts, codes ++ mk, c2)
  | XProj n i a =>
      do '(ta, ca, c1) <- call Gs Rs a c;
      match ta with
      | YT ts =>
          if Nat.eqb (length ts) n then
            do 'ti <- nth_error ts i;
            do 'off <- nth_error (offsets 0 ts) i;
            let (kp, c2) := fresh_vt I32 c1 in
            Some (ti, ca ++ [ILocalSet kp] ++ load_at kp off ti, c2)
          else None
      | YBot => Some (YBot, ca ++ [IUnreachable], c1)
      | _ => None
      end
  | XInl a =>
      do '(ta, ca, c1) <- call Gs Rs a c;
      let (mk, c2) := mk_sum 0 ta c1 in Some (YSum ta YBot, ca ++ mk, c2)
  | XInr a =>
      do '(ta, ca, c1) <- call Gs Rs a c;
      let (mk, c2) := mk_sum 1 ta c1 in Some (YSum YBot ta, ca ++ mk, c2)
  | XCase a l r =>
      do '(ta, ca, c1) <- call Gs Rs a c;
      match ta with
      | YSum tl tr =>
          let (kp, c2) := fresh_vt I32 c1 in
          let (kl, c3) := fresh tl c2 in
          let (kr, c4) := fresh tr c3 in
          do '(t1, cl, c5) <- call Gs ((tl, kl) :: Rs) l c4;
          do '(t2, cr, c6) <- call Gs ((tr, kr) :: Rs) r c5;
          do 't <- jc t1 t2;
          let (k, c7) := fresh t c6 in
          Some (t, ca ++ [ILocalSet kp; ILocalGet kp; ILoad I32 None 0;
                          IIf None (load_at kp payload tr ++ set_vars kr (nflat tr) ++ cr ++ coerce t2 t k ++ set_vars k (nflat t))
                                   (load_at kp payload tl ++ set_vars kl (nflat tl) ++ cl ++ coerce t1 t k ++ set_vars k (nflat t))] ++
                   get_vars k (nflat t), c7)
      | YBot => Some (YBot, ca ++ [IUnreachable], c1)
      | _ => None
      end
  | XNil => Some (YL YBot, [IConst I32 0], c)
  | XCons h t =>
      do '(th, ch, c1) <- call Gs Rs h c;
      do '(ttl, ct, c2) <- call Gs Rs t c1;
      do 'te <- elem ttl;
      do 'te' <- join th te;
      let (mk, c3) := mk_cell te' c2 in
      Some (YL te', ch ++ ct ++ mk, c3)
  | XFoldR l i b =>
      do '(tl, cl, c1) <- call Gs Rs l c;
      match tl with
      | YL te =>
          do '(ti, ci, c2) <- call Gs Rs i c1;
          let (kq, c3) := fresh_vt I32 c2 in
          let (kb, c4) := fresh_vt I32 c3 in
          let (kn, c5) := fresh_vt I32 c4 in
          let (kc, c6) := fresh_vt I32 c5 in
          let (ke, c7) := fresh te c6 in
          let body := memo_body (fun ta =>
            let (ka, c8) := fresh ta c7 in
            do '(tb, cb, c9) <- call Gs ((te, ke) :: (ta, ka) :: Rs) b c8;
            Some (tb, cb, c9, ka)) in
          do 'ta <- acc_fix max_iter (fun t => option_map fst4 (body t)) ti;
          do '(tb, cb, c9, ka) <- body ta;
          if sub ti ta && sub tb ta then
            Some (ta,
                  cl ++ [ILocalSet kq] ++ ci ++ set_vars ka (nflat ta) ++
                  [IGlobalGet 0; ILocalSet kb; IConst I32 0; ILocalSet kn;
                   IBlock None [ILoop None (
                     [ILocalGet kq; IEqz I32; IBrIf 1] ++
                     alloc_into 4 kc ++ [ILocalGet kc; ILocalGet kq; IStore I32 None 0;
                     ILocalGet kn; IConst I32 1; IBin I32 BAdd; ILocalSet kn;
                     ILocalGet kq; ILoad I32 None 0; ILocalSet kq;
                     IBr 0])];
                   IBlock None [ILoop None (
                     [ILocalGet kn; IEqz I32; IBrIf 1;
                      ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet kn;
                      ILocalGet kb; ILocalGet kn; IConst I32 4; IBin I32 BMul; IBin I32 BAdd;
                      ILoad I32 None 0; ILocalSet kc] ++
                     load_at kc payload te ++ set_vars ke (nflat te) ++ cb ++ set_vars ka (nflat ta) ++ [IBr 0])]] ++
                  get_vars ka (nflat ta), c9)
          else None
      | YV te =>
          let general := fun (_ : unit) =>
          do '(ti, ci, c2) <- call Gs Rs i c1;
          let (kp, c3) := fresh_vt I32 c2 in
          let (kn, c4) := fresh_vt I32 c3 in
          let (kc, c5) := fresh_vt I32 c4 in
          let (ke, c6) := fresh te c5 in
          let body := memo_body (fun ta =>
            let (ka, c7) := fresh ta c6 in
            do '(tb, cb, c8) <- call Gs ((te, ke) :: (ta, ka) :: Rs) b c7;
            Some (tb, cb, c8, ka)) in
          do 'ta <- acc_fix max_iter (fun t => option_map fst4 (body t)) ti;
          do '(tb, cb, c8, ka) <- body ta;
          if sub ti ta && sub tb ta then
            Some (ta,
                  cl ++ [ILocalSet kn; ILocalSet kp] ++ ci ++ set_vars ka (nflat ta) ++
                  [IBlock None [ILoop None (
                     [ILocalGet kn; IEqz I32; IBrIf 1;
                      ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet kn;
                      ILocalGet kp; ILocalGet kn; IConst I32 (Z.of_N (msize te)); IBin I32 BMul; IBin I32 BAdd;
                      ILocalSet kc] ++
                     load_at kc 0 te ++ set_vars ke (nflat te) ++ cb ++ set_vars ka (nflat ta) ++ [IBr 0])]] ++
                  get_vars ka (nflat ta), c8)
          else None in
          match i, b with
          | XNil, XCons h (XVar 1) =>

              if uses 1 h then general tt else
              let (kp, c2) := fresh_vt I32 c1 in
              let (kn, c3) := fresh_vt I32 c2 in
              let (ki, c4) := fresh_vt I32 c3 in
              let (kd, c5) := fresh_vt I32 c4 in
              let (kq, c6) := fresh_vt I32 c5 in
              let (kb, c7) := fresh_vt I64 c6 in
              let (ke, c8) := fresh te c7 in
              let (ka, c9) := fresh YU c8 in
              do '(th, ch, c10) <- call Gs ((te, ke) :: (YU, ka) :: Rs) h c9;
              let (kv, c11) := fresh th c10 in
              let pre := [ILocalGet kp; ILocalGet ki; IConst I32 (Z.of_N (msize te)); IBin I32 BMul; IBin I32 BAdd;
                          ILocalSet kq] ++ load_at kq 0 te ++ set_vars ke (nflat te) in
              if negb (is_scalar th) then general tt else
              Some (YV th, cl ++ [ILocalSet kn; ILocalSet kp] ++ map_code th kn ki kd kq kv kb pre ch, c11)
          | _, _ => general tt
          end
      | YBot => Some (YBot, cl ++ [IUnreachable], c1)
      | _ => None
      end
  | XRange lo hi i b =>
      do '(tlo, clo, c1) <- call Gs Rs lo c;
      do '(thi, chi, c2) <- call Gs Rs hi c1;
      let general := fun (_ : unit) =>
      do '(ti, ci, c3) <- call Gs Rs i c2;
      let (klo, c4) := fresh_vt I64 c3 in
      let (kk, c5) := fresh_vt I64 c4 in
      let body := memo_body (fun ta =>
        let (ka, c6) := fresh ta c5 in
        do '(tb, cb, c7) <- call Gs ((YI, kk) :: (ta, ka) :: Rs) b c6;
        Some (tb, cb, c7, ka)) in
      do 'ta <- acc_fix max_iter (fun t => option_map fst4 (body t)) ti;
      do '(tb, cb, c7, ka) <- body ta;
      if sub tlo YI && sub thi YI && sub ti ta && sub tb ta then
        Some (ta,
              clo ++ [ILocalSet klo] ++ chi ++ [ILocalSet kk] ++ ci ++ set_vars ka (nflat ta) ++
              [IBlock None [ILoop None (
                 [ILocalGet kk; ILocalGet klo; IRel I64 RLeS; IBrIf 1;
                  ILocalGet kk; IConst I64 1; IBin I64 BSub; ILocalSet kk] ++
                 cb ++ set_vars ka (nflat ta) ++ [IBr 0])]] ++
              get_vars ka (nflat ta), c7)
      else None in
      match i, b with
      | XNil, XCons h (XVar 1) =>

          if uses 1 h || negb (sub tlo YI && sub thi YI) then general tt else
          let (klo, c3) := fresh_vt I64 c2 in
          let (kk, c4) := fresh_vt I64 c3 in
          let (kn, c5) := fresh_vt I32 c4 in
          let (ki, c6) := fresh_vt I32 c5 in
          let (kd, c7) := fresh_vt I32 c6 in
          let (kq, c8) := fresh_vt I32 c7 in
          let (kb, c9) := fresh_vt I64 c8 in
          let (ka, c10) := fresh YU c9 in
          do '(th, ch, c11) <- call Gs ((YI, kk) :: (YU, ka) :: Rs) h c10;
          let (kv, c12) := fresh th c11 in
          if negb (is_scalar th) then general tt else
          Some (YV th,
                clo ++ [ILocalSet klo] ++ chi ++ [ILocalSet kk;
                ILocalGet kk; ILocalGet klo; IBin I64 BSub; IConst I64 0;
                ILocalGet kk; ILocalGet klo; IRel I64 RGtS; ISelect; ILocalTee kb;
                IConst I64 (2 ^ 31); IRel I64 RGeU; IIf None [IUnreachable] [];
                ILocalGet kb; IWrap; ILocalSet kn] ++
                map_code th kn ki kd kq kv kb
                  [ILocalGet klo; ILocalGet ki; IExtendU; IBin I64 BAdd; ILocalSet kk] ch, c12)
      | _, _ => general tt
      end
  | XWhile n s e0 b =>
      do '(tn, cn, c1) <- call Gs Rs n c;
      do '(ts, cs, c2) <- call Gs Rs s c1;
      let (kn, c3) := fresh_vt I64 c2 in
      let body := memo_body (fun ta =>
        let (ks, c4) := fresh ta c3 in
        do '(tc, cc, c5) <- call Gs ((ta, ks) :: Rs) e0 c4;
        do '(tb, cb, c6) <- call Gs ((ta, ks) :: Rs) b c5;
        Some (tb, (tc, cc, cb), c6, ks)) in
      do 'ta <- acc_fix max_iter (fun t => option_map fst4 (body t)) ts;
      do '(tb, (tc, cc, cb), c6, ks) <- body ta;
      if sub tn YI && sub ts ta && sub tb ta && sub tc YB then
        Some (ta,
              cn ++ [ILocalSet kn] ++ cs ++ set_vars ks (nflat ta) ++
              [IBlock None [ILoop None (
                 [ILocalGet kn; IConst I64 0; IRel I64 RLeS; IIf None [IUnreachable] []] ++
                 cc ++ [IEqz I32; IBrIf 1] ++
                 cb ++ set_vars ks (nflat ta) ++
                 [ILocalGet kn; IConst I64 1; IBin I64 BSub; ILocalSet kn; IBr 0])]] ++
              get_vars ks (nflat ta), c6)
      else None
  | XGLet a b =>
      do '(ta, ca, c1) <- call Gs Rs a c;
      let (k, c2) := fresh ta c1 in
      do '(tb, cb, c3) <- call (Gs ++ [(ta, k)]) Rs b c2;
      Some (tb, ca ++ set_vars k (nflat ta) ++ cb, c3)
  | XMatchL l n c0 =>
      do '(tl, cl, c1) <- call Gs Rs l c;
      match tl with
      | YL te =>
          let (kp, c2) := fresh_vt I32 c1 in
          let (kh, c3) := fresh te c2 in
          let (kt, c4) := fresh_vt I32 c3 in
          do '(t1, cn, c5) <- call Gs Rs n c4;
          do '(t2, cc, c6) <- call Gs ((te, kh) :: (YL te, kt) :: Rs) c0 c5;
          do 't <- jc t1 t2;
          let (k, c7) := fresh t c6 in
          Some (t, cl ++ [ILocalSet kp; ILocalGet kp; IEqz I32;
                          IIf None (cn ++ coerce t1 t k ++ set_vars k (nflat t))
                                   (load_at kp payload te ++ set_vars kh (nflat te) ++
                                    [ILocalGet kp; ILoad I32 None 0; ILocalSet kt] ++
                                    cc ++ coerce t2 t k ++ set_vars k (nflat t))] ++
                   get_vars k (nflat t), c7)
      | YV te =>
          let (kp, c2) := fresh_vt I32 c1 in
          let (kn, c3) := fresh_vt I32 c2 in
          let (kh, c4) := fresh te c3 in
          let (kt, c5) := fresh (YV te) c4 in
          do '(t1, cn, c6) <- call Gs Rs n c5;
          do '(t2, cc, c7) <- call Gs ((te, kh) :: (YV te, kt) :: Rs) c0 c6;
          do 't <- jc t1 t2;
          let (k, c8) := fresh t c7 in
          Some (t, cl ++ [ILocalSet kn; ILocalSet kp; ILocalGet kn; IEqz I32;
                          IIf None (cn ++ coerce t1 t k ++ set_vars k (nflat t))
                                   (load_at kp 0 te ++ set_vars kh (nflat te) ++
                                    [ILocalGet kp; IConst I32 (Z.of_N (msize te)); IBin I32 BAdd; ILocalSet kt;
                                     ILocalGet kn; IConst I32 1; IBin I32 BSub; ILocalSet (S kt)] ++
                                    cc ++ coerce t2 t k ++ set_vars k (nflat t))] ++
                   get_vars k (nflat t), c8)
      | YBot => Some (YBot, cl ++ [IUnreachable], c1)
      | _ => None
      end
  | XPrim (PBin OConcat) [a; b] =>

      let chain := cert_chain call Gs Rs in
      do '(ks, codes, c1) <- chain a c;
      do '(ks', codes', c2) <- chain b c1;


      if (N.of_nat (length (ks ++ ks')) <? 2 ^ 32)%N then
      let (kt, c3) := fresh_vt I64 c2 in
      let (kn, c4) := fresh_vt I32 c3 in
      let (kp, c5) := fresh_vt I32 c4 in
      let (kd, c6) := fresh_vt I32 c5 in
      Some (YS, codes ++ codes' ++ concat_code (ks ++ ks') kt kn kp kd, c6)
      else None
  | XPrim p es =>
      do '(ats, codes, c1) <- cexps es c;
      do '(rt, cp, c2) <- (cprim L) p ats c1;
      Some (rt, codes ++ cp, c2)
  | XBail => Some (YBot, [IUnreachable], c)
  end.

Fixpoint cert_cdefs (L : prim_lib) (db : N) (call : wasm_oracle)  (Gs : list (gty * nat)) (ds : list ge) (c : cst) : option (list (gty * nat) * list instr * cst) :=
  match ds with
  | [] => Some (Gs, [], c)
  | d :: ds' =>
      do '(t, code, c1) <- call Gs [] d c;
      let (k, c2) := fresh t c1 in
      do '(Gs', codes, c3) <- (cert_cdefs L db call) (Gs ++ [(t, k)]) ds' c2;
      Some (Gs', code ++ set_vars k (nflat t) ++ codes, c3)
  end.

Definition cert_ctick (L : prim_lib) (db : N) (call : wasm_oracle)  (p : gprog) (ins outs : list (list ty)) : option (func * cst) :=
  if forallb (forallb flat_col) outs then
    let '(Gs0, pro, c0) := in_globals 0 ins (mk_cst [I32] [] []) in
    do '(Gs, cd, c1) <- (cert_cdefs L db call) Gs0 (gp_defs p) c0;
    do '(rt, cm, c2) <- call Gs [] (gp_main p) c1;
    match rt with
    | YT ts =>
        if Nat.eqb (length ts) (length outs) && forallb out_ok (combine ts outs) then
          let (kr, c3) := fresh_vt I32 c2 in
          let (kh, c4) := fresh_vt I32 c3 in
          let (kq, c5) := fresh_vt I32 c4 in
          let (kc, c6) := fresh_vt I32 c5 in
          let (kd, c7) := fresh_vt I32 c6 in
          let (ki, c8) := fresh_vt I32 c7 in
          let (kn, c9) := fresh_vt I64 c8 in
          let (kb, c10) := fresh_vt I64 c9 in
          let epi := [ILocalSet kr] ++ alloc_into (8 * N.of_nat (length outs)) kh ++
                     outs_code kr kh kq kc kd ki kn kb 0 ts (offsets 0 ts) outs ++ [ILocalGet kh] in
          Some (mk_func [I32] [I32] (skipn 1 (c_locals c10)) (pro ++ cd ++ cm ++ epi), c10)
        else None
    | _ => None
    end
  else None.

Definition cert_compile_tick (call : wasm_oracle)  (L : prim_lib) (nt : nat) (p : gprog) (ins outs : list (list ty)) : option wmodule :=
  let db := heap_base nt in
  do '(f, c) <- cert_ctick L db call p ins outs;
  let top := round8 (db + N.of_nat (List.length (c_data c))) in
  let k := (inst_base L + List.length (c_insts c))%nat in
  Some (mk_wmodule (alloc :: pl_funcs L ++ c_insts c ++ [reset_func top; f])
                   [mk_global I32 true (Z.of_N top)]
                   (top / page_size + 1) None
                   [mk_data db (c_data c)]
                   [(tick_name, EFunc (S k)); (reset_name, EFunc k); (alloc_name, EFunc 0);
                    (hp_name, EGlobal 0); (mem_name, EMem)]).

Definition cert_cstep (L : prim_lib) (db : N) (call : wasm_oracle)  (p : gprog) (ins sts outs : list (list ty)) (c00 : cst) : option (func * cst) :=
  if forallb (forallb flat_col) outs then
    let '(Gi, pro, c0) := in_globals 0 ins (mk_cst [I32] (c_data c00) (c_insts c00)) in
    let '(Gtab, pro', c0') := tab_globals 0 sts c0 in
    let (kcs, c0'') := fresh_i32s (length sts) c0' in
    do '(Gs, cd, c1) <- (cert_cdefs L db call) (Gi ++ Gtab) (gp_defs p) c0'';
    do '(rt, cm, c2) <- call Gs [] (gp_main p) c1;
    match rt with
    | YT ts =>
        if Nat.eqb (length ts) (length outs + length sts) &&
           forallb tab_type_ok (combine (skipn (length outs) ts) sts) && forallb row_size_ok sts then
          let (kr, c3) := fresh_vt I32 c2 in
          let (kf, c4) := fresh_vt I32 c3 in
          do '(epi, kh, c5) <- rows_epi kr ts outs c4;
          do 'te <- tabs_out kr kf 0 (skipn (length outs) ts) (skipn (length outs) (offsets 0 ts));
          let (kp, c6) := fresh_vt I32 c5 in
          let (ke, c7) := fresh_vt I32 c6 in
          let (ks, c8) := fresh_vt I32 c7 in
          let (kl, c9) := fresh_vt I32 c8 in
          let (kd, c10) := fresh_vt I32 c9 in
          let (kq, c11) := fresh_vt I32 c10 in


          let keep :=
            [IGlobalGet 1; ILocalSet kd; IConst I32 0; ILocalSet kf;

             IGlobalGet 1; ILocalGet 0; IRel I32 RGtU; IIf None [IConst I32 1; ILocalSet kf] [];
             ILocalGet kf; IEqz I32;
             IIf None (keep_tabs kp ke ks kl kd kf kq 0 (skipn (length outs) ts) sts) []] in
          Some (mk_func [I32] [I32] (skipn 1 (c_locals c11))
                  (pro ++ pro' ++ counts_pro 0 kcs ++ cd ++ cm ++ [ILocalSet kr; IConst I32 0; ILocalSet kf] ++
                   epi ++ te ++ keep ++
                   [ILocalGet kf; IIf None [IGlobalGet 0; IGlobalSet 1] [ILocalGet kd; IGlobalSet 1]; ILocalGet kh]), c11)
        else None
    | _ => None
    end
  else None.

Definition cert_cload (L : prim_lib) (db : N) (call : wasm_oracle)  (p : gprog) (sts : list (list ty)) (c00 : cst) : option (func * cst) :=
  let '(Gi, pro, c0) := in_globals 0 sts (mk_cst [I32] (c_data c00) (c_insts c00)) in
  do '(Gs, cd, c1) <- (cert_cdefs L db call) Gi (gp_defs p) c0;
  do '(rt, cm, c2) <- call Gs [] (gp_main p) c1;
  match rt with
  | YT ts =>
      if Nat.eqb (length ts) (length sts) && forallb tab_type_ok (combine ts sts) then
        let (kr, c3) := fresh_vt I32 c2 in
        let (kf, c4) := fresh_vt I32 c3 in
        do 'te <- tabs_out kr kf 0 ts (offsets 0 ts);
        Some (mk_func [I32] [I32] (skipn 1 (c_locals c4))
                (pro ++ cd ++ cm ++ [ILocalSet kr; IConst I32 0; ILocalSet kf] ++ te ++
                 [IGlobalGet 0; IGlobalSet 1; IConst I32 0]), c4)
      else None
  | _ => None
  end.

Definition cert_cdump (L : prim_lib) (db : N) (call : wasm_oracle)  (p : gprog) (sts : list (list ty)) (c00 : cst) : option (func * cst) :=
  if forallb (forallb flat_col) sts then
    let '(Gtab, pro, c0) := tab_globals 0 sts (mk_cst [] (c_data c00) (c_insts c00)) in
    do '(Gs, cd, c1) <- (cert_cdefs L db call) Gtab (gp_defs p) c0;
    do '(rt, cm, c2) <- call Gs [] (gp_main p) c1;
    match rt with
    | YT ts =>
        if Nat.eqb (length ts) (length sts) then
          let (kr, c3) := fresh_vt I32 c2 in
          do '(epi, kh, c4) <- rows_epi kr ts sts c3;
          Some (mk_func [] [I32] (c_locals c4) (pro ++ cd ++ cm ++ [ILocalSet kr] ++ epi ++ [ILocalGet kh]), c4)
        else None
    | _ => None
    end
  else None.

Definition cert_compile_carried (call : wasm_oracle)  (L : prim_lib) (step load dump : gprog) (ins sts outs : list (list ty)) : option wmodule :=
  let k := List.length sts in
  let db := heap_base k in
  do '(fs, c1) <- cert_cstep L db call step ins sts outs (mk_cst [] [] []);
  do '(fl, c2) <- cert_cload L db call load sts c1;
  do '(fd, c3) <- cert_cdump L db call dump sts c2;
  let top := round8 (db + N.of_nat (List.length (c_data c3))) in
  let b := (inst_base L + List.length (c_insts c3))%nat in
  Some (mk_wmodule (alloc :: pl_funcs L ++ c_insts c3 ++ [reset_carried; clear_func top; fl; fs; fd])
                   [mk_global I32 true (Z.of_N top); mk_global I32 true (Z.of_N top)]
                   (top / page_size + 1) None
                   [mk_data db (c_data c3)]
                   [(reset_name, EFunc b); (clear_name, EFunc (S b)); (load_name, EFunc (S (S b)));
                    (step_name, EFunc (S (S (S b)))); (dump_name, EFunc (S (S (S (S b)))));
                    (alloc_name, EFunc 0); (hp_name, EGlobal 0); (mem_name, EMem)]).
