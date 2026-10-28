
type positive =
| XI of positive
| XO of positive
| XH

type z =
| Z0
| Zpos of positive
| Zneg of positive

(** val forallb : ('a1 -> bool) -> 'a1 list -> bool **)

let rec forallb f = function
| [] -> true
| a :: l0 -> (&&) (f a) (forallb f l0)

type ascii =
| Ascii of bool * bool * bool * bool * bool * bool * bool * bool

type string =
| EmptyString
| String of ascii * string

type ty =
| TUnit
| TBool
| TInt
| TStr
| TProd of ty * ty
| TSum of ty * ty
| TList of ty

type value =
| VUnit
| VBool of bool
| VInt of z
| VStr of string
| VPair of value * value
| VInl of value
| VInr of value
| VNil
| VCons of value * value

type unop =
| ONot
| ONeg
| OStrLen
| OShow
| OEscape
| OJoin
| OParseInt
| OChars
| OLower
| OUpper
| OCharLen
| OFromByte
| ORev

type binop =
| OAdd
| OSub
| OMul
| ODiv
| OMod
| OLt
| OLe
| OEq
| OAnd
| OOr
| OConcat
| OPrefix
| OSlice
| OByte
| OFind
| OSplit
| ORepeat
| OSliceChars

type gv =
| GU
| GB of bool
| GI of z
| GS of string
| GT of gv list
| GInl of gv
| GInr of gv
| GL of gv list
| GA of gv list
| GRaw of value
| GRef of int * gv list

type prim =
| PUn of unop
| PBin of binop
| PCmp
| PSortRows of ty list
| PSortPairs of ty list * ty
| PMergeRows of ty list
| PMinusRows of ty list
| PRowEq
| PArr
| PToList
| PLen
| PGet
| PRowEnc of ty list
| PRowDec of ty list
| PInsRows of ty list
| PRowCmp of ty list
| PBsearch of int * bool
| PRBsearch of ty list



(** val lift_scope : (int -> bool) -> int -> bool **)

let lift_scope p i =
  (fun fO fS n -> if n=0 then fO () else fS (n-1))
    (fun _ -> true)
    (fun j -> p j)
    i

(** val covers : (int -> bool) -> (int -> bool) -> Oc_core.ge -> bool **)

let rec covers gp lp = function
| Oc_core.XVar i -> lp i
| Oc_core.XGlob i -> gp i
| Oc_core.XLet0 (a, b) -> (&&) (covers gp lp a) (covers gp (lift_scope lp) b)
| Oc_core.XWith (es, b) ->
  (&&) (forallb (covers gp lp) es) (covers gp (fun _ -> true) b)
| Oc_core.XIf0 (c, a, b) ->
  (&&) ((&&) (covers gp lp c) (covers gp lp a)) (covers gp lp b)
| Oc_core.XTup es -> forallb (covers gp lp) es
| Oc_core.XProj (_, _, a) -> covers gp lp a
| Oc_core.XInl a -> covers gp lp a
| Oc_core.XInr a -> covers gp lp a
| Oc_core.XCase (a, l, r) ->
  (&&) ((&&) (covers gp lp a) (covers gp (lift_scope lp) l))
    (covers gp (lift_scope lp) r)
| Oc_core.XCons (h, t) -> (&&) (covers gp lp h) (covers gp lp t)
| Oc_core.XFoldR (l, i, b) ->
  (&&) ((&&) (covers gp lp l) (covers gp lp i))
    (covers gp (lift_scope (lift_scope lp)) b)
| Oc_core.XRange (lo, hi, i, b) ->
  (&&) ((&&) ((&&) (covers gp lp lo) (covers gp lp hi)) (covers gp lp i))
    (covers gp (lift_scope (lift_scope lp)) b)
| Oc_core.XWhile (n, s, c, b) ->
  (&&)
    ((&&) ((&&) (covers gp lp n) (covers gp lp s))
      (covers gp (lift_scope lp) c))
    (covers gp (lift_scope lp) b)
| Oc_core.XGLet (a, b) -> (&&) (covers gp lp a) (covers gp lp b)
| Oc_core.XMatchL (l, i, b) ->
  (&&) ((&&) (covers gp lp l) (covers gp lp i))
    (covers gp (lift_scope (lift_scope lp)) b)
| Oc_core.XPrim (_, es) -> forallb (covers gp lp) es
| _ -> true
