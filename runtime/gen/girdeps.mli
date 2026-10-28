
type positive =
| XI of positive
| XO of positive
| XH

type z =
| Z0
| Zpos of positive
| Zneg of positive

val forallb : ('a1 -> bool) -> 'a1 list -> bool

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



val lift_scope : (int -> bool) -> int -> bool

val covers : (int -> bool) -> (int -> bool) -> Oc_core.ge -> bool
