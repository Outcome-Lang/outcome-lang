;; Zarith for wasm_of_ocaml, which has no stubs for it (zarith_stubs_js has
;; only JavaScript ones). As in Zarith, an integer that fits an OCaml int
;; (31 bits here) is that int, and only larger ones are blocks: custom
;; blocks ("_z") holding a JavaScript BigInt. Arithmetic on two ints is done
;; here; anything with a large one goes to zarith_wasm.js. The runtime it
;; calls is linked as one module, "env" (whole-program compilation).

(module
   (import "env" "caml_raise_zero_divide" (func $caml_raise_zero_divide))
   (import "env" "caml_invalid_argument"
      (func $caml_invalid_argument (param (ref eq))))
   (import "env" "caml_raise_constant"
      (func $caml_raise_constant (param (ref eq))))
   (import "env" "caml_failwith" (func $caml_failwith (param (ref eq))))
   (import "env" "caml_named_value"
      (func $caml_named_value (param (ref eq)) (result (ref null eq))))
   (import "env" "caml_copy_int64"
      (func $caml_copy_int64 (param i64) (result (ref eq))))
   (import "env" "caml_jsbytes_of_string"
      (func $jsbytes_of_string (param (ref eq)) (result (ref eq))))
   (import "env" "caml_string_of_jsbytes"
      (func $string_of_jsbytes (param (ref eq)) (result (ref eq))))
   (import "env" "wrap" (func $wrap (param anyref) (result (ref eq))))
   (import "env" "unwrap" (func $unwrap (param (ref eq)) (result anyref)))
   (import "env" "caml_serialize_int_4"
      (func $serialize_int_4 (param (ref eq)) (param i32)))
   (import "env" "caml_serialize_int_1"
      (func $serialize_int_1 (param (ref eq)) (param i32)))
   (import "env" "caml_deserialize_int_4"
      (func $deserialize_int_4 (param (ref eq)) (result i32)))
   (import "env" "caml_deserialize_uint_1"
      (func $deserialize_uint_1 (param (ref eq)) (result i32)))

   (import "js" "olz_of_i64" (func $js_of_i64 (param i64) (result anyref)))
   (import "js" "olz_small" (func $js_small (param anyref) (result i32)))
   (import "js" "olz_to_i32" (func $js_to_i32 (param anyref) (result i32)))
   (import "js" "olz_fits64" (func $js_fits64 (param anyref) (result i32)))
   (import "js" "olz_to_i64" (func $js_to_i64 (param anyref) (result i64)))
   (import "js" "olz_op2"
      (func $js_op2 (param i32) (param anyref) (param anyref) (result anyref)))
   (import "js" "olz_op1"
      (func $js_op1 (param i32) (param anyref) (result anyref)))
   (import "js" "olz_shift"
      (func $js_shift (param i32) (param anyref) (param i32) (result anyref)))
   (import "js" "olz_cmp"
      (func $js_cmp (param anyref) (param anyref) (result i32)))
   (import "js" "olz_sign" (func $js_sign (param anyref) (result i32)))
   (import "js" "olz_numbits" (func $js_numbits (param anyref) (result i32)))
   (import "js" "olz_of_f64" (func $js_of_f64 (param f64) (result anyref)))
   (import "js" "olz_hash" (func $js_hash (param anyref) (result i32)))
   (import "js" "olz_to_dec" (func $js_to_dec (param anyref) (result anyref)))
   (import "js" "olz_format"
      (func $js_format (param anyref) (param anyref) (result anyref)))
   (import "js" "olz_parse"
      (func $js_parse (param i32) (param anyref) (param i32) (param i32)
         (result anyref)))

   (type $bytes (array (mut i8)))
   (type $block (array (mut (ref eq))))
   (type $float (struct (field f64)))
   (type $compare
      (func (param (ref eq)) (param (ref eq)) (param i32) (result i32)))
   (type $hash
      (func (param (ref eq)) (result i32)))
   (type $fixed_length (struct (field $bsize_32 i32) (field $bsize_64 i32)))
   (type $serialize
      (func (param (ref eq)) (param (ref eq)) (result i32) (result i32)))
   (type $deserialize (func (param (ref eq)) (result (ref eq)) (result i32)))
   (type $dup (func (param (ref eq)) (result (ref eq))))
   (type $custom_operations
      (struct
         (field $id (ref $bytes))
         (field $compare (ref null $compare))
         (field $compare_ext (ref null $compare))
         (field $hash (ref null $hash))
         (field $fixed_length (ref null $fixed_length))
         (field $serialize (ref null $serialize))
         (field $deserialize (ref null $deserialize))
         (field $dup (ref null $dup))))
   (type $custom (sub (struct (field (ref $custom_operations)))))

   (global $z_ops (ref $custom_operations)
      (struct.new $custom_operations
         (@string "_z")
         (ref.func $z_cmp)
         (ref.func $z_cmp)
         (ref.func $z_hash)
         (ref.null $fixed_length)
         (ref.func $z_serialize)
         (ref.func $z_deserialize)
         (ref.func $z_dup)))

   (type $zbig
      (sub final $custom
         (struct (field (ref $custom_operations)) (field $v anyref))))

   ;; ---------- representation ----------

   (func $small (param $v (ref eq)) (result i32)
      (ref.test (ref i31) (local.get $v)))

   (func $sv (param $v (ref eq)) (result i64)
      (i64.extend_i32_s (i31.get_s (ref.cast (ref i31) (local.get $v)))))

   ;; any value, as a BigInt
   (func $big (param $v (ref eq)) (result anyref)
      (if (call $small (local.get $v))
         (then (return (call $js_of_i64 (call $sv (local.get $v))))))
      (struct.get $zbig $v (ref.cast (ref $zbig) (local.get $v))))

   ;; a BigInt, as a value: an int when it fits one
   (func $norm (param $b anyref) (result (ref eq))
      (if (call $js_small (local.get $b))
         (then (return (ref.i31 (call $js_to_i32 (local.get $b))))))
      (struct.new $zbig (global.get $z_ops) (local.get $b)))

   (func $fits31 (param $x i64) (result i32)
      (i32.and (i64.ge_s (local.get $x) (i64.const -0x40000000))
               (i64.le_s (local.get $x) (i64.const 0x3FFFFFFF))))

   (func $of64 (param $x i64) (result (ref eq))
      (if (call $fits31 (local.get $x))
         (then (return (ref.i31 (i32.wrap_i64 (local.get $x))))))
      (struct.new $zbig (global.get $z_ops) (call $js_of_i64 (local.get $x))))

   (func $both_small (param $a (ref eq)) (param $b (ref eq)) (result i32)
      (i32.and (call $small (local.get $a)) (call $small (local.get $b))))

   (@string $overflow_name "ml_z_overflow")
   (@string $overflow_msg "Z.Overflow")

   (func $raise_overflow
      (call $caml_raise_constant
         (block $none (result (ref eq))
            (br_on_non_null 0 (call $caml_named_value (global.get $overflow_name)))
            (call $caml_failwith (global.get $overflow_msg))
            (unreachable))))

   ;; ---------- custom operations ----------

   ;; also compare_ext: one of the two may be an int
   (func $z_cmp
      (param $v1 (ref eq)) (param $v2 (ref eq)) (param i32) (result i32)
      (call $js_cmp (call $big (local.get $v1)) (call $big (local.get $v2))))

   (func $z_hash (param $v (ref eq)) (result i32)
      (call $js_hash (call $big (local.get $v))))

   ;; as its decimal digits: their count, then the digits
   (func $z_serialize
      (param $s (ref eq)) (param $v (ref eq)) (result i32) (result i32)
      (local $d (ref $bytes)) (local $i i32) (local $n i32)
      (local.set $d
         (ref.cast (ref $bytes)
            (call $string_of_jsbytes
               (call $wrap (call $js_to_dec (call $big (local.get $v)))))))
      (local.set $n (array.len (local.get $d)))
      (call $serialize_int_4 (local.get $s) (local.get $n))
      (loop $l
         (if (i32.lt_u (local.get $i) (local.get $n))
            (then
               (call $serialize_int_1 (local.get $s)
                  (array.get_u $bytes (local.get $d) (local.get $i)))
               (local.set $i (i32.add (local.get $i) (i32.const 1)))
               (br $l))))
      (i32.add (local.get $n) (i32.const 4))
      (i32.add (local.get $n) (i32.const 4)))

   (func $z_deserialize (param $s (ref eq)) (result (ref eq)) (result i32)
      (local $d (ref $bytes)) (local $i i32) (local $n i32)
      (local.set $n (call $deserialize_int_4 (local.get $s)))
      (local.set $d (array.new $bytes (i32.const 0) (local.get $n)))
      (loop $l
         (if (i32.lt_u (local.get $i) (local.get $n))
            (then
               (array.set $bytes (local.get $d) (local.get $i)
                  (call $deserialize_uint_1 (local.get $s)))
               (local.set $i (i32.add (local.get $i) (i32.const 1)))
               (br $l))))
      (call $norm
         (call $js_parse (i32.const 10)
            (call $unwrap (call $jsbytes_of_string (local.get $d)))
            (i32.const 0) (local.get $n)))
      (i32.add (local.get $n) (i32.const 4)))

   (func $z_dup (param $v (ref eq)) (result (ref eq))
      (struct.new $zbig (global.get $z_ops)
         (struct.get $zbig $v (ref.cast (ref $zbig) (local.get $v)))))

   ;; ---------- primitives ----------

   (func (export "ml_z_init") (param (ref eq)) (result (ref eq))
      (ref.i31 (i32.const 0)))

   (func $op2 (param $op i32) (param $a (ref eq)) (param $b (ref eq))
      (result (ref eq))
      (call $norm
         (call $js_op2 (local.get $op)
            (call $big (local.get $a)) (call $big (local.get $b)))))

   (func (export "ml_z_add") (param $a (ref eq)) (param $b (ref eq))
      (result (ref eq))
      (if (call $both_small (local.get $a) (local.get $b))
         (then
            (return
               (call $of64
                  (i64.add (call $sv (local.get $a)) (call $sv (local.get $b)))))))
      (call $op2 (i32.const 0) (local.get $a) (local.get $b)))

   (func (export "ml_z_sub") (param $a (ref eq)) (param $b (ref eq))
      (result (ref eq))
      (if (call $both_small (local.get $a) (local.get $b))
         (then
            (return
               (call $of64
                  (i64.sub (call $sv (local.get $a)) (call $sv (local.get $b)))))))
      (call $op2 (i32.const 1) (local.get $a) (local.get $b)))

   (func (export "ml_z_mul") (param $a (ref eq)) (param $b (ref eq))
      (result (ref eq))
      (if (call $both_small (local.get $a) (local.get $b))
         (then
            (return
               (call $of64
                  (i64.mul (call $sv (local.get $a)) (call $sv (local.get $b)))))))
      (call $op2 (i32.const 2) (local.get $a) (local.get $b)))

   ;; whether the product of two ints is not an int
   (func (export "ml_z_mul_overflows") (param $a (ref eq)) (param $b (ref eq))
      (result (ref eq))
      (ref.i31
         (i32.eqz
            (call $fits31
               (i64.mul (call $sv (local.get $a)) (call $sv (local.get $b)))))))

   ;; division of two ints: 3 truncated, 4 remainder, 5 floor, 6 ceiling
   (func $div_small (param $op i32) (param $a i64) (param $b i64) (result i64)
      (local $q i64) (local $r i64)
      (local.set $q (i64.div_s (local.get $a) (local.get $b)))
      (local.set $r (i64.rem_s (local.get $a) (local.get $b)))
      (if (i32.eq (local.get $op) (i32.const 4)) (then (return (local.get $r))))
      (if (i32.eqz (i64.eqz (local.get $r)))
         (then
            (if (i32.eq (local.get $op) (i32.const 5))
               (then
                  (if (i32.ne (i64.lt_s (local.get $r) (i64.const 0))
                              (i64.lt_s (local.get $b) (i64.const 0)))
                     (then (return (i64.sub (local.get $q) (i64.const 1)))))))
            (if (i32.eq (local.get $op) (i32.const 6))
               (then
                  (if (i32.eq (i64.lt_s (local.get $r) (i64.const 0))
                              (i64.lt_s (local.get $b) (i64.const 0)))
                     (then (return (i64.add (local.get $q) (i64.const 1)))))))))
      (local.get $q))

   (func $div (param $op i32) (param $a (ref eq)) (param $b (ref eq))
      (result (ref eq))
      ;; a large value is never 0
      (if (call $small (local.get $b))
         (then
            (if (i64.eqz (call $sv (local.get $b)))
               (then (call $caml_raise_zero_divide)))))
      (if (call $both_small (local.get $a) (local.get $b))
         (then
            (return
               (call $of64
                  (call $div_small (local.get $op)
                     (call $sv (local.get $a)) (call $sv (local.get $b)))))))
      (call $op2 (local.get $op) (local.get $a) (local.get $b)))

   (func (export "ml_z_div") (param $a (ref eq)) (param $b (ref eq))
      (result (ref eq))
      (call $div (i32.const 3) (local.get $a) (local.get $b)))

   (func (export "ml_z_rem") (param $a (ref eq)) (param $b (ref eq))
      (result (ref eq))
      (call $div (i32.const 4) (local.get $a) (local.get $b)))

   (func (export "ml_z_fdiv") (param $a (ref eq)) (param $b (ref eq))
      (result (ref eq))
      (call $div (i32.const 5) (local.get $a) (local.get $b)))

   (func (export "ml_z_cdiv") (param $a (ref eq)) (param $b (ref eq))
      (result (ref eq))
      (call $div (i32.const 6) (local.get $a) (local.get $b)))

   (func (export "ml_z_div_rem") (param $a (ref eq)) (param $b (ref eq))
      (result (ref eq))
      (array.new_fixed $block 3 (ref.i31 (i32.const 0))
         (call $div (i32.const 3) (local.get $a) (local.get $b))
         (call $div (i32.const 4) (local.get $a) (local.get $b))))

   ;; 0 neg, 1 abs, 2 succ, 3 pred
   (func $op1 (param $op i32) (param $a (ref eq)) (result (ref eq))
      (local $x i64)
      (if (call $small (local.get $a))
         (then
            (local.set $x (call $sv (local.get $a)))
            (return
               (call $of64
                  (if (result i64) (i32.eqz (local.get $op))
                     (then (i64.sub (i64.const 0) (local.get $x)))
                     (else
                        (if (result i64) (i32.eq (local.get $op) (i32.const 1))
                           (then
                              (select (i64.sub (i64.const 0) (local.get $x))
                                 (local.get $x)
                                 (i64.lt_s (local.get $x) (i64.const 0))))
                           (else
                              (if (result i64)
                                 (i32.eq (local.get $op) (i32.const 2))
                                 (then (i64.add (local.get $x) (i64.const 1)))
                                 (else
                                    (i64.sub (local.get $x) (i64.const 1))))))))))))
      (call $norm (call $js_op1 (local.get $op) (call $big (local.get $a)))))

   (func (export "ml_z_neg") (param $a (ref eq)) (result (ref eq))
      (call $op1 (i32.const 0) (local.get $a)))

   (func (export "ml_z_abs") (param $a (ref eq)) (result (ref eq))
      (call $op1 (i32.const 1) (local.get $a)))

   (func (export "ml_z_succ") (param $a (ref eq)) (result (ref eq))
      (call $op1 (i32.const 2) (local.get $a)))

   (func (export "ml_z_pred") (param $a (ref eq)) (result (ref eq))
      (call $op1 (i32.const 3) (local.get $a)))

   (@string $shift_msg "Z.shift: count argument must be positive")

   (func $count (param $n (ref eq)) (result i32)
      (local $c i32)
      (local.set $c (i31.get_s (ref.cast (ref i31) (local.get $n))))
      (if (i32.lt_s (local.get $c) (i32.const 0))
         (then (call $caml_invalid_argument (global.get $shift_msg))))
      (local.get $c))

   (func (export "ml_z_shift_left") (param $a (ref eq)) (param $n (ref eq))
      (result (ref eq))
      (local $c i32)
      (local.set $c (call $count (local.get $n)))
      (if (i32.and (call $small (local.get $a))
                   (i32.lt_u (local.get $c) (i32.const 32)))
         (then
            (return
               (call $of64
                  (i64.shl (call $sv (local.get $a))
                     (i64.extend_i32_u (local.get $c)))))))
      (call $norm
         (call $js_shift (i32.const 0) (call $big (local.get $a)) (local.get $c))))

   (func (export "ml_z_shift_right") (param $a (ref eq)) (param $n (ref eq))
      (result (ref eq))
      (local $c i32)
      (local.set $c (call $count (local.get $n)))
      (if (call $small (local.get $a))
         (then
            (return
               (call $of64
                  (i64.shr_s (call $sv (local.get $a))
                     (i64.extend_i32_u
                        (select (local.get $c) (i32.const 63)
                           (i32.lt_u (local.get $c) (i32.const 63)))))))))
      (call $norm
         (call $js_shift (i32.const 1) (call $big (local.get $a)) (local.get $c))))

   (func $compare (param $a (ref eq)) (param $b (ref eq)) (result i32)
      (local $x i64) (local $y i64)
      (if (call $both_small (local.get $a) (local.get $b))
         (then
            (local.set $x (call $sv (local.get $a)))
            (local.set $y (call $sv (local.get $b)))
            (return
               (i32.sub (i64.gt_s (local.get $x) (local.get $y))
                        (i64.lt_s (local.get $x) (local.get $y))))))
      ;; a large value is beyond every int, on the side of its sign
      (if (call $small (local.get $a))
         (then
            (return
               (i32.sub (i32.const 0)
                  (call $js_sign (call $big (local.get $b)))))))
      (if (call $small (local.get $b))
         (then (return (call $js_sign (call $big (local.get $a))))))
      (call $js_cmp (call $big (local.get $a)) (call $big (local.get $b))))

   (func (export "ml_z_compare") (param $a (ref eq)) (param $b (ref eq))
      (result (ref eq))
      (ref.i31 (call $compare (local.get $a) (local.get $b))))

   (func (export "ml_z_equal") (param $a (ref eq)) (param $b (ref eq))
      (result (ref eq))
      (ref.i31 (i32.eqz (call $compare (local.get $a) (local.get $b)))))

   (func (export "ml_z_sign") (param $a (ref eq)) (result (ref eq))
      (local $x i64)
      (if (call $small (local.get $a))
         (then
            (local.set $x (call $sv (local.get $a)))
            (return
               (ref.i31
                  (i32.sub (i64.gt_s (local.get $x) (i64.const 0))
                           (i64.lt_s (local.get $x) (i64.const 0)))))))
      (ref.i31 (call $js_sign (call $big (local.get $a)))))

   (func (export "ml_z_fits_int") (param $a (ref eq)) (result (ref eq))
      (ref.i31 (call $small (local.get $a))))

   (func (export "ml_z_to_int") (param $a (ref eq)) (result (ref eq))
      (if (i32.eqz (call $small (local.get $a)))
         (then (call $raise_overflow)))
      (local.get $a))

   (func (export "ml_z_to_int64") (param $a (ref eq)) (result (ref eq))
      (local $b anyref)
      (if (call $small (local.get $a))
         (then (return (call $caml_copy_int64 (call $sv (local.get $a))))))
      (local.set $b (call $big (local.get $a)))
      (if (i32.eqz (call $js_fits64 (local.get $b)))
         (then (call $raise_overflow)))
      (call $caml_copy_int64 (call $js_to_i64 (local.get $b))))

   (func (export "ml_z_numbits") (param $a (ref eq)) (result (ref eq))
      (local $x i64)
      (if (call $small (local.get $a))
         (then
            (local.set $x (call $sv (local.get $a)))
            (if (i64.lt_s (local.get $x) (i64.const 0))
               (then (local.set $x (i64.sub (i64.const 0) (local.get $x)))))
            (return
               (ref.i31
                  (i32.wrap_i64
                     (i64.sub (i64.const 64) (i64.clz (local.get $x))))))))
      (ref.i31 (call $js_numbits (call $big (local.get $a)))))

   (func (export "ml_z_hash") (param $a (ref eq)) (result (ref eq))
      (if (call $small (local.get $a)) (then (return (local.get $a))))
      (ref.i31 (call $js_hash (call $big (local.get $a)))))

   (func (export "ml_z_of_float") (param $f (ref eq)) (result (ref eq))
      (local $x f64)
      (local.set $x (f64.trunc (struct.get $float 0 (ref.cast (ref $float) (local.get $f)))))
      ;; NaN and the infinities
      (if (i32.eqz (f64.eq (f64.sub (local.get $x) (local.get $x)) (f64.const 0)))
         (then (call $raise_overflow)))
      (if (f64.lt (f64.abs (local.get $x)) (f64.const 0x1p62))
         (then (return (call $of64 (i64.trunc_f64_s (local.get $x))))))
      (call $norm (call $js_of_f64 (local.get $x))))

   (func (export "ml_z_format") (param $fmt (ref eq)) (param $a (ref eq))
      (result (ref eq))
      (call $string_of_jsbytes
         (call $wrap
            (call $js_format
               (call $unwrap (call $jsbytes_of_string (local.get $fmt)))
               (call $big (local.get $a))))))

   (@string $digit_msg "Z.of_substring_base: invalid digit")

   (func (export "ml_z_of_substring_base")
      (param $base (ref eq)) (param $s (ref eq)) (param $pos (ref eq))
      (param $len (ref eq)) (result (ref eq))
      (local $b anyref)
      (local.set $b
         (call $js_parse
            (i31.get_s (ref.cast (ref i31) (local.get $base)))
            (call $unwrap (call $jsbytes_of_string (local.get $s)))
            (i31.get_s (ref.cast (ref i31) (local.get $pos)))
            (i31.get_s (ref.cast (ref i31) (local.get $len)))))
      (if (ref.is_null (local.get $b))
         (then (call $caml_invalid_argument (global.get $digit_msg))))
      (call $norm (local.get $b))))
