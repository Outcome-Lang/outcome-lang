;; report.wat -- per-customer order totals, ascending cid, "{name} {total}\n".
;;
;; Memory layout:
;;   0x00200  decimal scratch (digits end at 0x220)
;;   0x01000  string region (customer names), bump-allocated
;;   0x10000  customers: rows of 16 bytes { cid i64 @0, name_ptr i32 @8, name_len i32 @12 }, sorted by cid
;;   0x20000  orders:    rows of 24 bytes { oid i64 @0, cid i64 @8, amount i64 @16 }
;;   0x40000  hash table: open addressing, linear probing, slots of 24 bytes { key i64 @0, total i64 @8, used i32 @16 }
;;   0x80000  occupied-slot list: i32 slot pointers (doubles as the per-tick clear list)
;;   0x90000  output arena
(module
  (memory (export "memory") 32)

  (global $c      (mut i32) (i32.const 0))
  (global $m      (mut i32) (i32.const 0))
  (global $strtop (mut i32) (i32.const 0x1000))
  (global $htend  (mut i32) (i32.const 0))   ;; end of the hash table (0x40000 + cap*24)
  (global $shift  (mut i64) (i64.const 0))   ;; 64 - log2(cap)
  (global $nslots (mut i32) (i32.const 0))   ;; occupied slots left over from the previous tick
  (global $outlen (mut i32) (i32.const 0))

  (func $dec (param $out i32) (param $v i64) (result i32)
    (local $p i32) (local $w i32) (local $n i32)
    (local.set $p (i32.const 0x220))
    (if (i64.lt_u (local.get $v) (i64.const 0x80000000))
      (then
        (local.set $w (i32.wrap_i64 (local.get $v)))
        (loop $l
          (local.set $p (i32.sub (local.get $p) (i32.const 1)))
          (i32.store8 (local.get $p)
            (i32.add (i32.rem_u (local.get $w) (i32.const 10)) (i32.const 48)))
          (local.set $w (i32.div_u (local.get $w) (i32.const 10)))
          (br_if $l (local.get $w))))
      (else
        (loop $l2
          (local.set $p (i32.sub (local.get $p) (i32.const 1)))
          (i32.store8 (local.get $p)
            (i32.add (i32.wrap_i64 (i64.rem_u (local.get $v) (i64.const 10))) (i32.const 48)))
          (local.set $v (i64.div_u (local.get $v) (i64.const 10)))
          (br_if $l2 (i64.ne (local.get $v) (i64.const 0))))))
    (local.set $n (i32.sub (i32.const 0x220) (local.get $p)))
    (i64.store (local.get $out) (i64.load (local.get $p)))
    (if (i32.gt_u (local.get $n) (i32.const 8))
      (then
        (i64.store offset=8 (local.get $out) (i64.load offset=8 (local.get $p)))
        (if (i32.gt_u (local.get $n) (i32.const 16))
          (then (i64.store offset=16 (local.get $out) (i64.load offset=16 (local.get $p)))))))
    (i32.add (local.get $out) (local.get $n)))

  ;; copy len bytes in 8-byte chunks (overshoot lands in arena / string-region slack)
  (func $copy (param $out i32) (param $src i32) (param $len i32) (result i32)
    (local $i i32)
    (loop $l
      (i64.store (i32.add (local.get $out) (local.get $i)) (i64.load (i32.add (local.get $src) (local.get $i))))
      (local.set $i (i32.add (local.get $i) (i32.const 8)))
      (br_if $l (i32.lt_u (local.get $i) (local.get $len))))
    (i32.add (local.get $out) (local.get $len)))

  ;; heapsort helper: sift slot pointer at a[root] down within a[0..n), ordering by slot key
  (func $sift (param $root i32) (param $n i32)
    (local $child i32) (local $rp i32) (local $cp i32) (local $ck i64)
    (block $done
      (loop $l
        (local.set $child (i32.add (i32.shl (local.get $root) (i32.const 1)) (i32.const 1)))
        (br_if $done (i32.ge_u (local.get $child) (local.get $n)))
        (local.set $cp (i32.load offset=0x80000 (i32.shl (local.get $child) (i32.const 2))))
        (local.set $ck (i64.load (local.get $cp)))
        (if (i32.lt_u (i32.add (local.get $child) (i32.const 1)) (local.get $n))
          (then
            (if (i64.lt_s (local.get $ck)
                  (i64.load (i32.load offset=0x80004 (i32.shl (local.get $child) (i32.const 2)))))
              (then
                (local.set $child (i32.add (local.get $child) (i32.const 1)))
                (local.set $cp (i32.load offset=0x80000 (i32.shl (local.get $child) (i32.const 2))))
                (local.set $ck (i64.load (local.get $cp)))))))
        (local.set $rp (i32.load offset=0x80000 (i32.shl (local.get $root) (i32.const 2))))
        (br_if $done (i64.ge_s (i64.load (local.get $rp)) (local.get $ck)))
        (i32.store offset=0x80000 (i32.shl (local.get $root) (i32.const 2)) (local.get $cp))
        (i32.store offset=0x80000 (i32.shl (local.get $child) (i32.const 2)) (local.get $rp))
        (local.set $root (local.get $child))
        (br $l))))

  (func $heapsort (param $n i32)
    (local $i i32) (local $t i32)
    (local.set $i (i32.shr_u (local.get $n) (i32.const 1)))
    (block $d
      (loop $l
        (br_if $d (i32.eqz (local.get $i)))
        (local.set $i (i32.sub (local.get $i) (i32.const 1)))
        (call $sift (local.get $i) (local.get $n))
        (br $l)))
    (local.set $i (local.get $n))
    (block $d2
      (loop $l2
        (local.set $i (i32.sub (local.get $i) (i32.const 1)))
        (br_if $d2 (i32.eqz (local.get $i)))
        (local.set $t (i32.load offset=0x80000 (i32.shl (local.get $i) (i32.const 2))))
        (i32.store offset=0x80000 (i32.shl (local.get $i) (i32.const 2)) (i32.load (i32.const 0x80000)))
        (i32.store (i32.const 0x80000) (local.get $t))
        (call $sift (i32.const 0) (local.get $i))
        (br $l2))))

  ;; setup(n): c = 300 customers; m = (n == 0 ? 1500 : n) orders
  (func (export "setup") (param $n i32)
    (local $k i32) (local $o i64) (local $row i32) (local $p i32) (local $cap i32) (local $lg i64)
    (global.set $c (i32.const 300))
    (global.set $m (select (i32.const 1500) (local.get $n) (i32.eqz (local.get $n))))
    (global.set $strtop (i32.const 0x1000))
    ;; customers
    (local.set $row (i32.const 0x10000))
    (local.set $k (i32.const 1))
    (block $d
      (loop $l
        (br_if $d (i32.gt_s (local.get $k) (global.get $c)))
        (i64.store (local.get $row) (i64.extend_i32_s (local.get $k)))
        (local.set $p (global.get $strtop))
        (i32.store (local.get $p) (i32.const 0x74737563))   ;; "cust"
        (local.set $p (call $dec (i32.add (local.get $p) (i32.const 4)) (i64.extend_i32_s (local.get $k))))
        (i32.store offset=8 (local.get $row) (global.get $strtop))
        (i32.store offset=12 (local.get $row) (i32.sub (local.get $p) (global.get $strtop)))
        (global.set $strtop (local.get $p))
        (local.set $row (i32.add (local.get $row) (i32.const 16)))
        (local.set $k (i32.add (local.get $k) (i32.const 1)))
        (br $l)))
    ;; orders
    (local.set $row (i32.const 0x20000))
    (local.set $o (i64.const 1))
    (block $d2
      (loop $l2
        (br_if $d2 (i64.gt_s (local.get $o) (i64.extend_i32_s (global.get $m))))
        (i64.store (local.get $row) (local.get $o))
        (i64.store offset=8 (local.get $row)
          (i64.add (i64.rem_s (i64.mul (local.get $o) (i64.const 13)) (i64.extend_i32_s (global.get $c))) (i64.const 1)))
        (i64.store offset=16 (local.get $row)
          (i64.add (i64.rem_s (i64.mul (local.get $o) (i64.const 37)) (i64.const 100)) (i64.const 1)))
        (local.set $row (i32.add (local.get $row) (i32.const 24)))
        (local.set $o (i64.add (local.get $o) (i64.const 1)))
        (br $l2)))
    ;; hash table capacity: power of two >= 2*m
    (local.set $cap (i32.const 2))
    (local.set $lg (i64.const 1))
    (block $d3
      (loop $l3
        (br_if $d3 (i32.ge_u (local.get $cap) (i32.shl (global.get $m) (i32.const 1))))
        (local.set $cap (i32.shl (local.get $cap) (i32.const 1)))
        (local.set $lg (i64.add (local.get $lg) (i64.const 1)))
        (br $l3)))
    (global.set $htend (i32.add (i32.const 0x40000) (i32.mul (local.get $cap) (i32.const 24))))
    (global.set $shift (i64.sub (i64.const 64) (local.get $lg)))
    (memory.fill (i32.const 0x40000) (i32.const 0) (i32.mul (local.get $cap) (i32.const 24)))
    (global.set $nslots (i32.const 0)))

  ;; tick()
  (func (export "tick") (result i32)
    (local $row i32) (local $end i32) (local $key i64) (local $amt i64) (local $slot i32)
    (local $ns i32) (local $i i32) (local $out i32) (local $lo i32) (local $hi i32) (local $mid i32)
    (local $crow i32) (local $shift i64) (local $htend i32)
    ;; clear the slots used by the previous tick
    (local.set $i (i32.const 0))
    (block $cd
      (loop $cl
        (br_if $cd (i32.ge_u (local.get $i) (global.get $nslots)))
        (local.set $slot (i32.load offset=0x80000 (i32.shl (local.get $i) (i32.const 2))))
        (i64.store (local.get $slot) (i64.const 0))
        (i64.store offset=8 (local.get $slot) (i64.const 0))
        (i32.store offset=16 (local.get $slot) (i32.const 0))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $cl)))
    ;; aggregate: totals[cid] += amount
    (local.set $shift (global.get $shift))
    (local.set $htend (global.get $htend))
    (local.set $ns (i32.const 0))
    (local.set $row (i32.const 0x20000))
    (local.set $end (i32.add (local.get $row) (i32.mul (global.get $m) (i32.const 24))))
    (block $ad
      (loop $al
        (br_if $ad (i32.ge_u (local.get $row) (local.get $end)))
        (local.set $key (i64.load offset=8 (local.get $row)))
        (local.set $amt (i64.load offset=16 (local.get $row)))
        (local.set $slot
          (i32.add (i32.const 0x40000)
            (i32.mul
              (i32.wrap_i64 (i64.shr_u (i64.mul (local.get $key) (i64.const 0x9E3779B97F4A7C15)) (local.get $shift)))
              (i32.const 24))))
        (block $found
          (loop $probe
            (if (i32.eqz (i32.load offset=16 (local.get $slot)))
              (then
                (i32.store offset=16 (local.get $slot) (i32.const 1))
                (i64.store (local.get $slot) (local.get $key))
                (i64.store offset=8 (local.get $slot) (local.get $amt))
                (i32.store offset=0x80000 (i32.shl (local.get $ns) (i32.const 2)) (local.get $slot))
                (local.set $ns (i32.add (local.get $ns) (i32.const 1)))
                (br $found)))
            (if (i64.eq (i64.load (local.get $slot)) (local.get $key))
              (then
                (i64.store offset=8 (local.get $slot) (i64.add (i64.load offset=8 (local.get $slot)) (local.get $amt)))
                (br $found)))
            (local.set $slot (i32.add (local.get $slot) (i32.const 24)))
            (if (i32.eq (local.get $slot) (local.get $htend))
              (then (local.set $slot (i32.const 0x40000))))
            (br $probe)))
        (local.set $row (i32.add (local.get $row) (i32.const 24)))
        (br $al)))
    (global.set $nslots (local.get $ns))
    ;; sort occupied slots by key
    (call $heapsort (local.get $ns))
    ;; emit, looking each cid up in the (sorted) customers table by binary search
    (local.set $out (i32.const 0x90000))
    (local.set $i (i32.const 0))
    (block $ed
      (loop $el
        (br_if $ed (i32.ge_u (local.get $i) (local.get $ns)))
        (local.set $slot (i32.load offset=0x80000 (i32.shl (local.get $i) (i32.const 2))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (local.set $key (i64.load (local.get $slot)))
        (local.set $lo (i32.const 0))
        (local.set $hi (global.get $c))
        (block $bd
          (loop $bl
            (br_if $bd (i32.ge_u (local.get $lo) (local.get $hi)))
            (local.set $mid (i32.shr_u (i32.add (local.get $lo) (local.get $hi)) (i32.const 1)))
            (if (i64.lt_s (i64.load offset=0x10000 (i32.shl (local.get $mid) (i32.const 4))) (local.get $key))
              (then (local.set $lo (i32.add (local.get $mid) (i32.const 1))))
              (else (local.set $hi (local.get $mid))))
            (br $bl)))
        (br_if $el (i32.ge_u (local.get $lo) (global.get $c)))
        (local.set $crow (i32.add (i32.const 0x10000) (i32.shl (local.get $lo) (i32.const 4))))
        (br_if $el (i64.ne (i64.load (local.get $crow)) (local.get $key)))
        (memory.copy (local.get $out) (i32.load offset=8 (local.get $crow)) (i32.load offset=12 (local.get $crow)))
        (local.set $out (i32.add (local.get $out) (i32.load offset=12 (local.get $crow))))
        (i32.store8 (local.get $out) (i32.const 0x20))
        (local.set $out (call $dec (i32.add (local.get $out) (i32.const 1)) (i64.load offset=8 (local.get $slot))))
        (i32.store8 (local.get $out) (i32.const 0x0a))
        (local.set $out (i32.add (local.get $out) (i32.const 1)))
        (br $el)))
    (global.set $outlen (i32.sub (local.get $out) (i32.const 0x90000)))
    (i32.const 0x90000))

  (func (export "tick_len") (result i32) (global.get $outlen))
)
