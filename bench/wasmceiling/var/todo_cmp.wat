;; todo.wat -- hand-written Wasm (MVP + bulk-memory + sign-ext) for the todo benchmarks.
;;
;; Memory layout:
;;   0x000000  escape class table (256 bytes): 0 = plain, 1 '<', 2 '>', 3 '&', 4 '"', 5 '\''
;;   0x000100  static string "New item" (8 bytes)
;;   0x000200  decimal scratch (digits written backwards ending at 0x220, slack after)
;;   0x001000  string region (titles), bump-allocated by $strtop
;;   0x100000  record table: rows of 24 bytes { id i64 @0, done i32 @8, title_ptr i32 @12, title_len i32 @16 }
;;   0x200000  output arena (reset every tick)
(module
  (memory (export "memory") 64)

  (global $count  (mut i32) (i32.const 0))       ;; rows in the table
  (global $strtop (mut i32) (i32.const 0x1000))  ;; bump pointer in the string region
  (global $outlen (mut i32) (i32.const 0))

  (data (i32.const 0x100) "New item")

  ;; ---- decimal printing: writes v in decimal at $out, returns the new $out ----
  ;; Digits are produced backwards into the scratch area, then copied forward in
  ;; 8-byte chunks (the arena has slack, so overshooting the store is harmless).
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

  ;; ---- HTML escape: copies [src, src+len) to out escaping < > & " ', returns new out ----
  (func $esc (param $out i32) (param $src i32) (param $len i32) (result i32)
    (local $end i32) (local $b i32) (local $c i32)
    (local.set $end (i32.add (local.get $src) (local.get $len)))
    (block $done
      (loop $l
        (br_if $done (i32.ge_u (local.get $src) (local.get $end)))
        (local.set $b (i32.load8_u (local.get $src)))
        (local.set $src (i32.add (local.get $src) (i32.const 1)))
        (if (i32.eqz (i32.or (i32.eq (local.get $b) (i32.const 0x3c))
                      (i32.or (i32.eq (local.get $b) (i32.const 0x3e))
                      (i32.or (i32.eq (local.get $b) (i32.const 0x26))
                      (i32.or (i32.eq (local.get $b) (i32.const 0x22))
                              (i32.eq (local.get $b) (i32.const 0x27)))))))
          (then
            (i32.store8 (local.get $out) (local.get $b))
            (local.set $out (i32.add (local.get $out) (i32.const 1)))
            (br $l)))
        (if (i32.eq (local.get $b) (i32.const 0x3c))
          (then ;; &lt;
            (i32.store (local.get $out) (i32.const 0x3b746c26))
            (local.set $out (i32.add (local.get $out) (i32.const 4)))
            (br $l)))
        (if (i32.eq (local.get $b) (i32.const 0x3e))
          (then ;; &gt;
            (i32.store (local.get $out) (i32.const 0x3b746726))
            (local.set $out (i32.add (local.get $out) (i32.const 4)))
            (br $l)))
        (if (i32.eq (local.get $b) (i32.const 0x26))
          (then ;; &amp;
            (i32.store (local.get $out) (i32.const 0x706d6126))
            (i32.store8 offset=4 (local.get $out) (i32.const 0x3b))
            (local.set $out (i32.add (local.get $out) (i32.const 5)))
            (br $l)))
        (if (i32.eq (local.get $b) (i32.const 0x22))
          (then ;; &quot;
            (i32.store (local.get $out) (i32.const 0x6f757126))
            (i32.store16 offset=4 (local.get $out) (i32.const 0x3b74))
            (local.set $out (i32.add (local.get $out) (i32.const 6)))
            (br $l)))
        ;; &#39;
        (i32.store (local.get $out) (i32.const 0x39332326))
        (i32.store8 offset=4 (local.get $out) (i32.const 0x3b))
        (local.set $out (i32.add (local.get $out) (i32.const 5)))
        (br $l)))
    (local.get $out))

  ;; ---- setup(n): build n todos ----
  (func (export "setup") (param $n i32)
    (local $i i32) (local $row i32) (local $p i32) (local $start i32)
    ;; escape class table
    (memory.fill (i32.const 0) (i32.const 0) (i32.const 256))
    (i32.store8 (i32.const 0x3c) (i32.const 1))
    (i32.store8 (i32.const 0x3e) (i32.const 2))
    (i32.store8 (i32.const 0x26) (i32.const 3))
    (i32.store8 (i32.const 0x22) (i32.const 4))
    (i32.store8 (i32.const 0x27) (i32.const 5))
    (global.set $strtop (i32.const 0x1000))
    (global.set $count (local.get $n))
    (local.set $row (i32.const 0x100000))
    (local.set $i (i32.const 1))
    (block $done
      (loop $l
        (br_if $done (i32.gt_s (local.get $i) (local.get $n)))
        (i64.store (local.get $row) (i64.extend_i32_s (local.get $i)))
        (i32.store offset=8 (local.get $row)
          (i32.eqz (i32.rem_s (local.get $i) (i32.const 3))))
        ;; title "Task {i} <x> & \"q\""
        (local.set $start (global.get $strtop))
        (local.set $p (local.get $start))
        (i32.store (local.get $p) (i32.const 0x6b736154))
        (i32.store8 offset=4 (local.get $p) (i32.const 0x20))
        (local.set $p (call $dec (i32.add (local.get $p) (i32.const 5)) (i64.extend_i32_s (local.get $i))))
        (i64.store (local.get $p) (i64.const 0x222026203e783c20))
        (i32.store16 offset=8 (local.get $p) (i32.const 0x2271))
        (local.set $p (i32.add (local.get $p) (i32.const 10)))
        (i32.store offset=12 (local.get $row) (local.get $start))
        (i32.store offset=16 (local.get $row) (i32.sub (local.get $p) (local.get $start)))
        (global.set $strtop (local.get $p))
        (local.set $row (i32.add (local.get $row) (i32.const 24)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $l))))

  ;; ---- tick(): render the list, return pointer to output ----
  (func (export "tick") (result i32)
    (local $out i32) (local $row i32) (local $end i32)
    (local.set $out (i32.const 0x200000))
    (i32.store (local.get $out) (i32.const 0x3e6c753c))          ;; "<ul>"
    (local.set $out (i32.add (local.get $out) (i32.const 4)))
    (local.set $row (i32.const 0x100000))
    (local.set $end (i32.add (local.get $row) (i32.mul (global.get $count) (i32.const 24))))
    (block $done
      (loop $l
        (br_if $done (i32.ge_u (local.get $row) (local.get $end)))
        ;; <li id="t
        (i64.store (local.get $out) (i64.const 0x223d646920696c3c))
        (i32.store8 offset=8 (local.get $out) (i32.const 0x74))
        (local.set $out (call $dec (i32.add (local.get $out) (i32.const 9)) (i64.load (local.get $row))))
        ;; " class="done">  /  " class="open">
        (i64.store (local.get $out) (i64.const 0x3d7373616c632022))
        (if (i32.load offset=8 (local.get $row))
          (then
            (i32.store offset=8 (local.get $out) (i32.const 0x6e6f6422))
            (i32.store16 offset=12 (local.get $out) (i32.const 0x2265)))
          (else
            (i32.store offset=8 (local.get $out) (i32.const 0x65706f22))
            (i32.store16 offset=12 (local.get $out) (i32.const 0x226e))))
        (i32.store8 offset=14 (local.get $out) (i32.const 0x3e))
        (local.set $out (call $esc (i32.add (local.get $out) (i32.const 15))
                                   (i32.load offset=12 (local.get $row))
                                   (i32.load offset=16 (local.get $row))))
        ;; </li>
        (i32.store (local.get $out) (i32.const 0x696c2f3c))
        (i32.store8 offset=4 (local.get $out) (i32.const 0x3e))
        (local.set $out (i32.add (local.get $out) (i32.const 5)))
        (local.set $row (i32.add (local.get $row) (i32.const 24)))
        (br $l)))
    ;; </ul>
    (i32.store (local.get $out) (i32.const 0x6c752f3c))
    (i32.store8 offset=4 (local.get $out) (i32.const 0x3e))
    (local.set $out (i32.add (local.get $out) (i32.const 5)))
    (global.set $outlen (i32.sub (local.get $out) (i32.const 0x200000)))
    (i32.const 0x200000))

  ;; ---- post(): append {2000000000, "New item", open}, then pop it; respond "redirect /" ----
  (func (export "post") (result i32)
    (local $row i32)
    (local.set $row (i32.add (i32.const 0x100000) (i32.mul (global.get $count) (i32.const 24))))
    (i64.store (local.get $row) (i64.const 2000000000))
    (i32.store offset=8 (local.get $row) (i32.const 0))
    (i32.store offset=12 (local.get $row) (i32.const 0x100))
    (i32.store offset=16 (local.get $row) (i32.const 8))
    (global.set $count (i32.add (global.get $count) (i32.const 1)))
    (global.set $count (i32.sub (global.get $count) (i32.const 1)))
    (i64.store (i32.const 0x200000) (i64.const 0x7463657269646572))
    (i32.store16 offset=8 (i32.const 0x200000) (i32.const 0x2f20))
    (global.set $outlen (i32.const 10))
    (i32.const 0x200000))

  (func (export "tick_len") (result i32) (global.get $outlen))
)
