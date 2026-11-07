;; reach.wat -- reachability from node 1 over a CSR graph.
;;
;; Memory layout:
;;   0x0200  decimal scratch (digits end at 0x220)
;;   0x1000  offsets: i32 off[0..n+1]   (node ids 1..n index directly; off[i]..off[i+1] are node i's targets)
;;   0x4000  targets: i32
;;   0x8000  seen: one byte per node (n+1 bytes), cleared with memory.fill each tick
;;   0xC000  queue: i32 (at most n entries)
;;  0x10000  output arena
(module
  (memory (export "memory") 4)

  (global $n (mut i32) (i32.const 0))
  (global $outlen (mut i32) (i32.const 0))

  (func $dec (param $out i32) (param $w i32) (result i32)
    (local $p i32) (local $n i32)
    (local.set $p (i32.const 0x220))
    (loop $l
      (local.set $p (i32.sub (local.get $p) (i32.const 1)))
      (i32.store8 (local.get $p)
        (i32.add (i32.rem_u (local.get $w) (i32.const 10)) (i32.const 48)))
      (local.set $w (i32.div_u (local.get $w) (i32.const 10)))
      (br_if $l (local.get $w)))
    (local.set $n (i32.sub (i32.const 0x220) (local.get $p)))
    (i64.store (local.get $out) (i64.load (local.get $p)))
    (if (i32.gt_u (local.get $n) (i32.const 8))
      (then (i64.store offset=8 (local.get $out) (i64.load offset=8 (local.get $p)))))
    (i32.add (local.get $out) (local.get $n)))

  ;; setup(n): edges i->i+1 (i<n) and i->((i*7 % n)+1), as CSR
  (func (export "setup") (param $n i32)
    (local $i i32) (local $k i32)
    (global.set $n (local.get $n))
    ;; offsets (node 0 unused: off[0] = off[1] = 0)
    (i32.store (i32.const 0x1000) (i32.const 0))
    (i32.store (i32.const 0x1004) (i32.const 0))
    (local.set $i (i32.const 1))
    (block $d
      (loop $l
        (br_if $d (i32.gt_s (local.get $i) (local.get $n)))
        (i32.store offset=0x1004 (i32.shl (local.get $i) (i32.const 2))
          (i32.add (i32.load offset=0x1000 (i32.shl (local.get $i) (i32.const 2)))
                   (select (i32.const 2) (i32.const 1) (i32.lt_s (local.get $i) (local.get $n)))))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $l)))
    ;; targets
    (local.set $i (i32.const 1))
    (block $d2
      (loop $l2
        (br_if $d2 (i32.gt_s (local.get $i) (local.get $n)))
        (local.set $k (i32.load offset=0x1000 (i32.shl (local.get $i) (i32.const 2))))
        (if (i32.lt_s (local.get $i) (local.get $n))
          (then
            (i32.store offset=0x4000 (i32.shl (local.get $k) (i32.const 2)) (i32.add (local.get $i) (i32.const 1)))
            (local.set $k (i32.add (local.get $k) (i32.const 1)))))
        (i32.store offset=0x4000 (i32.shl (local.get $k) (i32.const 2))
          (i32.add (i32.rem_s (i32.mul (local.get $i) (i32.const 7)) (local.get $n)) (i32.const 1)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $l2))))

  ;; tick(): BFS from node 1's successors; "reachable={count} sum={sum}"
  (func (export "tick") (result i32)
    (local $qh i32) (local $qt i32) (local $x i32) (local $y i32)
    (local $k i32) (local $kend i32) (local $count i32) (local $sum i32) (local $out i32)
    (memory.fill (i32.const 0x8000) (i32.const 0) (i32.add (global.get $n) (i32.const 1)))
    (local.set $x (i32.const 1))
    ;; Visit node 1's edges first, then whatever is dequeued; the queue holds pending nodes.
    (block $done
      (loop $bfs
        (local.set $k (i32.load offset=0x1000 (i32.shl (local.get $x) (i32.const 2))))
        (local.set $kend (i32.load offset=0x1004 (i32.shl (local.get $x) (i32.const 2))))
        (block $edges_done
          (loop $edges
            (br_if $edges_done (i32.ge_u (local.get $k) (local.get $kend)))
            (local.set $y (i32.load offset=0x4000 (i32.shl (local.get $k) (i32.const 2))))
            (local.set $k (i32.add (local.get $k) (i32.const 1)))
            (if (i32.eqz (i32.load8_u offset=0x8000 (local.get $y)))
              (then
                (i32.store8 offset=0x8000 (local.get $y) (i32.const 1))
                (i32.store offset=0xC000 (i32.shl (local.get $qt) (i32.const 2)) (local.get $y))
                (local.set $qt (i32.add (local.get $qt) (i32.const 1)))
                (local.set $count (i32.add (local.get $count) (i32.const 1)))
                (local.set $sum (i32.add (local.get $sum) (local.get $y)))))
            (br $edges)))
        (br_if $done (i32.ge_u (local.get $qh) (local.get $qt)))
        (local.set $x (i32.load offset=0xC000 (i32.shl (local.get $qh) (i32.const 2))))
        (local.set $qh (i32.add (local.get $qh) (i32.const 1)))
        (br $bfs)))
    (local.set $out (i32.const 0x10000))
    (i64.store (local.get $out) (i64.const 0x6c62616863616572))      ;; "reachable="
    (i32.store16 offset=8 (local.get $out) (i32.const 0x3d65))
    (local.set $out (call $dec (i32.add (local.get $out) (i32.const 10)) (local.get $count)))
    (i32.store (local.get $out) (i32.const 0x6d757320))              ;; " sum="
    (i32.store8 offset=4 (local.get $out) (i32.const 0x3d))
    (local.set $out (call $dec (i32.add (local.get $out) (i32.const 5)) (local.get $sum)))
    (global.set $outlen (i32.sub (local.get $out) (i32.const 0x10000)))
    (i32.const 0x10000))

  (func (export "tick_len") (result i32) (global.get $outlen))
)
