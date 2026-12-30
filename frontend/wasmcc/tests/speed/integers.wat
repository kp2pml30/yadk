;; The primes below 2^24, 6 times: a loop with loads and stores of octets, then one of xorshift on 64 bits
(module
	(import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
	(memory (export "memory") 256)
	(func $primes (result i32) (local $i i32) (local $j i32) (local $count i32)
		(loop $clear
			(i64.store (local.get $i) (i64.const 0))
			(br_if $clear (i32.lt_u (local.tee $i (i32.add (local.get $i) (i32.const 8))) (i32.const 16777216))))
		(local.set $i (i32.const 2))
		(loop $next
			(if (i32.eqz (i32.load8_u (local.get $i)))
				(then
					(local.set $count (i32.add (local.get $count) (i32.const 1)))
					(if (i32.lt_u (local.get $i) (i32.const 4096))
						(then
							(local.set $j (i32.mul (local.get $i) (local.get $i)))
							(loop $multiples
								(i32.store8 (local.get $j) (i32.const 1))
								(br_if $multiples (i32.lt_u (local.tee $j (i32.add (local.get $j) (local.get $i))) (i32.const 16777216))))))))
			(br_if $next (i32.lt_u (local.tee $i (i32.add (local.get $i) (i32.const 1))) (i32.const 16777216))))
		(local.get $count))
	(func $mix (param $n i32) (result i64) (local $x i64) (local $sum i64)
		(local.set $x (i64.const 88172645463325252))
		(loop $next
			(local.set $x (i64.xor (local.get $x) (i64.shl (local.get $x) (i64.const 13))))
			(local.set $x (i64.xor (local.get $x) (i64.shr_u (local.get $x) (i64.const 7))))
			(local.set $x (i64.xor (local.get $x) (i64.shl (local.get $x) (i64.const 17))))
			(local.set $sum (i64.add (i64.mul (local.get $sum) (i64.const 31)) (local.get $x)))
			(br_if $next (local.tee $n (i32.sub (local.get $n) (i32.const 1)))))
		(local.get $sum))
	(func (export "_start") (local $i i32) (local $sum i32)
		(loop $next
			(local.set $sum (i32.add (local.get $sum) (call $primes)))
			(br_if $next (i32.lt_u (local.tee $i (i32.add (local.get $i) (i32.const 1))) (i32.const 6))))
		(call $exit (i32.and (i32.add (local.get $sum) (i32.wrap_i64 (call $mix (i32.const 300000000)))) (i32.const 127)))))
