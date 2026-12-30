;; The Mandelbrot set on 1000 * 1000 points with at most 200 steps, all on f64
(module
	(import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
	(memory (export "memory") 0)
	(func $steps (param $a f64) (param $b f64) (result i32) (local $x f64) (local $y f64) (local $xx f64) (local $yy f64) (local $n i32)
		(block $out
			(loop $next
				(local.set $xx (f64.mul (local.get $x) (local.get $x)))
				(local.set $yy (f64.mul (local.get $y) (local.get $y)))
				(br_if $out (f64.gt (f64.add (local.get $xx) (local.get $yy)) (f64.const 4)))
				(local.set $y (f64.add (f64.mul (f64.mul (local.get $x) (local.get $y)) (f64.const 2)) (local.get $b)))
				(local.set $x (f64.add (f64.sub (local.get $xx) (local.get $yy)) (local.get $a)))
				(br_if $next (i32.lt_u (local.tee $n (i32.add (local.get $n) (i32.const 1))) (i32.const 200)))))
		(local.get $n))
	(func (export "_start") (local $i i32) (local $j i32) (local $sum i32)
		(loop $rows
			(local.set $j (i32.const 0))
			(loop $columns
				(local.set $sum (i32.add (local.get $sum) (call $steps
					(f64.sub (f64.div (f64.convert_i32_u (local.get $j)) (f64.const 400)) (f64.const 2))
					(f64.sub (f64.div (f64.convert_i32_u (local.get $i)) (f64.const 400)) (f64.const 1.25)))))
				(br_if $columns (i32.lt_u (local.tee $j (i32.add (local.get $j) (i32.const 1))) (i32.const 1000))))
			(br_if $rows (i32.lt_u (local.tee $i (i32.add (local.get $i) (i32.const 1))) (i32.const 1000))))
		(call $exit (i32.and (local.get $sum) (i32.const 127)))))
