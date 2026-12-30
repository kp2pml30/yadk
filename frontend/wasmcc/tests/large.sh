#!/usr/bin/env bash
# A module as text with much of everything: a run with more names than a block can have, SIZE nested blocks, a `br_table` with SIZE labels that take a value, SIZE functions
# in the table, SIZE operands that wait over a call, also as results of comparisons, 1000 parameters and 50000 locals, a long run on floats, and SIZE functions that end in a
# call of the next one
# Usage: large.sh SIZE >OUT.wat
set -euo pipefail
size=$1
# TIMES TEXT, where @ is the number and ~ the next one
repeat() { awk -v n="$1" -v t="$2" 'BEGIN { for (i = 0; i < n; i++) { s = t; gsub(/@/, i, s); gsub(/~/, i + 1, s); printf "%s ", s } }'; }
echo '(module (type $f (func (result i32))) (memory 1) (global $g (mut i64) (i64.const 1))'
echo "(table $size funcref) (elem (i32.const 0) $(repeat "$size" '$f@'))"
repeat "$size" '(func $f@ (result i32) (i32.const @))'
echo "(func \$run (param i32 i64) (result i64) (local \$x i64) (local.set \$x (local.get 1))"
repeat $((3 * size)) '(local.set $x (i64.xor (i64.mul (local.get $x) (i64.const 0x5DEECE66D)) (i64.shr_u (local.get 1) (i64.const @)))) (local.set 1 (i64.add (local.get 1) (local.get $x)))'
echo '(local.get $x))'
echo '(func $nest (param $n i32) (result i32) (local $r i32)'
repeat "$size" '(block'
echo '(br_if 77 (local.get $n))'
repeat "$size" '(local.set $r (i32.add (local.get $r) (i32.const @))))'
echo '(local.get $r))'
echo '(func $jumps (param $n i32) (result i32)'
repeat "$size" '(block (result i32) (i32.const @)'
echo "(i32.add (local.get \$n) (i32.const 5)) (br_table $(repeat "$size" '@') 0 (local.get \$n))"
repeat "$size" '(i32.xor))'
echo ')'
echo "(func \$wait (result i32) $(repeat "$size" '(i32.const @)') (call \$f3) $(repeat "$size" '(i32.sub)'))"
echo "(func \$bits (param i32) (result i32) $(repeat "$size" '(i32.lt_u (local.get 0) (i32.const @))') (call \$f3) $(repeat "$size" '(i32.sub)'))"
echo "(func \$params (param $(repeat 1000 i32)) (result i64) (i64.add (i64.extend_i32_u (local.get 0)) (i64.shl (i64.extend_i32_u (local.get 999)) (i64.const 7))))"
echo "(func \$locals (param i32) (result i64) (local $(repeat 49999 i64)) (local.set 49999 (i64.add (local.get 49998) (i64.const 3))) (i64.add (local.get 49999) (local.get 1)))"
echo '(func $floats (param $y f64) (result i64) (local $x f64)'
repeat $((3 * size)) '(local.set $x (f64.add (f64.mul (local.get $x) (f64.const 0.75)) (f64.sqrt (f64.abs (f64.sub (local.get $y) (f64.const @.5))))))
	(local.set $y (f64.convert_i32_s (i32.trunc_f64_s (f64.min (local.get $x) (f64.promote_f32 (f32.demote_f64 (local.get $y)))))))'
echo '(i64.reinterpret_f64 (local.get $x)))'
repeat "$size" '(func $chain@ (param i64 f32) (result i64) (return_call $chain~ (i64.add (i64.mul (local.get 0) (i64.const 3)) (i64.const @)) (local.get 1)))'
echo "(func \$chain$size (param i64 f32) (result i64) (i64.add (local.get 0) (i64.trunc_f32_u (local.get 1))))"
echo "(func \$to-params (result i64) (return_call \$params $(repeat 1000 '(i32.const ~)')))"
echo '(func $add (param i64) (global.set $g (i64.add (i64.mul (global.get $g) (i64.const 31)) (local.get 0))))
	(func (export "run") (result i64) (local $i i32)
		(call $add (call $run (i32.const 0) (i64.const 99)))
		(call $add (i64.extend_i32_s (call $nest (i32.const 0)))) (call $add (i64.extend_i32_s (call $nest (i32.const 1))))
		(loop $next
			(call $add (i64.extend_i32_s (call $jumps (local.get $i))))
			(call $add (i64.extend_i32_s (call_indirect (type $f) (local.get $i))))'
echo "			(br_if \$next (i32.lt_u (local.tee \$i (i32.add (local.get \$i) (i32.const 1))) (i32.const $size))))"
echo "		(call \$add (i64.extend_i32_s (call \$wait)))
		(call \$add (i64.extend_i32_s (call \$bits (i32.const 70))))
		(call \$add (call \$params $(repeat 1000 '(i32.const @)')))
		(call \$add (call \$locals (i32.const 1))) (call \$add (call \$locals (i32.const 1)))
		(call \$add (call \$floats (f64.const 1234.5))) (call \$add (call \$chain0 (i64.const 5) (f32.const 7))) (call \$add (call \$to-params))
		(global.get \$g)))"
