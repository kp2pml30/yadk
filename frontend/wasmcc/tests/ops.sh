#!/usr/bin/env bash
# A module as text that writes 1 line for each integer op with 1 or 2 operands: its number and a sum over the results for all pairs of some values. A pair that is a trap
# is left out. wasmtime has to write the same
# Usage: ops.sh >OUT.wat
set -euo pipefail
values=(0 1 2 3 5 7 8 15 16 31 32 33 63 64 65 100 127 128 255 256 32767 32768 65535 65536 0x7ffffffe 0x7fffffff 0x80000000 0x80000001 0xffff0000 0xfffffffe 0xffffffff
	0x100000000 0x123456789abcdef0 0x7fffffffffffffff 0x8000000000000000 0x8000000000000001 0xfedcba9876543210 0xaaaaaaaaaaaaaaaa 0x5555555555555555 0xffffffff00000000 0xffffffff80000000 0xfffffffffffffffe 0xffffffffffffffff)
n=${#values[@]}
echo '(module
	(import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
	(memory (export "memory") 1)
	(global $sum (mut i64) (i64.const 0))'
printf '\t(data (i32.const 1024)'
for v in "${values[@]}"; do
	printf ' "'
	for ((i = 0; i < 8; i++)); do printf '\\%02x' $(((v >> (8 * i)) & 255)); done
	printf '"'
done
echo ')
	(func $value (param $i i32) (result i64) (i64.load offset=1024 (i32.shl (local.get $i) (i32.const 3))))
	(func $add (param $x i64) (global.set $sum (i64.add (i64.xor (i64.rotl (global.get $sum) (i64.const 7)) (local.get $x)) (i64.const 1))))
	(func $line (param $op i32) (local $i i32) (local $x i64)
		(i64.store (i32.const 64) (i64.const 0x2020202020202020))
		(i32.store8 (i32.const 64) (i32.add (i32.const 65) (i32.shr_u (local.get $op) (i32.const 4))))
		(i32.store8 (i32.const 65) (i32.add (i32.const 65) (i32.and (local.get $op) (i32.const 15))))
		(local.set $x (global.get $sum))
		(loop $next
			(i32.store8 (i32.add (i32.const 67) (local.get $i)) (i32.add (i32.const 65) (i32.wrap_i64 (i64.shr_u (local.get $x) (i64.const 60)))))
			(local.set $x (i64.shl (local.get $x) (i64.const 4)))
			(br_if $next (i32.lt_u (local.tee $i (i32.add (local.get $i) (i32.const 1))) (i32.const 16))))
		(i32.store8 (i32.const 83) (i32.const 10))
		(i32.store (i32.const 0) (i32.const 64))
		(i32.store (i32.const 4) (i32.const 20))
		(drop (call $write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 8)))
		(global.set $sum (i64.const 0)))'
code=0 calls=
# KIND TYPE RESULT OP
one() {
	local x="(call \$value (local.get \$i))" r
	[[ $1 == i64 ]] || x="(i32.wrap_i64 $x)"
	r="($3 $x)"
	[[ $2 == i64 ]] || r="(i64.extend_i32_s $r)"
	echo "	(func \$op$code (local \$i i32) (loop \$next (call \$add $r) (br_if \$next (i32.lt_u (local.tee \$i (i32.add (local.get \$i) (i32.const 1))) (i32.const $n))))
		(call \$line (i32.const $code)))"
	calls+=" (call \$op$code)" code=$((code + 1))
}
two() {
	local x="(local.get \$x)" y="(local.get \$y)" r skip="(i32.const 0)"
	r="($3 $x $y)"
	[[ $2 == i64 ]] || r="(i64.extend_i32_s $r)"
	case $3 in
		*div* | *rem*) skip="($1.eqz $y)" ;;&
		*div_s) skip="(i32.or $skip (i32.and ($1.eq $y ($1.const -1)) ($1.eq $x ($1.const $([[ $1 == i32 ]] && echo 0x80000000 || echo 0x8000000000000000)))))" ;;
	esac
	local gx="(call \$value (local.get \$i))" gy="(call \$value (local.get \$j))"
	[[ $1 == i64 ]] || { gx="(i32.wrap_i64 $gx)"; gy="(i32.wrap_i64 $gy)"; }
	echo "	(func \$op$code (local \$i i32) (local \$j i32) (local \$x $1) (local \$y $1)
		(loop \$rows
			(local.set \$j (i32.const 0))
			(loop \$next
				(local.set \$x $gx) (local.set \$y $gy)
				(if $skip (then) (else (call \$add $r)))
				(br_if \$next (i32.lt_u (local.tee \$j (i32.add (local.get \$j) (i32.const 1))) (i32.const $n))))
			(br_if \$rows (i32.lt_u (local.tee \$i (i32.add (local.get \$i) (i32.const 1))) (i32.const $n))))
		(call \$line (i32.const $code)))"
	calls+=" (call \$op$code)" code=$((code + 1))
}
for t in i32 i64; do
	one $t i32 $t.eqz
	for o in eq ne lt_s lt_u gt_s gt_u le_s le_u ge_s ge_u; do two $t i32 $t.$o; done
	for o in clz ctz popcnt; do one $t $t $t.$o; done
	for o in add sub mul div_s div_u rem_s rem_u and or xor shl shr_s shr_u rotl rotr; do two $t $t $t.$o; done
done
one i64 i32 i32.wrap_i64
one i32 i64 i64.extend_i32_s
one i32 i64 i64.extend_i32_u
echo "	(func (export \"_start\")$calls))"
