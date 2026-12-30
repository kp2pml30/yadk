#!/usr/bin/env bash
# A module as text that writes 1 line for each op on numbers with 1 or 2 operands: its number and a sum over the results for all pairs of some values. A pair that is a trap
# is left out, and all NaNs count as the same one but for the ops on bits. wasmtime has to write the same
# Usage: ops.sh >OUT.wat
set -euo pipefail
values=(0 1 2 3 5 7 8 15 16 31 32 33 63 64 65 100 127 128 255 256 32767 32768 65535 65536 0x7ffffffe 0x7fffffff 0x80000000 0x80000001 0xffff0000 0xfffffffe 0xffffffff
	0x100000000 0x123456789abcdef0 0x7fffffffffffffff 0x8000000000000000 0x8000000000000001 0xfedcba9876543210 0xaaaaaaaaaaaaaaaa 0x5555555555555555 0xffffffff00000000 0xffffffff80000000 0xfffffffffffffffe 0xffffffffffffffff
	# f64: 0.5, -0.5, 0.999.., -0.999.., 1, -1, 1.5, -1.5, 2.5, 3.5, 2^31 - 1, 2^31 - 0.5, 2^31, -2^31, -2^31 - 0.5, -2^31 - 1, 2^32 - 0.5, 2^32
	0x3fe0000000000000 0xbfe0000000000000 0x3fefffffffffffff 0xbfefffffffffffff 0x3ff0000000000000 0xbff0000000000000 0x3ff8000000000000 0xbff8000000000000 0x4004000000000000 0x400c000000000000
	0x41dfffffffc00000 0x41dfffffffe00000 0x41e0000000000000 0xc1e0000000000000 0xc1e0000000100000 0xc1e0000000200000 0x41effffffff00000 0x41f0000000000000
	# below 2^63, 2^63, -2^63, below that, below 2^64, 2^64, the largest one, infinity, -infinity, NaNs, 2^52 + 0.5, between 2 floats of 32 bits
	0x43dfffffffffffff 0x43e0000000000000 0xc3e0000000000000 0xc3e0000000000001 0x43efffffffffffff 0x43f0000000000000 0x7fefffffffffffff 0x7ff0000000000000 0xfff0000000000000 0x7ff8000000000000 0x7ff0000000000001
	0x4330000000000001 0x3ff0000010000000 0x3ff0000030000000 0x36a0000000000000 0x3690000000000000
	# the same for f32
	0x3f000000 0xbf000000 0x3f7fffff 0xbf7fffff 0x3f800000 0xbf800000 0x3fc00000 0x40200000 0x40600000 0x4effffff 0x4f000000 0xcf000000 0xcf000001 0x4f7fffff 0x4f800000 0x5effffff 0x5f000000 0xdf000000 0xdf000001
	0x5f7fffff 0x5f800000 0x7f7fffff 0x7f800000 0xff800000 0x7fc00000 0x7f800001 0x4affffff)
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
# TYPE WORD: an i64 as this type; and the other way round
from_word() {
	case $1 in
		i32) echo "(i32.wrap_i64 $2)" ;;
		i64) echo "$2" ;;
		f32) echo "(f32.reinterpret_i32 (i32.wrap_i64 $2))" ;;
		f64) echo "(f64.reinterpret_i64 $2)" ;;
	esac
}
to_word() {
	case $1 in
		i32) echo "(i64.extend_i32_s $2)" ;;
		i64) echo "$2" ;;
		f32) echo "(i64.extend_i32_u (i32.reinterpret_f32 $2))" ;;
		f64) echo "(i64.reinterpret_f64 $2)" ;;
	esac
}
# TYPE RESULT OP VALUE: what adds the VALUE, which OP makes, to the sum
added() {
	case $2:$3 in
		i*:* | *.abs | *.neg | *.copysign | *reinterpret*) echo "(call \$add $(to_word "$2" "$4"))" ;;
		*) echo "(local.set \$r $4) (call \$add $(to_word "$2" "(select (local.get \$r) ($2.const nan) ($2.eq (local.get \$r) (local.get \$r)))"))" ;;
	esac
}
# TYPE RESULT OP
one() {
	local x="(local.get \$x)" skip="(i32.const 0)" low high
	case $3 in
		*.trunc_f*)
			case $3 in
				i32*_s) low=-2147483648 high=2147483648 ;;
				i32*_u) low=0 high=4294967296 ;;
				i64*_s) low=-9223372036854775808 high=9223372036854775808 ;;
				i64*_u) low=0 high=18446744073709551616 ;;
			esac
			skip="(i32.eqz (i32.and ($1.ge ($1.trunc $x) ($1.const $low)) ($1.lt $x ($1.const $high))))"
			;;
	esac
	echo "	(func \$op$code (local \$i i32) (local \$x $1) (local \$r $2)
		(loop \$next
			(local.set \$x $(from_word "$1" "(call \$value (local.get \$i))"))
			(if $skip (then) (else $(added "$1" "$2" "$3" "($3 $x)")))
			(br_if \$next (i32.lt_u (local.tee \$i (i32.add (local.get \$i) (i32.const 1))) (i32.const $n))))
		(call \$line (i32.const $code)))"
	calls+=" (call \$op$code)" code=$((code + 1))
}
two() {
	local x="(local.get \$x)" y="(local.get \$y)" skip="(i32.const 0)"
	case $3 in
		i*div* | i*rem*) skip="($1.eqz $y)" ;;&
		*div_s) skip="(i32.or $skip (i32.and ($1.eq $y ($1.const -1)) ($1.eq $x ($1.const $([[ $1 == i32 ]] && echo 0x80000000 || echo 0x8000000000000000)))))" ;;
	esac
	echo "	(func \$op$code (local \$i i32) (local \$j i32) (local \$x $1) (local \$y $1) (local \$r $2)
		(loop \$rows
			(local.set \$j (i32.const 0))
			(loop \$next
				(local.set \$x $(from_word "$1" "(call \$value (local.get \$i))")) (local.set \$y $(from_word "$1" "(call \$value (local.get \$j))"))
				(if $skip (then) (else $(added "$1" "$2" "$3" "($3 $x $y)")))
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
for t in f32 f64; do
	for o in eq ne lt gt le ge; do two $t i32 $t.$o; done
	for o in abs neg ceil floor trunc nearest sqrt; do one $t $t $t.$o; done
	for o in add sub mul div min max copysign; do two $t $t $t.$o; done
	for i in i32 i64; do for s in s u; do one $t $i $i.trunc_${t}_$s; one $i $t $t.convert_${i}_$s; done; done
done
one f64 f32 f32.demote_f64
one f32 f64 f64.promote_f32
one f32 i32 i32.reinterpret_f32
one f64 i64 i64.reinterpret_f64
one i32 f32 f32.reinterpret_i32
one i64 f64 f64.reinterpret_i64
echo "	(func (export \"_start\")$calls))"
