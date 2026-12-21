#!/usr/bin/env bash
# The gate of wasmcc.sh. The decoder (wasm.scm), on modules assembled from work/SX/cmd/wasm/*.wat by wabt's wat2wasm:
# the octet example gives exactly the IN text of the compiler command's octet run (ex.sxv, Args B K); ops, flow and
# fg2 give the terms of elab/tests/sx/data/prem (whose annotated peaks sx-prem proves); each feature outside the
# subset is refused with its name; every truncation of the example and every octet of it set to 0xff, 0x80 or
# 0x00, and garbage, are refused or decoded, never a crash; the untrusted compiler on the decoded example gives the
# pinned ELF, which exits 0; wasmcc.sh refuses a decoder output whose Args B K are not its own. With WASMCC_E2E=1
# also the whole compiler on the octet example (heavy: c_r34_compile's proof, many GB and hours, see SX-pilot): the
# ELF is the pinned one and exits 0
set -euo pipefail
cd "$(dirname "$0")/../../.."
lisp=${YA_LISP:-$(command -v ya-lisp || echo "$(nix build --no-link --print-out-paths .#ya-lisp)/bin/ya-lisp")}
wat2wasm=${WAT2WASM:-$(nix build --no-link --print-out-paths nixpkgs#wabt)/bin/wat2wasm}
t=work/SX/cmd
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT

fail() {
	echo "FAIL: $*" >&2
	exit 1
}
dec() { "$lisp" $t/wasm.scm "$@"; }

for m in ex ops flow fg2; do "$wat2wasm" "$t/wasm/$m.wat" -o "$s/$m.wasm"; done
# (a) the octet example, byte for byte
dec "$s/ex.wasm" "$s/ex.in" 9 5 1 || fail "ex: refused"
printf '%s\n' "$(<elab/tests/sx/data/mods/ex.sxv)" '(SCons 1 SNil) 9 5' >"$s/ex.want"
cmp -s "$s/ex.in" "$s/ex.want" || { diff "$s/ex.want" "$s/ex.in" >&2; fail "ex: another IN text"; }
echo "ok: ex"
for m in ops flow fg2; do
	dec "$s/$m.wasm" "$s/$m.in" 9 5 1 || fail "$m: refused"
	head -n -1 "$s/$m.in" | tr -s ' \t\n' ' ' >"$s/$m.got"
	tr -s ' \t\n' ' ' <"elab/tests/sx/data/prem/$m.sxv" >"$s/$m.want"
	cmp -s "$s/$m.got" "$s/$m.want" || { diff "$s/$m.want" "$s/$m.got" >&2; fail "$m: another term"; }
	echo "ok: $m"
done
[[ $(tail -n 1 "$s/ops.in") == '(SCons 1 SNil) 9 5' ]] || fail "ops: Args B K line"

# decoded NAME WAT TEXT: the module WAT decodes to a term whose 1-line text has TEXT
decoded() {
	printf '%s\n' "$2" >"$s/$1.wat"
	"$wat2wasm" "$s/$1.wat" -o "$s/$1.wasm" || fail "$1: wat2wasm"
	dec "$s/$1.wasm" "$s/$1.in" 9 5 || fail "$1: refused"
	tr -s ' \t\n' ' ' <"$s/$1.in" | sed 's/( /(/g' >"$s/$1.flat"
	grep -qF -- "$3" "$s/$1.flat" || { cat "$s/$1.in" >&2; fail "$1: no $3"; }
	echo "ok: decoded $1"
}
# br_if to a label with a result leaves its value: peak 2
decoded br-if-value '(module (func (result i32) (block (result i32) i32.const 1 i32.const 0 br_if 0)))' \
	'(CCons (Block (SCons I32 SNil) (CCons (C32 1) (CCons (C32 0) (CCons (BrIf 0) CNil)))) CNil) 2) SNil) 0 SNil)'
nest=$(printf '(block %.0s' {1..30})$(printf ')%.0s' {1..30})
decoded nested "(module (func $nest))" ' CNil)) CNil) 0) SNil) 0 SNil)'
body='i32.const 100000 i32.const 200000 i32.add i32.const 300000 i32.add i32.const 400000 i32.add i32.const 500000 i32.add'
decoded many "(module $(printf "(func (result i32) $body)%.0s" {1..40}))" ' CNil))))))))) 2) SNil)))))))))))'
grep -q "^$(printf '\t\t')(Func SNil (SCons I32 SNil) SNil" "$s/many.in" || fail "many: functions not at depth 2"

# refused NAME MESSAGE WAT [FLAGS]: the module WAT is refused, exit 1, with MESSAGE, and writes nothing
refused() {
	local name=$1 msg=$2 code=0
	printf '%s\n' "$3" >"$s/$name.wat"
	"$wat2wasm" ${4:-} "$s/$name.wat" -o "$s/$name.wasm" || fail "$name: wat2wasm"
	dec "$s/$name.wasm" "$s/$name.in" 9 5 ${5:-} 2>"$s/$name.log" || code=$?
	[[ $code == 1 ]] || { cat "$s/$name.log" >&2; fail "$name: exit $code"; }
	grep -qF -- "$msg" "$s/$name.log" || { cat "$s/$name.log" >&2; fail "$name: refused for another reason"; }
	[[ ! -e $s/$name.in ]] || fail "$name: wrote its output"
	echo "ok: refused $name"
}
f='(module (memory 1) (func (result i32)'
refused grow 'instruction memory.grow' "$f i32.const 1 memory.grow))"
refused f32 'instruction f32.convert_i32_s' '(module (func (result i32) i32.const 0 f32.convert_i32_s i32.const 0 f32.convert_i32_s f32.add i32.trunc_f32_s))'
refused f32-const 'instruction f32.const' "$f f32.const 1 i32.trunc_f32_s))"
refused f32-type 'f32 values' '(module (func (param f32)))'
refused mul 'instruction i32.mul' "$f i32.const 1 i32.const 2 i32.mul))"
refused if 'instruction if' "$f i32.const 1 (if (result i32) (then i32.const 1) (else i32.const 2))))"
refused drop 'instruction drop' "$f i32.const 1 i32.const 2 drop))"
refused nop 'instruction nop' "$f nop i32.const 0))"
refused tee 'instruction local.tee' '(module (func (param i32) (result i32) i32.const 1 local.tee 0))'
refused load32 'instruction i32.load ' "$f i32.const 0 i32.load))"
refused br-table 'instruction br_table' "$f (block i32.const 0 br_table 0) i32.const 0))"
refused dead 'code after br (unreachable code)' "$f (block br 0 br 0) i32.const 0))"
refused dead-ret 'code after return' "$f i32.const 0 return i32.const 1))"
refused import 'imports: the subset is a closed module' '(module (import "m" "f" (func)) (func))'
refused start 'a start function' '(module (func) (start 0))'
refused global 'globals' '(module (global i32 (i32.const 0)) (func))'
refused table 'tables' '(module (table 1 funcref) (func))'
refused params 'has 2 parameters' '(module (func (param i32 i32)))'
refused results 'has 2 results' '(module (func (result i32 i32) i32.const 0 i32.const 0))'
refused block-results 'a block with 2 results' '(module (func (block (result i32 i32) i32.const 0 i32.const 0) unreachable))'
refused block-params 'a block with parameters' '(module (func i32.const 0 (block (param i32) br 0)))'
refused max 'memory maximum of 70000 pages' '(module (memory 1 70000) (func))' --no-check
refused mems '2 memories' '(module (memory 1) (memory 1) (func))' --enable-multi-memory
refused pages 'more than 65536' '(module (memory 65537) (func))' --no-check
refused shared 'shared memory' '(module (memory 1 1 shared) (func))' --enable-threads
refused mem64 '64-bit memory' '(module (memory i64 1) (func))' --enable-memory64
refused data2 '2 data segments' '(module (memory 1) (data (i32.const 0) "a") (data (i32.const 0) "b") (func))'
refused data-off 'at offset 1' '(module (memory 1) (data (i32.const 1) "a") (func))'
refused passive 'passive data segment' '(module (memory 1) (data "a") (func))'
refused nofunc 'no function' '(module (memory 1))'
refused entry 'function 0 is the entry but not exported' '(module (func) (func (export "main")))'
refused align 'alignment 2^1' "$f i32.const 0 i32.load8_u align=2))" --no-check
refused typed 'on the operand stack' "$f i64.const 0))" --no-check
refused args 'given 0 arguments' '(module (func (param i32)))'
refused width 'past the width' '(module (func (param i32)))' '' 4294967296

# (c) truncated, damaged and garbage input: exit 1 with a message, or a decode; never another exit
n=$(wc -c <"$s/ex.wasm") valid=0
for ((i = 0; i < n; i++)); do
	head -c "$i" "$s/ex.wasm" >"$s/cut.wasm"
	code=0
	dec "$s/cut.wasm" "$s/cut.in" 9 5 1 2>"$s/cut.log" || code=$?
	# cut before the data section (the last), the example without its data is valid
	if ((code == 0)); then
		[[ $(head -n -1 "$s/cut.in" | tail -n 1) == $'\tSNil)' ]] || fail "cut at $i: decoded, not the example without data"
		((++valid == 1)) || fail "cut at $i: decoded a second time"
	else
		[[ $code == 1 ]] && grep -q '^wasm: ' "$s/cut.log" || { cat "$s/cut.log" >&2; fail "cut at $i: exit $code"; }
	fi
	for b in ff 80 00; do
		{ head -c "$i" "$s/ex.wasm"; printf "\\x$b"; tail -c +"$((i + 2))" "$s/ex.wasm"; } >"$s/bad.wasm"
		code=0
		dec "$s/bad.wasm" "$s/bad.in" 9 5 1 2>"$s/bad.log" || code=$?
		[[ $code == 0 || ($code == 1 && $(<"$s/bad.log") == wasm:*) ]] || { cat "$s/bad.log" >&2; fail "octet $i set to $b: exit $code"; }
	done
done
echo "ok: $n truncations, $((3 * n)) damaged octets"
printf 'garbage, not WASM' >"$s/g.wasm"
code=0
dec "$s/g.wasm" "$s/g.in" 9 5 2>"$s/g.log" || code=$?
[[ $code == 1 ]] && grep -q 'not a WASM binary module' "$s/g.log" || fail "garbage: exit $code"
printf '\0asm\1\0\0\0\1\x80\x80\x80\x80\x80\x00' >"$s/leb.wasm"
code=0
dec "$s/leb.wasm" "$s/leb.in" 9 5 2>"$s/leb.log" || code=$?
[[ $code == 1 ]] && grep -q 'malformed LEB128' "$s/leb.log" || fail "long LEB128: exit $code"
echo "ok: garbage"

# the untrusted compiler (bootstrap/sx-compiler/src/top/main.scm) on the decoded example: the pinned ELF, which returns
want=8eb90be2a8908010fec407f906db89a8fed7b3e988a344806778fd88b53a8d13
elab=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
head -n -1 "$s/ex.in" >"$s/ex.sxv"
"$elab" -I work -I . bootstrap/sx-compiler/src/top/main.scm "$s/ex.sxv" "$s/untrusted.elf" 9 5 1 || fail "untrusted compile"
[[ $(sha256sum "$s/untrusted.elf" | cut -d' ' -f1) == "$want" ]] || fail "untrusted: not the pinned ELF"
chmod +x "$s/untrusted.elf"
"$s/untrusted.elf" || fail "untrusted: the ELF exits $?"
echo "ok: untrusted compile"

# wasmcc.sh on a decoder whose Args B K line is not the command's (B 9 made 8): refused before any prover runs,
# nothing written
printf '#!/usr/bin/env bash\n"%s" "$@" || exit\nsed -i "$ s/ 9 5$/ 8 5/" "$3"\n' "$lisp" >"$s/tamper"
printf '#!/usr/bin/env bash\necho "prover reached" >&2\nexit 9\n' >"$s/noprove"
chmod +x "$s/tamper" "$s/noprove"
code=0
YA_LISP=$s/tamper YA_PROVE=$s/noprove bash $t/wasmcc.sh "$s/ex.wasm" "$s/tamper.elf" --args 1 --budget 9 --k 5 \
	>"$s/tamper.log" 2>&1 || code=$?
[[ $code == 1 ]] && grep -qF "the decoder's Args B K line is not \"(SCons 1 SNil) 9 5\": (SCons 1 SNil) 8 5" "$s/tamper.log" ||
	{ cat "$s/tamper.log" >&2; fail "tampered Args B K: exit $code"; }
[[ ! -e $s/tamper.elf && ! -e $s/tamper.elf.proof ]] || fail "tampered Args B K: wrote its output"
ls "$s" | grep -q '^tamper\.elf\.proof\.' && fail "tampered Args B K: left its scratch directory"
echo "ok: control tampered Args B K refused"

# wasmcc.sh's checks across the judged files, with a stand-in prover writing the statements of ex's real runs
# (wasm/ex.theorems: sx_cmd_result as stage.scm writes it, its result cut; sxp_premises; sxp_dec*, sxp_ty* as prem.scm
# writes them): accepted; with sx_cmd_result about another K, refused before anything is written
printf '%s\n' '#!/usr/bin/env bash' 'th=$WASMCC_THEOREMS' \
	'if [[ $1 == sx ]]; then mkdir -p "$6"; sed -n 1p "$th" | sed "$WASMCC_EDIT" >"$6/joined.mm0"; cp "$WASMCC_ELF" "$4"; exit; fi' \
	'for a; do [[ $p == --keep ]] && d=$a; p=$a; done' \
	'mkdir -p "$d"; if [[ " $* " == *" --decoders "* ]]; then sed -n "3,\$p" "$th"; else sed -n 2p "$th"; fi >"$d/joined.mm0"' \
	>"$s/standin"
chmod +x "$s/standin"
standin() {
	WASMCC_THEOREMS=$t/wasm/ex.theorems WASMCC_ELF=$s/untrusted.elf WASMCC_EDIT=$1 YA_PROVE=$s/standin \
		bash $t/wasmcc.sh "$s/ex.wasm" "$s/$2.elf" --args 1 --budget 9 --k 5 >"$s/$2.log" 2>&1
}
standin '' standin || { cat "$s/standin.log" >&2; fail "stand-in: refused"; }
grep -qF 'wasmcc: theorem: theorem sx_cmd_result: $ c_r34_compile (sx_Module' "$s/standin.log" &&
	grep -qF '(sx_SCons (sx_B1 sx_Z) sx_SNil) (sx_B1 (sx_B0 (sx_B0 (sx_B1 sx_Z)))) (sx_B1 (sx_B0 (sx_B1 sx_Z))) = sx_cmd_o0 $;' \
		"$s/standin.log" || { cat "$s/standin.log" >&2; fail "stand-in: Args B K not printed in full"; }
echo "ok: stand-in judged files accepted"
code=0
standin 's/ (sx_B1 (sx_B0 (sx_B1 sx_Z))) = / (sx_B0 (sx_B1 sx_Z)) = /' standin-k || code=$?
[[ $code == 3 ]] && grep -qF 'sx_cmd_result is not about the M Args B K of sxp_tyMod' "$s/standin-k.log" ||
	{ cat "$s/standin-k.log" >&2; fail "stand-in with another K: exit $code"; }
[[ ! -e $s/standin-k.elf && ! -e $s/standin-k.elf.proof ]] || fail "stand-in with another K: wrote its output"
echo "ok: control sx_cmd_result about another K refused"
code=0
standin 's/(sx_CCons (sx_C32 sx_Z) /(sx_CCons (sx_C32 (sx_B1 sx_Z)) /' standin-m || code=$?
[[ $code == 3 ]] && grep -qF 'sx_cmd_result is not about the M Args B K of sxp_tyMod' "$s/standin-m.log" ||
	{ cat "$s/standin-m.log" >&2; fail "stand-in with another module: exit $code"; }
[[ ! -e $s/standin-m.elf && ! -e $s/standin-m.elf.proof ]] || fail "stand-in with another module: wrote its output"
echo "ok: control sx_cmd_result about another module refused"

# (d) end to end
if [[ -n ${WASMCC_E2E:-} ]]; then
	bash $t/wasmcc.sh "$s/ex.wasm" "$s/ex.elf" --args 1 --budget 9 --k 5 --keep "$s/ex.proof" | tee "$s/e2e.log"
	[[ $(sha256sum "$s/ex.elf" | cut -d' ' -f1) == "$want" ]] || fail "e2e: not the pinned ELF of the octet example"
	chmod +x "$s/ex.elf"
	code=0
	"$s/ex.elf" || code=$?
	[[ $code == 0 ]] || fail "e2e: the ELF exits $code"
	echo "ok: e2e"
else
	echo "pending: e2e (WASMCC_E2E=1)"
fi
echo OK
