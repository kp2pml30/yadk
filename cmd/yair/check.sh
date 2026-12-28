#!/usr/bin/env bash
# The gate of the YAIR entry (cmd/yair.scm, yaircc.sh): the octet example's frontend output written as YAIR
# (ex.yair) translates to exactly the blocks and data the frontend computes (dump.scm); hello.yair to its pinned term;
# SX's c-p4c-src? holds on hello, load and tab and fails on their mutations (elab/tests/sx/cc/src.scm); each refusal
# names its reason and writes nothing; the ELFs of cpu.py end on the CPU as YAIR says. --e2e also runs yaircc.sh on
# hello, load, tab, loop and rec (a certifying `ya-prove sx` run of the backend each, 3 to 25 min warm) and runs the
# ELFs, which must exit 0. YA_ELAB / YA_PROVE as in cmd/check.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
lisp=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
source elab/roots.sh
source elab/limited.sh
t=cmd/yair
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT

fail() { echo "FAIL: $*" >&2; exit 1; }
yair() { "$lisp" -I . cmd/yair.scm "$@"; }

# (a) round trip: the dump is `(L D)`, the translation `L` and `D` on 2 lines
"$lisp" -I . elab/tests/sx/cc/dump.scm elab/tests/sx/data/mods/ex.sxv "$s/ex.ld" "$s/ex.nodes" 9 5 1
yair "$t/ex.yair" "$s/ex.in" || fail "ex: refused"
mapfile -t ld <"$s/ex.in"
(( ${#ld[@]} == 2 )) || fail "ex: not 2 lines"
[[ "(${ld[0]} ${ld[1]})" == "$(<"$s/ex.ld")" ]] || fail "ex: not the frontend's blocks and data"
echo "ok: ex round trip"

# (b) the hello program
yair "$t/hello.yair" "$s/hello.in" || fail "hello: refused"
cmp -s "$s/hello.in" "$t/hello.term" || fail "hello: not the pinned term"
echo "ok: hello"

# SX's source check c-p4c-src?: True on each translation, False on each mutation breaking a clause of p4c_src; not on ex,
# whose 600 kB term takes the interpreter beyond 20 min
for m in load tab; do yair "$t/$m.yair" "$s/$m.in" || fail "$m: refused"; done
"$lisp" -I . elab/tests/sx/cc/src.scm "$s/hello.in" "$s/load.in" "$s/tab.in" || fail "source check"
echo "ok: source check"

# (c) refused NAME REASON TEXT: TEXT is refused (exit 1) for REASON and no output is written
refused() {
	printf '%s\n' "$3" >"$s/$1.yair"
	if yair "$s/$1.yair" "$s/$1.out" 2>"$s/$1.log"; then fail "$1 accepted"; fi
	grep -qF -- "$2" "$s/$1.log" || { cat "$s/$1.log" >&2; fail "$1 refused for another reason"; }
	[[ ! -e $s/$1.out ]] || fail "$1 wrote its output"
	echo "ok: $1 refused"
}
pre='(dialect int) (memory heap 64 (size 2))'
blk() { printf '%s (block main () %s)' "$pre" "$1"; }
refused unknown-op 'unknown operation (int_mul ...)' "$(blk '(let a (const 64 1)) (let b (int_mul a a)) (let z (const 1 0)) (exit z)')"
refused unbound 'unbound variable q' "$(blk '(let a (const 64 1)) (let b (int_add a q)) (let z (const 1 0)) (exit z)')"
refused arity 'wrong arity: (int_add ...) takes 2 operands, not 1' "$(blk '(let a (const 64 1)) (let b (int_add a)) (let z (const 1 0)) (exit z)')"
refused jump-arity 'wrong arity: (jump main (z)) passes 1 arguments for 0' "$(blk '(let z (const 1 0)) (jump main (z))')"
refused type 'operand a of (exit ...) has type (bv 64), not (bv 1)' "$(blk '(let a (const 64 1)) (exit a)')"
refused no-dialect 'needs (dialect int)' '(block main () (let a (const 64 1)) (let b (int_add a a)) (let z (const 1 0)) (exit z))'
refused shadow 'a is bound already (no shadowing)' "$(blk '(let a (const 64 1)) (let a (const 64 2)) (let z (const 1 0)) (exit z)')"
refused then-branch 'a branch in the then-arm' "$(blk '(let c (const 1 1)) (branch c ((branch c ((exit c)) ((exit c)))) ((exit c)))')"
refused two-memories 'more than 1 memory' "$pre (memory other 64 (size 1)) (block main () (let z (const 1 0)) (exit z))"
refused wide-store 'R3 stores 1 octet' "$(blk '(let m (handle heap)) (let a (const 64 0)) (let v (const 64 1)) (let o (int_trunc 8 v)) (store m a 2 o na) (let z (const 1 0)) (exit z)')"
refused direct-memory 'heap is a memory, not a value' "$(blk '(let a (const 64 0)) (let o (load heap a 1 na)) (let z (const 1 0)) (exit z)')"
refused pre 'unknown item (pre ...)' "$(blk '(pre #"true") (let z (const 1 0)) (exit z)')"
refused ghost 'ghost parameters' "$pre (block main () (ghost (j nat)) (let z (const 1 0)) (exit z))"
refused param-type 'R3 passes only (bv 1), (bv 64) and code' "$pre (block main ((x (bv 8))) (let z (const 1 0)) (exit z))"
refused entry 'gives 0 values for the 1 parameters' "$pre (block main ((x (bv 64))) (let z (const 1 0)) (exit z))"
refused const 'not a (bv 1) value' "$(blk '(let z (const 1 2)) (exit z)')"
refused const-width 'R3 has constants of 1 and 64 bits' "$(blk '(let z (const 8 2)) (exit z)')"
refused after-end 'items after the terminator' "$(blk '(let z (const 1 0)) (exit z) (exit z)')"
refused no-end 'no terminator at the end' "$(blk '(let z (const 1 0))')"
refused same-value '2 blocks have the code value' "$pre (block a () (let z (const 1 0)) (exit z)) (block b (value (vHelper cz)) () (let z (const 1 0)) (exit z))"
refused unknown-form 'unknown module form (function ...)' "$pre (function f) (block main () (let z (const 1 0)) (exit z))"
refused import 'R3'"'"'s backend compiles 1 closed module' "$pre (import f) (block main () (let z (const 1 0)) (exit z))"
refused unknown-type 'unknown type (bv 32)' "$pre (block main ((x (bv 32))) (let z (const 1 0)) (exit z))"
refused table-fill 'and no (fill V)' "$pre (cells-log2 1) (table t 64 (code)) (block main () (let z (const 1 0)) (exit z))"
refused twice-clause '2 clauses (size ...)' '(memory heap 64 (size 1) (size 5)) (block main () (let z (const 1 0)) (exit z))'
refused bad-fill 'table t: not a (bv 64): garbage' '(table t 64 (bv 64) (init 1) (fill garbage)) (block main () (let z (const 1 0)) (exit z))'
refused cells-log2 'needs a natural K below 32' '(cells-log2 32) (block main () (let z (const 1 0)) (exit z))'
refused frame 'past R3'"'"'s frame of 64 cells' "$(blk "$(printf '(let a%d (const 64 0)) ' $(seq 0 64))(let z (const 1 0)) (exit z)")"

# bkprem.scm states the premises of hello at its term, and leaves NAME's open for REASON
"$lisp" -I . cmd/bkprem.scm "$t/hello.term" "$s" "$PWD" || fail "bkprem: hello"
grep -qF "theorem sxy_tyL: \$ sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) (sx_pair (sx_block (sx_vHelper sx_cz) sx_nil " "$s/claim.mm0" ||
	fail "bkprem: hello's claim"
[[ $(tail -n 1 "$s/claim.mm0") == "theorem sxy_premises: \$ sxc_bkPrem (sx_pair (sx_block (sx_vHelper sx_cz) sx_nil "* ]] ||
	fail "bkprem: no sxy_premises last"
"$lisp" -I . cmd/bkprem.scm "$t/hello.yair" "$s" "$PWD" 2>"$s/bkprem.err" && fail "bkprem: took a .yair for a term"
grep -qxF "bkprem: $t/hello.yair: not the blocks and data of a backend run" "$s/bkprem.err" || { cat "$s/bkprem.err" >&2; fail "bkprem: a .yair refused for another reason"; }
echo "ok: bkprem hello"
# hello's term with its heap replaced by HEAPS (yair.scm writes at most 1, as R3's p4c_src wants): a heap of octets
# short of its length stated, and 2 heaps or 1 of more octets than its length refused
h1='(pair (heap cz 2 4294967296 Nil) nil)'
hello=$(<"$t/hello.term")
[[ $hello == *"$h1"* ]] || fail "bkprem heaps: no heap in hello's term"
heaps() {
	mkdir -- "$s/$1"
	printf '%s\n' "${hello/"$h1"/"$2"}" >"$s/$1/term.in"
	"$lisp" -I . cmd/bkprem.scm "$s/$1/term.in" "$s/$1" "$PWD" 2>"$s/$1/err"
}
heaps heap-short '(pair (heap cz 2 4294967296 (Cons 9 Nil)) nil)' || { cat "$s/heap-short/err" >&2; fail "bkprem: heap-short"; }
grep -q '^theorem sxy_hl0: [$] nat_le (list_len (c_p4_hbytes sxy_D sx_Z)) (c_p4_hlen sxy_D sx_Z) = sx_True [$];$' "$s/heap-short/claim.mm0" &&
	grep -q '^theorem sxy_nh: [$] c_p4_nh sxy_D = sx_B1 sx_Z [$];$' "$s/heap-short/claim.mm0" || fail "bkprem heap-short: no heap's goals"
echo "ok: bkprem heap-short"
# bad-heap NAME HEAPS STATUS REASON: refused with STATUS for REASON
bad-heap() {
	local status=0
	heaps "$1" "$2" || status=$?
	((status == $3)) && grep -qF -- "$4" "$s/$1/err" || { cat "$s/$1/err" >&2; fail "bkprem $1: exit $status"; }
	[[ ! -e $s/$1/claim.mm0 ]] || fail "bkprem $1: wrote a claim"
	echo "ok: bkprem $1 refused"
}
h9='(heap (s cz) 1 4294967296 (Cons 9 Nil))'
bad-heap heap2 "(pair (heap cz 2 4294967296 Nil) (pair $h9 nil))" 1 'more than 1 heap: hH is false'
bad-heap heap-long '(pair (heap cz 0 4294967296 (Cons 9 Nil)) nil)' 1 'of more octets than its length: hH is false'
bad-heap heap-shape '(pair (heap cz x 4294967296 Nil) nil)' 3 'a heap not (heap H N MAX OCTETS)'
# tab256.yair: its claim linear, the cells' goals naming sxy_D, so far below 256 times its data's text
yair "$t/tab256.yair" "$s/tab256.in" || fail "tab256: refused"
mkdir -- "$s/tab256"
"$lisp" -I . cmd/bkprem.scm "$s/tab256.in" "$s/tab256" "$PWD" || fail "bkprem: tab256"
size=$(wc -c <"$s/tab256/claim.mm0") data=$(sed -n 's/^def sxy_D: class = [$] \(.*\) [$];$/\1/p' "$s/tab256/claim.mm0" | wc -c)
((size < 16 * data)) || fail "bkprem tab256: claim $size B, its data $data B"
echo "ok: bkprem tab256, claim $size B"
# loop.yair and rec.yair: translated, their premises stated (a code parameter, a code table of continuations)
for m in loop rec; do
	yair "$t/$m.yair" "$s/$m.in" || fail "$m: refused"
	mkdir -- "$s/$m"
	"$lisp" -I . cmd/bkprem.scm "$s/$m.in" "$s/$m" "$PWD" || fail "bkprem: $m"
done
echo "ok: bkprem loop, rec"
# tab.yair's entry values (a code value first, sig and entry reversed) and its 2 cells, each by its kind
yair "$t/tab.yair" "$s/tab.in" || fail "tab: refused"
mkdir -- "$s/tab"
"$lisp" -I . cmd/bkprem.scm "$s/tab.in" "$s/tab" "$PWD" || fail "bkprem: tab"
for g in 'sxy_hy0: .* = sym_tCode [$];$' 'sxy_hv0: .* = sym_codeV [$];$' 'sxy_hy1: .* = sym_tWord [$];$' \
	'sxy_te0: .* = sym_tCode [$];$' 'sxy_tc0x1: .* = sym_codeV [$];$' 'sxy_inc1: [$] nat_inc (sx_B1 sx_Z) = sx_B0 (sx_B1 sx_Z) [$];$'; do
	grep -q "^theorem $g" "$s/tab/claim.mm0" || fail "bkprem tab: no $g"
done
echo "ok: bkprem tab"
# bkprem-check.scm, yaircc.sh's read-back, on tab's claim joined and a backend theorem at its L D: accepted, and
# refused for an axiom past ZF's, files outside the root, a claim's own open theorem or def but sxy_L and sxy_D as
# nullary classes, sxy_premises at the defs, other blocks and data
c=$s/tab/check
mkdir -- "$c"
"$lisp" elab/mm0-join.scm "$s/tab/claim.mm0" "$c/joined.mm0"
args=$(sed -n 's/^theorem sxy_premises: [$] sxc_bkPrem \(.*\) [$];$/\1/p' "$s/tab/claim.mm0")
[[ -n $args ]] || fail "check: no sxy_premises in tab's claim"
bk() { { cat "$c/joined.mm0"; printf 'theorem sx_cmd_result: $ p4c_compile_cv %s = sx_ok sx_nil $;\n' "$1"; } >"$c/$2"; }
bk "$args" bk.mm0
check() { "$lisp" -I elab -I . cmd/bkprem-check.scm "$@"; }
check "$c/joined.mm0" "$s/tab/claim.mm0" "$PWD" "$c/bk.mm0" >"$c/ok.log" || { cat "$c/ok.log" >&2; fail "check: tab refused"; }
echo "ok: check tab"
# refused NAME REASON SPEC CLAIM ROOT BK
refuse() {
	local name=$1 reason=$2
	shift 2
	if check "$@" >"$c/$name.log" 2>&1; then fail "check $name accepted"; fi
	grep -qF -- "$reason" "$c/$name.log" || { cat "$c/$name.log" >&2; fail "check $name refused for another reason"; }
	echo "ok: check $name refused"
}
mkdir -p "$c/tree/elab"
cp elab/roots "$c/tree/elab/"
copy_sources "$c/tree"
printf 'axiom ax_bad (ph: wff): $ ph $;\n' >>"$c/tree/bootstrap/sx/eval/lemmas.mm0"
claim=$(<"$s/tab/claim.mm0")
printf '%s\n' "${claim//\"$PWD\//\"$c/tree/}" >"$c/x-axiom.mm0"
"$lisp" elab/mm0-join.scm "$c/x-axiom.mm0" "$c/x-axiom.joined.mm0"
refuse x-axiom 'axiom ax_bad is not 1 of ZF' "$c/x-axiom.joined.mm0" "$c/x-axiom.mm0" "$c/tree" "$c/bk.mm0"
refuse x-copy ', not under ' "$c/x-axiom.joined.mm0" "$c/x-axiom.mm0" "$PWD" "$c/bk.mm0"
refuse x-root ', not under ' "$c/joined.mm0" "$s/tab/claim.mm0" "$c/tree" "$c/bk.mm0"
sed '$i theorem sxy_open (ph: wff): $ ph -> ph $;' "$s/tab/claim.mm0" >"$c/x-claim.mm0"
"$lisp" elab/mm0-join.scm "$c/x-claim.mm0" "$c/x-claim.joined.mm0"
refuse x-claim "its own declarations are not a claim's" "$c/x-claim.joined.mm0" "$c/x-claim.mm0" "$PWD" "$c/bk.mm0"
# own NAME LINE: tab's claim with LINE before its last, refused as not a claim's
own() {
	sed "\$i $2" "$s/tab/claim.mm0" >"$c/$1.mm0"
	"$lisp" elab/mm0-join.scm "$c/$1.mm0" "$c/$1.joined.mm0"
	refuse "$1" "its own declarations are not a claim's" "$c/$1.joined.mm0" "$c/$1.mm0" "$PWD" "$c/bk.mm0"
}
own x-abbrev 'def sxy_X: class = $ sx_Z $;'
own x-abbrev-wff 'def sxy_W: wff = $ sxc_bkPrem sxy_L sxy_D $;'
own x-abbrev-args 'def sxy_A (A: class): class = $ A $;'
# sxy_premises at the defs, not the literals
sed '$s/^theorem sxy_premises: [$] sxc_bkPrem .* [$];$/theorem sxy_premises: $ sxc_bkPrem sxy_L sxy_D $;/' "$s/tab/claim.mm0" >"$c/x-defs.mm0"
grep -q '^theorem sxy_premises: [$] sxc_bkPrem sxy_L sxy_D [$];$' "$c/x-defs.mm0" || fail "check x-defs: unchanged"
"$lisp" elab/mm0-join.scm "$c/x-defs.mm0" "$c/x-defs.joined.mm0"
refuse x-defs 'sxy_premises names sxy_L or sxy_D' "$c/x-defs.joined.mm0" "$c/x-defs.mm0" "$PWD" "$c/bk.mm0"
# sxy_L without a value
sed 's/^def sxy_L: class = [$] .* [$];$/def sxy_L: class;/' "$s/tab/claim.mm0" >"$c/x-novalue.mm0"
grep -q '^def sxy_L: class;$' "$c/x-novalue.mm0" || fail "check x-novalue: unchanged"
"$lisp" elab/mm0-join.scm "$c/x-novalue.mm0" "$c/x-novalue.joined.mm0"
refuse x-novalue "its own declarations are not a claim's" "$c/x-novalue.joined.mm0" "$c/x-novalue.mm0" "$PWD" "$c/bk.mm0"
five='(sx_wordV (sx_B1 (sx_B0 (sx_B1 sx_Z))))'
[[ $args == *"$five"* ]] || fail "check: no entry value 5 in tab's term"
bk "${args/"$five"/(sx_wordV (sx_B0 (sx_B0 (sx_B1 sx_Z))))}" x-args.mm0
refuse x-args 'sxy_premises is not sxc_bkPrem' "$c/joined.mm0" "$s/tab/claim.mm0" "$PWD" "$c/x-args.mm0"
# untrue NAME REASON OLD NEW: tab's term with OLD replaced by NEW, a false premise bkprem refuses (exit 1) for REASON
untrue() {
	local term
	term=$(<"$s/tab.in")
	[[ $term == *"$3"* ]] || fail "bkprem $1: no $3 in tab's term"
	mkdir -- "$s/$1"
	printf '%s\n' "${term/"$3"/"$4"}" >"$s/$1/term.in"
	local status=0
	"$lisp" -I . cmd/bkprem.scm "$s/$1/term.in" "$s/$1" "$PWD" 2>"$s/$1/err" || status=$?
	((status == 1)) || fail "bkprem $1: exit $status, not 1"
	grep -qF -- "$2" "$s/$1/err" || { cat "$s/$1/err" >&2; fail "bkprem $1: not for $2"; }
	[[ ! -e $s/$1/claim.mm0 ]] || fail "bkprem $1: wrote a claim"
	echo "ok: bkprem $1 refused"
}
untrue entry-kind 'not of its parameter'"'"'s kind: hJ is false' '(old 1 (pair (codeV (vCode (CCons (C32 7) CNil)))' '(old 1 (pair (wordV 0)'
untrue entry-fewer 'the entry gives 1: hJ is false' '(pair (wordV 5) nil)' 'nil'
untrue entry-more 'the entry gives 3: hS is false (bk_dataOk wants exact counts)' '(pair (wordV 5) nil)' '(pair (wordV 5) (pair (wordV 5) nil))'
untrue cells-fewer 'fewer than 4 cells: hT is false' '(old 1 ' '(old 2 '
untrue cells-more 'more than 1 cells: hS is false (bk_dataOk wants exact counts)' '(old 1 ' '(old 0 '

# (d) the amd64 model against the CPU
limited_to 8G 3600 python3 -I "$t/cpu.py" "$lisp"

# (e) e2e NAME: yaircc.sh compiles NAME.yair with its theorem and the premises it proves, and the ELF exits 0
e2e() {
	cmd/yaircc.sh "$t/$1.yair" "$s/$1.elf" >"$s/$1.e2e.log" 2>&1 || { cat "$s/$1.e2e.log" >&2; fail "e2e $1: yaircc"; }
	grep -q '^yaircc: theorem: theorem sx_cmd_result: \$ p4c_compile_cv ' "$s/$1.e2e.log" || { cat "$s/$1.e2e.log" >&2; fail "e2e $1: no theorem"; }
	grep -q '^yaircc: premises proved: hL hD hJ hT hH, as sxy_premises: sxc_bkPrem L D ' "$s/$1.e2e.log" || { cat "$s/$1.e2e.log" >&2; fail "e2e $1: premises not proved"; }
	grep -q '^yaircc: source check proved: ' "$s/$1.e2e.log" || { cat "$s/$1.e2e.log" >&2; fail "e2e $1: source check not proved"; }
	local left
	left=$(sed -n '/^yaircc: premises left:$/,/^yaircc: wrote /p' "$s/$1.e2e.log" | grep '^  - ' || true)
	[[ $left == "  - hV: ir_valid "* && $left != *$'\n'* ]] || { cat "$s/$1.e2e.log" >&2; fail "e2e $1: not hV alone left"; }
	local status=0
	limited "$s/$1.elf" || status=$?
	(( status == 0 )) || fail "e2e $1: the ELF exited $status"
	echo "ok: e2e $1, the ELF exits 0"
}
if [[ ${1-} == --e2e ]]; then
	e2e hello
	e2e load
	e2e tab
	# a loop with a call by continuation, and a recursion with its stack in the memory and a code table
	e2e loop
	e2e rec
fi
echo OK
