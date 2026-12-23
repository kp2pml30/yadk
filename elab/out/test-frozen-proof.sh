#!/usr/bin/env bash
# Proofs given as MMU (core mm1's frozen-proof) and the file of --out, in both formats:
# - :let of their own, with the names the writer gives its shared subproofs, names bound twice and
#   names of hypotheses, and a proof of 2^60 steps when its :let are expanded: mm0-rs and mm0-c accept
#   the MMU, and the MMB written directly is the one mm0-rs makes of it
# - malformed ones are an error that names the theorem, and no older file is left
# - a write that fails leaves no file, partial or older
#   elab/out/test-frozen-proof.sh    LISP, MM0_RS, MM0_C
set -euo pipefail
cd "$(dirname "$0")/../.."
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
ln -s "$PWD"/elab/{core,mm0,out} "$s/"

fail() {
	printf 'frozen proof: %s\n' "$@" >&2
	exit 1
}

cat >"$s/model.mm0" <<'MM0'
delimiter $ ( ) $;
strict provable sort wff;
term im (p q: wff): wff;
infixr im: $->$ prec 25;
axiom two (a b: wff): $ a $ > $ b $ > $ a -> b $;
axiom dup (a: wff): $ a -> a $ > $ a -> a $ > $ a -> a $;
MM0
# the theorem t of MM0 TEXT, with the frozen proof of DUMMIES PROOF, in NAME.scm
theorem() {
	{ cat "$s/model.mm0"; echo "theorem t (a b: wff): \$ a \$ > \$ b \$ > \$ $2 \$;"; } >"$s/$1.mm0"
	cat >"$s/$1.scm" <<SCM
(import (core file) (core main) (core mm1))
(define P (proof-file "$1.mm0"))
(delimiter P #"( )")
(sort P wff strict provable)
(term P im ((p q wff)) wff)
(infixr P im #"->" 25)
(axiom P two ((a b wff) (_ #"a") (_ #"b")) #"a -> b")
(axiom P dup ((a wff) (_ #"a -> a") (_ #"a -> a")) #"a -> a")
(theorem P pub t ((a b wff) (h #"a") (g #"b")) #"$2" (frozen-proof '$3 '$4))
(define main (proof-main P))
SCM
}

check() { timeout 60 "$LISP" "$s/$1.scm" check --out "$s/$1.$2" >"$s/$1.log" 2>&1; }

accepted() {
	local format
	theorem "$@"
	for format in mmu mmb; do check "$1" $format || fail "$1.$format:" "$(tail -n 3 "$s/$1.log")"; done
	timeout 1200 taskset -c 0 "$MM0_RS" compile -q "$s/$1.mmu" "$s/$1.rs.mmb" >"$s/$1.rs.log" 2>&1 || fail "$1: mm0-rs:" "$(tail -n 5 "$s/$1.rs.log")"
	for format in mmb rs.mmb; do
		"$MM0_C" "$s/$1.$format" <"$s/$1.mm0" >"$s/$1.c.log" 2>&1 || fail "$1.$format: mm0-c:" "$(tail -n 3 "$s/$1.c.log")"
		python3 -IB elab/strip-mmb.py "$s/$1.$format" "$s/$1.$format.s"
	done
	cmp "$s/$1.mmb.s" "$s/$1.rs.mmb.s" || fail "$1: the MMB is not that of the MMU"
}

aa='(two (a a) h h)' bb='(two (b b) g g)'
# the writer names the subproof used twice H1 too
accepted captured '(a -> a) -> (b -> b) -> a -> a' '()' \
	"(two ((im a a) (im (im b b) (im a a))) $aa (:let H1 $bb (two ((im b b) (im a a)) H1 $aa)))"
# H5 is used in a subproof that is shared, and so written before H5's :let
accepted escaped '((b -> b) -> b) -> (b -> b) -> b' '()' \
	"(:let H5 $bb (two ((im (im b b) b) (im (im b b) b)) (two ((im b b) b) H5 g) (two ((im b b) b) H5 g)))"
accepted rebound '(a -> a) -> b -> b' '()' "(:let H $aa (two ((im a a) (im b b)) H (:let H $bb H)))"
accepted hypothesis 'b -> b' '()' '(:let h g (two (b b) h h))'
accepted body 'a -> a' '()' "(:let H $aa H)"
deep="(:let L0 $aa " close=
for ((i = 1; i <= 60; i++)); do deep+="(:let L$i (dup (a) L$((i - 1)) L$((i - 1))) " close+=')'; done
accepted deep 'a -> a' '()' "$deep L60$close)"
(($(stat -c %s "$s/deep.mmb") < 4096)) || fail "deep: $(stat -c %s "$s/deep.mmb") bytes, its sharing is lost"
echo 'frozen proof: :let of their own are accepted in MMU and in MMB, the same bytes, shared as they were'

n=0
# malformed DUMMIES PROOF
malformed() {
	local format code
	n=$((n + 1))
	theorem "bad$n" 'a -> b' "$@"
	for format in mmu mmb; do
		echo stale >"$s/bad$n.$format"
		code=0
		check "bad$n" $format || code=$?
		[[ $code == 1 && ! -e $s/bad$n.$format ]] && grep -q 'error\[syntax\] in t' "$s/bad$n.log" || fail "malformed $*, .$format: exit $code" "$(tail -n 3 "$s/bad$n.log")"
	done
}
for p in '(two)' 5 '()' '(:conv a)' '(:conv a a . h)' '(two (a b) h . g)' '(two a h g)' '(two (a . b) h g)' \
	'(two ((im a . a) b) h g)' '(two (a 5) h g)' '(two (a b) h (two))' '((two) (a b) h g)' '(:let H h)' '(:let (H) h H)' \
	'(:let 5 h (two (a b) h g))' '(:conv (im a . b) a h)' '(:conv (im a b) (:sym . a) h)'; do
	malformed '()' "$p"
done
for ds in 5 '(x)' '((x))' '((x wff) . y)' '((5 wff))'; do malformed "$ds" '(two (a b) h g)'; done
echo "frozen proof: $n malformed ones are errors in their theorem, with no file left"

# a write over the limit returns an error where its signal is ignored; the output comes by a pipe, which has none
unwritten() {
	local blocks=$1 file=$2 code=0
	shift 2
	echo stale >"$file"
	(trap '' XFSZ && ulimit -f "$blocks" && exec "$@") 2>&1 | cat >"$s/write.log" || code=$?
	[[ $code == 1 && ! -e $file && ! -e $file.statements ]] && grep -q "cannot write $file$" "$s/write.log" || fail "a failed write of $file, $blocks blocks: exit $code" "$(tail -n 3 "$s/write.log")"
}
for blocks in 0 1; do
	for format in mmu mmb; do unwritten $blocks "$s/deep.$format" "$LISP" "$s/deep.scm" check --out "$s/deep.$format"; done
	check deep mmu
	unwritten $blocks "$s/deep.mmb" "$LISP" elab/mmu-mmb.scm "$s/deep.mmu" "$s/deep.mmb"
done
unwritten 0 "$s/deep.emit" "$LISP" "$s/body.scm" check --emit "$s/deep.emit"
echo 'frozen proof: a write that fails leaves no file'
