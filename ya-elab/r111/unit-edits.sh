#!/usr/bin/env bash
# What an edit makes again (core/cache.scm), on a tree of 4 units and 2 libraries of helpers: a, b on
# a, c on b, d on a, b on the helpers h and r, c on r. Each edit is made in a copy of the tree, on a
# copy of the cache the tree filled, checked with 1 and 3 jobs:
# - the units not from the cache are those named, no more and no fewer, also in a second run
# - the MMB is that of a run with no cache, as are the errors where a declaration fails
#   ya-elab/r111/unit-edits.sh LISP DIR
set -euo pipefail
lisp=$(realpath "$1")
s=$2
mkdir -p "$s/tree/t"
cp -r ya-elab/{core,mm0,out} "$s/tree/"

fail() {
	printf 'unit edits: %s\n' "$@" >&2
	exit 1
}

cat >"$s/tree/model.mm0" <<'MM0'
delimiter $ ( $ $ ) $;
strict provable sort wff;
term im (p q: wff): wff;
infixr im: $->$ prec 25;
axiom ax1 (a b: wff): $ a -> b -> a $;
axiom mp (a b: wff): $ a -> b $ > $ a $ > $ b $;
theorem wk (a b: wff) (h: $ a $): $ b -> a $;
def tw (a: wff): wff = $ a -> a $;
theorem both (a: wff) (h: $ a $): $ (a -> a) -> a -> a $;
theorem last (a b: wff) (h: $ a $): $ b -> b -> a $;
theorem side (a b: wff) (h: $ a $): $ b -> a $;
MM0
cat >"$s/tree/t/a.scm" <<'SCM'
(define-library (t a) (import (owl toplevel) (core file)) (export F) (begin
	(define F (unit "a"))
	(delimiter F #"(" #")")
	(sort F wff strict provable)
	(term F im ((p q wff)) wff)
	(infixr F im #"->" 25)
	(axiom F ax1 ((a b wff)) #"a -> b -> a")
	(axiom F mp ((a b wff) (h1 #"a -> b") (h2 #"a")) #"b")
	(theorem F pub wk ((a b wff) (h #"a")) #"b -> a" '(mp ax1 h))))
SCM
cat >"$s/tree/t/h.scm" <<'SCM'
(define-library (t h) (import (owl toplevel)) (export step) (begin
	(define (step x) (list 'mp 'ax1 x))))
SCM
# a ref of MM1's Lisp world
cat >"$s/tree/t/r.scm" <<'SCM'
(define-library (t r) (import (owl toplevel) (core mm1)) (export seen) (begin
	(define seen (mm1-static-ref (put empty 'name "r") 't/r:seen 0))))
SCM
cat >"$s/tree/t/b.scm" <<'SCM'
(define-library (t b) (import (owl toplevel) (core file) (core mm1) (prefix (t a) a:) (only (t h) step) (only (t r) seen)) (export F twice) (begin
	(define F (unit "b"))
	(import-unit F a:F)
	(define (once x) (step x))
	(define (twice x) (once (once x)))
	(def F tw ((a wff)) wff #"a -> a")
	(def F local pair ((a b wff)) wff #"a -> b")
	(infixl F pair #"~>" 24)
	(theorem F local weaken ((a b wff) (_ #"a") (h #"b")) #"a -> b" '(mp ax1 h))
	(theorem F local spare ((a b wff) (h #"b")) #"a -> b" (once 'h))
	(theorem F pub both ((a wff) (h #"a")) #"(a -> a) -> a -> a" '(weaken (weaken h h) (weaken h h)))))
SCM
cat >"$s/tree/t/c.scm" <<'SCM'
(define-library (t c) (import (owl toplevel) (core file) (core mm1) (prefix (t b) b:) (only (t r) seen)) (export F) (begin
	(define F (unit "c"))
	(import-unit F b:F)
	(theorem F pub last ((a b wff) (h #"a")) #"b -> b -> a" (b:twice 'h))
	(theorem F local uses ((a b wff) (h #"b")) #"a -> b" '(spare h))
	(theorem F local reads ((a b wff) (h #"b")) #"a -> b"
		(mm1-proof (tac-bind (mm1-get! seen) (λ (n) (tac-return (if (= n 0) '(mp ax1 h) '(wk h)))))))))
SCM
cat >"$s/tree/t/d.scm" <<'SCM'
(define-library (t d) (import (owl toplevel) (core file) (prefix (t a) a:)) (export F) (begin
	(define F (unit "d"))
	(import-unit F a:F)
	(theorem F pub side ((a b wff) (h #"a")) #"b -> a" '(mp ax1 h))))
SCM
printf '(import (core file) (core main) (prefix (t c) c:) (prefix (t d) d:))\n(define P (proof-file "model.mm0"))\n(import-unit P c:F)\n(import-unit P d:F)\n(define main (proof-main P))\n' >"$s/tree/top.scm"

# check DIR NAME [ARG]...: DIR's check, its output in DIR/NAME.log, its exit code in $code
check() {
	local d=$1 name=$2
	shift 2
	code=0
	"$lisp" "$d/top.scm" check --out "$d/$name.mmb" "$@" >"$d/$name.log" 2>&1 || code=$?
}

# missed LOG: the units of it not from the cache
missed() { awk '$1 == "cache-unit" && $4 == "miss" { print $2 }' "$1" | sort | tr -d '\n'; }

# the errors in LOG
errors() { grep 'error\[' "$1" || :; }

# fill TREE: $s/TREE is the base of the edits to come, its cache filled
fill() {
	base=$s/$1
	check "$base" fill --cache "$base/cache" --cache-trace
	[[ $code == 0 && $(missed "$base/fill.log") == abcd ]] || fail "$1: not all made on no cache" "$(<"$base/fill.log")"
	check "$base" warm --cache "$base/cache" --cache-trace
	[[ $code == 0 && -z $(missed "$base/warm.log") ]] || fail "$1: not all from its cache" "$(<"$base/warm.log")"
	cmp "$base/fill.mmb" "$base/warm.mmb" || fail "$1: another MMB on its cache"
}

# edit NAME FILE SED: the tree $s/NAME, first a copy of the base, with SED done in FILE
edit() {
	[[ -d $s/$1 ]] || { mkdir "$s/$1" && cp -r "$base"/{core,mm0,out,t,model.mm0,top.scm} "$s/$1/"; }
	sed -i "$3" "$s/$1/$2"
	! cmp -s "$s/$1/$2" "$base/$2" || fail "$1: $2 was not changed"
}

# edited NAME MISSED [AGAIN [CODE]]: $s/NAME on the base's cache has MISSED made again, then AGAIN
edited() {
	local d=$s/$1 exit=${4:-0} jobs want run
	YA_LISP_JOBS=1 check "$d" plain
	[[ $code == "$exit" ]] || fail "$1: no cache: exit $code" "$(<"$d/plain.log")"
	for jobs in 1 3; do
		cp -r "$base/cache" "$d/cache-$jobs"
		for run in first again; do
			want=$2
			[[ $run == first ]] || want=${3:-}
			YA_LISP_JOBS=$jobs check "$d" "$run-$jobs" --cache "$d/cache-$jobs" --cache-trace
			[[ $code == "$exit" ]] || fail "$1: $jobs jobs, $run: exit $code" "$(<"$d/$run-$jobs.log")"
			[[ $(missed "$d/$run-$jobs.log") == "$want" ]] ||
				fail "$1: $jobs jobs, $run: made '$(missed "$d/$run-$jobs.log")' again, not '$want'" "$(<"$d/$run-$jobs.log")"
			if [[ $exit == 0 ]]; then
				cmp "$d/plain.mmb" "$d/$run-$jobs.mmb" || fail "$1: $jobs jobs, $run: another MMB than with no cache"
			else
				[[ ! -e $d/$run-$jobs.mmb && -n $(errors "$d/plain.log") && $(errors "$d/plain.log") == "$(errors "$d/$run-$jobs.log")" ]] ||
					fail "$1: $jobs jobs, $run: not the errors of a run with no cache" "$(<"$d/$run-$jobs.log")"
			fi
		done
	done
}

fill tree
edit comment t/a.scm '1i # a comment'
edited comment a
edit proof-bottom t/a.scm "/wk/s/'(mp ax1 h)/'(mp ax1 (mp (mp ax1 h) h))/"
edited proof-bottom a
edit proof t/b.scm "s/'(weaken (weaken h h) (weaken h h))/'(mp ax1 (mp ax1 h))/"
edited proof b
edit proof-code t/b.scm "s/(once 'h)/(step 'h)/"
edited proof-code b
edit statement t/b.scm 's/spare ((a b wff)/spare ((b a wff)/'
edited statement bc
edit definition t/b.scm '/pair/s/#"a -> b"/#"b -> a"/'
edited definition bc
edit notation t/b.scm 's/#"~>" 24/#"~>" 23/'
edited notation bc
edit notation-bottom t/a.scm 's/im #"->" 25/im #"->" 26/'
edited notation-bottom abcd
edit option t/b.scm 's/^\t(import-unit F a:F)$/&\n\t(set-option F fuel 100000)/'
edited option bc
edit function t/b.scm "s/(define (once x) (step x))/(define (once x) (list 'mp 'ax1 x))/"
edited function bc
edit value t/b.scm "s/(define (twice x) (once (once x)))/(define (twice x) (once (list 'wk x)))/"
edited value bc
edit library t/h.scm "s/(list 'mp 'ax1 x)/(list 'wk x)/"
edited library bc
edit reordered t/b.scm '/local weaken/{h;d}; /local spare/G'
edited reordered bc
edit import t/b.scm 's/(only (t r) seen)/& (only (owl string) string-append)/'
edited import bc
edit import-unit t/d.scm 's/(prefix (t a) a:)/& (prefix (only (t b) F) b:)/; s/^\t(import-unit F a:F)$/&\n\t(import-unit F b:F)/'
edited import-unit d
edit visible t/b.scm 's/local spare/pub spare/'
edit visible model.mm0 '/^theorem both/i theorem spare (a b: wff) (h: $ b $): $ a -> b $;'
edited visible bc
echo 'unit edits: a comment or a proof makes its unit again; a statement, definition, notation, option, function, value, helper library, order, import or visibility its importers too'

# what makes results is in every key, the program around it in none
for f in core/main core/cache core/source core/imports out/link; do
	edit "${f#*/}" "$f.scm" '$a # a comment'
	edited "${f#*/}" ''
done
for f in core/file core/conv core/elab out/mmb mm0/parse; do
	edit "${f#*/}" "$f.scm" '$a # a comment'
	edited "${f#*/}" abcd
done
echo 'unit edits: an edit of the driver or the linker makes no unit again, one of the elaborator, the forms or the MMB compiler all'

# b's spare says less, so c's uses has no proof; a proof that fails, its importer's entry there
edit invalid t/b.scm '/spare/s/#"a -> b"/#"b -> b"/'
edited invalid bc c 1
edit broken t/b.scm "s/(once 'h)/'h/"
edited broken b b 1
echo 'unit edits: a proof that fails, or that a changed statement breaks, is reported on every run'

# the proof changes the ref c reads
edit world t/b.scm "s/(once 'h)/(mm1-proof (tac-bind (mm1-set! seen 1) (λ (_) (tac-return '(mp ax1 h)))))/"
edited world bc bc
echo 'unit edits: a proof that comes to change the Lisp world makes its importers again'

# where b shows more of F than its forms, its proofs count as what it shows
n=0
while IFS= read -r form; do
	n=$((n + 1))
	base=$s/tree
	edit "shows-$n" t/b.scm "s|^\\t(define (once x) (step x))\$|&\\n\\t$form|"
	fill "shows-$n"
	edit "shown-$n" t/b.scm "s/'(weaken (weaken h h) (weaken h h))/'(mp ax1 (mp ax1 h))/"
	edited "shown-$n" bc
done <<'FORMS'
(define G F)
(define G (list a:F))
(define G `(x ,(get F 'name \#f)))
(define-values (G) (values F))
(define G (vector F))
(define-syntax keep (syntax-rules () ((_ x) 'x)))
(define (G) F)
(define (quasiquote x) x)\n\t(define G `F)
FORMS
echo "unit edits: $n ways for a unit to take its F as a value make its proofs part of what importers see"
