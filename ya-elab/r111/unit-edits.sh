#!/usr/bin/env bash
# What an edit makes again (core/cache.scm), on a tree of 5 units and 2 libraries of helpers: a, b on
# a, c on b, d on a, b on r, whose ref of MM1's Lisp world c reads; b on the helpers h, on g.
# Each edit is made in a copy of the tree, on a copy of the cache the tree filled, checked with 1 and
# 3 jobs:
# - the units not from the cache are those named, no more and no fewer, also in a second run
# - the MMB is that of a run with no cache, as are the errors where a declaration fails
# Then runs on 1 cache in turn: edits made and taken back, options, and code that makes entries
# broken and repaired
# Last the same edits on a tree with proofs in steps and tactics (core/steps.scm): a, its tactics' unit
# k with a helper library n, l on both, o on l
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
cat >"$s/tree/t/g.scm" <<'SCM'
(define-library (t g) (import (owl toplevel)) (export axiom-1) (begin
	(define axiom-1 'ax1)))
SCM
cat >"$s/tree/t/h.scm" <<'SCM'
(define-library (t h) (import (owl toplevel) (only (t g) axiom-1)) (export step) (begin
	(define (step x) (list 'mp axiom-1 x))))
SCM
cat >"$s/tree/t/r.scm" <<'SCM'
(define-library (t r) (import (owl toplevel) (core file) (core mm1)) (export F seen) (begin
	(define F (unit "r"))
	(define seen (mm1-static-ref F 't/r:seen 0))))
SCM
cat >"$s/tree/t/b.scm" <<'SCM'
(define-library (t b) (import (owl toplevel) (core file) (core mm1) (prefix (t a) a:) (only (t h) step) (prefix (t r) r:)) (export F twice) (begin
	(define F (unit "b"))
	(import-unit F a:F)
	(import-unit F r:F)
	(define (once x) (step x))
	(define (twice x) (once (once x)))
	(define (tagged x) (let ((t (car x))) (cond ((eq? t 'F) 'F) (else t))))
	(def F tw ((a wff)) wff #"a -> a")
	(def F local pair ((a b wff)) wff #"a -> b")
	(infixl F pair #"~>" 24)
	(generate F (λ (env param)
		(list (list 'local '(theorem made ((reg x wff ()) (reg y wff ())) ((h x)) (im y x)) (if param '(mp ax1 h) '(wk h))))))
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
		(mm1-proof (tac-bind (mm1-get! seen) (λ (n) (tac-return (case n ((0) '(mp ax1 h)) ((1) '(wk h)) (else 'h)))))))))
SCM
cat >"$s/tree/t/d.scm" <<'SCM'
(define-library (t d) (import (owl toplevel) (core file) (prefix (t a) a:)) (export F) (begin
	(define F (unit "d"))
	(import-unit F a:F)
	(theorem F pub side ((a b wff) (h #"a")) #"b -> a" '(mp ax1 h))))
SCM
# a macro that gives what is in a quote, for the trees that import it
cat >"$s/tree/t/m.scm" <<'SCM'
(define-library (t m) (import (owl toplevel)) (export unquoted) (begin
	(define-syntax unquoted (syntax-rules (quote) ((_ (quote x)) x)))))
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

# fill TREE [UNITS]: $s/TREE, of UNITS, is the base of the edits to come, its cache filled
fill() {
	base=$s/$1
	check "$base" fill --cache "$base/cache" --cache-trace
	[[ $code == 0 && $(missed "$base/fill.log") == "${2:-abcdr}" ]] || fail "$1: not all made on no cache" "$(<"$base/fill.log")"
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

# same NAME RUN WANT EXIT: the last run, RUN of $s/NAME, exited with EXIT, made the units WANT again
# and gave what $s/NAME/plain did
same() {
	local d=$s/$1
	[[ $code == "$4" ]] || fail "$1: $2: exit $code" "$(<"$d/$2.log")"
	[[ $(missed "$d/$2.log") == "$3" ]] || fail "$1: $2: made '$(missed "$d/$2.log")' again, not '$3'" "$(<"$d/$2.log")"
	if [[ $4 == 0 ]]; then
		cmp "$d/plain.mmb" "$d/$2.mmb" || fail "$1: $2: another MMB than with no cache"
	else
		[[ ! -e $d/$2.mmb && -n $(errors "$d/plain.log") && $(errors "$d/plain.log") == "$(errors "$d/$2.log")" ]] ||
			fail "$1: $2: not the errors of a run with no cache" "$(errors "$d/plain.log")" "$(<"$d/$2.log")"
	fi
}

# plain NAME EXIT: $s/NAME run with no cache
plain() {
	YA_LISP_JOBS=1 check "$s/$1" plain
	[[ $code == "$2" ]] || fail "$1: no cache: exit $code" "$(<"$s/$1/plain.log")"
}

# edited NAME MISSED [AGAIN [CODE]]: $s/NAME on the base's cache has MISSED made again, then AGAIN
edited() {
	local d=$s/$1 exit=${4:-0} jobs
	plain "$1" "$exit"
	for jobs in 1 3; do
		cp -r "$base/cache" "$d/cache-$jobs"
		YA_LISP_JOBS=$jobs check "$d" "first-$jobs" --cache "$d/cache-$jobs" --cache-trace
		same "$1" "first-$jobs" "$2" "$exit"
		YA_LISP_JOBS=$jobs check "$d" "again-$jobs" --cache "$d/cache-$jobs" --cache-trace
		same "$1" "again-$jobs" "${3:-}" "$exit"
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
edit generator t/b.scm "s/(if param '(mp ax1 h) '(wk h))/(if param '(wk h) '(mp ax1 h))/"
edited generator bc
edit function t/b.scm "s/(define (once x) (step x))/(define (once x) (list 'mp 'ax1 x))/"
edited function bc
edit value t/b.scm "s/(define (twice x) (once (once x)))/(define (twice x) (once (list 'wk x)))/"
edited value bc
edit library t/h.scm "s/(list 'mp axiom-1 x)/(list 'wk x)/"
edited library bc
edit library-import t/g.scm "s/(define axiom-1 'ax1)/(define axiom-1 (car '(ax1)))/"
edited library-import bc
edit reordered t/b.scm '/local weaken/{h;d}; /local spare/G'
edited reordered bc
edit import t/b.scm 's/(only (t h) step)/& (only (owl string) string-append)/'
edited import bc
edit import-unit t/d.scm 's/(prefix (t a) a:)/& (prefix (only (t b) F) b:)/; s/^\t(import-unit F a:F)$/&\n\t(import-unit F b:F)/'
edited import-unit d
edit visible t/b.scm 's/local spare/pub spare/'
edit visible model.mm0 '/^theorem both/i theorem spare (a b: wff) (h: $ b $): $ a -> b $;'
edited visible bc
echo 'unit edits: a comment or a proof makes its unit again; a statement, definition, notation, option, generator, function, value, helper library, what one imports, order, import or visibility its importers too'

# what makes results is in every key, the program around it in none
for f in core/main core/model core/cache core/source core/imports core/place out/link; do
	edit "${f#*/}" "$f.scm" '$a # a comment'
	edited "${f#*/}" ''
done
for f in core/file core/conv core/elab core/steps core/job core/entry out/mmb mm0/parse; do
	edit "${f#*/}" "$f.scm" '$a # a comment'
	edited "${f#*/}" abcdr
done
echo 'unit edits: an edit of the driver, the load of the .mm0 or the linker makes no unit again, one of the elaborator, the jobs, the forms or the MMB compiler all'

# b's spare says less, so c's uses has no proof; a proof that fails, its importer's entry there
edit invalid t/b.scm '/spare/s/#"a -> b"/#"b -> b"/'
edited invalid bc c 1
edit broken t/b.scm "s/(once 'h)/'h/"
edited broken b b 1
# a fails, and b, on it, has c's uses fail
edit broken-both t/a.scm "/wk/s/'(mp ax1 h)/'h/"
edit broken-both t/b.scm '/spare/s/#"a -> b"/#"b -> b"/'
edited broken-both abc ac 1
echo 'unit edits: a proof that fails, or that a changed statement breaks, is reported on every run'

# the proof changes the ref c reads, to what gives it another proof, or none
world="(mm1-proof (tac-bind (mm1-set! r:seen N) (λ (_) (tac-return '(mp ax1 h)))))"
edit world t/b.scm "s/(once 'h)/${world/N/1}/"
edited world bc bc
! cmp -s "$s/world/plain.mmb" "$s/tree/fill.mmb" || fail "world: c's proof is the same"
edit world-breaks t/b.scm "s/(once 'h)/${world/N/2}/"
edited world-breaks bc bc 1
edit world-broken t/b.scm "s/(once 'h)/${world/N/2}/; s/'(weaken (weaken h h) (weaken h h))/'h/"
edited world-broken bc bc 1
[[ $(errors "$s/world-broken/plain.log" | wc -l) == 2 ]] || fail "world-broken: not b's error and c's"
edit world-on-broken t/b.scm "s/(once 'h)/${world/N/2}/"
edit world-on-broken t/a.scm "/wk/s/'(mp ax1 h)/'h/"
edited world-on-broken abc abc 1
echo 'unit edits: a proof that comes to change the Lisp world makes its importers again, also where another proof fails'

# where b shows more of F than its forms, its proofs count as what it shows
n=0
while IFS= read -r form; do
	n=$((n + 1))
	base=$s/tree
	edit "shows-$n" t/b.scm "s|^\\t(define (once x) (step x))\$|&\\n\\t$form|; s|(only (t h) step)|& (t m)|"
	[[ $form == *unquoted* ]] || sed -i 's| (t m)||' "$s/shows-$n/t/b.scm"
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
(define G ((λ (quote x) 'F) (λ (f) (get f 'decls \#f)) 0))
(define G (let ((quote (λ (f) (get f 'decls \#f)))) 'F))
(define G ((λ (quote x) 'a:F) (λ (f) (get f 'decls \#f)) 0))
(define G (let* ((a 1) (quote (λ (f) (get f 'decls \#f)))) 'F))
(define G (unquoted 'F))
FORMS
base=$s/tree
echo "unit edits: $n ways for a unit to take its F as a value make its proofs part of what importers see"

# edits in turn on 1 cache, each taken back: the units not on it are those never made as they are
mkdir "$s/turns" && cp -r "$base"/{core,mm0,out,t,model.mm0,top.scm,cache} "$s/turns/"
turn=0
# turn NAME MISSED [CODE]: the files t/ and model.mm0 of $s/NAME on the cache
turn() {
	turn=$((turn + 1))
	rm -r "$s/turns/t"
	cp -r "$s/$1"/{t,model.mm0} "$s/turns/"
	plain turns "${3:-0}"
	check "$s/turns" "turn-$turn" --cache "$s/turns/cache" --cache-trace
	same turns "turn-$turn" "$2" "${3:-0}"
}
turn proof b
turn tree ''
turn statement bc
turn proof ''
turn broken b 1
turn world bc
turn tree ''
turn proof-bottom a
turn world bc
turn invalid bc 1
turn visible bc
turn statement ''
turn tree ''
echo "unit edits: $turn edits in turn on 1 cache, each with the MMB or the errors of a run with no cache"

# options in turn on 1 cache, then again
mkdir "$s/options" && cp -r "$base"/{core,mm0,out,t,model.mm0,top.scm} "$s/options/"
for want in abcdr ''; do
	for args in '' '--param p' '--param q' '--fuel 50000' '--fuel 60000' '--store ref' '--store ref --param p'; do
		# shellcheck disable=SC2086
		YA_LISP_JOBS=1 check "$s/options" plain $args
		# shellcheck disable=SC2086
		check "$s/options" on --cache "$s/options/cache" --cache-trace $args
		same options on "$want" 0
		[[ $args != '--param p' ]] || cp "$s/options/on.mmb" "$s/options/param.mmb"
	done
done
! cmp -s "$s/options/param.mmb" "$base/fill.mmb" || fail "options: --param gives the same MMB"
echo 'unit edits: --param, --fuel and --store in turn on 1 cache, each its own entries'

# code that makes entries, broken and then repaired: on 1 cache the good code has none of the other's
# repaired NAME FILE SED MISSED: the tree with SED done in FILE fills a cache with a failure or
# another MMB; with FILE as it was, MISSED is made again
repaired() {
	local d=$s/repaired-$1
	edit "repaired-$1" "$2" "$3"
	check "$d" broken --cache "$d/cache"
	[[ $code != 0 ]] || ! cmp -s "$d/broken.mmb" "$base/fill.mmb" || fail "repaired-$1: the edit changes nothing"
	cp "$base/$2" "$d/$2"
	plain "repaired-$1" 0
	check "$d" good --cache "$d/cache" --cache-trace
	same "repaired-$1" good "$4" 0
}
repaired model core/model.scm 's/(let ((decls (flat-decls loaded cache)))/(let ((decls (reverse (cdr (reverse (flat-decls loaded cache))))))/' ''
repaired job core/job.scm "s/(jrun (fold /(jrun (fold (λ (run _) (put run 'param \"p\")) (fold /; s/empty result-options))/empty result-options) '(0)))/" abcdr
echo 'unit edits: entries of a broken load of the .mm0, or of broken jobs, are not those of the repaired code'

# proofs in steps, and tactics. The steps F and a:F are names in data: they show nothing of those
base=$s/tree
mkdir -p "$s/steps/t" && cp -r "$base"/{core,mm0,out} "$s/steps/" && cp "$base/t/a.scm" "$s/steps/t/"
sed '/^def tw/,$d' "$base/model.mm0" >"$s/steps/model.mm0"
cat >"$s/steps/t/n.scm" <<'SCM'
(define-library (t n) (import (owl toplevel)) (export find-stated) (begin
	(define (find-stated goal ctx) (find (λ (h) (equal? (cadr h) goal)) (get ctx 'hyps #f)))))
SCM
cat >"$s/steps/t/k.scm" <<'SCM'
(define-library (t k) (import (owl toplevel) (core file) (prefix (t a) a:) (only (t n) find-stated)) (export F) (begin
	(define F (unit "k"))
	(import-unit F a:F)
	(tactic F assumption (λ (goal ctx args cert)
		(let ((h (find-stated goal ctx))) (values (and h (car h)) #f))))
	(tactic F listed (λ (goal ctx args cert)
		(values (or cert 'h) (or cert 'h))))
	(theorem F id ((a wff) (h #"a")) #"a" '(mp (mp ax1 h) h))))
SCM
cat >"$s/steps/t/l.scm" <<'SCM'
(define-library (t l) (import (owl toplevel) (core file) (prefix (t a) a:) (prefix (t k) k:)) (export F) (begin
	(define F (unit "l"))
	(import-unit F a:F)
	(import-unit F k:F)
	(tactic F weaken (λ (goal ctx args cert) (values (list 'wk (car args)) #f)))
	(theorem F double ((a b wff) (h #"a")) #"b -> b -> a"
		(proof
			(F #"b -> a" (by weaken h))
			(a:F #"a" (by listed :cert h))
			(h2 #"b -> a" (by assumption))
			(by weaken h2)))))
SCM
cat >"$s/steps/t/o.scm" <<'SCM'
(define-library (t o) (import (owl toplevel) (core file) (prefix (t l) l:)) (export F) (begin
	(define F (unit "o"))
	(import-unit F l:F)
	(theorem F uses ((a b wff) (h #"a")) #"b -> b -> a" (proof (h2 #"b -> b -> a" (double h)) (by assumption)))))
SCM
printf '(import (core file) (core main) (prefix (t o) o:))\n(define P (proof-file "model.mm0"))\n(import-unit P o:F)\n(define main (proof-main P))\n' >"$s/steps/top.scm"
fill steps aklo
edit step-term t/l.scm 's/(F #"b -> a" (by weaken h))/(F #"b -> a" (mp ax1 (id h)))/'
edited step-term l
edit step-type t/l.scm 's/(a:F #"a" (by listed :cert h))/(a:F #"a -> a" (wk h))/'
edited step-type l
edit step-last t/l.scm 's/(by weaken h2)/(wk h2)/'
edited step-last l
edit certificate t/l.scm 's/:cert h)/:cert (id h))/'
edited certificate l
edit nested t/l.scm '/(proof$/,$d'
printf "\t\t'(wk (wk h)))))\n" >>"$s/nested/t/l.scm"
edited nested l
edit tactic t/l.scm "s/(list 'wk (car args))/(list 'mp 'ax1 (car args))/"
edited tactic lo
edit tactic-import t/k.scm "s/(values (or cert 'h) (or cert 'h))/(let ((c (or cert 'h))) (values c c))/"
edited tactic-import klo
edit tactic-library t/n.scm "s/(define (find-stated goal ctx) .*/(define (find-stated goal ctx) (find (λ (h) (equal? goal (cadr h))) (reverse (get ctx 'hyps #f))))))/"
edited tactic-library klo
edit tactic-new t/k.scm "s/^\t(tactic F listed/\t(tactic F more (λ (goal ctx args cert) (values #f #f)))\n&/"
edited tactic-new klo
edit certificate-stale t/l.scm 's/:cert h)/:cert (wk h))/'
edited certificate-stale l l 1
grep -q 'error\[stale\] in double at a:F: ' "$s/certificate-stale/plain.log" || fail 'certificate-stale: another error' "$(<"$s/certificate-stale/plain.log")"
edit certificate-missing t/l.scm 's/ :cert h)/)/'
edited certificate-missing l l 1
grep -q 'error\[uncertified\] in double at a:F: ' "$s/certificate-missing/plain.log" || fail 'certificate-missing: another error' "$(<"$s/certificate-missing/plain.log")"
edit tactic-broken t/k.scm 's/(values (and h (car h)) #f)/(values #f "broken")/'
edited tactic-broken klo lo 1
echo 'unit edits: a step, its type or a certificate makes its unit again, a tactic, what its code uses or a new one its importers too; a stale or missing certificate is reported on every run'

# a tactic that takes its F, or an imported one, as a value: the proofs are part of what importers see
n=0
while IFS= read -r form; do
	n=$((n + 1))
	base=$s/steps
	edit "tactic-shows-$n" t/l.scm "s|^\\t(tactic F weaken|\\t$form\\n&|"
	fill "tactic-shows-$n" aklo
	edit "tactic-shown-$n" t/l.scm 's/(by weaken h2)/(wk h2)/'
	edited "tactic-shown-$n" lo
done <<'FORMS'
(tactic F leak (λ (goal ctx args cert) (values #f (and (get F 'decls \#f) \#f))))
(tactic F leak (λ (goal ctx args cert) (values #f (and (get a:F 'decls \#f) \#f))))
(tactic F leak (let ((quote (λ (f) (get f 'decls \#f)))) (and 'F (λ (goal ctx args cert) (values \#f \#f)))))
FORMS
echo "unit edits: $n ways for a tactic's code to take an F make its unit's proofs part of what importers see"
