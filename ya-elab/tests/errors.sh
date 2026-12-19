#!/usr/bin/env bash
# What errors say and where (core/error.scm, core/main.scm, fix/read.scm):
# - the reports of names.scm are those of tests/errors/names.expect; accepted.scm has none, and
#   mm0-c accepts it
# - an error of a unit has the unit's file and line, also when a job elaborated it
# - a source that cannot be read is reported with the place and the form that is open
# Usage: errors.sh YA-LISP SCRATCH
set -euo pipefail
lisp=$(realpath "$1")
s=$2/errors
cd "$(dirname "$0")/../.."
elab=$PWD/ya-elab
t=$elab/tests/errors
mkdir -p "$s/t"
ln -s "$elab"/{core,mm0,out,tests} "$s/"
cp "$t"/*.scm "$s/"
cd "$s"

fail() {
	printf 'errors: %s\n' "$@" >&2
	exit 1
}

code=0
"$lisp" names.scm check >names.log 2>&1 || code=$?
[[ $code == 1 ]] || fail "names.scm: exit $code" "$(<names.log)"
diff "$t/names.expect" names.log >&2 || fail "the report differs from $t/names.expect"
for store in c ref; do
	"$lisp" accepted.scm check --store $store --out $store.mmb >accepted.log 2>&1 || fail 'accepted.scm:' "$(<accepted.log)"
done
cmp c.mmb ref.mmb || fail 'accepted.scm: the stores have other MMBs'
mm0-c c.mmb <"$elab/tests/steps/logic.mm0" >accepted.log 2>&1 || fail "accepted.scm: mm0-c: exit $?" "$(<accepted.log)"
echo "errors: $(grep -c 'error\[' names.log) reports as pinned; what is none of them is accepted by mm0-c"

printf '(define-library (t u)\n\t(import (owl toplevel) (core file) (prefix (tests steps logic) logic:))\n\t(export F)\n\t(begin
		(define F (unit "another name"))\n\t\t(import-unit F logic:F)
		(theorem F good ((a wff) (h #"a")) #"a" (quote h))
		(theorem F old ((a b wff) (h #"a")) #"b" (quote h))
		(theorem F steps ((a b wff) (h #"a")) #"b"\n\t\t\t(proof\n\t\t\t\t(h1 #"a" h)\n\t\t\t\t# 2 lines\n\t\t\t\t(h2 #"b"\n\t\t\t\t\th1)\n\t\t\t\t(by search)))
		%s))\n' '' >t/u.scm
printf '(import (core file) (core main) (prefix (t u) u:))\n(define F (proof-file "tests/steps/logic.mm0"))\n(import-unit F u:F)\n(define main (proof-main F))\n' >unit.scm
for jobs in 1 3; do
	code=0
	YA_LISP_JOBS=$jobs "$lisp" unit.scm check >unit.log 2>&1 || code=$?
	[[ $code == 1 && $(sed -n 's/^\(.*\): error\[\([a-z]*\)\] in \([a-z]*\) .*/\1 \2 \3/p' unit.log) == "./t/u.scm:8 unify old
./t/u.scm:13 unify steps
./t/u.scm:15 uncertified steps" ]] || fail "the errors of a unit, $jobs jobs: exit $code" "$(<unit.log)"
done
sed -i 's/(quote h))$/(quote h))(theorem F good ((a wff) (h #"a")) #"a" (quote h))/; s/^\t\t))$/\t\t(generate F (λ (env param) "no"))))/' t/u.scm
code=0
"$lisp" unit.scm check >unit.log 2>&1 || code=$?
[[ $code == 1 ]] && grep -q "^\./t/u.scm:7: error\[statement\] in good: " unit.log || fail "a name there twice in a unit: exit $code" "$(<unit.log)"
# generated defs mm0-c would refuse: a value over a variable its type does not list, 56 dummies
printf '(define-library (t g)\n\t(import (owl toplevel) (core file) (prefix (tests steps logic) logic:))\n\t(export F)\n\t(begin
		(define F (unit "g"))\n\t\t(import-unit F logic:F)
		(generate F (λ (env param) (list (list (quote local) DEF #f))))))\n' >t/g.scm
sed 's/(t u)/(t g)/' unit.scm >g.scm
for c in "deps|(quote (def d ((bound x nat ())) (wff ()) () (P x)))|the value depends on x" \
	"dummies|(list (quote def) (quote d) (quote ()) (quote (wff ())) (map (λ (i) (list (string->symbol (str \"y\" i)) (quote nat))) (iota 0 1 56)) (quote (P (zero))))|more than 55 bound variables"; do
	IFS='|' read -r name def part <<<"$c"
	sed -i "s|(list (quote local) .* #f)|(list (quote local) $def #f)|; s|DEF|$def|" t/g.scm
	code=0
	"$lisp" g.scm check >g.log 2>&1 || code=$?
	[[ $code == 1 ]] && grep -q "error\[statement\] in d: .*$part" g.log || fail "a generated def, $name: exit $code" "$(<g.log)"
done
# a unit of the program itself has no file that a command could name
printf '(define-library (inner)\n\t(import (owl toplevel) (core file) (prefix (tests steps logic) logic:))\n\t(export F)\n\t(begin
		(define F (unit "inner"))\n\t\t(import-unit F logic:F)\n\t\t(theorem F x ((a wff) (h #"a")) #"a" (proof (by search)))))\n' >inner.scm
sed 's/(t u)/(inner)/' unit.scm >>inner.scm
code=0
"$lisp" inner.scm check >unit.log 2>&1 || code=$?
[[ $code == 1 ]] && grep -q '^inner:0: error\[uncertified\] in x at root: ' unit.log && ! grep -q '^fix: ' unit.log || fail "a unit in the program: exit $code" "$(<unit.log)"
echo 'errors: those of a unit have its file and line, with 1 and 3 jobs'

# unreadable NAME WANT...: what is said of NAME.scm, standard input, has each line WANT
unreadable() {
	local name=$1 want code=0
	shift
	cat >"$name.scm"
	"$lisp" -I "$elab" "$elab/fix/syntax.scm" "${top:-$name.scm}" -- . >"$name.log" 2>&1 || code=$?
	[[ $code == 1 ]] || fail "$name: exit $code" "$(<"$name.log")"
	for want; do grep -qxF -- "$want" "$name.log" || fail "$name: not: $want" "$(<"$name.log")"; done
	(($(wc -l <"$name.log") == $#)) || fail "$name: other lines" "$(<"$name.log")"
}
unreadable missing 'missing.scm:2:1: error[read]: an unclosed (: (theorem F x ((a wff) (h #"a")) #"a"' \
	'missing.scm:4:3: by the indentation of line 5, this form lacks a ): (h1 #"a" h' <<'SCM'
(define F 1)
(theorem F x ((a wff) (h #"a")) #"a"
	(proof
		(h1 #"a" h
		h1))
(define G 1)
SCM
unreadable extra "extra.scm:4:5: error[read]: an unexpected ): ))" \
	"extra.scm:4:3: by its indentation this is in the form that starts in line 1, where line 3 has a ) too many: h1))" <<'SCM'
(theorem F x ((a wff) (h #"a")) #"a"
	(proof
		(h1 #"a" h)))
		h1))
(define G 1)
SCM
unreadable dot 'dot.scm:2:6: error[read]: a dot in a vector: . 2))' <<'SCM'
(define F
	#(1 . 2))
SCM
unreadable string 'string.scm:2:6: error[read]: an unclosed string or symbol: #"a h)' <<'SCM'
(define F
	(h1 #"a h)
	h1)
SCM
top=unit.scm unreadable t/u './t/u.scm:1:1: error[read]: an unclosed (: (define-library (t u)' <<<'(define-library (t u)'
echo 'errors: sources that cannot be read, with the place and what is open'
