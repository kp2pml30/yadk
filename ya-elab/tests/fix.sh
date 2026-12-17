#!/usr/bin/env bash
# `ya-prove fix` (ya-elab/fix):
# - tests/fix/source.scm, a library, becomes fixed.scm with report.expect as the report, with 1 and 3
#   jobs, with and without a cache; --check writes nothing and says check.expect; a second run finds
#   nothing
# - a program, line ends, a symbolic link, the file's mode, the limits, a file that changes meanwhile
# - what was fixed completely elaborates, and mm0-c accepts it
# Usage: fix.sh YA-LISP SCRATCH
set -euo pipefail
PATH=$(dirname "$(realpath "$1")"):$PATH
s=$2/fix
cd "$(dirname "$0")/../.."
elab=$PWD/ya-elab
t=$elab/tests/fix
mkdir -p "$s/tests/fix"
ln -s "$elab"/{core,mm0,out} "$s/"
ln -s "$elab/tests/steps" "$s/tests/"
cd "$s"
export YA_ELAB_CACHE=$s/cache

fail() {
	printf 'fix: %s\n' "$@" >&2
	exit 1
}

# fix CODE ARG...: the exit code is CODE; the report in fix.log
fix() {
	local want=$1 code=0
	shift
	bash "$elab/fix/fix.sh" "$@" >fix.log 2>&1 || code=$?
	[[ $code == "$want" ]] || fail "fix $*: exit $code, not $want" "$(<fix.log)"
}

# same EXPECTED FILE WHAT
same() { diff "$1" "$2" >&2 || fail "$3: $2 is not $1"; }

for jobs in 1 3; do
	for cold in --cold ''; do
		cp "$t/source.scm" tests/fix/source.scm
		YA_LISP_JOBS=$jobs fix 1 --check $cold tests/fix/source.scm
		same "$t/source.scm" tests/fix/source.scm 'after --check'
		same "$t/check.expect" fix.log "--check, $jobs jobs $cold"
		YA_LISP_JOBS=$jobs fix 1 $cold tests/fix/source.scm
		same "$t/report.expect" fix.log "$jobs jobs $cold"
		same "$t/fixed.scm" tests/fix/source.scm "$jobs jobs $cold"
	done
done
stat -c %i tests/fix/source.scm >before
fix 1 tests/fix/source.scm
same "$t/fixed.scm" tests/fix/source.scm 'the second run'
grep -q ': 0 edits, ' fix.log && [[ $(stat -c %i tests/fix/source.scm) == "$(<before)" ]] || fail 'the second run wrote' "$(<fix.log)"
echo "fix: $(grep -c ': wrote \|: removed ' "$t/report.expect") edits in a library and what stays, as pinned; --check writes nothing, a second run neither"

# program BODY: main.scm, a program with theorem x of a, b, h1: a and h2: a -> b
program() {
	printf '(import (core file) (core main) (prefix (tests steps logic) logic:))\n(define F (proof-file "tests/steps/logic.mm0"))\n(import-unit F logic:F)\n%s\n(define main (proof-main F))' "$1"
}
theorem='(theorem F x ((a b wff) (h1 #"a") (h2 #"a -> b")) #"b /\ a" (proof'
# accepted FILE: it elaborates, and mm0-c accepts the MMB
accepted() {
	ya-elab "$1" check --out out.mmb >accepted.log 2>&1 || fail "$1 is not proved:" "$(<accepted.log)"
	mm0-c out.mmb <tests/steps/logic.mm0 >accepted.log 2>&1 || fail "$1: mm0-c: exit $?" "$(<accepted.log)"
}

# the line ends stay, with or without one at the end, and so do the mode and a link
before="$theorem
		(h3 (ax_mp h2 h1)) (h4 _ (ax_an h1 h1)) # é
		(h5 #\"a /\\ a\" (ax_an h1 _))
		(ax_an (by search) (by assumption))))"
after="$theorem
		(h3 #\"b\" (ax_mp h2 h1)) (h4 #\"a /\\ a\" (ax_an h1 h1)) # é
		(h6 #\"a\" ?)
		(h5 #\"a /\\ a\" (ax_an h1 h6))
		(ax_an (by search :cert (h2 h1)) (by assumption))))"
mkdir real
ln -s "$s/tests" real/
for ends in unix dos; do
	program "$before" >real/main.scm
	program "$after" >want.scm
	[[ $ends == unix ]] || sed -i 's/$/\r/' real/main.scm want.scm
	chmod 640 real/main.scm
	ln -sfn real/main.scm main.scm
	for run in 1 2; do
		fix 1 main.scm
		cmp want.scm real/main.scm || fail "$ends, run $run: another text" "$(diff want.scm real/main.scm)" "$(<fix.log)"
	done
	[[ -L main.scm && $(stat -c %a real/main.scm) == 640 ]] || fail "$ends: the link or the mode is gone"
done
rm main.scm
echo 'fix: a program by a symbolic link, with LF and CRLF and no line end at the end, its mode kept'

# 2 sources, and what is fixed completely
program "$theorem (h3 (ax_mp h2 h1)) (ax_an (by search) h1)))" >main.scm
program "$theorem (ax_an (by search :cert (h2)) h1)))" >stale.scm
fix 1 --check main.scm stale.scm
fix 0 main.scm stale.scm
for file in main stale; do accepted $file.scm; done
fix 0 --check main.scm stale.scm
echo 'fix: 2 programs with nothing left are accepted by mm0-c'

# what is longer than the limit is not written, the rest is
program "$theorem (h3 (ax_mp h2 h1)) (h4 (! ax_1 a b)) (ax_an (by search) h1)))" >main.scm
program "$theorem (h3 #\"b\" (ax_mp h2 h1)) (h4 (! ax_1 a b)) (ax_an (by search) h1)))" >want.scm
fix 1 --limit 3 main.scm
cmp want.scm main.scm || fail 'the limit: another text' "$(<main.scm)"
grep -q '^main.scm:4: error\[syntax\] in x at h4: .* 11 characters, .*: state a smaller step$' fix.log &&
	grep -q '^main.scm:4: error\[uncertified\] in x at 1: .* 7 characters, .*: state a smaller step; the one found is :cert (h2 h1)$' fix.log ||
	fail 'the limit: another report' "$(<fix.log)"
echo 'fix: nothing longer than --limit is written'

# what is not fixed at all stays as it is
refused() {
	local code=$1 want=$2 sum
	shift 2
	sum=$(md5sum "${@: -1}")
	fix "$code" "$@"
	grep -qF -- "$want" fix.log || fail "fix $*: not: $want" "$(<fix.log)"
	[[ $(md5sum "${@: -1}") == "$sum" ]] || fail "fix $*: it wrote"
}
program "$theorem (h3 (ax_mp h2 h1)) (h3 (ax_an h1 h1)) h3)" >open.scm
refused 1 'open.scm:4:1: error[read]: an unclosed (' open.scm
program "(define x y) $theorem h1))" >crash.scm
refused 1 "What is 'y'?" crash.scm
printf '(define-library (a b) (export F) (begin))' >place.scm
refused 1 'library (a b) is not in the file of its name, a/b.scm' place.scm
echo '(define x 1)' >none.scm
refused 1 'no proofs to fix' none.scm
refused 2 'fix takes the proofs only, not the model' tests/steps/logic.mm0
refused 2 'usage: ya-prove fix' --limit x main.scm
program "$theorem (h3 (ax_an h1 h1)) (h3 (ax_an h1 h2)) (h1 h2) (ax_an (by search :cert (h2 h1)) h1)))" >clash.scm
refused 1 'h3 is a step already' clash.scm
program "$theorem (h3 (ax_an h1 h1)) # caf"$'\xe9'"
	(ax_an (by search) h1)))" >latin.scm
refused 1 'latin.scm:4:92: error[read]: a byte that is not UTF-8, inside a form' latin.scm
printf '\xef\xbb\xbf%s' "$(<main.scm)" >bom.scm
refused 1 'bom.scm:1:1: error[read]: a byte order mark' bom.scm
program "$theorem (ax_an (by search) h1)))" >linked.scm
ln linked.scm link.scm
refused 1 'linked.scm: nothing written, it has more than 1 hard link' linked.scm
[[ linked.scm -ef link.scm ]] || fail 'the hard link is gone'
echo 'fix: a source that does not load, has no proofs or clashing steps is left as it is'

# a theorem that another definition of F has, though the form of the first has the same text: the
# program, and a library that exports both
looks() { printf "(tactic F look (λ (goal ctx args cert) (if (eq? cert '%s) (values #f \"not %s\") (values 'h1 '%s))))" "$1" "$2" "$2"; }
made='(define-syntax made (syntax-rules () ((made f . parts) (theorem f . parts))))'
same='F same ((a wff) (h1 #"a")) #"a" (proof (by look :cert g)))'
units() {
	printf '(define F (unit "a"))\n(import-unit F logic:F)\n%s\n(theorem %s\n(define A F)\n%s\n%s\n(import-unit F logic:F)\n%s\n(made %s\n(theorem F more ((a wff) (h1 #"a")) #"a" (proof (by look)))' "$(looks f g)" "$same" "$made" "$1" "$(looks g f)" "$same"
}
{
	printf '(import (core file) (core main) (prefix (tests steps logic) logic:))\n'
	units '(define F (proof-file "tests/steps/logic.mm0"))'
	printf '\n(define main (proof-main F))'
} >again.scm
{
	printf '(define-library (two)\n(import (owl toplevel) (core file) (prefix (tests steps logic) logic:))\n(export F A)\n(begin\n'
	units '(define F (unit "b"))'
	printf '))'
} >two.scm
for file in again two; do
	sed 's/(proof (by look))/(proof (by look :cert f))/' $file.scm >want.scm
	for run in 1 2; do
		fix 1 $file.scm
		cmp want.scm $file.scm || fail "$file, run $run: another text" "$(diff want.scm $file.scm)"
		grep -q 'error\[stale\] in same at root: .*; not written: the file has no ' fix.log || fail "$file: same is not reported" "$(<fix.log)"
	done
done
program '(import-unit F A)' | sed '1s/$/\n(import (only (two) A))/' >useA.scm
accepted useA.scm
echo 'fix: a form whose theorem is not that of the last F is left as it is'

# a name of 2 theorems
program '(theorem F x ((a wff) (h1 #"a")) #"a" (proof (by search)))
(theorem F x ((a wff) (h1 #"a")) #"a" (proof (h2 _ h1) h2))' >twice.scm
refused 1 'error[uncertified] in x at root: ' twice.scm
grep -q 'error\[statement\] in x: duplicate' fix.log || fail 'the second x is not reported' "$(<fix.log)"

# the errors of the file, then those of the units it imports
printf '(define-library (u%s)\n(import (owl toplevel) (core file) (prefix (tests steps logic) logic:))\n(export F)\n(begin (define F (unit "u%s")) (import-unit F logic:F)\n(theorem F y%s ((a b wff)) #"a" (proof (ax_mp _ _)))\n\n\n\n\n(theorem F z%s ((a b wff)) #"a" (proof (ax_mp _ _)))))' 1 1 1 1 >u1.scm
sed 's/u1/u2/g; s/y1/y2/; s/z1/z2/' u1.scm >u2.scm
program '(import-unit F one:F) (import-unit F two:F)


(theorem F x ((a b wff)) #"a" (proof (ax_mp _ _)))' | sed '1s/$/ (import (prefix (u1) one:) (prefix (u2) two:))/' >main.scm
fix 1 main.scm
[[ $(sed -n 's/^\([^:]*\):\([0-9]*\): error.*/\1:\2/p' fix.log | sed 's|.*/||' | tr '\n' ' ') == 'main.scm:7 u1.scm:5 u1.scm:10 u2.scm:5 u2.scm:10 ' ]] || fail 'the order of the errors' "$(<fix.log)"
echo 'fix: the errors of a file come before those of its units, each file by line'

# a file that changes between reading and writing
(
	# shellcheck source=/dev/null
	source "$elab/fix/fix.sh"
	printf old >old; printf new >new; printf old >file
	replace file old new && [[ $(<file) == new ]] || fail 'replace: the file is not the new one'
	printf other >file
	! replace file old new && [[ $(<file) == other ]] || fail 'replace: what changed meanwhile is gone'
	[[ -z $(find . -maxdepth 1 -name '.file.fix.*') ]] || fail 'replace: a partial file is left'
)
echo 'fix: a file that changes meanwhile is not replaced'
