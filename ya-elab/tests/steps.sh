#!/usr/bin/env bash
# The proof form (issue #7, I7.2; core/steps.scm):
# - steps-unit.scm on both stores, with 1 and 3 jobs, with and without a cache, to MMB and MMU: the
#   same bytes, which mm0-c accepts, and the --emit proofs of jobs with 1 and 3 those of a run that
#   elaborates its units itself; steps-bad.scm's reports in both formats, as tests/steps/*.expect
#   pins them
# - theorems in steps are the same MMB and MMU as with the nested terms; 60 steps that each use the
#   one before twice stay small, as do 200 doublings in 1 term and 60 Fibonacci haves, in every mode;
#   --profile times units; a negative control for a unit's theorem
# - tactics are in scope as declarations are, each name once; a proof whose tactic has no certificate
#   writes nothing and is reported again from the cache, as the certificate reported makes it pass
# Usage: steps.sh YA-LISP SCRATCH
set -euo pipefail
lisp=$(realpath "$1")
s=$2/steps
cd "$(dirname "$0")/../.."
model=ya-elab/tests/steps/logic.mm0
mkdir -p "$s/tree/t"
ln -s "$PWD"/ya-elab/{core,mm0,out,tests} "$s/tree/"

fail() {
	printf 'steps: %s\n' "$@" >&2
	exit 1
}

# check FILE NAME [ARG]...: FILE's check, its output in NAME.log, its exit code in $code
check() {
	local file=$1 name=$2
	shift 2
	code=0
	timeout "${limit:-600}" "$lisp" "$file" check "$@" >"$s/$name.log" 2>&1 || code=$?
}

# good FILE NAME: FILE elaborates in every mode to the same output, NAME.mmb and NAME.mmu
good() {
	local format store jobs run
	for format in mmb mmu; do
		check "$1" "$2" --out "$s/$2.$format"
		[[ $code == 0 ]] || fail "$2: $format: exit $code" "$(<"$s/$2.log")"
		for store in c ref; do
			for jobs in 1 3; do
				for run in none cold warm; do
					opts=(--store $store --out "$s/again.$format")
					[[ $run == none ]] || opts+=(--cache "$s/cache-$2-$format-$store-$jobs")
					YA_LISP_JOBS=$jobs check "$1" again "${opts[@]}"
					[[ $code == 0 ]] && cmp "$s/$2.$format" "$s/again.$format" ||
						fail "$2: $format, store $store, $jobs jobs, cache $run: exit $code or another output" "$(<"$s/again.log")"
				done
				! grep -q '^cache: 0 hits' "$s/again.log" || fail "$2: no hits on the second run" "$(<"$s/again.log")"
			done
		done
	done
	# jobs keep their outcomes' proofs for --emit alone: the same lines, one for each theorem, as a
	# run with --profile and 1 job, which elaborates the units itself
	YA_LISP_JOBS=1 check "$1" emit --emit "$s/$2.proofs" --profile
	[[ $code == 0 && $(wc -l <"$s/$2.proofs") == $(sed -n 's/.*: \([0-9]*\) theorems elaborated.*/\1/p' "$s/emit.log") ]] ||
		fail "$2: --emit with --profile: exit $code or not a line for each theorem" "$(<"$s/emit.log")"
	for jobs in 1 3; do
		YA_LISP_JOBS=$jobs check "$1" emit --emit "$s/again.proofs"
		[[ $code == 0 ]] && cmp "$s/$2.proofs" "$s/again.proofs" || fail "$2: --emit, $jobs jobs: exit $code or other proofs" "$(<"$s/emit.log")"
	done
	"$lisp" ya-elab/mmu-mmb.scm "$s/$2.mmu" "$s/again.mmb" >"$s/again.log" 2>&1 && cmp "$s/$2.mmb" "$s/again.mmb" || fail "$2: the MMU is not the MMB" "$(<"$s/again.log")"
	mm0-c "$s/$2.mmb" <$model >"$s/again.log" 2>&1 || fail "$2: mm0-c exit $?" "$(<"$s/again.log")"
}

good ya-elab/steps-unit.scm unit
for mode in line sexp; do
	for store in c ref; do
		check ya-elab/steps-bad.scm "$mode" --store $store --errors "$mode"
		[[ $code == 1 ]] || fail "$mode: exit $code" "$(<"$s/$mode.log")"
		diff ya-elab/tests/steps/$mode.expect "$s/$mode.log" >&2 || fail "$mode, store $store: the report differs from tests/steps/$mode.expect"
	done
done
echo "steps: $(sed -n 's/.*: \([0-9]*\) theorems elaborated.*/\1/p' "$s/unit.log") theorems, the same on both stores, 1 and 3 jobs and a cache, accepted by mm0-c; $(grep -c 'error\[' ya-elab/tests/steps/line.expect) errors as pinned in both formats"

# 1 theorem alone, its variants, and a negative control, which has the good proof for a failed one
unit=ya-elab/steps-unit.scm
check $unit only --only tactics
[[ $code == 0 ]] && grep -q ': 1 theorems elaborated and replay-checked, 0 errors;' "$s/only.log" || fail "--only: exit $code" "$(<"$s/only.log")"
check ya-elab/steps-bad.scm only-bad --only isolated
[[ $code == 1 ]] && diff <(grep ' in isolated at ' ya-elab/tests/steps/line.expect) <(grep 'error\[' "$s/only-bad.log") >&2 || fail "--only isolated: exit $code"
check $unit variants --variants ya-elab/tests/steps/broken.sexp
[[ $code == 0 ]] && grep -qx 'variants: 5 broken proofs, 0 not rejected as expected' "$s/variants.log" || fail "--variants: exit $code" "$(<"$s/variants.log")"
sed 's/(by conj h3 h1)/(by conj h1 h3)/' $unit >"$s/tree/control.scm"
! cmp -s $unit "$s/tree/control.scm" || fail 'the control is steps-unit.scm as it is'
check "$s/tree/control.scm" control --negative-control "$s/unit.mmu" --out "$s/control.mmu"
[[ $code == 1 ]] && grep -q ': a negative control, 1 failed theorems with the proofs of ' "$s/control.log" && cmp "$s/unit.mmu" "$s/control.mmu" ||
	fail "--negative-control: exit $code" "$(<"$s/control.log")"
echo 'steps: --only, 5 --variants and a --negative-control'

# program NAME UNIT...: the program NAME.scm of the units t/UNIT.scm
program() {
	local name=$1 u
	shift
	{
		printf '(import (core file) (core main)'
		printf ' (prefix (t %s) %s:)' $(for u; do echo "$u" "$u"; done)
		printf ')\n(define P (proof-file "tests/steps/logic.mm0"))\n'
		printf '(import-unit P %s:F)\n' "$@"
		printf '(define main (proof-main P))\n'
	} >"$s/tree/$name.scm"
}
# unit NAME IMPORTS FORMS: the unit t/NAME.scm, on the logic and the units t/IMPORT
unit() {
	local u
	{
		printf '(define-library (t %s) (import (owl toplevel) (core file) (prefix (tests steps logic) logic:)' "$1"
		for u in $2; do printf ' (prefix (t %s) %s:)' "$u" "$u"; done
		printf ') (export F) (begin\n(define F (unit "%s"))\n(import-unit F logic:F)\n' "$1"
		for u in $2; do printf '(import-unit F %s:F)\n' "$u"; done
		printf '%s))\n' "$3"
	} >"$s/tree/t/$1.scm"
}

unit nested '' "
(theorem F mpd ((a b c wff) (h1 #\"a -> b\") (h2 #\"a -> b -> c\")) #\"a -> c\" '(ax_2 h2 h1))
(theorem F id ((a wff)) #\"a -> a\" '(mpd (! ax_1 _ a) ax_1))
(theorem F twice ((a b c wff) (h1 #\"a\") (h2 #\"a -> b\") (h3 #\"a -> b -> c\")) #\"(c /\\ b) /\\ b\"
	'(ax_an (ax_an (ax_mp (mpd h2 h3) h1) (ax_mp h2 h1)) (ax_mp h2 h1)))
(theorem F quantified ((a wff) (h #\"a\")) #\"a\" '(ax_inst (! ax_gen y _ (ax_mp ax_1 h))))
(theorem F folded ((a wff) (h #\"both a\")) #\"a /\\ a\" '(ax_mp id h))"
unit stepped '' "
(theorem F mpd ((a b c wff) (h1 #\"a -> b\") (h2 #\"a -> b -> c\")) #\"a -> c\" (proof (h3 #\"(a -> b) -> a -> c\" (ax_2 h2)) (h3 h1)))
(theorem F id ((a wff)) #\"a -> a\" (proof (h1 (! ax_1 a a)) (h2 #\"a -> (a -> a) -> a\" ax_1) (mpd h1 h2)))
(theorem F twice ((a b c wff) (h1 #\"a\") (h2 #\"a -> b\") (h3 #\"a -> b -> c\")) #\"(c /\\ b) /\\ b\"
	(proof (h4 #\"b\" (ax_mp h2 h1)) (h5 (mpd h2 h3)) (h6 #\"c\" (by search :cert (h3 h1 h2 h1))) (h7 #\"c\" (ax_mp h5 h1)) (h8 #\"c /\\ b\" (by conj h7 h4)) (by conj h8 h4)))
(theorem F quantified ((a wff) (h #\"a\")) #\"a\" (proof (h2 #\"P y -> a\" (ax_mp ax_1 h)) (h3 #\"al y (P y -> a)\" (ax_gen h2)) (ax_inst h3)))
(theorem F folded ((a wff) (h #\"both a\")) #\"a /\\ a\" (proof (h2 #\"a /\\ a -> a /\\ a\" id) (ax_mp h2 h)))"
for name in nested stepped; do
	program $name $name
	good "$s/tree/$name.scm" $name
done
for format in mmb mmu; do cmp "$s/nested.$format" "$s/stepped.$format" || fail "steps are another $format than nested terms"; done
echo 'steps: 5 theorems in steps and as nested terms are the same MMB and MMU'
# --profile with 1 job and no cache times the units, which no job does
YA_LISP_JOBS=1 check "$s/tree/nested.scm" profile --profile
[[ $code == 0 ]] && grep -q '^profile: unit nested ' "$s/profile.log" || fail "--profile: exit $code or no time of unit nested" "$(<"$s/profile.log")"
# a negative control for a theorem of a unit, which the run elaborates itself, next to a unit a job
# elaborates, whose outcomes have no proofs
unit kept '' "(theorem F kept ((a wff) (h #\"a\")) #\"a\" '(ax_mp (ax_mp ax_1 h) h))"
program pair nested kept
check "$s/tree/pair.scm" pair --out "$s/pair.mmu"
[[ $code == 0 ]] || fail "pair: exit $code" "$(<"$s/pair.log")"
sed -i 's/(ax_2 h2 h1)/(ax_2 h1 h2)/' "$s/tree/t/nested.scm"
for jobs in 1 3; do
	YA_LISP_JOBS=$jobs check "$s/tree/pair.scm" control --negative-control "$s/pair.mmu" --out "$s/control.mmu"
	[[ $code == 1 ]] && grep -q ': a negative control, 1 failed theorems with the proofs of ' "$s/control.log" && cmp "$s/pair.mmu" "$s/control.mmu" ||
		fail "--negative-control in a unit, $jobs jobs: exit $code or other bytes" "$(<"$s/control.log")"
done
echo 'steps: a negative control for a theorem of a unit, next to a unit of a job'

steps=
for i in {1..60}; do steps+="(h$i #\"a\" (dup h$((i - 1)) h$((i - 1))))"; done
unit doubled '' "
(theorem F dup ((a wff) (h1 #\"a\") (h2 #\"a\")) #\"a\" '(ax_mp (ax_mp ax_1 h1) h2))
(theorem F doubled ((a wff) (h0 #\"a\")) #\"a\" (proof $steps h60))"
program doubled doubled
good "$s/tree/doubled.scm" doubled
size=$(stat -c %s "$s/doubled.mmb")
((size < 4096)) || fail "60 doubling steps are an MMB of $size bytes"
echo "steps: 60 doubling steps are an MMB of $size bytes"
# the same as 1 term whose parts are used again (eq?), 2^200 as a tree: refine, extract, replay and
# the writers take each part once
unit shared '' "
(theorem F dup ((a wff) (h1 #\"a\") (h2 #\"a\")) #\"a\" '(ax_mp (ax_mp ax_1 h1) h2))
(define (doubling k p) (if (= k 0) p (doubling (- k 1) (list 'dup p p))))
(theorem F doubled ((a wff) (h0 #\"a\")) #\"a\" (doubling 200 'h0))"
# and as 60 haves, each proved from the 2 before it, reached by paths of other haves: extract walks
# each have's proof once. Each check takes a second, and a part taken once per use, 2^200 or
# fib(60) of them, would never end: the limit of 60 s and the unification steps are the bound
haves=" (have 'h1 \"a\" (refine '(dup h0 h0)))"
for i in {2..60}; do haves+=" (have 'h$i \"a\" (refine '(dup h$((i - 1)) h$((i - 2)))))"; done
unit haved '' "
(theorem F dup ((a wff) (h1 #\"a\") (h2 #\"a\")) #\"a\" '(ax_mp (ax_mp ax_1 h1) h2))
(theorem F haved ((a wff) (h0 #\"a\")) #\"a\" (tac-then$haves (refine '(dup h60 h59))))"
for name in shared haved; do
	program $name $name
	limit=60 good "$s/tree/$name.scm" $name
	grep -q '; [0-9]\{1,3\} unification steps$' "$s/$name.log" || fail "$name: not linear" "$(<"$s/$name.log")"
done
echo "steps: 200 doublings in 1 term and 60 Fibonacci haves are MMBs of $(stat -c %s "$s/shared.mmb") and $(stat -c %s "$s/haved.mmb") bytes, on both stores, 1 and 3 jobs, a cache and --emit"

# tactics. error NAME WANT: the program fails with a line that has WANT
error() {
	check "$s/tree/$1.scm" "$1"
	[[ $code == 1 ]] && grep -qF -- "$2" "$s/$1.log" || fail "$1: exit $code, not: $2" "$(<"$s/$1.log")"
}
own='(tactic F own (λ (goal ctx args cert) (values (quote h) #f)))'
use='(theorem F NAME ((a wff) (h #"a")) #"a" (proof (by own)))'
unit one '' "$own
${use/NAME/one_use}"
unit other '' "$own"
unit left one "${use/NAME/left_use}"
unit right one "${use/NAME/right_use}"
unit diamond 'left right' "${use/NAME/diamond_use}"
program diamond diamond
good "$s/tree/diamond.scm" diamond
unit apart '' "${use/NAME/apart_use}"
program apart one apart
error apart 'error[unknown] in apart_use at root: unknown tactic own'
unit both 'one other' ''
program both both
error both 'an import: duplicate: tactic own is of one and of other'
unit again one "$own"
program again again
error again 'error[statement] in own: a tactic of this name is there already, of one'
unit value '' '(tactic F own (quote h))'
program value value
error value 'error[syntax] in own: a tactic is a procedure'
# a program's own tactic, then an import with one of its name
{
	printf '(import (core file) (core main) (prefix (tests steps logic) logic:) (prefix (t one) one:))\n'
	printf '(define F (proof-file "tests/steps/logic.mm0"))\n%s\n(import-unit F one:F)\n(define main (proof-main F))\n' "$own"
} >"$s/tree/late.scm"
error late 'an import: duplicate: tactic own is of the program and of one'
echo 'steps: tactics come with the units imported, each name of 1 unit'

unit user '' '(theorem F user ((a b wff) (h1 #"a -> b") (h2 #"a")) #"b" (proof (h3 #"b" (by search)) h3))'
program user user
for jobs in 1 3; do
	for misses in 2 1; do
		echo stale >"$s/user.mmb"
		YA_LISP_JOBS=$jobs check "$s/tree/user.scm" user --errors sexp --cache "$s/cache-user-$jobs" --out "$s/user.mmb"
		[[ $code == 1 && ! -e $s/user.mmb ]] && grep -qF "(cert (h1 h2))" "$s/user.log" && grep -q " $misses misses$" "$s/user.log" ||
			fail "user: $jobs jobs, $misses misses: exit $code" "$(<"$s/user.log")"
	done
	[[ $(find "$s/cache-user-$jobs" -path '*/elab/unit/*' -type f ! -name '.*' | wc -l) == 1 ]] || fail 'user: the unit without a certificate left a cache entry'
done
sed -i 's/(by search)/(by search :cert (h1 h2))/' "$s/tree/t/user.scm"
good "$s/tree/user.scm" user
echo 'steps: a missing certificate fails the unit on every run and leaves no cache entry; written out it passes'

# an error in a tactic ends the run (core/steps.scm says so), with no output and no entry
unit crash '' '(tactic F crash (λ (goal ctx args cert) (car goal)))
(theorem F crashed ((a wff) (h #"a")) #"a" (proof (by crash)))'
program crash crash
for jobs in 1 3; do
	YA_LISP_JOBS=$jobs check "$s/tree/crash.scm" crash --cache "$s/cache-crash-$jobs" --out "$s/crash.mmb"
	[[ $code != 0 && ! -e $s/crash.mmb ]] && grep -q 'car on non-pair a' "$s/crash.log" || fail "crash: $jobs jobs: exit $code" "$(<"$s/crash.log")"
	[[ ! -d $s/cache-crash-$jobs/elab/unit ]] || [[ $(find "$s/cache-crash-$jobs" -path '*/elab/unit/*' -type f ! -name '.*' | wc -l) -le 1 ]] ||
		fail 'crash: the unit with the error left a cache entry'
done
echo 'steps: an error in a tactic fails the run'
