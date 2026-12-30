#!/usr/bin/env bash
# The theorems kept of a unit that is elaborated again (core job): after a change only the theorems that depend
# on it are proven again, also when the run before had a failed one; every MMB and error is that of a run with
# no cache
# Usage: kept.sh YA-LISP SCRATCH
set -euo pipefail
lisp=$(realpath "$1")
s=$2/kept
cd "$(dirname "$0")/../.."
mkdir -p "$s/tree/t"
ln -s "$PWD"/elab/{core,mm0,out,tests} "$s/tree/"
s=$(realpath "$s")

fail() {
	printf 'kept: %s\n' "$@" >&2
	exit 1
}

printf '(import (core file) (core main) (prefix (t u) u:))\n(define F (proof-file "tests/steps/logic.mm0"))\n(import-unit F u:F)\n(define main (proof-main F))\n' >"$s/tree/unit.scm"

# source_of TACTIC STATEMENT PROOF HELPER: a generated theorem, which is proven again each time, and 4 others, with
# a tactic before the 3rd; HELPER is of another library, which the tactic calls
source_of() {
	printf '(define-library (t h)\n\t(import (owl toplevel))\n\t(export same)\n\t(begin (define (same x) %s)))\n' "$4" >"$s/tree/t/h.scm"
	printf '(define-library (t u)\n\t(import (owl toplevel) (core file) (t h) (prefix (tests steps logic) logic:))\n\t(export F)\n\t(begin
		(define F (unit "u"))\n\t\t(import-unit F logic:F)
		(generate F (λ (env param) (list (list (quote local) (quote (theorem made ((reg a wff ())) ((h a)) a)) (quote h)))))
		(theorem F one ((a wff) (h #"a")) #"a" (quote h))
		(theorem F two %s %s)
		(tactic F mine %s)
		(theorem F three ((a wff) (h #"a")) #"a" (quote h))
		(theorem F four ((a b wff) (h #"b")) #"b" (quote h))))\n' "$2" "$3" "$1" >"$s/tree/t/u.scm"
}

# run NAME STATUS PROVEN: PROVEN theorems are proven, and the MMB and errors are those of no cache
run() {
	local code=0 n
	for name in plain "$1"; do
		cache=()
		[[ $name == plain ]] || cache=(--cache "$s/cache")
		code=0
		rm -f -- "$s/$name.mmb"
		(cd "$s/tree" && YA_LISP_JOBS=$jobs "$lisp" unit.scm check --out "$s/$name.mmb" "${cache[@]}") >"$s/$name.log" 2>&1 || code=$?
		[[ $code == "$2" ]] || fail "$name, $jobs jobs: exit $code" "$(<"$s/$name.log")"
	done
	n=$(sed -n 's/.*: \([0-9]*\) theorems elaborated.*/\1/p' "$s/$1.log")
	[[ $n == "$3" ]] || fail "$1, $jobs jobs: $n theorems proven, not $3" "$(<"$s/$1.log")"
	diff <(grep 'error\[' "$s/plain.log") <(grep 'error\[' "$s/$1.log") >&2 || fail "$1: another report"
	[[ $2 == 1 ]] || cmp "$s/plain.mmb" "$s/$1.mmb" || fail "$1, $jobs jobs: another MMB"
}

tactic='(λ (g) (same g))'
two='((a wff) (h #"a")) #"a"'
for jobs in 1 3; do
	rm -rf -- "$s/cache"
	source_of "$tactic" "$two" '(quote h)' x
	(cd "$s/tree" && "$lisp" unit.scm check) >"$s/count.log" 2>&1 || fail 'the program:' "$(<"$s/count.log")"
	all=$(sed -n 's/.*: \([0-9]*\) theorems elaborated.*/\1/p' "$s/count.log")
	run cold 0 "$all"
	run warm 0 0
	# only the 2nd one's proof
	source_of "$tactic" "$two" '(proof (h1 #"a" h) h1)' x
	run proof 0 2
	# it fails: the others are kept, and are there when it is right
	source_of "$tactic" "$two" '(quote zz)' x
	run failed 1 1
	source_of "$tactic" "$two" '(quote h)' x
	printf "# again\n" >>"$s/tree/t/u.scm"
	run back 0 1
	# most fail: they are still there when all is right but another one changed
	sed -i 's/(theorem F three/(theorem F three_/; s/#"a" (quote h))$/#"a" (quote zz))/' "$s/tree/t/u.scm"
	run all-failed 1 2
	source_of "$tactic" "$two" '(quote h)' x
	sed -i 's/F four/F another/' "$s/tree/t/u.scm"
	run all-back 0 2
	# what a theorem after it can see
	source_of "$tactic" '((a b wff) (h #"a")) #"a"' '(quote h)' x
	run statement 0 4
	source_of '(λ (g) (same (same g)))' "$two" '(quote h)' x
	run tactic 0 3
	source_of "$tactic" "$two" '(quote h)' '(begin x)'
	run other-helper 0 1
	source_of "$tactic" "$two" '(quote h)' '(car (list x))'
	run helper 0 3
	# a file that is damaged is made again
	source_of "$tactic" "$two" '(quote h)' x
	sed -i 's/F one ((a wff)/F one ((b a wff)/' "$s/tree/t/u.scm"
	mapfile -t entries < <(find "$s/cache/elab/kept" -type f ! -name '.*')
	for e in "${entries[@]}"; do truncate -s -1 "$e"; done
	run damaged 0 5
	sed -i 's/F four/F other/' "$s/tree/t/u.scm"
	run repaired 0 2
done
# a run in which 1 failed says the steps of the others
sed -i 's/#"b" (quote h)/#"b" (quote zz)/' "$s/tree/t/u.scm"
! (cd "$s/tree" && "$lisp" unit.scm check --steps) >"$s/steps.log" 2>&1 && grep -qx 'steps one 1' "$s/steps.log" || fail 'steps:' "$(<"$s/steps.log")"
echo 'kept: only what depends on a change is proven again, with the MMBs and errors of no cache'
