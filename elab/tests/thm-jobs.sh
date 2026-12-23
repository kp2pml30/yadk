#!/usr/bin/env bash
# Generated theorems proven in jobs (core thm-jobs): with 2 and 3 jobs the reports and the MMB of
# tests/thm-jobs/gen.scm are those of 1 job, also with theorems that fail, statements that stop the run
# and a proof that is no data; mm0-c accepts the MMB; jobs prove the theorems they can take
# Usage: thm-jobs.sh YA-LISP SCRATCH
set -euo pipefail
lisp=$(realpath "$1")
s=$2/thm-jobs
cd "$(dirname "$0")/../.."
mkdir -p "$s/tree"
ln -s "$PWD"/elab/{core,mm0,out,tests} "$s/tree/"
cp elab/tests/thm-jobs/gen.scm "$s/tree/"

fail() {
	printf 'thm-jobs: %s\n' "$@" >&2
	exit 1
}

# run JOBS CASE STATUS: the output in JOBS.log and JOBS.err, the MMB, if any, in JOBS.mmb
run() {
	local code=0
	rm -f -- "$s/out.mmb" "$s/$1.mmb"
	(cd "$s/tree" && YA_LISP_JOBS=$1 "$lisp" gen.scm check --param "$2" --progress 100 --out "$s/out.mmb") >"$s/$1.log" 2>"$s/$1.err" || code=$?
	[[ $code == "$3" ]] || fail "$2, $1 jobs: exit $code" "$(<"$s/$1.log")" "$(<"$s/$1.err")"
	[[ ! -e $s/out.mmb ]] || mv -- "$s/out.mmb" "$s/$1.mmb"
}

# the theorems proven in jobs in run JOBS
proven() { awk '/ theorems proven in jobs, / { n += $4 } END { print n + 0 }' "$s/$1.err"; }

for case in good failed ahead twice sort mark crash; do
	status=1
	[[ $case != good ]] || status=0
	run 1 "$case" $status
	[[ $(proven 1) == 0 ]] || fail "$case: jobs with 1 job"
	for jobs in 2 3; do
		run $jobs "$case" $status
		diff "$s/1.log" "$s/$jobs.log" >&2 || fail "$case, $jobs jobs: another report"
		diff <(grep -v ' in jobs, ' "$s/1.err" | sed 's/ [0-9]* ms:/:/') <(grep -v ' in jobs, ' "$s/$jobs.err" | sed 's/ [0-9]* ms:/:/') >&2 ||
			fail "$case, $jobs jobs: other messages"
		(($(proven $jobs) > 0)) || fail "$case, $jobs jobs: none proven in jobs"
		if [[ $case == good ]]; then
			cmp "$s/1.mmb" "$s/$jobs.mmb" || fail "$jobs jobs: another MMB"
			# 700 t, 420 u of 6 kinds, 70 v, 70 w, id, cg and long
			[[ $(proven $jobs) == 1263 ]] || fail "$jobs jobs: $(proven $jobs) proven in jobs"
		else
			[[ ! -e $s/$jobs.mmb ]] || fail "$case, $jobs jobs: an MMB"
		fi
	done
	[[ $case != good ]] || mm0-c "$s/1.mmb" <elab/tests/steps/logic.mm0 >"$s/mm0-c.log" 2>&1 || fail "mm0-c: exit $?" "$(<"$s/mm0-c.log")"
done
echo 'thm-jobs: reports and MMB with 2 and 3 jobs as with 1, accepted by mm0-c'
