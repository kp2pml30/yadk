#!/usr/bin/env bash
# YA_PROF: the report names a library's and a program's definitions, self and total, from source
# and from the library cache, and the program runs as it does without it
set -euo pipefail

lisp=$(realpath "${1:-$(command -v ya-lisp)}")
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd "$scratch"
export YA_LISP_CACHE=$scratch/cache

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

mkdir prof
cat >prof/hot.scm <<'EOF'
(define-library (prof hot)
   (import (owl toplevel))
   (export spin)
   (begin
      (define (spin n acc)
         (if (eq? n 0) acc (spin (- n 1) (+ acc 1))))))
EOF
cat >main.scm <<'EOF'
(import (owl toplevel) (prof hot))

(define (outer k)
   (if (eq? k 0) 0 (+ 1 (spin 2000000 0) (outer (- k 1)))))

(define (main sys)
   (debug-print (outer 3))
   3)
EOF

# column TABLE COLUMN NAME REPORT: the column of NAME's row in TABLE, self or total
column() {
	awk -v t="by $1" -v c="$2" -v name="$3" '/^by / { in_t = $0 == t } in_t && substr($0, 34) == name { print $c; exit }' "$4"
}

# check REPORT: spin runs most samples, outer and main wait on it as long
check() {
	local spin outer main
	spin=$(column self 1 'spin (prof hot)' "$1") outer=$(column total 3 outer "$1") main=$(column total 3 main "$1")
	[[ -n $spin && -n $outer && -n $main ]] || fail "$1: a definition is not named:" "$(<"$1")"
	awk -v s="$spin" -v o="$outer" -v m="$main" 'BEGIN { exit !(s > 50 && o > 50 && m > 50) }' ||
		fail "$1: spin self $spin%, outer total $outer%, main total $main%:" "$(<"$1")"
	grep -q '^# samples [0-9]*: code' "$1" || fail "$1: no summary"
}

code=0
"$lisp" main.scm 2>plain.err || code=$?
[[ $code == 3 && $(<plain.err) == 6000003 ]] || fail "plain: $code $(<plain.err)"
[[ ! -e cache/profile ]] || fail "a run without YA_PROF caches as profiling"

# from source, then from the profile's own cache
for run in source cached; do
	code=0
	YA_PROF=$run.txt "$lisp" main.scm 2>$run.err || code=$?
	[[ $code == 3 && $(<$run.err) == 6000003 ]] || fail "$run: $code $(<$run.err)"
	check $run.txt
done
[[ -d cache/profile ]] || fail "the profile's libraries are not cached apart"

# the plain cache keeps code without labels
code=0
"$lisp" main.scm 2>plain.err || code=$?
[[ $code == 3 && $(<plain.err) == 6000003 ]] || fail "plain after profiling: $code $(<plain.err)"

code=0
YA_PROF=- "$lisp" main.scm 2>stderr.txt || code=$?
[[ $code == 3 ]] && grep -q '^6000003$' stderr.txt && grep -q '^by total$' stderr.txt || fail "YA_PROF=-: $code" "$(<stderr.txt)"

# par-map jobs, on 2 threads, profiled into the main report
cat >jobs.scm <<'EOF'
(import (owl toplevel) (ya par) (prof hot))

(define (job n) (+ 1 (spin n 0)))

(define (main sys)
   (debug-print (fold + 0 (par-map job '(1000000 1000000 1000000 1000000))))
   0)
EOF
YA_LISP_JOBS=2 YA_PROF=jobs.txt "$lisp" jobs.scm 2>jobs.err || fail "jobs: $(<jobs.err)"
[[ $(<jobs.err) == 4000004 ]] || fail "jobs: $(<jobs.err)"
spin=$(column self 1 'spin (prof hot)' jobs.txt) job=$(column total 3 job jobs.txt)
in_jobs=$(sed -n 's/^# samples .*; in par-map jobs [0-9]* (\(.*\)%)$/\1/p' jobs.txt)
[[ -n $spin && -n $job && -n $in_jobs ]] || fail "jobs: a definition is not named:" "$(<jobs.txt)"
awk -v s="$spin" -v j="$job" -v p="$in_jobs" 'BEGIN { exit !(s > 50 && j > 50 && p > 50) }' ||
	fail "jobs: spin self $spin%, job total $job%, in jobs $in_jobs%:" "$(<jobs.txt)"

# on 1 thread the jobs run on the main one, whose timer ticks for them too: a sample per ms of CPU
YA_LISP_JOBS=1 YA_PROF=inline.txt "$lisp" jobs.scm 2>inline.err || fail "inline jobs: $(<inline.err)"
rate=$(awk '/^# ya-lisp profile/ { cpu = $(NF - 5) } /^# samples/ { n = $3 + 0 } END { if (cpu > 0) print n / cpu / 1000 }' inline.txt)
awk -v r="$rate" 'BEGIN { exit !(r > 0.7 && r < 1.2) }' || fail "inline jobs: $rate samples per ms of CPU:" "$(<inline.txt)"

# %p is the process id; a declared C function's ticks are its own row
cat >ext.scm <<'EOF'
(import (owl toplevel) (ya hash))

(define (loop n bv)
   (if (eq? n 0) 0 (begin (blake3 bv) (loop (- n 1) bv))))

(define (main sys)
   (loop 400 (make-bytevector 1000000 7)))
EOF
YA_PROF=ext.%p.txt "$lisp" ext.scm 2>ext.err || fail "ext: $(<ext.err)"
reports=(ext.*.txt)
[[ ${#reports[@]} == 1 && ${reports[0]} =~ ^ext\.[0-9]+\.txt$ ]] || fail "%p: ${reports[*]}"
blake=$(awk '/^by self/ { t = 1 } t && / \(C\)$/ { print $1, $NF, $(NF - 1); exit }' "${reports[0]}")
[[ $blake == *' (C) blake3' ]] && awk -v s="${blake%% *}" 'BEGIN { exit !(s > 50) }' ||
	fail "ext: the hash is not the top C row: $blake" "$(<"${reports[0]}")"

code=0
YA_PROF=missing/report.txt "$lisp" main.scm 2>missing.err || code=$?
[[ $code == 3 ]] && grep -q 'YA_PROF: cannot write missing/report.txt' missing.err || fail "unwritable: $code $(<missing.err)"
echo profile: OK
