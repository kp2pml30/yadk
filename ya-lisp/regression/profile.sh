#!/usr/bin/env bash
# YA_PROF: the report names a library's and a program's definitions, self and total, from source
# and from the library cache, and the program runs as it does without it
set -euo pipefail

lisp=$(realpath "${1:-$(command -v ya-lisp)}")
source=$(realpath "${2:-$(dirname "$0")/..}")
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

# at least REPORT MIN TABLE COLUMN NAME ...: each NAME's column in TABLE is at least MIN
at_least() {
	local report=$1 min=$2 table=$3 col=$4 name value
	shift 4
	for name in "$@"; do
		value=$(column "$table" "$col" "$name" "$report")
		[[ -n $value ]] || fail "$report: $name is not named:" "$(<"$report")"
		awk -v v="$value" -v m="$min" 'BEGIN { exit !(v >= m) }' || fail "$report: $name has $value% $table, under $min%:" "$(<"$report")"
	done
}

# no_overcount REPORT PREFIX ...: the total of the definition named PREFIX... is its self, give or
# take a callee, as what it calls is short
no_overcount() {
	local report=$1 prefix row
	shift
	for prefix in "$@"; do
		row=$(awk -v p="$prefix" '/^by self/ { t = 1 } t && index(substr($0, 34), p) == 1 { print $1, $3; exit }' "$report")
		[[ -n $row ]] || fail "$report: no row named $prefix...:" "$(<"$report")"
		awk -v s="${row% *}" -v t="${row#* }" 'BEGIN { exit !(t <= s + 5) }' || fail "$report: $prefix... self and total $row:" "$(<"$report")"
	done
}

# check REPORT: spin runs most samples, outer and main wait on it all along
check() {
	at_least "$1" 50 self 1 'spin (prof hot)'
	at_least "$1" 90 total 3 'spin (prof hot)' outer main
	grep -q '^# samples [0-9]*: code' "$1" || fail "$1: no summary"
}

# marked DIR: the files under DIR with code labelled for the profile, by its FF FE 50 46
marked() {
	LC_ALL=C grep -rlaP '\xff\xfe\x50\x46' "$1" || true
}

code=0
"$lisp" main.scm 2>plain.err || code=$?
[[ $code == 3 && $(<plain.err) == 6000003 ]] || fail "plain: $code $(<plain.err)"
[[ ! -e cache/profile ]] || fail "a run without YA_PROF caches as profiling"

# from source, then from the profile's own cache, which compiles no more
for run in source cached; do
	code=0
	YA_PROF=$run.txt "$lisp" main.scm 2>$run.err || code=$?
	[[ $code == 3 && $(<$run.err) == 6000003 ]] || fail "$run: $code $(<$run.err)"
done
at_least source.txt 50 self 1 'spin (prof hot)'
check cached.txt
no_overcount cached.txt '- (owl ' '+ (owl '
[[ -n $(marked cache/profile) ]] || fail "the profile's libraries are not cached apart"
[[ -z $(marked cache/lisp) ]] || fail "the plain cache has labelled code:" "$(marked cache/lisp)"
! grep -q 'profile-name\|profile-claim' cached.txt || fail "the naming of the image's code is sampled:" "$(<cached.txt)"

# the plain cache keeps code without labels
code=0
"$lisp" main.scm 2>plain.err || code=$?
[[ $code == 3 && $(<plain.err) == 6000003 ]] || fail "plain after profiling: $code $(<plain.err)"
[[ -z $(marked cache/lisp) ]] || fail "the plain cache has labelled code after profiling:" "$(marked cache/lisp)"

# 1 loop: main waits on spin all along, and - and + run as briefly as they are called
cat >loop.scm <<'EOF'
(import (owl toplevel) (prof hot))

(define (main sys)
   (debug-print (spin 6000000 0))
   0)
EOF
YA_PROF=loop.txt "$lisp" loop.scm 2>loop.err || fail "loop: $(<loop.err)"
at_least loop.txt 90 total 3 'spin (prof hot)' main
no_overcount loop.txt '- (owl ' '+ (owl '

# images are built as without YA_PROF: --preload and --bootstrap
cat >lib.scm <<'EOF'
(import (owl toplevel) (prof hot))

(define (main sys)
   (debug-print (spin 10 0))
   0)
EOF
"$lisp" --preload lib.scm -o plain.fasl
YA_PROF=preload.txt "$lisp" --preload lib.scm -o profiled.fasl 2>preload.err
cmp plain.fasl profiled.fasl || fail "--preload with YA_PROF makes another image:" "$(<preload.err)"
if [[ -f $source/ol.scm ]]; then
	(cd "$source" && "$lisp" --bootstrap ol.scm -o "$scratch/plain-ol.fasl" &&
		YA_PROF=$scratch/bootstrap.txt "$lisp" --bootstrap ol.scm -o "$scratch/profiled-ol.fasl") ||
		fail "--bootstrap failed"
	cmp plain-ol.fasl profiled-ol.fasl || fail "--bootstrap with YA_PROF makes another image"
	[[ -z $(marked profiled-ol.fasl) ]] || fail "--bootstrap with YA_PROF labels code"
fi

code=0
YA_PROF=- "$lisp" main.scm 2>stderr.txt || code=$?
[[ $code == 3 ]] && grep -q '^6000003$' stderr.txt && grep -q '^by total$' stderr.txt || fail "YA_PROF=-: $code" "$(<stderr.txt)"

# the live heap by type after a full collection, at its peak: 8 bytevectors of 1 MB held all along,
# and of 2 lists of 1M pairs (3 words, 22.9 MiB) the first while the second grows, which collections
# that are full see in part
cat >heap.scm <<'EOF'
(import (owl toplevel))

(define (build n acc) (if (eq? n 0) acc (build (- n 1) (cons n acc))))

(define (main sys)
   (lets ((bs (map (λ (_) (make-bytevector 1000000 7)) (build 8 '())))
          (a (build 1000000 '()))
          (b (build 1000000 '())))
      (debug-print (+ (length bs) (length a) (length b))))
   (debug-print (length (build 10 '())))
   0)
EOF
YA_PROF=heap.txt "$lisp" heap.scm 2>heap.err || fail "heap: $(<heap.err)"
[[ $(<heap.err) == $'2000008\n10' ]] || fail "heap: $(<heap.err)"
heap=$(grep '^# heap: ' heap.txt) || fail "heap: no census:" "$(<heap.txt)"
mib() { sed -n "s/.*[:,] $1 \([0-9.]*\) MiB.*/\1/p" <<<"$heap"; }
awk -v p="$(mib pairs)" -v b="$(mib bytevectors)" 'BEGIN { exit !(p >= 22.5 && p < 47 && b >= 7.6 && b < 8.5) }' ||
	fail "heap: not the pairs and bytevectors held:" "$heap"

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
in_jobs=$(sed -n 's/^# samples .*; in par-map jobs [0-9]* (\(.*\)%)$/\1/p' jobs.txt)
awk -v p="$in_jobs" 'BEGIN { exit !(p > 50) }' || fail "jobs: $in_jobs% in jobs:" "$(<jobs.txt)"
at_least jobs.txt 50 self 1 'spin (prof hot)'
at_least jobs.txt "$(awk -v p="$in_jobs" 'BEGIN { print p - 10 }')" total 3 'spin (prof hot)' job
no_overcount jobs.txt '- (owl ' '+ (owl '
# no total over 100%, as when a row adds up the entries of its definition per sample
awk '/^by total/ { t = 1 } t && $3 + 0 > 100 { exit 1 }' jobs.txt || fail "jobs: a total over 100%:" "$(<jobs.txt)"
# code that several definitions share is named for no one of them
awk '/^by / { t = 1; next } t && substr($0, 34) ~ /^[^#].* and others/ { exit 1 }' jobs.txt || fail "jobs: shared code under 1 name:" "$(<jobs.txt)"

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

# SIGUSR1 writes the report so far, and the run goes on to its own at the end
cat >long.scm <<'EOF'
(import (owl toplevel) (prof hot))

(define (rounds k)
   (if (eq? k 1) (spin 6000000 0) (begin (spin 6000000 0) (rounds (- k 1)))))

(define (main sys)
   (debug-print (rounds 10))
   0)
EOF
YA_PROF=long.txt "$lisp" long.scm 2>long.err &
pid=$!
sleep 0.3
for _ in $(seq 100); do
	kill -USR1 "$pid" 2>/dev/null || break
	sleep 0.1
	[[ ! -s long.txt ]] || break
done
[[ -s long.txt ]] || fail "SIGUSR1: no report while running"
cp long.txt snapshot.txt
code=0
wait "$pid" || code=$?
[[ $code == 0 && $(<long.err) == 6000000 ]] || fail "SIGUSR1: the run ended $code $(<long.err)"
grep -q '^by total' snapshot.txt || fail "SIGUSR1: no tables:" "$(<snapshot.txt)"
at_least long.txt 50 self 1 'spin (prof hot)'
early=$(sed -n 's/^# samples \([0-9]*\):.*/\1/p' snapshot.txt) final=$(sed -n 's/^# samples \([0-9]*\):.*/\1/p' long.txt)
((early < final)) || fail "SIGUSR1: $early samples in the snapshot, $final at the end"

# while the main VM waits on a par-map job, the job writes its own
cat >longjob.scm <<'EOF'
(import (owl toplevel) (ya par) (prof hot))

(define (rounds k)
   (if (eq? k 1) (spin 6000000 0) (begin (spin 6000000 0) (rounds (- k 1)))))

(define (main sys)
   (debug-print (car (par-map rounds '(10 1))))
   0)
EOF
YA_LISP_JOBS=2 YA_PROF=longjob.txt "$lisp" longjob.scm 2>longjob.err &
pid=$!
sleep 1
for _ in $(seq 100); do
	kill -USR1 "$pid" 2>/dev/null || break
	sleep 0.1
	! grep -q "^# a par-map job's alone" longjob.txt 2>/dev/null || break
done
grep -q "^# a par-map job's alone" longjob.txt || fail "SIGUSR1 in a job: no job's report:" "$(cat longjob.txt 2>/dev/null)"
at_least longjob.txt 50 self 1 'spin (prof hot)'
code=0
wait "$pid" || code=$?
[[ $code == 0 && $(<longjob.err) == 6000000 ]] || fail "SIGUSR1 in a job: the run ended $code $(<longjob.err)"
! grep -q "^# a par-map job's alone" longjob.txt || fail "SIGUSR1 in a job: the report at the end is the job's"

code=0
YA_PROF=missing/report.txt "$lisp" main.scm 2>missing.err || code=$?
[[ $code == 3 ]] && grep -q 'YA_PROF: cannot write missing/report.txt' missing.err || fail "unwritable: $code $(<missing.err)"
echo profile: OK
