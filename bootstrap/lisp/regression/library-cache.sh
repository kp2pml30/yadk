#!/usr/bin/env bash
# The compilation cache of libraries: hits, keys over imports, eq? across cached libraries, corrupt
# blobs and where the cache lives
set -euo pipefail

lisp=$(realpath "${1:-$(command -v ya-lisp)}")
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd "$scratch"

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

# library NAME IMPORTS BODY: t/NAME.scm, which says it loads from source
library() {
	printf '(define-library (t %s)\n   (import (owl toplevel) %s)\n   (export %s)\n   (begin\n      (debug-print "load %s")\n%s))\n' \
		"$1" "$2" "$3" "$1" "$4" >"t/$1.scm"
}

mkdir t
# c's tag is private: only eq? on the very object tells a unit
library c '' 'make-unit unit? unit-value' '
		(define tag (list (quote unit)))
		(define (make-unit x) (cons tag x))
		(define (unit? x) (and (pair? x) (eq? (car x) tag)))
		(define (unit-value x) (cdr x))'
library b '(only (t c) make-unit unit?)' 'wrap wrapped?' '
		(define (wrap x) (make-unit (list (quote b) x)))
		(define wrapped? unit?)'
library a '(prefix (t b) b:) (rename (t c) (unit-value value))' 'check made' '
		(define made (b:wrap 42))
		(define (check x) (and (b:wrapped? x) (value x)))'
library d '' 'other' '
		(define other (string-append "unrelated" "!"))'
cat >main.scm <<'SCM'
(import (owl toplevel) (t a) (t c) (t d))
(define (main sys)
	(debug-print (check made) " " (check (make-unit 7)) " " (unit? made) " " (check (list 'unit)) " " other)
	0)
SCM
result='(b 42) 7 #true #false unrelated!'

# run → the libraries loaded from source and the result
run() {
	"$lisp" main.scm 2>&1 || fail "exit status $?"
}
expect() {
	local got
	got=$(run)
	[[ $got == "$1" ]] || fail "expected:" "$1" "got:" "$got"
}
blobs() {
	find "$1" -type f ! -path '*/lisp/library/.sweep-count' | sort
}

export YA_LISP_CACHE=$scratch/cache
cold=$'load c\nload b\nload a\nload d\n'"$result"
expect "$cold"
[[ $(blobs cache/lisp/library | wc -l) == 4 ]] || fail "4 library blobs:" "$(blobs cache)"
[[ $(blobs cache/lisp/library-head | wc -l) == 4 ]] || fail "4 head blobs:" "$(blobs cache)"
! blobs cache | grep -Ev '^cache/lisp/library(-head)?/[0-9a-hjkmnp-tv-z]{2}/[0-9a-hjkmnp-tv-z]{2}/[0-9a-hjkmnp-tv-z]{48}$' ||
	fail "blob paths:" "$(blobs cache)"
expect "$result"
expect "$result"

cat >key.scm <<'SCM'
(import (owl toplevel) (ya sys) (t a))
(define (main sys)
	(debug-print (cdr (assq made (sys-export-keys sys 'made))))
	0)
SCM
key=$("$lisp" key.scm 2>&1) || fail "$key"
[[ $key =~ ^[0-9a-hjkmnp-tv-z]{52}$ ]] || fail "no key for made: $key"

cat >image-keys.scm <<'SCM'
(import (owl toplevel) (ya hash) (ya sys) (ya fasl))
(define (main sys)
	(let ((a (assq blake3 (sys-export-keys sys 'blake3))) (b (assq fasl-encode (sys-export-keys sys 'fasl-encode))))
		(if (and a b (not (equal? (cdr a) (cdr b)))) 0 1)))
SCM
"$lisp" image-keys.scm || fail 'image libraries share a provenance key'

# sys-library-sources: a library's key, file, the file's hash, and its import sets with their keys
# and whether they may bind a macro; the same from source and from the cache, none of the image's
library mac '' 'twice' '
		(define-syntax twice (syntax-rules () ((_ x) (+ x x))))'
library src '(only (t c) unit?) (t mac)' 'four' '(define four (twice 2))'
cat >sources.scm <<'SCM'
(import (owl toplevel) (ya sys) (ya hash) (t src))
(define (main sys)
	(lets ((all (sys-library-sources sys))
				(of (λ (name) (car (filter (λ (x) (equal? (cadr x) name)) all))))
				(src (of '(t src))) (c (of '(t c))) (mac (of '(t mac)))
				(imports (list-ref src 4)))
		(debug-print (length all) " " (map car imports))
		(debug-print (equal? (list-ref src 3) (blake3 (read-file (sys-fs sys) (caddr src)))) " "
			(equal? (car src) (cdr (assq four (sys-export-keys sys 'four)))) " "
			(equal? (cdr (cadr imports)) (list (car c) #false)) " "
			(equal? (cdr (caddr imports)) (list (car mac) #true)) " "
			(equal? (cadr (car imports)) (cdr (assq blake3 (sys-export-keys sys 'blake3)))) " "
			(cdr (cadr (car imports))) " " (caddr (car imports))))
	0)
SCM
sources=$'3 ((owl toplevel) (only (t c) unit?) (t mac))\n#true #true #true #true #false (owl toplevel) #false'
[[ $("$lisp" sources.scm 2>&1) == $'load mac\nload src\n'"$sources" ]] || fail 'library sources:' "$("$lisp" sources.scm 2>&1)"
[[ $("$lisp" sources.scm 2>&1) == "$sources" ]] || fail 'library sources from the cache:' "$("$lisp" sources.scm 2>&1)"

printf '(import (owl toplevel) (ya par))\n(define F (par-jobs))\n(define (main sys) 0)\n' >jobs.scm
if "$lisp" jobs.scm >/dev/null 2>&1; then fail 'library construction observed scheduler width'; fi
printf '(import (owl toplevel) (ya par))\n(define (main sys) (if (= 4 (par-jobs sys)) 0 1))\n' >jobs.scm
YA_LISP_JOBS=4 "$lisp" jobs.scm || fail 'main cannot observe scheduler width'
printf '(import (owl toplevel) (ya par))\n(define (main sys) (if (= 1 (par-jobs sys)) 0 1))\n' >jobs.scm
cpu=$(sed -n 's/^Cpus_allowed_list:[[:space:]]*\([0-9]*\).*/\1/p' /proc/self/status)
env -u YA_LISP_JOBS taskset -c "$cpu" "$lisp" jobs.scm || fail 'more threads than CPUs the process may use'
if YA_LISP_JOBS=2 taskset -c "$cpu" "$lisp" jobs.scm; then fail 'YA_LISP_JOBS is not above the CPUs the process may use'; fi

# Image exports are filtered before a user library is built (also under --preload).
printf '(import (t probe))\n(define (main sys) 0)\n' >probe.scm
for route in ext getenv; do
	case $route in
	ext) imports='(owl core)'; expr='(let loop ((i 1)) (if (equal? (car (ext 0 i #f #f)) "par-jobs") (ext i #f #f #f) (loop (+ i 1))))'; why="What is 'ext'" ;;
	getenv) imports='(only (owl io) getenv)'; expr='(getenv "YA_LISP_JOBS")'; why='library (owl io)' ;;
	esac
	printf '(define-library (t probe) (import (owl toplevel) %s) (export F) (begin (define F %s)))\n' "$imports" "$expr" >t/probe.scm
	for mode in run preload; do
		args=(probe.scm); [[ $mode == run ]] || args=(--preload probe.scm -o probe.fasl)
		if "$lisp" "${args[@]}" >probe.log 2>&1; then fail "$mode: $route exposed scheduler width"; fi
		grep -Fq "$why" probe.log || fail "$mode: unexpected $route diagnostic" "$(<probe.log)"
	done
done

# A separate library budget spans both compiled environments and import headers.
for prefix in library library-head; do
	d=bounded/lisp/$prefix/00/00
	mkdir -p "$d"; truncate -s 2M "$d/$(printf '%048d' 0)"
	touch -d '2 days ago' "$d/$(printf '%048d' 0)"
done
YA_LISP_CACHE=bounded YA_LISP_CACHE_MIB=1 "$lisp" main.scm >bounded.log 2>&1 || fail 'bounded cache run'
for prefix in library library-head; do
	[[ ! -e bounded/lisp/$prefix/00/00/$(printf '%048d' 0) ]] || fail "$prefix escaped library cache budget"
done

# c changes: c, b and a miss, d does not; only c's head is new
before=$(blobs cache)
printf '\n' >>t/c.scm
expect $'load c\nload b\nload a\n'"$result"
new=$(comm -13 <(echo "$before") <(blobs cache))
[[ $(grep -c /library/ <<<"$new") == 3 && $(grep -c /library-head/ <<<"$new") == 1 ]] || fail "new blobs:" "$new"
expect "$result"

# A hit renews its mtime, which the sweep ranks by
for prefix in library library-head; do
	hit=$(grep "/lisp/$prefix/" <<<"$new" | head -1)
	touch -d '3 days ago' "$hit"
	expect "$result"
	(($(date +%s) - $(stat -c %Y "$hit") < 600)) || fail "a $prefix hit kept its old mtime"
done

mkdir entry
cp key.scm entry/
[[ $("$lisp" -I "$PWD" entry/key.scm 2>&1) == "$("$lisp" key.scm 2>&1)" ]] || fail 'separate library root'
new_key=$("$lisp" key.scm 2>&1) || fail "$new_key"
[[ $new_key =~ ^[0-9a-hjkmnp-tv-z]{52}$ && $new_key != "$key" ]] || fail "stale key: $new_key"

# a corrupt blob misses and is written again: a library's compiles it, a head's reads the file
rm -r cache
expect "$cold"
for blob in $(blobs cache); do
	size=$(stat -c %s "$blob")
	for broken in flip truncate garbage; do
		case $broken in
			flip) printf '\x55' | dd of="$blob" bs=1 seek=$((size / 2)) conv=notrunc status=none ;;
			truncate) truncate -s $((size - 1)) "$blob" ;;
			garbage) printf 'oops' >"$blob" ;;
		esac
		cp "$blob" corrupt
		got=$(run)
		case $blob in
			*/library/*) [[ $got == load*"$result" ]] || fail "$broken $blob: not a miss:" "$got" ;;
			*) [[ $got == "$result" ]] || fail "$broken $blob:" "$got" ;;
		esac
		! cmp -s corrupt "$blob" || fail "$broken $blob: not written again"
		expect "$result"
	done
done

# imports of a library loaded otherwise: an inline library is not cached, nor what imports it
cat >inline.scm <<'SCM'
(define-library (t inline) (import (owl toplevel)) (export n) (begin (define n 5)))
(import (owl toplevel) (t e))
(define (main sys) (debug-print m) 0)
SCM
library e '(t inline)' 'm' '
		(define m (+ n 1))'
for i in 1 2; do
	[[ $("$lisp" inline.scm 2>&1) == $'load e\n6' ]] || fail "inline run $i"
done

# a file of 2 libraries loads from source each time
printf '(define-library (t two) (import (owl toplevel)) (export x) (begin (debug-print "load two") (define x 1)))\n(define-library (t other) (import (owl toplevel)) (export y) (begin (define y 2)))\n' >t/two.scm
printf '(import (owl toplevel) (t two))\n(define (main sys) (debug-print x) 0)\n' >two.scm
for i in 1 2; do
	[[ $("$lisp" two.scm 2>&1) == $'load two\n1' ]] || fail "two run $i"
done

# a circular import is still an error
library p '(t q)' 'p' '(define p 1)'
library q '(t p)' 'q' '(define q 1)'
printf '(import (owl toplevel) (t p))\n(define (main sys) 0)\n' >circular.scm
if "$lisp" circular.scm >circular.err 2>&1; then fail "circular import accepted"; fi
grep -q 'Circular dependency' circular.err || fail "circular:" "$(<circular.err)"

# program FILE IMPORT ... -- EXPR: FILE.scm, which prints EXPR
program() {
	local file=$1 imports=()
	shift
	while [[ $1 != -- ]]; do imports+=("$1"); shift; done
	printf '(import (owl toplevel) %s)\n(define (main sys) (debug-print %s) 0)\n' "${imports[*]}" "$2" >"$file.scm"
}
# run FILE EXPECTED
expect-run() {
	local got
	got=$("$lisp" "$1.scm" 2>&1) || fail "$1: exit status $?" "$got"
	[[ $got == "$2" ]] || fail "$1: expected:" "$2" "got:" "$got"
}

# an import in a library's body: the library loads from source, as its key does not cover it
library i1 '' 'iv' '(define iv 1)'
library ib '' 'bv' '
		(import (t i1))
		(define bv iv)'
program body '(t ib)' -- bv
expect-run body $'load ib\nload i1\n1'
expect-run body $'load ib\n1'
library i1 '' 'iv' '(define iv 2)'
expect-run body $'load ib\nload i1\n2'
# also when what it imports there is loaded already: it is not copied
library tag '' 'tag' '(define tag (list (quote tag)))'
library it '' 'tagged' '
		(import (t tag))
		(define tagged tag)'
program body-eq '(t tag)' '(t it)' -- '(eq? tag tagged)'
expect-run body-eq $'load tag\nload it\n#true'
expect-run body-eq $'load it\n#true'
# a library defined in a library's body: neither is cached
library in '' 'outer' '
		(define-library (t nested) (import (owl toplevel)) (export inner) (begin (define inner 3)))
		(import (t nested))
		(define outer inner)'
program nested '(t in)' -- outer
expect-run nested $'load in\n3'
expect-run nested $'load in\n3'

# the loader's state is not in a library body's environment, nor in its *toplevel*
library state '(owl ff)' 'n' '
		(define n (ff-fold (λ (n k v) (if (and (symbol? k) (not (memq k (quote (*libraries* *library-keys*))))) n (+ n 1))) 0 *toplevel*))'
program state '(t state)' -- n
expect-run state $'load state\n0'
expect-run state 0
library libs '' 'n' '(define n (length *libraries*))'
program libs '(t libs)' -- n
if "$lisp" libs.scm >libs.err 2>&1; then fail "libs: *libraries* bound in a library:" "$(<libs.err)"; fi
grep -q "\*libraries\*" libs.err || fail "libs:" "$(<libs.err)"

# a library a program defines again: what imports it is keyed by the definition it sees
library ra '' 'x' '(define x (list 1))'
library rb '(t ra)' 'y' '(define y x)'
program plain '(t ra)' '(t rb)' -- '(list x y (eq? x y))'
cat >redef.scm <<'SCM'
(import (owl toplevel) (t ra))
(define-library (t ra) (import (owl toplevel)) (export x) (begin (define x (list 2))))
(import (t rb))
(define (main sys) (debug-print (list x y (eq? x y))) 0)
SCM
expect-run redef $'load ra\nload rb\n((1) (2) #false)'
expect-run plain $'load rb\n((1) (1) #true)'
expect-run redef $'load rb\n((1) (2) #false)'
expect-run plain '((1) (1) #true)'

# a blob made on a table of other symbols' names misses: sv's blob on s = qwfp put under its key on qwfx
library sym '' 's' '(define s (quote qwfp))'
library sv '(t sym)' 'v marker' '
		(define marker "sv-marker")
		(define v (string->symbol (string-append (symbol->string s) "!")))'
program sym '(t sv)' -- v
expect-run sym $'load sym\nload sv\nqwfp!'
old=$(grep -rl sv-marker cache/lisp/library)
library sym '' 's' '(define s (quote qwfx))'
expect-run sym $'load sym\nload sv\nqwfx!'
new=$(grep -rl sv-marker cache/lisp/library | grep -vxF "$old")
[[ -n $old && -n $new ]] || fail "sym: v's blobs"
cp "$old" "$new"
expect-run sym $'load sv\nqwfx!'

# where the cache lives
mkdir home xdg
export HOME=$scratch/home
unset XDG_CACHE_HOME
export YA_LISP_CACHE=
expect "$cold"
expect "$cold"
[[ -z $(find home xdg -type f) ]] || fail "YA_LISP_CACHE= wrote files"
unset YA_LISP_CACHE
(
	export XDG_CACHE_HOME=$scratch/xdg
	expect "$cold"
	[[ $(blobs xdg/ya-lisp/lisp/library | wc -l) == 4 ]] || fail "no blobs under XDG_CACHE_HOME"
	expect "$result"
)
[[ -z $(find home -type f) ]] || fail "blobs under HOME with XDG_CACHE_HOME set"
# a relative XDG_CACHE_HOME is ignored
export XDG_CACHE_HOME=rel
expect "$cold"
[[ ! -e rel ]] || fail "a relative XDG_CACHE_HOME used"
[[ $(blobs home/.cache/ya-lisp/lisp/library | wc -l) == 4 ]] || fail "no blobs under HOME"
expect "$result"
unset XDG_CACHE_HOME
# a directory not ASCII is the one named, as is a home; one not UTF-8 counts as unset
mkdir utf8
(
	cd utf8
	cp -r ../t ../main.scm .
	unset YA_LISP_CACHE XDG_CACHE_HOME
	YA_LISP_CACHE=$PWD/cä expect "$cold"
	HOME=$PWD/hö expect "$cold"
	YA_LISP_CACHE=$'\xff' HOME=$PWD/hö expect "$result"
	[[ $(blobs cä/lisp/library | wc -l) == 4 && $(blobs hö/.cache/ya-lisp/lisp/library | wc -l) == 4 ]] ||
		fail "blobs not under cä and hö:" "$(find . -path ./t -prune -o -print)"
	[[ $(find . -mindepth 1 -maxdepth 1 | sort | tr '\n' ' ') == './cä ./hö ./main.scm ./t ' ]] ||
		fail "other directories:" "$(find . -mindepth 1 -maxdepth 1)"
)
# an unwritable cache is no error
HOME=/nonexistent
expect "$cold"
expect "$cold"
echo "library cache OK"
