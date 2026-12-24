#!/usr/bin/env bash
set -euo pipefail
lisp=$(realpath "$1")
vm=$(realpath "$2")
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd "$scratch"
cat >main.scm <<'SCM'
(import (owl toplevel) (ya cache) (ya hash) (ya fasl))
(define (main sys)
	(lets ((args (cdr (command-line sys))) (prefix (car args)) (version (cadr args))
				(xs (cddr args)) (cache (make-cache (sys-fs sys) "files"))
				(g (make-cached cache prefix version (lambda xs (debug-print 'miss) #false))))
		(debug-print (apply g xs))
		0))
SCM
run() { "$lisp" main.scm "$@" 2>&1; }
# expect TEXT COMMAND: COMMAND exits with 0 and writes TEXT
expect() {
	local want=$1 got
	shift
	got=$("$@" 2>&1) || { echo "exit status $?: $*"$'\n'"$got" >&2; exit 1; }
	[[ $got == "$want" ]] || { echo "$*: $got"$'\n'"expected: $want" >&2; exit 1; }
}
miss=$'miss\n#false'
expect "$miss" run elab/a-b v a b c d
expect '#false' run elab/a-b v a b c d
files=(files/elab/a-b/??/??/*)
[[ ${#files[@]} == 1 && ${files[0]##*/} =~ ^[0-9a-hjkmnp-tv-z]{48}$ ]]
cat >path.scm <<'SCM'
(import (owl toplevel) (ya hash) (ya fasl))
(define (main sys)
	(lets ((args (cdr (command-line sys))) (h (hash32 (blake3 (fasl-encode
				(list (image-hash) (fasl-format) (car args) (cadr args) (cddr args)))))))
		(debug-print (string-append "files/" (car args) "/" (substring h 0 2) "/" (substring h 2 4) "/" (substring h 4 52)))
		0))
SCM
expect "${files[0]}" "$lisp" path.scm elab/a-b v a b c d
cp "${files[0]}" good
for broken in truncated corrupt; do
	if [[ $broken == truncated ]]; then truncate -s 1 "${files[0]}"; else printf 'oops' >"${files[0]}"; fi
	expect "$miss" run elab/a-b v a b c d
	cmp good "${files[0]}"
done
expect "$miss" run elab/a-b w a b c d
expect "$miss" run elab/a-b v
expect "$miss" run A1 v a b c d
for prefix in '' /a a/ a--b a/-b . ../a é; do
	if run "$prefix" v >bad.log; then echo "accepted prefix '$prefix'" >&2; exit 1; fi
	grep -q 'invalid cache prefix' bad.log
done
cat >arity.scm <<'SCM'
(import (owl toplevel) (ya cache))
(define (main sys)
	(let* ((c (make-cache (sys-fs sys) "files"))
				(f (make-cached c "arity" 0 (lambda (a b c d) (list a b c d))))
				(x (list 5)) (g (make-cached c "identity" 0 (lambda () x))))
		(if (and (eq? (g) x) (equal? (f 1 2 3 4) '(1 2 3 4))) 0 1)))
SCM
"$lisp" arity.scm
cat >split.scm <<'SCM'
(import (owl toplevel) (ya cache))
(define (main sys)
	(lets ((cache (make-cache (sys-fs sys) "files"))
				(key (cache-key "split" 0 '(a))) (missing (list 'missing)))
		(if (and (eq? (cache-lookup cache key missing) missing)
					(cache-store cache key #false)
					(eq? (cache-lookup cache key missing) #false)) 0 1)))
SCM
"$lisp" split.scm
for call in '(g (lambda (x) x))' '(g 1)'; do
	printf '(import (owl toplevel) (ya cache))\n(define (main sys) (define g (make-cached (make-cache (sys-fs sys) "files") "refuse" 0 (lambda (x) (lambda () x)))) %s 0)\n' "$call" >refuse.scm
	if "$lisp" refuse.scm 2>bad.log; then echo "accepted $call" >&2; exit 1; fi
	grep -q 'cannot encode procedure' bad.log
done
# Preloading an unrelated library changes the image, not the call
mkdir pre
printf '(define-library (pre other) (import (owl core)) (export marker) (begin (define marker 42)))\n' >pre/other.scm
printf '(import (pre other))\n' >preload.scm
"$lisp" --preload preload.scm -o other.fasl
expect "$miss" "$vm" other.fasl main.scm A1 v a b c d
expect '#false' "$vm" other.fasl main.scm A1 v a b c d
# A file in place of the directory prevents publication, but not evaluation
mkdir blocked
cp main.scm blocked/
touch blocked/files
(cd blocked && expect "$miss" run A1 v)
