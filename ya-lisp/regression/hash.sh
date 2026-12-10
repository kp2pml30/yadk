#!/usr/bin/env bash
# (ya hash) and write-file-atomic
set -euo pipefail

lisp=$(realpath "${1:-$(command -v ya-lisp)}")
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd "$scratch"

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

# run NAME PROGRAM: its stderr, failing unless it exits 0
run() {
	printf '(import (owl toplevel) (owl list-extra) (scheme base) (ya hash))\n%s\n' "$2" >"$1.scm"
	"$lisp" "$1.scm" 2>"$1.err" || fail "$1: exit status $?:" "$(<"$1.err")"
	cat "$1.err"
}

# BLAKE3 vectors from b3sum, hash32 from an independent base32 of the same bytes
expected='nw9mkefnz6gtd8209qn3dq6996dwp9e9nq0h5dycka9wns0z69h0
cgvv7b1r8s8k7zxp7dtjeemdpn4cap26bnwxp0zx6pe6sndxkp2g
cgvv7b1r8s8k7zxp7dtjeemdpn4cap26bnwxp0zx6pe6sndxkp2g
0000000000000000000000000000000000000000000000000000
zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzg'
got=$(run vectors '(define (main sys)
	(debug-print (hash32 (blake3 (bytevector))))
	(debug-print (hash32 (blake3 (string->utf8 "abc"))))
	(debug-print (hash32 (blake3 (list (string->utf8 "a") (bytevector) (string->utf8 "bc")))))
	(debug-print (hash32 (list->bytevector (make-list 32 0))))
	(debug-print (hash32 (list->bytevector (make-list 32 255))))
	0)')
[[ $got == "$expected" ]] || fail "vectors:" "$got"

for bad in '(blake3 (list 1))' '(blake3 "abc")' '(blake3 (cons (bytevector) (bytevector)))' '(hash32 (bytevector 1 2))' '(hash32 (make-list 32 0))'; do
	printf '(import (owl toplevel) (owl list-extra) (ya hash))\n(define (main sys) %s 0)\n' "$bad" >bad.scm
	code=0
	"$lisp" bad.scm 2>bad.err || code=$?
	[[ $code == 1 ]] || fail "$bad: exit status $code" "$(<bad.err)"
done

image='(define (main sys) (debug-print (image-hash)) 0)'
first=$(run image "$image")
[[ $first =~ ^[0-9a-hjkmnp-tv-z]{51}[0g]$ ]] || fail "image-hash: $first"
[[ $(run image "$image") == "$first" ]] || fail "image-hash differs between runs"
# write-file-atomic: parents made, replaced whole, no temporary file left, a failure is #false
got=$(run atomic '(define (main sys)
	(define fs (sys-fs sys))
	(debug-print (write-file-atomic fs "a/b/c" (list (string->utf8 "one") (string->utf8 "two"))))
	(debug-print (read-file-string fs "a/b/c"))
	(debug-print (write-file-atomic fs "a/b/c" (string->utf8 "3")))
	(debug-print (read-file-string fs "a/b/c"))
	(debug-print (write-file-atomic fs "a/b" (string->utf8 "x")))
	(debug-print (write-file-atomic fs "a/b/c/d" (string->utf8 "x")))
	(debug-print (write-file-atomic fs "a/b/" (string->utf8 "x")))
	(debug-print (write-file-atomic fs (string-append "a/" (list->string (make-list 255 #\n))) (list)))
	(debug-print (write-file-atomic fs "a/e" (list)))
	(debug-print (read-file fs "a/e"))
	0)')
[[ $got == '#true
onetwo
#true
3
#false
#false
#false
#true
#true
#u8()' ]] || fail "atomic:" "$got"
[[ $(find a | sort | tr '\n' ' ') == "a a/b a/b/c a/e a/$(printf 'n%.0s' {1..255}) " ]] || fail "atomic: files left:" "$(find a)"
[[ $(stat -c %a a/b/c) == $(printf '%o' $((0666 & ~$(umask)))) ]] || fail "atomic: mode $(stat -c %a a/b/c)"
