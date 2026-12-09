#!/usr/bin/env bash
set -euo pipefail

lisp=${1:-ya-lisp}
"$lisp" "$(dirname "$0")/reader.scm"

scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

# The reader shows the line from the start of the failing datum and a caret under the failure
reject() {
	local input=$1 context=$2 out
	printf '%s' "$input" >"$scratch/input.scm"
	if out=$("$lisp" "$scratch/input.scm" 2>&1); then
		printf 'reader accepted %q\n' "$input" >&2
		exit 1
	fi
	if [[ $out != *"$context"*"syntax error"* ]]; then
		printf 'unexpected reader error for %q:\n%s\n' "$input" "$out" >&2
		exit 1
	fi
}
reject $'#\tignored\n42' $'  #\tignored\n  ^\n'
reject '#"unclosed' $'  #"unclosed\n    ^\n'
reject '1 #;2 3' $'  #;2 3\n  ^\n'
# `;` is not a comment and cannot start or continue a symbol
reject $'1 ; a\n2' $'  ; a\n  ^\n'
reject '(a;b)' $'  (a;b)\n    ^\n'
reject ';' $'  ;\n  ^\n'

# A comment may end a file that has no final newline
printf '(define (main sys) 0)\n# last' >"$scratch/comment.scm"
"$lisp" "$scratch/comment.scm"
printf '(define (main sys) 0) # last' >"$scratch/comment.scm"
"$lisp" "$scratch/comment.scm"
