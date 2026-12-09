#!/usr/bin/env bash
set -euo pipefail

lisp=${1:-ya-lisp}
"$lisp" "$(dirname "$0")/reader.scm"

scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

# A syntax error is a load error: the line from the start of the failing datum, a caret under
# the failure, nothing else on stderr
reject() {
	local input=$1 context=$2 out
	printf '%s' "$input" >"$scratch/input.scm"
	if out=$("$lisp" "$scratch/input.scm" 2>&1); then
		printf 'reader accepted %q\n' "$input" >&2
		exit 1
	fi
	if [[ $out != "error: cannot load $scratch/input.scm:"$'\n'"  syntax error: "*$'\n'"$context" ]]; then
		printf 'unexpected reader error for %q:\n%s\n' "$input" "$out" >&2
		exit 1
	fi
}
reject $'#\tignored\n42' $'    #\tignored\n    ^'
reject '#"unclosed' $'    #"unclosed\n      ^'
reject '1 #;2 3' $'    #;2 3\n    ^'
# `;` is not a comment and cannot start or continue a symbol
reject $'1 ; a\n2' $'    ; a\n    ^'
reject '(a;b)' $'    (a;b)\n      ^'
reject ';' $'    ;\n    ^'

# A comment may end a file that has no final newline
printf '(define (main sys) 0)\n# last' >"$scratch/comment.scm"
"$lisp" "$scratch/comment.scm"
printf '(define (main sys) 0) # last' >"$scratch/comment.scm"
"$lisp" "$scratch/comment.scm"

# A program may start with a #! line
printf '#!/usr/bin/env ya-lisp\n(define (main sys) (debug-print "hashbang") 0)\n' >"$scratch/hashbang.scm"
[[ $("$lisp" "$scratch/hashbang.scm" 2>&1) == hashbang ]]
