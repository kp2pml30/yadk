#!/usr/bin/env bash
set -euo pipefail

lisp=${1:-ya-lisp}
"$lisp" "$(dirname "$0")/reader.scm"

scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

# A syntax error is a load error: the file, line and column in runes of the failure, the line from
# the start of the failing datum, a caret under the failure, nothing else on stderr
reject() {
	local input=$1 place=$2 context=$3 out
	printf '%s' "$input" >"$scratch/input.scm"
	if out=$("$lisp" "$scratch/input.scm" 2>&1); then
		printf 'reader accepted %q\n' "$input" >&2
		exit 1
	fi
	if [[ $out != "error: cannot load $scratch/input.scm:"$'\n'"  $scratch/input.scm:$place: syntax error: "*$'\n'"$context" ]]; then
		printf 'unexpected reader error for %q:\n%s\n' "$input" "$out" >&2
		exit 1
	fi
}
reject $'#\tignored\n42' 1:1 $'    #\tignored\n    ^'
reject '#"unclosed' 1:3 $'    #"unclosed\n      ^'
reject '1 #;2 3' 1:3 $'    #;2 3\n    ^'
# `;` is not a comment and cannot start or continue a symbol
reject $'1 ; a\n2' 1:3 $'    ; a\n    ^'
reject '(a;b)' 1:3 $'    (a;b)\n      ^'
reject ';' 1:1 $'    ;\n    ^'
reject $'(define (f x)\n  (+ x 1))\n\n  (g "é" (a;b))' 4:12 $'    (g "é" (a;b))\n             ^'

# A comment may end a file that has no final newline
printf '(define (main sys) 0)\n# last' >"$scratch/comment.scm"
"$lisp" "$scratch/comment.scm"
printf '(define (main sys) 0) # last' >"$scratch/comment.scm"
"$lisp" "$scratch/comment.scm"

# A program may start with a #! line
printf '#!/usr/bin/env ya-lisp\n(define (main sys) (debug-print "hashbang") 0)\n' >"$scratch/hashbang.scm"
out=$("$lisp" "$scratch/hashbang.scm" 2>&1)
[[ $out == hashbang ]]
