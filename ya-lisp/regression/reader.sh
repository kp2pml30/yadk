#!/usr/bin/env bash
set -euo pipefail

lisp=${1:-ya-lisp}
"$lisp" "$(dirname "$0")/reader.scm"

# The reader shows the text up to the failure and a caret under it
reject() {
	local input=$1 context=$2 out
	if out=$("$lisp" -e "$input" 2>&1); then
		printf 'reader accepted %q\n' "$input" >&2
		exit 1
	fi
	if [[ $out != *"$context"*"not parseable"* ]]; then
		printf 'unexpected reader error for %q:\n%s\n' "$input" "$out" >&2
		exit 1
	fi
}
reject $'#\tignored\n42' $'  #\t\n  ^\n'
reject '#"unclosed' $'  #"unclosed\n    ^\n'
reject '1 #;2 3' $'  1 #;\n    ^\n'
# `;` is not a comment and cannot start or continue a symbol
reject $'1 ; a\n2' $'  1 ;\n    ^\n'
reject 'a;b' $'  a;\n   ^\n'
reject ';' $'  ;\n  ^\n'
