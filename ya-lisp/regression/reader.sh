#!/usr/bin/env bash
set -euo pipefail

lisp=${1:-ya-lisp}
"$lisp" "$(dirname "$0")/reader.scm"
for invalid in $'#\tignored\n42' '#"unclosed'; do
	if "$lisp" -e "$invalid"; then
		printf 'reader accepted %q\n' "$invalid" >&2
		exit 1
	fi
done
