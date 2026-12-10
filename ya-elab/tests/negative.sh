#!/usr/bin/env bash
# Negative controls: each tests/negative/*.mm0 starts with "-- expect: KIND LINE [FILE]" and must
# be rejected with that kind at that line of FILE (default: itself; relative to tests/negative)
# Usage: negative.sh YA-LISP
set -euo pipefail
lisp=$1
dir=ya-elab/tests/negative
cd "$(dirname "$0")/../.."

files=("$dir"/*.mm0)
out=$("$lisp" ya-elab/mm0-check.scm "${files[@]}") && { echo "negative: every file was accepted" >&2; exit 1; }
failed=0
for f in "${files[@]}"; do
	read -r _ _ kind line where < <(head -1 "$f")
	where=${where:+$dir/$where}
	where=${where:-$f}
	actual=$(awk -v f="$f:" 'index($0, f) == 1 { print; exit }' <<<"$out" | sed 's/^[^ ]*: in an import: //')
	if [[ $actual != "$where:$line:"*": error[$kind]"* ]]; then
		echo "negative: $f: expected error[$kind] at $where:$line, got: $actual" >&2
		failed=$((failed + 1))
	fi
done
echo "negative: ${#files[@]} files, $failed not rejected as expected"
((failed == 0))
