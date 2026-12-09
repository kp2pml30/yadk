#!/usr/bin/env bash
set -euo pipefail

lisp=${1:-ya-lisp}
missing=$(mktemp -d)/missing.scm
if out=$("$lisp" "$missing" 2>&1); then
	echo "loading a missing file succeeded" >&2
	exit 1
fi
if [[ $out != *"Could not find file"*"$missing"* ]]; then
	printf 'unexpected error for a missing file:\n%s\n' "$out" >&2
	exit 1
fi
