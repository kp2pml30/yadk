#!/usr/bin/env bash
# The primitives of the meaning of ya-lisp against ya-lisp itself, with calls.scm: a call without a row has to be an error there too
# Usage: calls.sh [YA-LISP [SEED [COUNT]]]
set -euo pipefail
lisp=${1:-ya-lisp} seed=${2:-1} count=${3:-300}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
"$lisp" -I . frontend/lisp/tests/calls.scm "$dir" "$seed" "$count"
# every 16th run sweeps the cache, which takes seconds on a large one: these have their own, and so do those of diff.sh
export XDG_CACHE_HOME=$dir/cache
wrong=0
for f in "$dir"/*.scm; do
	code=0
	timeout 20 "$lisp" "$f" >/dev/null 2>"$dir/err" || code=$?
	if [[ $code != 1 || $(head -n 1 "$dir/err") != "error: "* || $(head -n 1 "$dir/err") == "error: cannot load"* ]]; then
		echo "$(<"$f") ends with $code $(head -c 200 "$dir/err")" >&2
		wrong=$((wrong + 1))
	fi
done
((wrong == 0)) || { echo "$wrong calls without a row are no error of ya-lisp" >&2; exit 1; }
echo "calls: OK"
