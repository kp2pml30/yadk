#!/usr/bin/env bash
# The baseline compiler as an ELF against `bl-image` of backend/amd64-baseline, octet for octet
# Usage: check.sh [YA-ELAB [COUNT [SEED [all]]]]
set -euo pipefail
lisp=${1:-ya-elab}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "baseline: $*" >&2; exit 1; }

"$lisp" -I elab -I . frontend/myair/main.scm backend/baseline/{arena,main,loop,amd64}.myair >"$dir/baseline.yair"
"$lisp" -I elab -I . cmd/yc.scm "$dir/baseline.yair" "$dir/baseline"
chmod +x "$dir/baseline"

mkdir "$dir/cases"
"$lisp" -I . backend/baseline/tests/bottom.scm "$dir/cases" "${2:-300}" "${3:-1}" "${@:4:1}"
count=0
for f in "$dir"/cases/*.in; do
	want=0 got=0
	[[ -s ${f%.in}.want ]] || want=1
	"$dir/baseline" <"$f" >"$dir/out" || got=$?
	((got == want)) || fail "exit $got, not $want, for $(basename "$f")"
	cmp "$dir/out" "${f%.in}.want" || fail "other octets for $(basename "$f")"
	(($(stat -c %s "$dir/out") <= 4096 + 9 * $(stat -c %s "$f"))) || fail "more output than the arena has for $(basename "$f")"
	count=$((count + 1))
done
broken=0
for f in "$dir"/cases/*.broken; do
	got=0
	"$dir/baseline" <"$f" >"$dir/out" || got=$?
	((got <= 1)) || fail "exit $got for $(basename "$f")"
	broken=$((broken + 1))
done
echo "baseline: $count programs and $broken broken ones: OK"
