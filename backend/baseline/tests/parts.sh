#!/usr/bin/env bash
# parts.myair is what parts.scm writes, and no large input takes more of the arena than its part
# Usage: parts.sh [YA-ELAB [RECORDS [all]]], where `all` prints each shape: octets of the input, then used octets and the part of the
# output, the changes and the open branches, for 64 of the input
set -euo pipefail
lisp=${1:-ya-elab} records=${2:-1000} all=${3:-}
cd "$(dirname "$0")/../../.."
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
fail() { echo "parts: $*" >&2; exit 1; }
src=backend/baseline

"$lisp" -I elab -I . $src/parts.scm $src/{arena,main,loop,amd64,objects}.myair >"$dir/parts.myair"
cmp "$dir/parts.myair" $src/parts.myair || fail "write parts.myair again: parts.scm $src/{arena,main,loop,amd64,objects}.myair"

"$lisp" -I elab -I . frontend/myair/main.scm $src/{parts,arena}.myair $src/tests/usage.myair $src/{loop,amd64,objects}.myair >"$dir/usage.yair"
"$lisp" -I elab -I . cmd/yc.scm "$dir/usage.yair" "$dir/usage"
chmod +x "$dir/usage"

mkdir "$dir/shapes"
"$lisp" -I . $src/tests/shapes.scm "$dir/shapes" "$records"
count=0
for plan in "$dir"/shapes/*.plan; do
	name=$(basename "$plan" .plan)
	$src/tests/shape.sh "${plan%.plan}" >"$dir/in"
	octets=$(stat -c %s "$dir/in")
	"$dir/usage" <"$dir/in" >"$dir/used" || fail "$name is refused"
	read -r out out_part log log_part open open_part < <(od -An -v -tu8 -w48 "$dir/used")
	[[ -z $all ]] || echo "$name $octets $((out * 64 / octets)) $((out_part * 64 / octets)) $((log * 64 / octets)) $((log_part * 64 / octets)) $((open * 64 / octets)) $((open_part * 64 / octets))"
	((out <= out_part && log <= log_part && open <= open_part)) || fail "$name takes more than its part"
	count=$((count + 1))
done
echo "parts: $count shapes of $records records in their parts: OK"
