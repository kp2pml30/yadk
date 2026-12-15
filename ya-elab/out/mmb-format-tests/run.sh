#!/usr/bin/env bash
# Exercise private encoders without adding them to the production API
set -euo pipefail
d=$(dirname "$(realpath "$0")")
root=$(realpath "$d/../..")
lisp=${LISP:-$(nix build --no-link --print-out-paths "$root/..#ya-elab")/bin/ya-elab}
mkdir -p "${FORMAT_TMP:-${TMPDIR:-/tmp}}"
s=$(mktemp -d "$(realpath "${FORMAT_TMP:-${TMPDIR:-/tmp}}")/mmb-format.XXXXXXXX")
trap 'rm -rf -- "${s:?}"' EXIT
export YA_LISP_CACHE="$s/cache-lisp"
mkdir "$s/out"
ln -s "$root/mm0" "$s/mm0"
cp "$root"/out/*.scm "$s/out/"
# These constructors materialize one pair per octet, even bytevector's variadic arguments
if grep -nE '\((bytevector |bytevector-copy |list->bytevector |string->bytes |string->list )' "$root/out/mmb.scm"; then
	echo 'MMB encoder uses a byte-list path' >&2
	exit 1
fi
helpers='dedup add add-all shared? subst entry-header stmt-head cmd u32 u64 rope-chunks rope-bytes sort-flags pack fill refs-empty block-size'
awk -v names="$helpers" '/^\t\(export mmb-chunks / {sub(/\)$/, " " names ")")} {print}' "$root/out/mmb.scm" >"$s/out/mmb.scm"
cp "$d"/*.scm "$s/"
for case in dedup width pack index link; do
	"$lisp" "$s/$case.scm"
done
reject() {
	local script=$1 arg=$2 needle=$3
	if "$lisp" "$s/$script.scm" "$arg" >"$s/err.log" 2>&1; then
		echo "accepted $script $arg" >&2
		return 1
	fi
	grep -Fq -- "$needle" "$s/err.log" || { cat "$s/err.log" >&2; return 1; }
}
for field in statement-length command-operand header index; do
	reject overflow "$field" "MMB unsigned field out of range: '$field"
done
for case in type length; do
	reject bad-join "$case" 'expected bytevectors fitting in one raw object'
done
for case in width negative narrow overflow; do
	reject bad-scalar "$case" 'bytevector-uint-le:'
done
echo 'MMB format: sharing, widths, packed fields, index names, linking and overflow checks OK'
