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
helpers='key-hash dedup subst entry-header stmt-head cmd u32 u64 rope-chunks rope-bytes'
awk -v names="$helpers" '/^\t\(export mmb-chunks\)/ {sub(/mmb-chunks\)/, "mmb-chunks " names ")")} {print}' "$root/out/mmb.scm" >"$s/out/mmb.scm"
cp "$d"/*.scm "$s/"
for case in hash width pack; do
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
echo 'MMB format: hash, widths, packed output and invalid fields OK'
