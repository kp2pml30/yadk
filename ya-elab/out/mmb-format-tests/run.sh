#!/usr/bin/env bash
# Run a format unit test with access to private encoders, without changing their public API
set -euo pipefail
d=$(dirname "$(realpath "$0")")
root=$(realpath "$d/../..")
: "${FORMAT_TMP:?set FORMAT_TMP to private scratch}" "${LISP:?set LISP to ya-elab}"
s=$(mktemp -d "$FORMAT_TMP/test.XXXXXXXX")
export YA_LISP_CACHE="$FORMAT_TMP/cache-lisp"
mkdir -p "$s/out"
ln -s "$root/mm0" "$s/mm0"
ln -s "$root/out/mmu.scm" "$s/out/mmu.scm"
awk -v names="${2:-}" '/^\t\(export mmb-chunks\)/ {sub(/mmb-chunks\)/, "mmb-chunks " names ")")} {print}' "$root/out/mmb.scm" >"$s/out/mmb.scm"
cp "$d/$1.scm" "$s/test.scm"
"$LISP" "$s/test.scm" "${@:3}"
