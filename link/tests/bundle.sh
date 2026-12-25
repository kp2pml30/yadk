#!/usr/bin/env bash
# bundle.sh YA-ELAB MM0-C MMB MM0 YAIR: packs them, takes the parts out again, and tries broken libs
set -euo pipefail
root=$(realpath "$(dirname "$0")/../..")
lisp=$1 mm0c=$2 mmb=$3 mm0=$4 yair=$5
s=$(mktemp -d)
trap 'rm -rf -- "${s:?}"' EXIT
lib() { "$lisp" -I "$root" "$root/cmd/lib.scm" "$@"; }
fail() { echo "bundle: $*" >&2; exit 1; }
refuses() {
	local why=$1
	shift
	if lib "$@" 2>"$s/err"; then fail "accepted: $why"; fi
	grep -Fq -- "$why" "$s/err" || fail "expected '$why', got: $(cat "$s/err")"
}
# poke FILE POSITION OCTETS...: a copy of the lib with the octets there
poke() {
	cp "$s/lib" "$s/$1"
	printf "$(printf '\\x%s' "${@:3}")" | dd of="$s/$1" bs=1 seek="$2" conv=notrunc status=none
}

lib pack "$mmb" "$mm0" "$yair" "$s/lib"
lib part mm0 "$s/lib" "$s/mm0"
lib part yair "$s/lib" "$s/yair"
cmp "$s/mm0" "$mm0"
cmp "$s/yair" "$yair"
bash "$root/cmd/lib-check.sh" "$lisp" "$mm0c" "$s/lib"

: >"$s/empty"
lib pack "$mmb" "$mm0" "$s/empty" "$s/none"
lib part yair "$s/none" "$s/yair"
cmp "$s/yair" "$s/empty"

{ cat "$mm0"; echo 'theorem not_there: $ T. $;'; } >"$s/more.mm0"
lib pack "$mmb" "$s/more.mm0" "$yair" "$s/more"
if bash "$root/cmd/lib-check.sh" "$lisp" "$mm0c" "$s/more" 2>/dev/null; then fail 'a statement without a proof passes'; fi

refuses 'it has such a part already' pack "$s/lib" "$mm0" "$yair" "$s/twice"
refuses 'no part YAIR' part yair "$mmb" "$s/out"
refuses 'not an MMB' part mm0 "$mm0" "$s/out"
refuses "can't be read" part mm0 "$s/nothing" "$s/out"
index=$(od -An -tu8 -j32 -N8 "$s/lib" | tr -d ' ')
count=$(od -An -tu8 -j"$index" -N8 "$s/lib" | tr -d ' ')
last=$((index + 8 + 16 * (count - 1)))
poke tag "$last" 4d 4d 30 20
refuses 'a tag is in the index twice' part mm0 "$s/tag" "$s/out"
poke long $((last + 4)) ff ff ff ff
refuses 'YAIR is out of bounds' part yair "$s/long" "$s/out"
poke far $((last + 8)) ff ff ff ff ff ff ff ff
refuses 'YAIR is out of bounds' part yair "$s/far" "$s/out"
poke count "$index" ff ff ff ff ff ff ff ff
refuses 'the index is out of bounds' part mm0 "$s/count" "$s/out"
poke index 32 ff ff ff ff ff ff ff ff
refuses 'the index is out of bounds' part mm0 "$s/index" "$s/out"
head -c 20 "$s/lib" >"$s/short"
refuses 'not an MMB' part mm0 "$s/short" "$s/out"
echo 'bundle: parts, mm0-c and 11 broken libs OK'
