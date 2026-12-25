#!/usr/bin/env bash
# bundle.sh YA-ELAB MM0-C MMB MM0 YAIR: packs them, takes the parts out again, and tries files that are no libs
set -euo pipefail
root=$(realpath "$(dirname "$0")/../..")
lisp=$1 mm0c=$2 mmb=$3 mm0=$4 yair=$5
s=$(mktemp -d)
trap 'rm -rf -- "${s:?}"' EXIT
lib() { "$lisp" -I "$root" "$root/cmd/lib.scm" "$@"; }
check() { bash "$root/cmd/lib-check.sh" "$lisp" "$mm0c" "$1"; }
fail() { echo "bundle: $*" >&2; exit 1; }
refuses() {
	local why=$1
	shift
	if timeout 20 "$lisp" -I "$root" "$root/cmd/lib.scm" "$@" 2>"$s/err"; then fail "accepted: $why"; fi
	grep -Fq -- "$why" "$s/err" || fail "expected '$why', got: $(cat "$s/err")"
}
number() { od -An -tu8 -j"$2" -N8 "$1" | tr -d ' '; }
octets() { od -An -v -tx1 -j"$2" -N"$3" "$1"; }
# poke FROM TO POSITION OCTETS...: a copy with the octets there
poke() {
	cp "$s/$1" "$s/$2"
	printf "$(printf '\\x%s' "${@:4}")" | dd of="$s/$2" bs=1 seek="$3" conv=notrunc status=none
}
# round MMB MM0 YAIR: packed as $s/lib, it has the same parts, the MMB as it was but for p_index, and its entries first
round() {
	lib pack "$1" "$2" "$3" "$s/lib"
	lib part mm0 "$s/lib" "$s/mm0"
	lib part yair "$s/lib" "$s/yair"
	cmp "$s/mm0" "$2"
	cmp "$s/yair" "$3"
	cmp -n 32 "$s/lib" "$1"
	cmp -i 40 -n $(($(stat -Lc %s "$1") - 40)) "$s/lib" "$1"
	local old new count=0
	old=$(number "$1" 32) new=$(number "$s/lib" 32)
	((old == 0)) || count=$(number "$1" "$old")
	(($(number "$s/lib" "$new") == count + 2)) || fail 'the number of entries'
	((count == 0)) || [[ $(octets "$1" $((old + 8)) $((16 * count))) == "$(octets "$s/lib" $((new + 8)) $((16 * count)))" ]] || fail 'the old entries'
}

: >"$s/empty"
round "$mmb" "$mm0" "$s/empty"
cp "$mmb" "$s/mmb"
poke mmb bare 32 00 00 00 00 00 00 00 00
round "$s/bare" "$mm0" "$yair"
check "$s/lib"
# longer than a bytevector can be
head -c 17000001 /dev/zero | tr '\0' ' ' >"$s/long"
round "$mmb" "$s/long" "$s/long"
round "$mmb" "$mm0" "$yair"
check "$s/lib"
{ cat "$mm0"; echo 'theorem not_there: $ T. $;'; } >"$s/more.mm0"
lib pack "$mmb" "$s/more.mm0" "$yair" "$s/more"
if check "$s/more" 2>/dev/null; then fail 'a statement without a proof passes'; fi

refuses 'it has such a part already' pack "$s/lib" "$mm0" "$yair" "$s/out"
refuses 'no part YAIR' part yair "$mmb" "$s/out"
refuses 'not an MMB' part mm0 "$mm0" "$s/out"
refuses "can't be read" part mm0 "$s/nothing" "$s/out"
index=$(number "$s/lib" 32)
last=$((index + 8 + 16 * ($(number "$s/lib" "$index") - 1)))
yair_at=$(number "$s/lib" $((last + 8)))
ones='ff ff ff ff ff ff ff ff'
# broken WHY POSITION OCTETS...
broken() {
	poke lib broken "${@:2}"
	refuses "$1" part mm0 "$s/broken" "$s/out"
}
le8() { printf '%016x\n' "$1" | fold -w2 | tac | tr '\n' ' '; }
broken 'a tag is in the index twice' "$last" 4d 4d 30 20
broken 'a part is out of bounds' $((last + 4)) ff ff ff ff
broken 'a part is out of bounds' $((last + 8)) $ones
broken 'a part is out of bounds' $((last + 8)) $(le8 40)
broken 'a part is out of bounds' $((last + 8)) $(le8 $((yair_at - 1)))
broken 'the parts overlap' $((last + 8)) $(le8 "$(number "$s/lib" $((last - 8)))")
broken 'the index is out of bounds' "$index" $ones
broken 'the index is out of bounds' 32 $ones
broken 'the index is out of bounds' 32 $(le8 $((index + 1)))
# a good index at a position that is not aligned
{ cat "$s/lib"; printf .; tail -c +$((index + 1)) "$s/lib"; } >"$s/odd0"
poke odd0 odd 32 $(le8 $(($(stat -c %s "$s/lib") + 1)))
refuses 'the index is out of bounds' part mm0 "$s/odd" "$s/out"
head -c 20 "$s/lib" >"$s/short"
refuses 'not an MMB' part mm0 "$s/short" "$s/out"
{ cat "$s/lib"; head -c 960008 /dev/zero; } >"$s/many0"
size=$(stat -c %s "$s/lib")
((size % 8 == 0)) || fail 'the index is not at the end'
poke many0 many1 32 $(le8 "$size")
poke many1 many "$size" $(le8 60000)
refuses 'too many entries' part mm0 "$s/many" "$s/out"
[[ ! -e $s/out ]] || fail 'a refused file has an output'
echo 'bundle: parts, old entries, mm0-c, parts of 17 MB and refusals OK'
