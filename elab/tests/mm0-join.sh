#!/usr/bin/env bash
# elab/mm0-join.scm against `mm0-rs join`: the same bytes on the corner cases below, run from the
# joined file's directory or another one; an import with a doc comment, which mm0-rs leaves unjoined, refused. With
# --all also every tracked .mm0 of the roots (roots.sh): the same bytes, or both fail
# Usage: mm0-join.sh YA-LISP MM0-RS [--all]
set -euo pipefail
lisp=$1 rs=$2 all=${3:-}
cd "$(dirname "$0")/../.."
source elab/roots.sh
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

# same FILE: FILE (absolute) joined by both, byte for byte
same() {
	(cd "$(dirname "$1")" && "$rs" join "$(basename "$1")" "$s/rs.mm0" >/dev/null 2>&1) || return 2
	"$lisp" elab/mm0-join.scm "$1" "$s/ya.mm0" >/dev/null 2>&1 && cmp -s "$s/rs.mm0" "$s/ya.mm0"
}

c=$s/cases
mkdir -p "$c/sub"
printf 'sort a;\n' >"$c/a.mm0"
printf 'import "a.mm0";\nsort b;\n' >"$c/b.mm0"
printf 'import "../a.mm0";\n-- a comment\nsort d;' >"$c/sub/d.mm0"
# a diamond, an import twice, ../ paths, imports on 1 line, no final newline
printf 'import "b.mm0"; import "a.mm0";\nimport "sub/d.mm0";\nimport "b.mm0";\nsort top;\n' >"$c/diamond.mm0"
printf 'sort s;\npure import "a.mm0";\nsort t;\n' >"$c/modifier.mm0"
printf 'sort s;\nexit;\nimport "a.mm0";\n' >"$c/exit.mm0"
printf -- '-- a comment --| not a doc comment\nimport "a.mm0";\n' >"$c/comment.mm0"
for f in diamond modifier exit comment; do
	same "$c/$f.mm0" || fail "mm0-join: $f.mm0 differs from mm0-rs join"
done
# run from another directory than the file's, above it and beside it
(cd "$c" && "$rs" join sub/d.mm0 "$s/rs.mm0" >/dev/null 2>&1) && "$lisp" elab/mm0-join.scm "$c/sub/d.mm0" "$s/ya.mm0" "$c" &&
	cmp -s "$s/rs.mm0" "$s/ya.mm0" || fail "mm0-join: sub/d.mm0 joined from its parent differs from mm0-rs join"
(cd "$c/sub" && "$rs" join ../diamond.mm0 "$s/rs.mm0" >/dev/null 2>&1) && "$lisp" elab/mm0-join.scm "$c/diamond.mm0" "$s/ya.mm0" "$c/sub" &&
	cmp -s "$s/rs.mm0" "$s/ya.mm0" || fail "mm0-join: diamond.mm0 joined from sub/ differs from mm0-rs join"
# refused NAME REASON
refused() {
	! "$lisp" elab/mm0-join.scm "$c/$1.mm0" "$s/ya.mm0" 2>"$s/refused.log" || fail "mm0-join: $1.mm0 joined"
	grep -qF -- "$2" "$s/refused.log" || fail "mm0-join: $1.mm0 refused for another reason:" "$(<"$s/refused.log")"
}
printf 'sort s;\n--| doc\nimport "a.mm0";\n' >"$c/doc.mm0"
refused doc "$c/doc.mm0: an import with a doc comment at byte 16, which mm0-rs does not join"
printf 'import "cycle.mm0";\n' >"$c/cycle.mm0"
refused cycle "an import cycle through $c/cycle.mm0"
n=8
if [[ $all == --all ]]; then
	while read -r f; do
		code=0
		same "$PWD/$f" || code=$?
		if ((code == 2)); then
			! "$lisp" elab/mm0-join.scm "$PWD/$f" "$s/ya.mm0" 2>"$s/refused.log" || fail "mm0-join: $f joined, mm0-rs cannot"
			grep '^mm0-join: ' "$s/refused.log" || fail "mm0-join: $f: no reason:" "$(<"$s/refused.log")"
		elif ((code)); then
			fail "mm0-join: $f differs from mm0-rs join"
		fi
		n=$((n + 1))
	done < <(git ls-files -- "${source_roots[@]/%//*.mm0}")
fi
echo "mm0-join: $n files OK"
