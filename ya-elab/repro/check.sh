#!/usr/bin/env bash
# Regressions of the transpiled path on small trees: each transpiled by tools/mm1-transpile, proved by
# ya-elab and judged by mm0-rs (exit 0) and mm0-c (exit 0) against its .mm0
# - redef: a def takes a global bound before it as its value then, as mm0-rs compiles it (h, and a
#   def calling the one it replaces); one not bound yet is looked up when it runs (a letrec);
#   group.mm1, a bound reference into a letrec group that binds the name again, is refused
# - scope: a unit is elaborated against its imports only: b's proof names a dummy foo, which c, a
#   sibling b does not import, declares as a term. root.mm1 (c, b) with no cache, on a fresh cache,
#   and on the cache root2.mm1 (b only) filled: accepted each time, the same MMU; also when the
#   entries it hit are removed from the cache once it is prepared. Over its size, a publish removes
#   the least recently hit entries
# - frozen: 2 sibling units importing 1 frozen library (--frozen), as a diamond over it, with no
#   cache and on the cache: accepted, the same MMU
# - effects: MM1 Lisp on hidden state, translated to tactics (ELABORATOR.md E12.4); the units it
#   changes the Lisp world of are not cached
# - options: set-option holds in its unit and the units importing it only: u sets fuel 0, v, its
#   sibling, proves th1 next to it, w, importing u, runs out of fuel
# - cache keys: the run's --store and --fuel and the contents of the frozen files a unit reads change
#   its key
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash ya-elab/repro/check.sh "$@"
fi

[[ -e tools/bin/mm0-c ]] || bash tools/link.sh
bash tools/pins.sh
lisp=$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab
transpile=$(nix build --no-link --print-out-paths .#mm1-transpile)/bin/mm1-transpile
rs=$(readlink -e tools/bin/mm0-rs)
c=$(readlink -e tools/bin/mm0-c)
r=ya-elab/repro
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

# prove OUT DIR ROOT [CACHE [COMMAND ...]]: ROOT.mm1 of DIR transpiled into OUT, proved into
# OUT/ROOT.mmu by OUT/ROOT.scm, on the result cache CACHE if given (COMMAND run once it is prepared),
# and judged against DIR/ROOT.mm0 joined; the cache's entries are published once the verdict passed
prove() {
	local out=$1 dir=$2 root=$3 cache=${4:-} opts=()
	shift $(($# < 4 ? $# : 4))
	mkdir -p "$out"
	ln -sfn "$PWD/ya-elab/core" "$PWD/ya-elab/mm0" "$PWD/ya-elab/out" "$out/"
	"$transpile" --root "$dir/$root.mm1" --own "$dir" --out "$out/t" --name t "${targs[@]}" >"$out/$root.transpile" 2>&1 ||
		fail "$root: transpiler:" "$(<"$out/$root.transpile")"
	printf '(import (core file) (prefix (only (t %s) F) top:))\n(define P (proof-file "%s"))\n(import-unit P top:F)\n(define main (proof-main P))\n' \
		"$root" "$(realpath --relative-to="$out" "$dir/$root.mm0")" >"$out/$root.scm"
	if [[ -n $cache ]]; then
		bash ya-elab/cache.sh prepare "$lisp" "$out" "$cache" "$out/new" t >"$out/$root.cache"
		opts=(--cache "$out/new")
		(($# == 0)) || "$@"
	fi
	"$lisp" "$out/$root.scm" check --out "$out/$root.mmu" "${opts[@]}" >"$out/$root.out" 2>&1 || fail "$root: elaboration:" "$(tail -5 "$out/$root.out")"
	(cd "$dir" && "$rs" join "$root.mm0" "$out/$root.joined.mm0")
	"$rs" compile -q "$out/$root.mmu" "$out/$root.mmb" >"$out/$root.rs.log" 2>&1 || fail "$root: mm0-rs:" "$(tail -5 "$out/$root.rs.log")"
	"$c" "$out/$root.mmb" <"$out/$root.joined.mm0" >"$out/$root.c.log" 2>&1 || fail "$root: mm0-c:" "$(tail -5 "$out/$root.c.log")"
	[[ -z $cache ]] || bash ya-elab/cache.sh publish "$out/new" "$cache"
}

# transpiler arguments of the next prove
targs=()

prove "$s/redef" $r/redef a
echo "redef: $(grep -o '[0-9]* theorems elaborated' "$s/redef/a.out"), accepted by mm0-rs and mm0-c"
code=0
"$transpile" --root $r/redef/group.mm1 --own $r/redef --out "$s/group" --name t >"$s/group.log" 2>&1 || code=$?
[[ $code == 1 ]] && grep -q 'h refers to g as it is before a def of the same letrec group binds it again, not mapped' "$s/group.log" ||
	fail "redef: group.mm1: exit $code" "$(<"$s/group.log")"
echo "redef: group.mm1 refused: $(<"$s/group.log")"

prove "$s/cold" $r/scope root
prove "$s/fresh" $r/scope root "$s/cache1"
prove "$s/other" $r/scope root2 "$s/cache2"
prove "$s/warm" $r/scope root "$s/cache2"
grep -qx 'cache: 0 hits, 4 misses, 0 entries that did not match their sum made again' "$s/fresh/root.cache" &&
	grep -qx 'cache: 2 hits, 2 misses, 0 entries that did not match their sum made again' "$s/warm/root.cache" ||
	fail "scope: hits" "$(cat "$s"/{fresh,warm}/root.cache)"
cmp "$s/cold/root.mmu" "$s/fresh/root.mmu" && cmp "$s/cold/root.mmu" "$s/warm/root.mmu" || fail "scope: the MMU differs on the cache"
echo "scope: root.mm1 accepted with no cache, on a fresh cache and with b's entry from root2.mm1's closure (2 hits), the same MMU"
# frozen: siblings u1 and u2 both import the frozen lib.mm1; root's proof unfolds its def an
for run in cold fresh warm; do
	mkdir -p "$s/frozen-$run"
	"$rs" compile $r/frozen/lib/lib.mm1 "$s/frozen-$run/lib.mmu" >/dev/null 2>&1 || fail "frozen: mm0-rs cannot export lib.mm1"
	targs=(--frozen $r/frozen/lib/lib.mm1 lib.mmu "$(realpath --relative-to="$s/frozen-$run" $r/frozen/lib/lib.mm0)")
	case $run in
	cold) prove "$s/frozen-$run" $r/frozen/src root ;;
	*) prove "$s/frozen-$run" $r/frozen/src root "$s/frozen.cache" ;;
	esac
	cmp "$s/frozen-cold/root.mmu" "$s/frozen-$run/root.mmu" || fail "frozen: the MMU on the $run cache differs"
done
targs=()
echo "frozen: 2 siblings importing 1 frozen library accepted with no cache, on a fresh cache and warm, the same MMU"

# a run reads the links prepare made: the entries it hit removed from the cache before it runs
cp -r "$s/cache2" "$s/cache3"
prove "$s/gone" $r/scope root "$s/cache3" find "$s/cache3" -name '*.mm[u0]' -delete
grep -qx 'cache: 3 hits, 1 misses, 0 entries that did not match their sum made again' "$s/gone/root.cache" && cmp "$s/cold/root.mmu" "$s/gone/root.mmu" ||
	fail "cache: a run whose entries were removed after prepare" "$(<"$s/gone/root.cache")"
echo "cache: a run whose hit entries are removed from the cache after prepare reads its own links, the same MMU"
# over its size, a publish removes the least recently hit entries: 3 of 400 KiB in a cache of 1 MiB
mkdir -p "$s/lru/cache" "$s/lru/new"
for k in old mid hit; do
	head -c 409600 /dev/zero >"$s/lru/cache/$k.mmu"
	: >"$s/lru/cache/$k.mm0"
	(cd "$s/lru/cache" && sha256sum "$k.mmu" "$k.mm0" >"$k.sum")
done
touch -d '3 days ago' "$s/lru/cache/old.sum" "$s/lru/cache/hit.sum"
touch -d '2 days ago' "$s/lru/cache/mid.sum"
touch -c "$s/lru/cache/hit.sum"
# left by publishes that died: a temporary file and an entry without its sum, a day old, and a
# temporary file of a publish running now; only the entries count towards the size
for f in .dead.mmu.1 dead.mmu .live.mmu.2; do head -c 409600 /dev/zero >"$s/lru/cache/$f"; done
touch -d '2 days ago' "$s/lru/cache/.dead.mmu.1" "$s/lru/cache/dead.mmu"
YA_ELAB_CACHE_MIB=1 bash ya-elab/cache.sh publish "$s/lru/new" "$s/lru/cache"
[[ $(cd "$s/lru/cache" && ls -A | LC_ALL=C sort) == "$(printf '%s\n' .live.mmu.2 hit.mm0 hit.mmu hit.sum mid.mm0 mid.mmu mid.sum)" ]] ||
	fail "cache: the sweep kept" "$(ls -A "$s/lru/cache")"
echo "cache: over its size, a publish removes the least recently hit entries, and what dead publishes left a day later"

# effects: MM1 Lisp on hidden state (get-decl at load time, an atom map a later file inserts into, a
# ref counting across theorems and files, focus, a goal walk with set! of metavariables, have, a
# formula as Lisp, an antiquotation in a statement, a recursive function of variable arity); the
# units whose Lisp changed the world get no cache entry, so on the cache only lib.mm1 hits
prove "$s/effects-cold" $r/effects root
prove "$s/effects-fresh" $r/effects root "$s/effects.cache"
prove "$s/effects-warm" $r/effects root "$s/effects.cache"
grep -qx 'cache: 1 hits, 3 misses, 0 entries that did not match their sum made again' "$s/effects-warm/root.cache" ||
	fail "effects: hits on the warm cache" "$(<"$s/effects-warm/root.cache")"
cmp "$s/effects-cold/root.mmu" "$s/effects-fresh/root.mmu" && cmp "$s/effects-cold/root.mmu" "$s/effects-warm/root.mmu" ||
	fail "effects: the MMU differs on the cache"
echo "effects: $(grep -o '[0-9]* theorems elaborated' "$s/effects-cold/root.out"), accepted by mm0-rs and mm0-c; on the cache only the unit with no effects hits, the same MMU"

# options: hand-written units, as the transpiler writes them
cp -r $r/options "$s/options"
ln -s "$PWD/ya-elab/core" "$PWD/ya-elab/mm0" "$PWD/ya-elab/out" "$s/options/"
"$lisp" "$s/options/ok.scm" check >"$s/options/ok.out" 2>&1 || fail "options: a sibling's option holds:" "$(tail -3 "$s/options/ok.out")"
code=0
"$lisp" "$s/options/bad.scm" check >"$s/options/bad.out" 2>&1 || code=$?
[[ $code == 1 ]] && grep -q 'error\[fuel\] in th1' "$s/options/bad.out" || fail "options: an imported option does not hold: exit $code" "$(tail -3 "$s/options/bad.out")"
echo "options: set-option holds in its unit and its importers, not in a sibling"

# Cache keys: a unit reading a frozen library, keyed with the run's check arguments
mkdir -p "$s/keys/t"
printf '(define-library (t u)\n\t(import (owl toplevel) (core file))\n\t(export F)\n\t(begin\n\t\t(define F (unit "u.mm1"))\n\t\t(frozen F "lib.mmu" "lib.mm0")))\n' >"$s/keys/t/u.scm"
echo '(sort a)' >"$s/keys/lib.mmu"
echo 'sort a;' >"$s/keys/lib.mm0"
# keyof [CHECK-ARG ...]: the unit's key on a copy of the tree
keyof() {
	local d
	d=$(mktemp -d -p "$s")
	cp -r "$s/keys/." "$d"
	bash ya-elab/cache.sh prepare "$lisp" "$d" "$s/keys.cache" "$d/new" t -- "$@" >/dev/null
	grep -oP '\(unit "u.mm1" "\K[0-9a-f]{64}' "$d/t/u.scm"
}
plain=$(keyof)
[[ $(keyof --out x.mmu --profile) == "$plain" ]] || fail "cache keys: --out or --profile changes the key"
[[ $(keyof --store ref) != "$plain" && $(keyof --fuel 5) != "$plain" ]] || fail "cache keys: --store or --fuel does not change the key"
echo '(sort b)' >"$s/keys/lib.mmu"
[[ $(keyof) != "$plain" ]] || fail "cache keys: the frozen MMU's contents do not change the key"
echo "cache keys: --store, --fuel and a frozen file's contents change a unit's key, --out and --profile do not"
echo OK
