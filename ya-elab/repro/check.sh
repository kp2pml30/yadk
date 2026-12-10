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
# - cache keys: the run's --store and --fuel, the contents of the frozen files a unit reads and the text
#   of a library of helpers it imports, --param and a library that sets options change its key; a unit
#   importing after a declaration is no hit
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
	"$transpile" --root "$dir/$root.mm1" --own "$dir" --out "$out/t" --name t >"$out/$root.transpile" 2>&1 ||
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
	[[ -z $cache ]] || bash ya-elab/cache.sh publish "$lisp" "$out/new" "$cache"
}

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
# a run reads the links prepare made: the entries it hit removed from the cache before it runs
cp -r "$s/cache2" "$s/cache3"
prove "$s/gone" $r/scope root "$s/cache3" find "$s/cache3" \( -name '*.mmu' -o -name '*.fasl' \) -delete
grep -qx 'cache: 3 hits, 1 misses, 0 entries that did not match their sum made again' "$s/gone/root.cache" && cmp "$s/cold/root.mmu" "$s/gone/root.mmu" ||
	fail "cache: a run whose entries were removed after prepare" "$(<"$s/gone/root.cache")"
echo "cache: a run whose hit entries are removed from the cache after prepare reads its own links, the same MMU"
# over its size, a publish removes the least recently hit entries: 3 of 400 KiB in a cache of 1 MiB
mkdir -p "$s/lru/cache" "$s/lru/new"
for k in old mid hit; do
	head -c 409600 /dev/zero >"$s/lru/cache/$k.mmu"
	: >"$s/lru/cache/$k.fasl"
	bash ya-elab/cache.sh sum "$lisp" "$s/lru/cache" "$k"
done
touch -d '3 days ago' "$s/lru/cache/old.sum" "$s/lru/cache/hit.sum"
touch -d '2 days ago' "$s/lru/cache/mid.sum"
touch -c "$s/lru/cache/hit.sum"
YA_ELAB_CACHE_MIB=1 bash ya-elab/cache.sh publish "$lisp" "$s/lru/new" "$s/lru/cache"
[[ $(cd "$s/lru/cache" && ls) == "$(printf '%s\n' hit.fasl hit.mmu hit.sum mid.fasl mid.mmu mid.sum)" ]] ||
	fail "cache: the sweep kept" "$(ls "$s/lru/cache")"
echo "cache: over its size, a publish removes the least recently hit entries"

# Cache keys: a unit reading a frozen library, keyed with the run's check arguments
mkdir -p "$s/keys/t"
printf '(define-library (t u)\n\t(import (owl toplevel) (core file)\n\t\t(only (t h) x))\n\t(export F)\n\t(begin\n\t\t(define F (unit "u.mm1"))\n\t\t(frozen F "lib.mmu" "lib.mm0")))\n' >"$s/keys/t/u.scm"
# a library of helpers, not a unit
printf '(define-library (t h)\n\t(import (owl toplevel))\n\t(export x)\n\t(begin\n\t\t(define x 1)))\n' >"$s/keys/t/h.scm"
echo '(sort a)' >"$s/keys/lib.mmu"
echo 'sort a;' >"$s/keys/lib.mm0"
# keyof [CHECK-ARG ...]: the unit's key on a copy of the tree
keyof() {
	local d
	d=$(mktemp -d -p "$s")
	cp -r "$s/keys/." "$d"
	bash ya-elab/cache.sh prepare "$lisp" "$d" "$s/keys.cache" "$d/new" t -- "$@" >/dev/null
	grep -oP '\(unit "u.mm1" "\K[0-9a-z]{52}' "$d/t/u.scm"
}
plain=$(keyof)
[[ $(keyof --out x.mmu --profile) == "$plain" ]] || fail "cache keys: --out or --profile changes the key"
[[ $(keyof --store ref) != "$plain" && $(keyof --fuel 5) != "$plain" ]] || fail "cache keys: --store or --fuel does not change the key"
echo '(sort b)' >"$s/keys/lib.mmu"
[[ $(keyof) != "$plain" ]] || fail "cache keys: the frozen MMU's contents do not change the key"
plain=$(keyof)
sed -i "s/x 1/x 2/" "$s/keys/t/h.scm"
[[ $(keyof) != "$plain" ]] || fail "cache keys: the text of a library of helpers it imports does not change the key"
# a library that sets options, which apply to every unit, imported or not, and --param
printf '(define-library (t o)\n\t(import (owl toplevel) (core file))\n\t(export F)\n\t(begin\n\t\t(define F (unit "o.mm1"))\n\t\t(set-option F fuel 5)))\n' >"$s/keys/t/o.scm"
plain=$(keyof)
sed -i "s/fuel 5/fuel 6/" "$s/keys/t/o.scm"
[[ $(keyof) != "$plain" ]] || fail "cache keys: a library that sets options does not change the key"
[[ $(keyof --param p) != "$(keyof)" ]] || fail "cache keys: --param does not change the key"
# a unit importing after a declaration is no hit: its stub would put the declaration first
mkdir -p "$s/late/t"
printf '(define-library (t w)\n\t(import (owl toplevel) (core file)\n\t\t(prefix (only (t o) F) o:))\n\t(export F)\n\t(begin\n\t\t(define F (unit "w.mm1"))\n\t\t(sort F a)\n\t\t(import-unit F o:F)))\n' >"$s/late/t/w.scm"
cp "$s/keys/t/o.scm" "$s/late/t/"
late() {
	local d
	d=$(mktemp -d -p "$s")
	cp -r "$s/late/." "$d"
	bash ya-elab/cache.sh prepare "$lisp" "$d" "$s/late.cache" "$d/new" t >"$d/out"
	head -1 "$d/out"
	grep -oP '\(unit "w.mm1" "\K[0-9a-z]{52}' "$d/t/w.scm" || true
}
k=$(late | tail -1)
[[ -n $k ]] || fail "cache: no key for a unit importing after a declaration"
: >"$s/late.cache/$k.mmu"
: >"$s/late.cache/$k.fasl"
bash ya-elab/cache.sh sum "$lisp" "$s/late.cache" "$k"
[[ $(late | head -1) == 'cache: 0 hits, 2 misses, 0 entries that did not match their sum made again' ]] ||
	fail "cache: a unit importing after a declaration is a hit"
echo "cache keys: --store, --fuel, --param, a frozen file's contents, a helper library's text and a library that sets options change a unit's key, --out and --profile do not; a unit importing after a declaration is no hit"

# Hand-written trees: a sort and a term in a, b importing a with only a notation, c an axiom using it
nb() {
	mkdir -p "$1/t"
	printf '(define-library (t a)\n\t(import (owl toplevel) (core file))\n\t(export F)\n\t(begin\n\t\t(define F (unit "a.mm1"))\n\t\t(sort F wff provable)\n\t\t(term F an ((a b wff)) wff)))\n' >"$1/t/a.scm"
	printf '(define-library (t b)\n\t(import (owl toplevel) (core file)\n\t\t(prefix (only (t a) F) a:))\n\t(export F)\n\t(begin\n\t\t(define F (unit "b.mm1"))\n\t\t(import-unit F a:F)\n\t\t(infixl F an #"/\\" 34)))\n' >"$1/t/b.scm"
	printf '(define-library (t c)\n\t(import (owl toplevel) (core file)\n\t\t(prefix (only (t b) F) b:))\n\t(export F)\n\t(begin\n\t\t(define F (unit "c.mm1"))\n\t\t(import-unit F b:F)\n\t\t(axiom F ax ((a b wff)) #"a /\\ b")))\n' >"$1/t/c.scm"
	printf '(import (core file) (prefix (only (t c) F) top:))\n(define P (proof-file "x.mm0"))\n(import-unit P top:F)\n(define main (proof-main P))\n' >"$1/top.scm"
	printf 'provable sort wff;\nterm an (a b: wff): wff;\ninfixl an: $/\\$ prec 34;\naxiom ax (a b: wff): $ a /\\ b $;\n' >"$1/x.mm0"
}
# hand OUT SRC [CACHE [CHECK-ARG ...]]: a copy of the tree SRC in OUT checked into OUT/out.mmu, on the
# result cache CACHE if given (what prepare says in OUT/cache.out), its entries then published
hand() {
	local out=$1 src=$2 cache=${3:-} opts=()
	shift $(($# < 3 ? $# : 3))
	cp -r "$src" "$out"
	ln -sfn "$PWD/ya-elab/core" "$PWD/ya-elab/mm0" "$PWD/ya-elab/out" "$out/"
	if [[ -n $cache ]]; then
		bash ya-elab/cache.sh prepare "$lisp" "$out" "$cache" "$out/new" t -- "$@" >"$out/cache.out" 2>&1 || return 1
		opts=(--cache "$out/new")
	fi
	"$lisp" "$out/top.scm" check --out "$out/out.mmu" "${opts[@]}" "$@" >"$out/check.out" 2>&1 || return 1
	[[ -z $cache ]] || bash ya-elab/cache.sh publish "$lisp" "$out/new" "$cache"
}
# warm NAME SRC LINE: SRC checked with no cache, on a fresh cache and on it filled, the same MMU, LINE
# what prepare says on the filled cache
warm() {
	local d=$s/$1
	mkdir -p "$d"
	hand "$d/cold" "$2" || fail "$1: no cache:" "$(tail -3 "$d/cold/check.out")"
	hand "$d/fill" "$2" "$d/cache" || fail "$1: fresh cache:" "$(tail -3 "$d/fill/cache.out" "$d/fill/check.out")"
	hand "$d/warm" "$2" "$d/cache" || fail "$1: filled cache:" "$(tail -3 "$d/warm/cache.out" "$d/warm/check.out")"
	[[ $(head -1 "$d/warm/cache.out") == "$3" ]] || fail "$1: on the filled cache: $(head -1 "$d/warm/cache.out")"
	cmp "$d/cold/out.mmu" "$d/fill/out.mmu" && cmp "$d/cold/out.mmu" "$d/warm/out.mmu" || fail "$1: the MMU differs on the cache"
}
nb "$s/nb"
warm nb "$s/nb" 'cache: 3 hits, 0 misses, 0 entries that did not match their sum made again'
echo "cache: a unit with only a notation is a hit, the same MMU"
echo OK
