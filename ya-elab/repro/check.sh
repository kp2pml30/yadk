#!/usr/bin/env bash
# Regressions of the transpiled path on small trees: each transpiled by tools/mm1-transpile, proved by
# ya-elab and judged by mm0-rs (exit 0) and mm0-c (exit 0) against its .mm0
# - redef: a def takes a global bound before it as its value then, as mm0-rs compiles it (h, and a
#   def calling the one it replaces); one not bound yet is looked up when it runs (a letrec);
#   group.mm1, a bound reference into a letrec group that binds the name again, is refused, and
#   kinds.mm1, a function defined twice, pure and then effectful
# - scope: a unit is elaborated against its imports only: b's proof names a dummy foo, which c, a
#   sibling b does not import, declares as a term. root.mm1 (c, b) with no cache, on a fresh cache,
#   and on the cache root2.mm1 (b only) filled: accepted each time, the same MMU; also when the
#   entries it hit are removed from the cache once it is prepared. Over its size, a publish removes
#   the least recently hit entries, and what publishes that died left a day later
# - frozen: 2 sibling units importing 1 frozen library (--frozen), as a diamond over it, with no
#   cache and on the cache: accepted, the same MMU
# - effects: MM1 Lisp on hidden state, translated to tactics (ELABORATOR.md E12.4); the units it
#   changes the Lisp world of are not cached
# - diamond: sibling units over 1 library changing its refs, merged by imports as mm0-rs merges them;
#   a ref MM1 would have 2 copies of is an error when read
# - options: set-option holds in its unit and the units importing it only: u sets fuel 0, v, its
#   sibling, proves th1 next to it, w, importing u, runs out of fuel
# - cache keys: the run's --store and --fuel, the contents of the frozen files a unit reads and the text
#   of a library of helpers it imports and --param change its key, a unit setting options it does not
#   import does not; a unit importing after a declaration is no hit
# - hand-written trees on the cache: a unit with only a notation, what a whole hit keeps, a tree
#   prepared already, entries swept or not writable; keys of the options a unit imports and of
#   frozen files, --only and --variants, the memo of prepare
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash ya-elab/repro/check.sh "$@"
fi

[[ -e tools/bin/mm0-c ]] || bash tools/link.sh
bash tools/pins.sh
lisp=$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab
transpile=$(nix build --no-link --print-out-paths .#mm1-transpile)/bin/mm1-transpile
# mm0-rs on 1 CPU: on more it can hang in a race (DECISIONS.md), and a hang fails after 20 min
rs=(timeout 1200 taskset -c 0 "$(readlink -e tools/bin/mm0-rs)")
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
	"$lisp" ya-elab/mm0-join.scm "$(realpath "$dir")/$root.mm0" "$out/$root.joined.mm0" || fail "$root: the .mm0 join failed"
	"${rs[@]}" compile -q "$out/$root.mmu" "$out/$root.mmb" >"$out/$root.rs.log" 2>&1 || fail "$root: mm0-rs:" "$(tail -5 "$out/$root.rs.log")"
	"$c" "$out/$root.mmb" <"$out/$root.joined.mm0" >"$out/$root.c.log" 2>&1 || fail "$root: mm0-c:" "$(tail -5 "$out/$root.c.log")"
	[[ -z $cache ]] || bash ya-elab/cache.sh publish "$lisp" "$out/new" "$cache"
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
code=0
"$transpile" --root $r/redef/kinds.mm1 --own $r/redef --out "$s/kinds" --name t >"$s/kinds.log" 2>&1 || code=$?
[[ $code == 1 ]] && grep -q 'pick is defined twice, as values of different kinds, not mapped' "$s/kinds.log" ||
	fail "redef: kinds.mm1: exit $code" "$(<"$s/kinds.log")"
echo "redef: kinds.mm1, a function defined pure and then effectful, refused"
code=0
"$transpile" --root $r/redef/rest.mm1 --own $r/redef --out "$s/rest" --name t >"$s/rest.log" 2>&1 || code=$?
[[ $code == 1 ]] && grep -q 'f is defined with and without a rest parameter, not mapped' "$s/rest.log" ||
	fail "redef: rest.mm1: exit $code" "$(<"$s/rest.log")"
echo "redef: rest.mm1, a function defined with and without a rest parameter, refused"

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
	"${rs[@]}" compile $r/frozen/lib/lib.mm1 "$s/frozen-$run/lib.mmu" >/dev/null 2>&1 || fail "frozen: mm0-rs cannot export lib.mm1"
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
# left by publishes that died: a temporary file and entry files without their sum, a day old, and a
# temporary file of a publish running now; only the entries count towards the size
for f in .tmp.dead dead.mmu dead.fasl .tmp.live; do head -c 409600 /dev/zero >"$s/lru/cache/$f"; done
touch -d '2 days ago' "$s/lru/cache/.tmp.dead" "$s/lru/cache/dead.mmu" "$s/lru/cache/dead.fasl"
YA_ELAB_CACHE_MIB=1 bash ya-elab/cache.sh publish "$lisp" "$s/lru/new" "$s/lru/cache"
[[ $(cd "$s/lru/cache" && ls -A | LC_ALL=C sort) == "$(printf '%s\n' .tmp.live hit.fasl hit.mmu hit.sum mid.fasl mid.mmu mid.sum)" ]] ||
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
(cd $r/effects && "${rs[@]}" compile -q held.mm1 >"$s/held.rs" 2>&1) || fail "effects: mm0-rs rejects held.mm1:" "$(tail -3 "$s/held.rs")"
code=0
(prove "$s/held" $r/effects held) 2>"$s/held.err" || code=$?
[[ $code == 1 ]] && grep -q 'a ref held in a value, which MM1 reads through here: not mapped' "$s/held.err" ||
	fail "effects: held.mm1: exit $code" "$(<"$s/held.err")"
echo "effects: held.mm1, a ref a parameter holds given to null?, refused"
(cd $r/effects && "${rs[@]}" compile -q truth.mm1 >"$s/truth.rs" 2>&1) || fail "effects: mm0-rs rejects truth.mm1:" "$(tail -3 "$s/truth.rs")"
code=0
(prove "$s/truth" $r/effects truth) 2>"$s/truth.err" || code=$?
[[ $code == 1 ]] && grep -q 'a ref held in a value, tested, which MM1 reads through: not mapped' "$s/truth.err" ||
	fail "effects: truth.mm1: exit $code" "$(<"$s/truth.err")"
echo "effects: truth.mm1, a ref a parameter holds tested by if, refused"
(cd $r/effects && "${rs[@]}" compile -q closed.mm1 >"$s/closed.rs" 2>&1) || fail "effects: mm0-rs rejects closed.mm1:" "$(tail -3 "$s/closed.rs")"
code=0
(prove "$s/closed" $r/effects closed) 2>"$s/closed.err" || code=$?
[[ $code == 1 ]] && grep -q 'the proof term of a closed goal, read: not mapped' "$s/closed.err" ||
	fail "effects: closed.mm1: exit $code" "$(<"$s/closed.err")"
echo "effects: closed.mm1, a closed goal's proof read past goal?, refused"
"$transpile" --root $r/effects/fails.mm1 --own $r/effects --out "$s/fails" --name t >"$s/fails.log" 2>&1 ||
	fail "effects: fails.mm1: transpiler:" "$(<"$s/fails.log")"
grep -q '(mm1-error "boom")' "$s/fails/fails.scm" && ! grep -q '(error "boom")' "$s/fails/fails.scm" ||
	fail "effects: fails.mm1: an error among effects is not a tactic failure:" "$(grep boom "$s/fails/fails.scm")"
echo "effects: fails.mm1, an error among effects is a tactic failure"
code=0
"$transpile" --root $r/effects/bound.mm1 --own $r/effects --out "$s/bound" --name t >"$s/bound.log" 2>&1 || code=$?
[[ $code == 1 ]] && grep -q "an mvar pattern's boundness #t is not mapped, only _" "$s/bound.log" ||
	fail "effects: bound.mm1: exit $code" "$(<"$s/bound.log")"
echo "effects: bound.mm1, an mvar pattern matching boundness #t, refused"
code=0
"$transpile" --root $r/effects/anti.mm1 --own $r/effects --out "$s/anti" --name t >"$s/anti.log" 2>&1 || code=$?
[[ $code == 1 ]] && grep -q "q1: the antiquotation ,(begin (tick) 'a) of its statement runs effects" "$s/anti.log" ||
	fail "effects: anti.mm1: exit $code" "$(<"$s/anti.log")"
echo "effects: anti.mm1, a statement whose antiquotation runs effects, refused"
for f in "anti2 d2: the antiquotation ,(begin (tick) 'a) of its value" "anti3 q3: the antiquotation ,[begin (tick) 'a] of its statement"; do
	code=0
	"$transpile" --root "$r/effects/${f%% *}.mm1" --own $r/effects --out "$s/${f%% *}" --name t >"$s/${f%% *}.log" 2>&1 || code=$?
	[[ $code == 1 ]] && grep -qF "${f#* } runs effects" "$s/${f%% *}.log" || fail "effects: ${f%% *}.mm1: exit $code" "$(<"$s/${f%% *}.log")"
done
echo "effects: anti2.mm1 (a def's value) and anti3.mm1 (,[...]) refused"
"$transpile" --root $r/effects/count.mm1 --own $r/effects --out "$s/count" --name t --report "$s/count.report" >"$s/count.log" 2>&1 ||
	fail "effects: count.mm1: transpiler:" "$(<"$s/count.log")"
grep -qx 'construct 1 match' "$s/count.report" && grep -qx 'construct 1 effectful builtin get-goals' "$s/count.report" ||
	fail "effects: count.mm1: the passes dropped are counted:" "$(grep 'match\|get-goals' "$s/count.report")"
echo "effects: count.mm1, an effectful function's dropped pure pass is not counted"

# diamond: siblings a and b import lib and change its refs; each theorem holds only on the world
# mm0-rs gives (it compiles each root): siblings' fresh refs are 2 refs, the last import's
# globals win, also back to an earlier import's when imported again; a ref that a's own global and
# lib's both reach, changed by a and b, is 2 copies in MM1 and an error when read
for root in root again clash temps; do
	(cd $r/diamond && "${rs[@]}" compile -q $root.mm1 >"$s/diamond-$root.rs" 2>&1) || fail "diamond: mm0-rs rejects $root.mm1:" "$(tail -3 "$s/diamond-$root.rs")"
done
prove "$s/diamond" $r/diamond root
prove "$s/diamond" $r/diamond again
prove "$s/diamond" $r/diamond temps
code=0
(prove "$s/diamond" $r/diamond clash) 2>"$s/diamond-clash.err" || code=$?
[[ $code == 1 ]] && grep -q 'error\[tactic\] in c1: the ref lib.mm1#0 of lib.mm1 is changed differently by b.mm1' "$s/diamond-clash.err" ||
	fail "diamond: clash.mm1: exit $code" "$(<"$s/diamond-clash.err")"
echo "diamond: root, again accepted as mm0-rs elaborates them; clash refused: $(grep -o 'the ref [^:]*: MM1' "$s/diamond-clash.err" | head -1)"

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
# --param; a unit that sets options, which hold in it and its importers only: u does not import it
printf '(define-library (t o)\n\t(import (owl toplevel) (core file))\n\t(export F)\n\t(begin\n\t\t(define F (unit "o.mm1"))\n\t\t(set-option F fuel 5)))\n' >"$s/keys/t/o.scm"
plain=$(keyof)
sed -i "s/fuel 5/fuel 6/" "$s/keys/t/o.scm"
[[ $(keyof) == "$plain" ]] || fail "cache keys: a unit that sets options and is not imported changes the key"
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
echo "cache keys: --store, --fuel, --param, a frozen file's contents and a helper library's text change a unit's key, --out, --profile and a unit setting options it does not import do not; a unit importing after a declaration is no hit"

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
	local d=$s/run/$1
	mkdir -p "$d"
	hand "$d/cold" "$2" || fail "$1: no cache:" "$(tail -n 3 "$d/cold/check.out")"
	hand "$d/fill" "$2" "$d/cache" || fail "$1: fresh cache:" "$(tail -n 3 "$d/fill/cache.out" "$d/fill/check.out")"
	hand "$d/warm" "$2" "$d/cache" || fail "$1: filled cache:" "$(tail -n 3 "$d/warm/cache.out" "$d/warm/check.out")"
	[[ $(head -1 "$d/warm/cache.out") == "$3" ]] || fail "$1: on the filled cache: $(head -1 "$d/warm/cache.out")"
	cmp "$d/cold/out.mmu" "$d/fill/out.mmu" && cmp "$d/cold/out.mmu" "$d/warm/out.mmu" || fail "$1: the MMU differs on the cache"
}
nb "$s/nb"
warm nb "$s/nb" 'cache: 3 hits, 0 misses, 0 entries that did not match their sum made again'
echo "cache: a unit with only a notation is a hit, the same MMU"
# a tree prepared already, its units keyed or hits, is refused: a run would write under its old keys
d=$s/run/nb
for t in fill warm; do
	code=0
	bash ya-elab/cache.sh prepare "$lisp" "$d/$t" "$d/cache" "$d/$t/again" t -- --fuel 6 >"$d/$t/again.out" 2>&1 || code=$?
	((code == 1)) && grep -q 'was prepared already' "$d/$t/again.out" || fail "cache: a tree prepared already: exit $code" "$(<"$d/$t/again.out")"
done
# also when its prepared libraries are not among those prepared again, but reached from them
mkdir -p "$d/warm/u"
code=0
bash ya-elab/cache.sh prepare "$lisp" "$d/warm" "$d/cache" "$d/warm/again2" u >"$d/warm/again2.out" 2>&1 || code=$?
((code == 1)) && grep -q 'was prepared already' "$d/warm/again2.out" || fail "cache: a tree prepared already, other dirs: exit $code" "$(<"$d/warm/again2.out")"
echo "cache: a tree prepared already is refused"
# an entry with its sum and no MMU, as a sweep leaves it, is a miss, not one that did not match its sum
cp -r "$d/cache" "$d/swept"
rm "$d/swept/$(awk '$1 == "t/a.scm" { print $2 }' "$d/fill/new/keys").mmu"
hand "$d/sweep" "$s/nb" "$d/swept" || fail "cache: a swept entry:" "$(tail -n 3 "$d/sweep/cache.out" "$d/sweep/check.out")"
[[ $(head -1 "$d/sweep/cache.out") == 'cache: 2 hits, 1 misses, 0 entries that did not match their sum made again' ]] ||
	fail "cache: a swept entry: $(head -1 "$d/sweep/cache.out")"
# what prepare cannot write fails it: a library, the tree of the cut hits
nb "$d/ro" && chmod a-w "$d/ro/t/a.scm"
nb "$d/treeless" && mkdir -p "$d/treeless/new/hit/tree.fasl"
cannot=(treeless)
# as root, a file not writable is
[[ $(id -u) == 0 ]] || cannot+=(ro)
for t in "${cannot[@]}"; do
	code=0
	bash ya-elab/cache.sh prepare "$lisp" "$d/$t" "$d/cache" "$d/$t/new" t >"$d/$t.out" 2>&1 || code=$?
	((code == 1)) && grep -q '^cache: cannot write' "$d/$t.out" || fail "cache: $t: exit $code" "$(<"$d/$t.out")"
done
echo "cache: an entry with no MMU is a miss; prepare fails when it cannot write a library or the tree"

# The lines a hit keeps, on a whole hit ((list 1), no declaration, makes a unit whole): a head
# with a multibyte character after it, a comment line in a declaration, and a form that binds F
# again, which makes no hit
nb "$s/mb"
pad=$(printf '%056d' 0 | tr 0 x)
sed -i "s|^\t\t(sort F wff provable)\$|\t\t(list 1)\n\t\t(sort F wff provable) # $pad\xc3\xa9|" "$s/mb/t/a.scm"
warm multibyte "$s/mb" 'cache: 3 hits, 0 misses, 0 entries that did not match their sum made again'
nb "$s/cm"
sed -i 's|^\t\t(axiom F ax ((a b wff)) #"a /\\ b")))$|\t\t(list 1)\n\t\t(axiom F ax ((a b wff))\n\t\t# its statement\n\t\t\t#"a /\\ b")))|' "$s/cm/t/c.scm"
grep -q '# its statement' "$s/cm/t/c.scm" || fail "comment: the library was not changed"
warm comment "$s/cm" 'cache: 3 hits, 0 misses, 0 entries that did not match their sum made again'
nb "$s/rebind"
sed -i "s|^\t\t(term F an ((a b wff)) wff)))\$|\t\t(term F an ((a b wff)) wff)\n\t\t(list 1)\n\t\t(define-values (F z) (values (put F 'decls (cons (list 'sort 'foo 'pub \"sort foo;\" #f) (get F 'decls '()))) 1))))|" "$s/rebind/t/a.scm"
sed -i 's|^term an (a b: wff): wff;$|&\nsort foo;|' "$s/rebind/x.mm0"
grep -q define-values "$s/rebind/t/a.scm" && grep -q foo "$s/rebind/x.mm0" || fail "rebind: the tree was not changed"
warm rebind "$s/rebind" 'cache: 2 hits, 1 misses, 0 entries that did not match their sum made again'
nb "$s/blank"
sed -i 's|^\t\t(define F (unit "a.mm1"))$|&\n\t\t(list 1)|' "$s/blank/t/a.scm"
printf '\n\t\n' >>"$s/blank/t/a.scm"
warm blank "$s/blank" 'cache: 3 hits, 0 misses, 0 entries that did not match their sum made again'
echo "cache: a whole hit keeps a head cut at a multibyte character, a comment line in a declaration and blank lines at the end whole; a unit binding F again is no hit"

# key TREE ID [CHECK-ARG ...]: the key of the unit ID on a copy of TREE
key() {
	local d
	d=$(mktemp -d -p "$s")
	cp -r "$1/." "$d"
	bash ya-elab/cache.sh prepare "$lisp" "$d" "$s/key.cache" "$d/new" t -- "${@:3}" >/dev/null
	awk -v id="$2" '$1 == id { print $2 }' "$d/new/keys"
}
# unit NAME IMPORTS FORMS DIR: DIR/t/NAME.scm, the unit NAME.mm1, IMPORTS and FORMS with escapes
unit() { printf '(define-library (t %s)\n\t(import (owl toplevel) (core file)%b)\n\t(export F)\n\t(begin\n\t\t(define F (unit "%s.mm1"))%b))\n' "$1" "$2" "$1" "$3" >"$4/t/$1.scm"; }
# options: set-option holds in its unit and the units importing it, directly or not, so only those
# options are in a unit's key: not those of a unit the program imports and it does not. The program
# runs u, o, w and z: y imports o, z imports w, w imports o1 and o2 in turn
mkdir -p "$s/opt/t"
printf '(import (core file)\n\t(prefix (only (t u) F) u:)\n\t(prefix (only (t o) F) o:)\n\t(prefix (only (t w) F) w:)\n\t(prefix (only (t z) F) z:))\n(define P (proof-file "x.mm0"))\n(import-unit P u:F)\n(import-unit P o:F)\n(import-unit P w:F)\n(import-unit P z:F)\n(define main (proof-main P))\n' >"$s/opt/top.scm"
unit u '' '\n\t\t(sort F a)' "$s/opt"
unit o '\n\t\t(only (t p) v)' '\n\t\t(set-option F extra-args v)' "$s/opt"
printf '(define-library (t p)\n\t(import (owl toplevel))\n\t(export v)\n\t(begin\n\t\t(define v #f)))\n' >"$s/opt/t/p.scm"
unit y '\n\t\t(prefix (only (t o) F) o:)' '\n\t\t(import-unit F o:F)\n\t\t(sort F b)' "$s/opt"
unit o1 '' '\n\t\t(set-option F fuel 5)' "$s/opt"
unit o2 '' '\n\t\t(set-option F fuel 6)' "$s/opt"
unit w '\n\t\t(prefix (only (t o1) F) o1:)\n\t\t(prefix (only (t o2) F) o2:)' '\n\t\t(import-unit F o1:F)\n\t\t(import-unit F o2:F)' "$s/opt"
unit z '\n\t\t(prefix (only (t w) F) w:)' '\n\t\t(import-unit F w:F)\n\t\t(sort F c)' "$s/opt"
u=$(key "$s/opt" t/u.scm) y=$(key "$s/opt" t/y.scm)
sed -i 's/v #f/v #t/' "$s/opt/t/p.scm"
[[ $(key "$s/opt" t/u.scm) == "$u" ]] || fail "cache keys: the options of a unit the program imports and u does not change u's key"
[[ $(key "$s/opt" t/y.scm) != "$y" ]] || fail "cache keys: the options of an imported unit, by the library it reads them from, do not change the key"
z=$(key "$s/opt" t/z.scm)
sed -i 's/fuel 5/fuel 7/' "$s/opt/t/o1.scm"
[[ $(key "$s/opt" t/u.scm) == "$u" ]] || fail "cache keys: the options of a unit the program imports and u does not change u's key"
[[ $(key "$s/opt" t/z.scm) != "$z" ]] || fail "cache keys: an option of a unit imported through another does not change the key"
z=$(key "$s/opt" t/z.scm)
unit w '\n\t\t(prefix (only (t o1) F) o1:)\n\t\t(prefix (only (t o2) F) o2:)' '\n\t\t(import-unit F o2:F)\n\t\t(import-unit F o1:F)' "$s/opt"
[[ $(key "$s/opt" t/z.scm) != "$z" ]] || fail "cache keys: the order options merge in does not change the key"
[[ $(key "$s/opt" t/u.scm) == "$u" ]] || fail "cache keys: the order of options u does not import changes its key"
# a sibling importing the same unit that sets options is no part of the key
mkdir -p "$s/share/t"
unit o '' '\n\t\t(set-option F fuel 5)' "$s/share"
unit u '\n\t\t(prefix (only (t o) F) o:)' '\n\t\t(import-unit F o:F)\n\t\t(sort F a)' "$s/share"
printf '(import (core file) (prefix (only (t u) F) top:))\n(define P (proof-file "x.mm0"))\n(import-unit P top:F)\n(define main (proof-main P))\n' >"$s/share/top.scm"
plain=$(key "$s/share" t/u.scm)
unit v '\n\t\t(prefix (only (t o) F) o:)' '\n\t\t(import-unit F o:F)\n\t\t(sort F b)' "$s/share"
[[ $(key "$s/share" t/u.scm) == "$plain" ]] || fail "cache keys: a unit the program does not import changes the key"
sed -i 's/fuel 5/fuel 6/' "$s/share/t/o.scm"
[[ $(key "$s/share" t/u.scm) != "$plain" ]] || fail "cache keys: an option of an imported unit does not change the key"
# keys made from the memo are those made from the texts
mkdir -p "$s/unk/t"
unit u '' '\n\t\t(sort F a)' "$s/unk"
unit x1 '' '\n\t\t# a comment' "$s/unk"
unit x2 '' '\n\t\t# a comment' "$s/unk"
[[ $(key "$s/unk" t/u.scm) == "$(key "$s/unk" t/u.scm)" ]] || fail "cache keys: the memo of prepare changes a key"
# --param given empty is not --param not given
[[ $(key "$s/opt" t/u.scm --param '') != "$(key "$s/opt" t/u.scm)" ]] || fail "cache keys: --param '' is no --param"
# with --only or --variants no unit gets a key or is cut
for a in --only --variants; do
	d=$(mktemp -d -p "$s")
	cp -r "$s/opt/." "$d"
	bash ya-elab/cache.sh prepare "$lisp" "$d" "$s/key.cache" "$d/new" t -- $a x >"$d/out"
	diff -r "$s/opt/t" "$d/t" >/dev/null && [[ ! -s $d/new/keys ]] || fail "cache: $a: the tree was prepared" "$(<"$d/out")"
done
echo "cache keys: the options of the units a unit imports, directly or not, the order they merge in and --param '' change its key, those of a unit it does not import do not; --only and --variants prepare nothing"

# frozen files: a .mm0's imports change the key; read as file.scm reads them, from the proof file's
# directory as it is named, with .. taken lexically; a missing one fails prepare
mkdir -p "$s/fz/t" "$s/sym/deep/tree/t"
unit u '' '\n\t\t(frozen F "lib.mmu" "lib.mm0")' "$s/fz"
echo '(sort a)' >"$s/fz/lib.mmu"
printf 'import "dep.mm0";\nsort a;\n' >"$s/fz/lib.mm0"
echo 'sort b;' >"$s/fz/dep.mm0"
plain=$(key "$s/fz" t/u.scm)
echo 'sort c;' >"$s/fz/dep.mm0"
[[ $(key "$s/fz" t/u.scm) != "$plain" ]] || fail "cache keys: the import of a frozen .mm0 does not change the key"
rm "$s/fz/lib.mmu"
code=0
bash ya-elab/cache.sh prepare "$lisp" "$s/fz" "$s/key.cache" "$s/fz/new" t >"$s/fz.out" 2>&1 || code=$?
((code == 1)) && grep -q 'cannot read the frozen file' "$s/fz.out" || fail "cache: a missing frozen file: exit $code" "$(<"$s/fz.out")"
unit v '' '\n\t\t(frozen F "../lib.mmu")' "$s/sym/deep/tree"
ln -s deep/tree "$s/sym/link"
echo '(sort a)' >"$s/sym/lib.mmu"
echo '(sort a)' >"$s/sym/deep/lib.mmu"
symkey() {
	rm -rf "$s/sym/deep/tree/new"
	cp "$s/sym/deep/tree/t/v.scm" "$s/sym/v.scm"
	bash ya-elab/cache.sh prepare "$lisp" "$s/sym/link" "$s/key.cache" "$s/sym/link/new" t >/dev/null
	awk '$1 == "t/v.scm" { print $2 }' "$s/sym/link/new/keys"
	cp "$s/sym/v.scm" "$s/sym/deep/tree/t/v.scm"
}
plain=$(symkey)
echo '(sort b)' >"$s/sym/lib.mmu"
[[ $(symkey) != "$plain" ]] || fail "cache keys: a frozen file is not read from the proof file's directory as it is named"
echo "cache keys: a frozen .mm0's imports change a unit's key, read as file.scm reads them; a missing frozen file fails prepare"

# the memo of prepare: facts of the text only, keyed by the build
mkdir -p "$s/memo"
memo() {
	local d=$s/memo/$1
	cp -r "$s/nb" "$d"
	mkdir -p "$d/new/hit"
	"$lisp" ya-elab/cache.scm prepare "$d" "$s/memo/cache" "$d/new" --build "$s/memo/build" \
		--files "$d"/t/*.scm --roots "$d/top.scm" --check >/dev/null
	find "$s/memo/cache/prepare" -type f | wc -l
}
echo 1 >"$s/memo/build"
n=$(memo 1)
echo 2 >"$s/memo/build"
(($(memo 2) > n)) || fail "cache: the memo of prepare is not keyed by the build"
! grep -rqa 'wff provable' "$s/memo/cache/prepare" || fail "cache: the memo of prepare keeps text"
echo "cache: the memo of prepare keeps facts only, keyed by the build"
echo OK
