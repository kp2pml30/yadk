#!/usr/bin/env bash
# Regressions of the transpiled path on small trees: each transpiled by tools/mm1-transpile, proved by
# ya-elab and judged by mm0-rs (exit 0) and mm0-c (exit 0) against its .mm0
# - redef: a def takes a global bound before it as its value then, as mm0-rs compiles it (h, and a
#   def calling the one it replaces); one not bound yet is looked up when it runs (a letrec);
#   group.mm1, a bound reference into a letrec group that binds the name again, is refused, and
#   kinds.mm1, a function defined twice, pure and then effectful; fn? of functions of each kind and of
#   other values
# - scope: a unit is elaborated against its imports only: b's proof names a dummy foo, which c, a
#   sibling b does not import, declares as a term. root.mm1 (c, b) with no cache, on a fresh cache,
#   and on the cache root2.mm1 (b only) filled: accepted each time, the same MMU
# - frozen: 2 sibling units importing 1 frozen library (--frozen), as a diamond over it, with no
#   cache and on the cache: accepted, the same MMU
# - dummies: a tactic of the file's own walks the metavariables left and sets each to a dummy
# - exports: a name that a --committed library next to its .mm1 does not export is refused
# - effects: MM1 Lisp on hidden state, translated to tactics (ELABORATOR.md E12.4); the units it
#   changes the Lisp world of are not cached
# - diamond: sibling units over 1 library changing its refs, merged by imports as mm0-rs merges them;
#   a ref MM1 would have 2 copies of is an error when read
# - options: set-option holds in its unit and the units importing it only: u sets fuel 0, v, its
#   sibling, proves th1 next to it, w, importing u, runs out of fuel
# - cache keys: the run's --store and --fuel, --out's format, the contents of the frozen files a unit reads and the text
#   of a library of helpers it imports and --param change its key, a unit setting options it does not
#   import does not; a unit importing after a declaration is no hit
# - hand-written trees: notation-only units, missing entries, unwritable cache, imported options,
#   frozen files, --only and --variants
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

# prove OUT DIR ROOT [CACHE]: transpile, elaborate and judge against DIR/ROOT.mm0 joined
prove() {
	local out=$1 dir=$2 root=$3 cache=${4:-} opts=()
	mkdir -p "$out"
	ln -sfn "$PWD/ya-elab/core" "$PWD/ya-elab/mm0" "$PWD/ya-elab/out" "$out/"
	"$transpile" --root "$dir/$root.mm1" --own "$dir" --out "$out/t" --name t "${targs[@]}" >"$out/$root.transpile" 2>&1 ||
		fail "$root: transpiler:" "$(<"$out/$root.transpile")"
	printf '(import (core file) (core main) (prefix (only (t %s) F) top:))\n(define P (proof-file "%s"))\n(import-unit P top:F)\n(define main (proof-main P))\n' \
		"$root" "$(realpath --relative-to="$out" "$dir/$root.mm0")" >"$out/$root.scm"
	[[ -z $cache ]] || opts=(--cache "$cache" --cache-trace)
	"$lisp" "$out/$root.scm" check --out "$out/$root.mmu" "${opts[@]}" >"$out/$root.out" 2>&1 || fail "$root: elaboration:" "$(tail -5 "$out/$root.out")"
	"$lisp" ya-elab/mm0-join.scm "$(realpath "$dir")/$root.mm0" "$out/$root.joined.mm0" || fail "$root: the .mm0 join failed"
	"${rs[@]}" compile -q "$out/$root.mmu" "$out/$root.mmb" >"$out/$root.rs.log" 2>&1 || fail "$root: mm0-rs:" "$(tail -5 "$out/$root.rs.log")"
	"$c" "$out/$root.mmb" <"$out/$root.joined.mm0" >"$out/$root.c.log" 2>&1 || fail "$root: mm0-c:" "$(tail -5 "$out/$root.c.log")"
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
grep -qx 'cache: 0 hits, 4 misses' "$s/fresh/root.out" &&
	grep -qx 'cache: 2 hits, 2 misses' "$s/warm/root.out" ||
	fail "scope: hits" "$(cat "$s"/{fresh,warm}/root.out)"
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

# dummies: a tactic written in MM1 gives each metavariable left a dummy
prove "$s/dummies" $r/dummies root
grep -q '((aux1 set))' "$s/dummies/root.mmu" || fail "dummies: same1 has no dummy aux1" "$(<"$s/dummies/root.mmu")"
echo "dummies: root.mm1's own tactic names the dummy its proof leaves"

# exports: a root using a Lisp global of a committed base: kept.mm1 one its library exports, gone.mm1
# one that only base/lib.mm1 has
exports() { "$transpile" --root $r/exports/$1.mm1 --own $r/exports --committed $r/exports/base base --out "$s/exports" --name t >"$s/$1.log" 2>&1; }
exports kept || fail "exports: kept.mm1:" "$(<"$s/kept.log")"
code=0
exports gone || code=$?
[[ $code == 1 ]] && grep -q 'gone.mm1: gone of base/lib.mm1 is not exported by its committed library' "$s/gone.log" ||
	fail "exports: gone.mm1: exit $code" "$(<"$s/gone.log")"
echo "exports: gone.mm1, using what a committed library does not export, refused"

# effects: MM1 Lisp on hidden state (get-decl at load time, an atom map a later file inserts into, a
# ref counting across theorems and files, focus, a goal walk with set! of metavariables, have, a
# formula as Lisp, an antiquotation in a statement, a recursive function of variable arity); the
# units whose Lisp changed the world get no cache entry, so on the cache only lib.mm1 hits
prove "$s/effects-cold" $r/effects root
prove "$s/effects-fresh" $r/effects root "$s/effects.cache"
while read -r key; do
	[[ -e $s/effects.cache/$key ]] || "$lisp" "$r/seed-unit.scm" "$s/effects.cache" "$key" empty
done < <(awk '$1 == "cache-unit" {print $3}' "$s/effects-fresh/root.out")
prove "$s/effects-warm" $r/effects root "$s/effects.cache"
grep -qx 'cache: 1 hits, 3 misses' "$s/effects-warm/root.out" ||
	fail "effects: hits on the warm cache" "$(<"$s/effects-warm/root.out")"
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
key() {
	local d lib=${2%.scm} src=$1 name
	shift 2
	d=$(mktemp -d -p "$s")
	name=${lib##*/}.mm1
	printf '(import (core file) (core main) (prefix (only (%s) F) top:))\n(define P (proof-file "x.mm0"))\n(import-unit P top:F)\n(define main (proof-main P))\n' "${lib//\// }" >"$d/top.scm"
	# Some fixtures specify only the unit, not a complete model. Inspect its key before the verdict.
	"$lisp" -I "$PWD/ya-elab" -I "$src" "$d/top.scm" check --base "$src" --cache "$s/key.cache" --cache-trace "$@" >"$d/out" || :
	awk -v u="$name" '$1 == "cache-unit" && $2 == u && $3 ~ /^elab\/unit\// {print $3; seen=1} END {exit !seen}' "$d/out"
}
keyof() { key "$s/keys" t/u.scm "$@"; }
plain=$(keyof)
[[ $(keyof --out "$s/test.mmb" --strip --profile) == "$plain" ]] || fail "cache keys: --out FILE.mmb, --strip or --profile changes the key"
[[ $(keyof --out "$s/test.mmu") != "$plain" ]] || fail "cache keys: MMU and MMB share a key"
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
k=$(key "$s/late" t/w.scm)
[[ ! -e $s/key.cache/$k ]] || fail 'cache: stored a unit importing after a declaration'
echo "cache keys: --store, --fuel, --param, --out FILE.mmu, a frozen file's contents and a helper library's text change a unit's key, --out FILE.mmb, --strip, --profile and a unit setting options it does not import do not; a unit importing after a declaration is no hit"

# Hand-written trees: a sort and a term in a, b importing a with only a notation, c an axiom using it
nb() {
	mkdir -p "$1/t"
	printf '(define-library (t a)\n\t(import (owl toplevel) (core file))\n\t(export F)\n\t(begin\n\t\t(define F (unit "a.mm1"))\n\t\t(sort F wff provable)\n\t\t(term F an ((a b wff)) wff)))\n' >"$1/t/a.scm"
	printf '(define-library (t b)\n\t(import (owl toplevel) (core file)\n\t\t(prefix (only (t a) F) a:))\n\t(export F)\n\t(begin\n\t\t(define F (unit "b.mm1"))\n\t\t(import-unit F a:F)\n\t\t(infixl F an #"/\\" 34)))\n' >"$1/t/b.scm"
	printf '(define-library (t c)\n\t(import (owl toplevel) (core file)\n\t\t(prefix (only (t b) F) b:))\n\t(export F)\n\t(begin\n\t\t(define F (unit "c.mm1"))\n\t\t(import-unit F b:F)\n\t\t(axiom F ax ((a b wff)) #"a /\\ b")))\n' >"$1/t/c.scm"
	printf '(import (core file) (core main) (prefix (only (t c) F) top:))\n(define P (proof-file "x.mm0"))\n(import-unit P top:F)\n(define main (proof-main P))\n' >"$1/top.scm"
	printf 'provable sort wff;\nterm an (a b: wff): wff;\ninfixl an: $/\\$ prec 34;\naxiom ax (a b: wff): $ a /\\ b $;\n' >"$1/x.mm0"
}
# hand OUT SRC [CACHE [CHECK-ARG ...]]: a copy of the tree SRC in OUT checked into OUT/out.mmu, on the
# result cache CACHE if given
hand() {
	local out=$1 src=$2 cache=${3:-} opts=()
	shift $(($# < 3 ? $# : 3))
	cp -r "$src" "$out"
	ln -sfn "$PWD/ya-elab/core" "$PWD/ya-elab/mm0" "$PWD/ya-elab/out" "$out/"
	[[ -z $cache ]] || opts=(--cache "$cache" --cache-trace)
	"$lisp" "$out/top.scm" check --out "$out/out.mmu" "${opts[@]}" "$@" >"$out/check.out" 2>&1 || return 1
}
# warm NAME SRC LINE: SRC checked with no cache, on a fresh cache and on it filled, the same MMU, LINE
# the hit/miss counts on the filled cache
warm() {
	local d=$s/run/$1
	mkdir -p "$d"
	hand "$d/cold" "$2" || fail "$1: no cache:" "$(tail -n 3 "$d/cold/check.out")"
	hand "$d/fill" "$2" "$d/cache" || fail "$1: fresh cache:" "$(tail -n 3 "$d/fill/check.out")"
	hand "$d/warm" "$2" "$d/cache" || fail "$1: filled cache:" "$(tail -n 3 "$d/warm/check.out")"
	grep -Fxq "$3" "$d/warm/check.out" || fail "$1: on the filled cache: $(grep '^cache:' "$d/warm/check.out")"
	cmp "$d/cold/out.mmu" "$d/fill/out.mmu" && cmp "$d/cold/out.mmu" "$d/warm/out.mmu" || fail "$1: the MMU differs on the cache"
}
mkdir -p "$s/origin/t"
cat >"$s/origin/t/gen.scm" <<'SCM'
(define-library (t gen) (import (owl toplevel) (core file) (only (core tactic) state-get)) (export F)
	(begin (define F (unit "origin.mm1")) (sort F wff provable)
		(generate F (λ (env param) (list (list 'pub '(theorem test ((reg p wff ())) ((h p)) p)
			(λ (s) ((refine (if (equal? (state-get s 'file) "origin.mm1") 'h 'wrong-file)) s))))))))
SCM
printf '(import (core file) (core main) (prefix (t gen) g:))\n(define P (proof-file "x.mm0"))\n(import-unit P g:F)\n(define main (proof-main P))\n' >"$s/origin/top.scm"
printf 'provable sort wff;\ntheorem test (p: wff) (h: $p$): $p$;\n' >"$s/origin/x.mm0"
warm origin "$s/origin" 'cache: 1 hits, 0 misses'
nb "$s/nb"
warm nb "$s/nb" 'cache: 3 hits, 0 misses'
echo "cache: a unit with only a notation is a hit, the same MMU"
d=$s/run/nb
k=$(awk '$1 == "cache-unit" && $2 == "b.mm1" { print $3 }' "$d/fill/check.out")
"$lisp" "$r/seed-unit.scm" "$d/cache" "$k" partial
hand "$d/partial" "$s/nb" "$d/cache" && grep -Fxq 'cache: 2 hits, 1 misses' "$d/partial/check.out" && cmp "$d/partial/out.mmu" "$d/cold/out.mmu" || fail 'partial notation step was not rebuilt'
diff -r "$s/nb/t" "$d/warm/t" || fail 'proof sources were rewritten'
cp -r "$d/cache" "$d/swept"
k=$(awk '$1 == "cache-unit" && $2 == "a.mm1" { print $3 }' "$d/fill/check.out")
[[ $k == elab/unit/* && -f $d/swept/$k ]] || fail 'missing a.mm1 blob'
rm -- "$d/swept/$k"
hand "$d/sweep" "$s/nb" "$d/swept" || fail 'cannot use partially evicted cache'
grep -Fxq 'cache: 2 hits, 1 misses' "$d/sweep/check.out" && cmp "$d/sweep/out.mmu" "$d/cold/out.mmu" || fail 'partially evicted cache'
touch "$d/blocked"
hand "$d/unwritable" "$s/nb" "$d/blocked" && cmp "$d/unwritable/out.mmu" "$d/cold/out.mmu" || fail 'unwritable cache changed output'

# The cache keys the loaded library, including multibyte text, comments and rebinding F
nb "$s/mb"
pad=$(printf '%056d' 0 | tr 0 x)
sed -i "s|^\t\t(sort F wff provable)\$|\t\t(list 1)\n\t\t(sort F wff provable) # $pad\xc3\xa9|" "$s/mb/t/a.scm"
warm multibyte "$s/mb" 'cache: 3 hits, 0 misses'
nb "$s/cm"
sed -i 's|^\t\t(axiom F ax ((a b wff)) #"a /\\ b")))$|\t\t(list 1)\n\t\t(axiom F ax ((a b wff))\n\t\t# its statement\n\t\t\t#"a /\\ b")))|' "$s/cm/t/c.scm"
grep -q '# its statement' "$s/cm/t/c.scm" || fail "comment: the library was not changed"
warm comment "$s/cm" 'cache: 3 hits, 0 misses'
nb "$s/rebind"
sed -i "s|^\t\t(term F an ((a b wff)) wff)))\$|\t\t(term F an ((a b wff)) wff)\n\t\t(list 1)\n\t\t(define-values (F z) (values (put F 'decls (cons (list 'sort 'foo 'pub \"sort foo;\" #f) (get F 'decls '()))) 1))))|" "$s/rebind/t/a.scm"
sed -i 's|^term an (a b: wff): wff;$|&\nsort foo;|' "$s/rebind/x.mm0"
grep -q define-values "$s/rebind/t/a.scm" && grep -q foo "$s/rebind/x.mm0" || fail "rebind: the tree was not changed"
warm rebind "$s/rebind" 'cache: 3 hits, 0 misses'
nb "$s/blank"
sed -i 's|^\t\t(define F (unit "a.mm1"))$|&\n\t\t(list 1)|' "$s/blank/t/a.scm"
printf '\n\t\n' >>"$s/blank/t/a.scm"
warm blank "$s/blank" 'cache: 3 hits, 0 misses'
echo "cache: multibyte text, comments, blank lines and rebinding F replay the same MMU"

# unit NAME IMPORTS FORMS DIR: DIR/t/NAME.scm, the unit NAME.mm1, IMPORTS and FORMS with escapes
unit() { printf '(define-library (t %s)\n\t(import (owl toplevel) (core file)%b)\n\t(export F)\n\t(begin\n\t\t(define F (unit "%s.mm1"))%b))\n' "$1" "$2" "$1" "$3" >"$4/t/$1.scm"; }
# options: set-option holds in its unit and the units importing it, directly or not, so only those
# options are in a unit's key: not those of a unit the program imports and it does not. The program
# runs u, o, w and z: y imports o, z imports w, w imports o1 and o2 in turn
mkdir -p "$s/opt/t"
printf '(import (core file) (core main)\n\t(prefix (only (t u) F) u:)\n\t(prefix (only (t o) F) o:)\n\t(prefix (only (t w) F) w:)\n\t(prefix (only (t z) F) z:))\n(define P (proof-file "x.mm0"))\n(import-unit P u:F)\n(import-unit P o:F)\n(import-unit P w:F)\n(import-unit P z:F)\n(define main (proof-main P))\n' >"$s/opt/top.scm"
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
printf '(import (core file) (core main) (prefix (only (t u) F) top:))\n(define P (proof-file "x.mm0"))\n(import-unit P top:F)\n(define main (proof-main P))\n' >"$s/share/top.scm"
plain=$(key "$s/share" t/u.scm)
unit v '\n\t\t(prefix (only (t o) F) o:)' '\n\t\t(import-unit F o:F)\n\t\t(sort F b)' "$s/share"
[[ $(key "$s/share" t/u.scm) == "$plain" ]] || fail "cache keys: a unit the program does not import changes the key"
sed -i 's/fuel 5/fuel 6/' "$s/share/t/o.scm"
[[ $(key "$s/share" t/u.scm) != "$plain" ]] || fail "cache keys: an option of an imported unit does not change the key"
# The key is stable across runs
mkdir -p "$s/unk/t"
unit u '' '\n\t\t(sort F a)' "$s/unk"
unit x1 '' '\n\t\t# a comment' "$s/unk"
unit x2 '' '\n\t\t# a comment' "$s/unk"
[[ $(key "$s/unk" t/u.scm) == "$(key "$s/unk" t/u.scm)" ]] || fail "cache keys: key changed between runs"
# --param given empty is not --param not given
[[ $(key "$s/opt" t/u.scm --param '') != "$(key "$s/opt" t/u.scm)" ]] || fail "cache keys: --param '' is no --param"
# with --only or --variants no unit gets a key or is cut
for a in --only --variants; do
	d=$(mktemp -d -p "$s")
	arg=ax
	if [[ $a == --variants ]]; then arg=$d/variants; touch "$arg"; fi
	"$lisp" -I "$PWD/ya-elab" "$s/nb/top.scm" check --cache "$d/cache" "$a" "$arg" >"$d/out" || [[ $a == --only ]] || fail "$a failed"
	[[ ! -d $d/cache/elab/unit ]] || fail "cache: $a stored units"
done
echo "cache keys: the options of the units a unit imports, directly or not, the order they merge in and --param '' change its key, those of a unit it does not import do not; --only and --variants store no unit results"

# frozen files: a .mm0's imports change the key; read as the run reads them, from the proof file's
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
if key "$s/fz" t/u.scm; then fail 'missing frozen file produced a usable key'; fi
unit v '' '\n\t\t(frozen F "../lib.mmu")' "$s/sym/deep/tree"
ln -s deep/tree "$s/sym/link"
echo '(sort a)' >"$s/sym/lib.mmu"
echo '(sort a)' >"$s/sym/deep/lib.mmu"
symkey() { key "$s/sym/link" t/v.scm; }
plain=$(symkey)
echo '(sort b)' >"$s/sym/lib.mmu"
[[ $(symkey) != "$plain" ]] || fail "cache keys: a frozen file is not read from the proof file's directory as it is named"
echo "cache keys: a frozen .mm0's imports change a unit's key, read as the run reads them; a missing frozen file has no cache key"

echo OK
