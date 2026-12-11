#!/usr/bin/env bash
# The corpus gates (ELABORATOR.md E8.10): per task of ya-elab/corpus/tasks.txt, its tree staged as
# its own check.sh stages it, its headline .mm1 closure transpiled by tools/mm1-transpile, elaborated
# by ya-elab from the axioms up (no frozen MMU) and judged as the R1.1.1 gate is:
# - the staged tree: a copy of work/ (tracked files), the task's stage command run in it; every
#   R0.2b, R0.2c or lib copy of work/'s R0.2b or R0.2c, the same files importing the same files
#   (base.py), is the shared base, transpiled once (--extern)
# - the counts of the transpiler and of ya-elab, and the statement comparison, as ya-elab/corpus/TASK.expect
# - the theorems ya-elab/corpus/TASK.explicit lists (ELABORATOR.md E12.8, each with why) get the proof term
#   mm0-rs found instead of their source, those TASK.frozen-proof lists its MMU proof as it is
# - ya-elab --out on the result cache (ya-elab/cache.sh; none with --cold); copies of 1 file in 2
#   tasks share a cache entry when their transpiled text and imports are the same
# - the verdict .mm0 (the task's .mm0 joined by mm0-rs) and our MMU as ya-elab/corpus/TASK.sha256
#   pins them, the MMU as a run with no cache made it, so a run on the cache gives the same bytes; the
#   .mm0's primitives those of hello/primitives.allow; mm0-rs (exit 0) and mm0-c (exit 0) accept our MMU
# - the run's cache entries published once these checks pass
# - every statement equal to mm0-rs's own elaboration of the same tree
# - negative controls: the last theorem of the headline file proved by the proof of the theorem
#   before it, rejected by ya-elab; the last theorem of the joined .mm0 stated as the one before
#   it, rejected by mm0-c against our MMB
# A line per task, then OK when all pass
#   ya-elab/corpus/check.sh [--cold] [--update] [--all | TASK...]    the default: tasks.txt's fast lines;
#     --update (with --cold) writes TASK.sha256 and TASK.expect from the run instead of checking them
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ -z ${IN_NIX_SHELL:-} ]]; then
	exec nix develop -c bash ya-elab/corpus/check.sh "$@"
fi

[[ -e third-party/mm0/examples/set.mm0 && -e tools/bin/mm0-c ]] || bash tools/link.sh
bash tools/pins.sh
lisp=$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab
transpile=$(nix build --no-link --print-out-paths .#mm1-transpile)/bin/mm1-transpile
# mm0-rs on 1 CPU: on more it can hang in a race (DECISIONS.md), and a hang fails after 20 min
rs=(timeout 1200 taskset -c 0 "$(readlink -e tools/bin/mm0-rs)")
c=$(readlink -e tools/bin/mm0-c)
time=${TIME:-/run/current-system/sw/bin/time}
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
d=ya-elab/corpus
CACHE=${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}
all= update=
tasks=()
for a in "$@"; do
	case $a in
	--cold) CACHE= ;;
	--update) update=1 ;;
	--all) all=1 ;;
	*) tasks+=("$a") ;;
	esac
done
if [[ -n $update && -n $CACHE ]]; then
	echo "--update pins the MMU of a run with no cache: give --cold too" >&2
	exit 2
fi
if ((${#tasks[@]} == 0)); then
	mapfile -t tasks < <(awk -v all="$all" '!/^#/ && NF && (all || $2 == "fast") { print $1 }' $d/tasks.txt)
fi
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
start=$SECONDS

fail() {
	printf '%s\n' "$@" >&2
	exit 1
}

# timed LABEL COMMAND ...: seconds of COMMAND into $s/T.time
timed() {
	local label=$1
	shift
	"$time" -a -o "$s/T.time" -f "$label %e" "$@"
}

# judge MMU MM0: 0 when mm0-rs converts MMU (exit 0) and mm0-c accepts the MMB, 2 when mm0-rs
# fails, 1 when mm0-c rejects
judge() {
	local base=${1%.mmu}
	rm -f -- "$base.mmb"
	"${rs[@]}" compile -q "$1" "$base.mmb" >"$base.rs.log" 2>&1 || return 2
	"$c" "$base.mmb" <"$2" >"$base.c.log" 2>&1 || return 1
}

# The work/ copy all tasks stage in
mkdir -p "$s/tree"
git ls-files -z work | tar --null -T - -cf - | tar -C "$s/tree" -xf -
ln -s "$PWD/tools" "$PWD/third-party" "$s/tree/"
w=$s/tree/work

# field TASK N: field N of TASK's line
field() { awk -v t="$1" -v n="$2" '$1 == t { print $n }' $d/tasks.txt; }

# extern TREE: --extern arguments for every R0.2b, R0.2c or lib directory under TREE that is a copy
# of work/'s R0.2b or R0.2c (base.py: the same files, importing the same files)
externs() {
	local dir base
	while read -r dir; do
		base=R0.2b
		[[ $(basename "$dir") != R0.2c ]] || base=R0.2c
		! python3 -I -B $d/base.py "$dir" "work/$base" || printf -- '--extern\n%s\nbase %s\n' "$dir" "$base"
	done < <(find "$1" -type d \( -name R0.2b -o -name R0.2c -o -name lib \) | sort)
}
# control: a copy of R0.2c one level deeper, whose imports out of it name other files, is not the base
mkdir -p "$s/control/x"
cp -r work/R0.2c "$s/control/x/lib"
! python3 -I -B $d/base.py "$s/control/x/lib" work/R0.2c || fail "base.py: a copy of R0.2c importing other files is the base"

for t in "${tasks[@]}"; do
	[[ -n $(field "$t" 1) ]] || fail "$t: not in $d/tasks.txt"
	: >"$s/T.time"
	tree=$w
	stage=$(field "$t" 3)
	case $stage in
	none) ;;
	snapshot) (cd "$w/$t" && python3 -I snapshot.py "$s/$t.tree" >/dev/null) && tree=$s/$t.tree ;;
	snapshot-r331) (cd "$w/$t" && python3 -I snapshot.py r331 "$s/$t.tree" >/dev/null) && tree=$s/$t.tree ;;
	stage) (cd "$w/$t" && python3 -I -B stage.py >/dev/null) ;;
	stage-verify) (cd "$w/$t" && python3 -I -B stage.py --verify >/dev/null) ;;
	stage-dir) (cd "$w/$t" && rm -rf stage && python3 -I -B stage.py stage >/dev/null) ;;
	stage-out)
		(cd "$w/$t" && python3 -I stage.py "$s/$t.tree" >/dev/null)
		(cd "$w" && find "$t" \( -name wip -o -name snap -o -name build -o -name stage \) -prune -o -name '*.mm[01]' -print) |
			while read -r f; do mkdir -p "$s/$t.tree/$(dirname "$f")" && cp "$w/$f" "$s/$t.tree/$f"; done
		tree=$s/$t.tree
		;;
	*) fail "$t: unknown stage $stage" ;;
	esac
	root=$tree/$(field "$t" 4)
	mm0=$tree/$(field "$t" 5)
	o=$s/$t
	mkdir -p "$o"
	ln -s "$PWD/ya-elab/core" "$PWD/ya-elab/mm0" "$PWD/ya-elab/out" "$o/"
	mapfile -t ext < <(externs "$tree")
	fallback=()
	for kind in explicit frozen-proof; do
		[[ ! -e $d/$t.$kind ]] || fallback+=(--$kind "$d/$t.$kind")
	done
	timed transpile "$transpile" --root "$root" --own "$tree" --out "$o/t" --name t "${ext[@]}" "${fallback[@]}" \
		--report "$o/report.txt" --names "$o/names.txt" >"$o/transpile.log" 2>&1 || fail "$t: transpiler:" "$(tail -3 "$o/transpile.log")"
	# the base: the R0.2b and R0.2c files it imports, transpiled from work/
	mapfile -t roots < <(grep -rhoP '\(base \K(R0\.2[bc])( [^() ]+)+(?=\))' "$o/t" | sort -u | awk '{ printf "--root\nwork/%s/", $1; for (i = 2; i < NF; i++) printf "%s/", $i; printf "%s.mm1\n", $NF }')
	if ((${#roots[@]})); then
		"$transpile" "${roots[@]}" --own work --out "$o/base" --name base >"$o/base.log" 2>&1 || fail "$t: transpiler, the base:" "$(tail -3 "$o/base.log")"
	fi
	rel=$(realpath --relative-to="$o" "$mm0")
	lib=$(realpath --relative-to="$tree" "${root%.mm1}" | tr / ' ')
	printf '(import (core file) (prefix (only (t %s) F) top:))\n(define P (proof-file "%s"))\n(import-unit P top:F)\n(define main (proof-main P))\n' \
		"$lib" "$rel" >"$o/top.scm"
	cp -r "$o" "$o.bad"
	opts=()
	if [[ -n $CACHE ]]; then
		bash ya-elab/cache.sh prepare "$lisp" "$o" "$CACHE" "$o/new" t base >"$o/cache.out"
		opts=(--cache "$o/new")
	fi
	code=0
	timed ya-elab "$lisp" "$o/top.scm" check --out "$o/out.mmu" "${opts[@]}" >"$o/elab.out" 2>&1 || code=$?
	((code == 0)) || fail "$t: elaboration:" "$(grep -m5 'error' "$o/elab.out")" "$(tail -2 "$o/elab.out")"
	summary=$(grep "theorems elaborated" "$o/elab.out" | sed "s|^$o/||")
	# the verdict .mm0 and our MMU, pinned: the MMU as a run with no cache made it
	(cd "$(dirname "$mm0")" && "${rs[@]}" join "$(basename "$mm0")" "$o/joined.mm0")
	[[ -z $update ]] || (cd "$o" && sha256sum joined.mm0 out.mmu) >"$d/$t.sha256"
	(cd "$o" && sha256sum --quiet -c "$OLDPWD/$d/$t.sha256" 2>/dev/null) ||
		fail "$t: the joined .mm0 or our MMU${CACHE:+ on the cache} differs from $d/$t.sha256: $(cd "$o" && sha256sum joined.mm0 out.mmu)"
	"$lisp" ya-elab/hello-audit.scm "$o/joined.mm0" >"$o/prims" || fail "$t: audit:" "$(tail -3 "$o/prims")"
	diff -u ya-elab/hello/primitives.allow "$o/prims" >&2 || fail "$t: the joined .mm0 trusts other primitives"
	code=0
	t0=$EPOCHREALTIME
	judge "$o/out.mmu" "$o/joined.mm0" || code=$?
	awk -v a="$t0" -v b="$EPOCHREALTIME" 'BEGIN { printf "verdict %.2f\n", b - a }' >>"$s/T.time"
	((code == 0)) || fail "$t: verdict: judged $code" "$(cat "$o/out.rs.log" "$o/out.c.log" | tail -n 5)"
	# the statements against mm0-rs's
	timed mm0-rs "${rs[@]}" compile -q "$root" "$o/rs.mmu" >/dev/null
	"$lisp" ya-elab/mmu-compare.scm "$o/out.mmu" "$o/rs.mmu" "$o/names.txt" >"$o/compare.txt" ||
		fail "$t: statements differ from mm0-rs's:" "$(grep differs "$o/compare.txt" | head -5)"
	# the counts, those of a run with no cache
	{
		cat "$o/report.txt"
		echo "$summary" | sed 's/; [0-9]* unification steps$//' |
			perl -pe 's/: (\d+) theorems elaborated and replay-checked, (\d+) errors, (\d+) theorems from the cache/": " . ($1 + $3) . " theorems elaborated and replay-checked, $2 errors"/e'
		grep '^statements ' "$o/compare.txt"
	} >"$o/expect"
	[[ -z $update ]] || cp "$o/expect" "$d/$t.expect"
	diff -u "$d/$t.expect" "$o/expect" >&2 || fail "$t: counts differ from $d/$t.expect"
	# the entries this run wrote, once the verdict and the checks passed
	[[ -z $CACHE ]] || bash ya-elab/cache.sh publish "$lisp" "$o/new" "$CACHE"
	# negative: the last theorem of a file proved by the theorem before it
	bad=$o.bad
	# the last file of the closure with 2 theorems
	name=
	for f in $(awk '$1 == "file" { print $2 }' "$o/report.txt" | tac); do
		scm=t/${f%.mm1}.scm
		! name=$(python3 -I -B $d/break.py proof "$bad/$scm" "$bad/$scm.new") || break
	done
	[[ -n $name ]] || fail "$t: negative proof: no file with 2 theorems"
	mv "$bad/$scm.new" "$bad/$scm"
	opts=()
	[[ -z $CACHE ]] || { bash ya-elab/cache.sh prepare "$lisp" "$bad" "$CACHE" "$bad/new" t base >/dev/null && opts=(--cache "$bad/new"); }
	code=0
	"$lisp" "$bad/top.scm" check "${opts[@]}" >"$bad/elab.out" 2>&1 || code=$?
	[[ $code == 1 ]] && grep -q "error\[\(unify\|sort\|dv\|goals\|unsolved\|arity\|unknown\|unknown-name\|replay\|fuel\|occurs\)\] in $name" "$bad/elab.out" ||
		fail "$t: negative proof: exit $code, $name not rejected" "$(tail -3 "$bad/elab.out")"
	# negative: the last theorem of the joined .mm0 stated as the one before it
	python3 -I -B $d/break.py statement "$o/joined.mm0" "$o/bad.mm0" || fail "$t: negative statement: not 2 theorems of 2 statements in the joined .mm0"
	code=0
	"$c" "$o/out.mmb" <"$o/bad.mm0" >"$o/bad.log" 2>&1 || code=$?
	((code == 255)) || fail "$t: negative statement: mm0-c exit $code, not 255"
	printf '%s: OK; %s; %s; transpile %s s, ya-elab %s s, verdict %s s, mm0-rs compile %s s\n' "$t" \
		"$(grep -oE '[0-9]+ theorems elaborated|[0-9]+ theorems from the cache' "$o/elab.out" | paste -sd, | sed 's/,/, /')" \
		"$(head -1 "$o/cache.out" 2>/dev/null || echo 'no cache')" \
		"$(awk '$1 == "transpile" { print $2 }' "$s/T.time")" "$(awk '$1 == "ya-elab" { print $2 }' "$s/T.time")" \
		"$(awk '$1 == "verdict" { print $2 }' "$s/T.time")" "$(awk '$1 == "mm0-rs" { print $2 }' "$s/T.time")"
	echo "$t: negative proof $name rejected by ya-elab ($(grep -o "error\[[a-z-]*\] in $name" "$bad/elab.out" | grep -v -m1 statement)), negative statement rejected by mm0-c (exit 255)"
done
echo "time: $((SECONDS - start)) s"
echo OK
