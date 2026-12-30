#!/usr/bin/env bash
# The corpus gates (ELABORATOR.md E8.10): per task of elab/corpus/tasks.txt, its headline
# elaborated by ya-elab from the axioms up (no frozen MMU) and judged as the gate elab/r111 judges. A task
# whose headline is committed as HEADLINE.scm (in a root, roots.sh) is the source: it is
# elaborated as it is. Else
# its tree is staged as its own check.sh stages it and the headline .mm1 closure transpiled by
# tools/mm1-transpile:
# - the staged tree: a copy of the roots (tracked files), the task's stage command run in it
# - the counts of the transpiler and of ya-elab, and the statement comparison, as elab/corpus/TASK.expect
# - the theorems elab/corpus/TASK.explicit lists (ELABORATOR.md E12.8, each with why) get the proof term
#   mm0-rs found instead of their source, those TASK.frozen-proof lists its MMU proof as it is
# - every statement equal to mm0-rs's own elaboration of the same tree
# A committed task, and every task:
# - the libraries: ya-elab's (core, mm0, out) and the committed ones, in 1 tree
# - ya-elab --out on the result cache; copies of 1 file in 2
#   tasks share a cache entry when their transpiled text and imports are the same
# - with --cold --test on a cache of this run alone, empty at its start: every theorem is proved in this run.
#   --cold uses at most 4 workers unless YA_LISP_JOBS says, as each holds a heap
# - our MMB, as YA_MMB says (proof-gate.sh): written from the proofs in memory, the default, or
#   converted from our MMU. An MMU is made besides only to compare statements, of a transpiled task
#   or with --switch, and then it must be the MMU of the judged MMB (mm0-rs's stripped MMB of it)
# - the count of ya-elab as elab/corpus/TASK.expect
# - the verdict .mm0 (the task's .mm0 joined by elab/mm0-join.scm, byte for byte as mm0-rs join)
#   and our MMB, without its index and with it, as elab/corpus/TASK.sha256 pins them; the index is
#   another with YA_MMB=mm0-rs, and not compared. A run on the cache gives the pinned bytes, and a
#   second run on the cache too; the .mm0's primitives those of hello/primitives.allow; mm0-c
#   (exit 0) accepts our MMB, and the converter (exit 0) our MMU when there is one
# - ya-elab writes the run's cache entries before these checks; a verdict never rests on them, as the
#   MMB of every run is judged
# - negative controls: the last theorem of the last file with 2 theorems (of the closure, or the
#   headline and its imports first) proved by the proof of the theorem before it, rejected by ya-elab; the last
#   theorem of the joined .mm0 stated as the one before it, rejected by mm0-c against our MMB
# - a committed task's elab/corpus/TASK.controls (controls.py): named spec edits of the joined
#   .mm0, well-formed to mm0-rs, rejected by mm0-c, named source edits (.scm, .mm0) rejected by ya-elab in their theorem (a
#   program edit alone may instead name the declaration that differs from the .mm0), an audit script that accepts our MMB and rejects the MMB of each named leak (source edits) with its
#   text, the declarations of an older .mm0 it keeps, and the files its defs name run with the exit
#   status it says
# - with --switch SHA, once when the task is switched: every statement equal, names and dummy
#   order too, to mm0-rs's elaboration of the task's .mm1 tree at SHA, staged as tasks.txt says there
# A line per task, then OK when all pass
#   elab/corpus/check.sh [--test] [--cold] [--all | TASK...]    default: tasks.txt's fast lines
#   elab/corpus/check.sh --stale [--tools] [TASK...]    default: all; runs nothing, says which tasks changed since elab/corpus/TASK.key
#   (keys.py), with --tools also fails for those that ran with another gate or ya-elab
#   Without --test only prove the headline. With --test, run the checks above; --update --cold,
#   --key and --switch SHA are test-only options. --update and --key write TASK.key when the task passes
set -euo pipefail
cd "$(dirname "$0")/../.."
source elab/proof-gate.sh
source elab/memory.sh
args=("$@")
proof_options "$@"
set -- "${rest[@]}"
d=elab/corpus
CACHE=${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}
all= update= switch= stale= key=
tasks=()
while (($#)); do
	case $1 in
	--update) update=1 ;;
	--all) all=1 ;;
	--stale) stale=1 ;;
	--key) key=1 ;;
	--switch)
		switch=${2:?--switch takes a commit}
		shift
		;;
	*) tasks+=("$1") ;;
	esac
	shift
done
if [[ -n $stale ]]; then
	[[ -z $test_mode$update$switch$key && ${#cold[@]} == 0 ]] || { echo '--stale takes only tasks' >&2; exit 2; }
	lisp=$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab
	exec python3 -I -B $d/keys.py "$lisp" stale "${tasks[@]}"
fi
if [[ -n $update && ${#cold[@]} == 0 ]]; then
	echo "--update pins the MMB of a run that proves every theorem: give --cold too" >&2
	exit 2
fi
if [[ -n $update$key && $YA_MMB == mm0-rs ]]; then
	echo "--update and --key are for the index ya-elab writes: YA_MMB is direct or ours" >&2
	exit 2
fi
if ((${#tasks[@]} == 0)); then
	mapfile -t tasks < <(awk -v all="$all" '!/^#/ && NF && (all || $2 == "fast") { print $1 }' $d/tasks.txt)
fi
field() { awk -v t="$1" -v n="$2" '$1 == t { print $n }' "$d/tasks.txt"; }
staged=$test_mode
for t in "${tasks[@]}"; do
	head=$(field "$t" 4)
	[[ -n $head ]] || { echo "$t: not in $d/tasks.txt" >&2; exit 2; }
	git ls-files --error-unmatch "$head.scm" &>/dev/null || staged=1
done
if [[ -n $staged ]]; then
	[[ -n ${IN_NIX_SHELL:-} ]] || exec nix develop -c bash elab/corpus/check.sh "${args[@]}"
	[[ -e third-party/mm0/examples/set.mm0 && -e tools/bin/mm0-c ]] || bash tools/link.sh
	transpile=$(nix build --no-link --print-out-paths .#mm1-transpile)/bin/mm1-transpile
fi
if [[ -n $test_mode ]]; then
	bash tools/pins.sh
	lisp=$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab
	# mm0-rs on 1 CPU, YA_RS_CPU: on more it can hang in a race (DECISIONS.md), and a hang fails after YA_RS_LIMIT seconds
	rs=(timeout "${YA_RS_LIMIT:-1200}" taskset -c "${YA_RS_CPU:-0}" "$(readlink -e tools/bin/mm0-rs)")
	c=$(readlink -e tools/bin/mm0-c)
else
	[[ -z $switch$update$key ]] || { echo '--switch, --update and --key require --test' >&2; exit 2; }
	prove=$(proof_command)
fi
time=${TIME:-/run/current-system/sw/bin/time}
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
s=$(mktemp -d)
# the MMU pass that mmu_ahead started, if it is not waited for yet
mmu_pid=
stop_mmu() {
	[[ -n $mmu_pid ]] || return 0
	kill -- "-$mmu_pid" 2>/dev/null || kill "$mmu_pid" 2>/dev/null || :
	wait "$mmu_pid" 2>/dev/null || :
}
trap 'stop_mmu; rm -rf -- "$s"' EXIT
if ((${#cold[@]})); then
	CACHE=$s/cache
	cpus=$(nproc)
	export YA_LISP_JOBS=${YA_LISP_JOBS:-$((cpus < 4 ? cpus : 4))}
fi
opts=(--cache "$CACHE")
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

# sandboxed FILE: FILE run in its directory with no input or environment, writing no file (its output
# included), with no network where unshare -rn works; exit status 124 after 10 s, 153 on a write
isolate=()
! unshare -rn true 2>/dev/null || isolate=(unshare -rn)
sandboxed() {
	(cd "$(dirname "$1")" && ulimit -f 0 && exec timeout 10 "${isolate[@]}" env -i "$1") </dev/null
}

# rs-failed TASK CODE WHAT: stop on an mm0-rs run that exited CODE
rs-failed() {
	if (($2 == 124)); then
		fail "$1: mm0-rs $3 timed out (the race of DECISIONS.md?), not a verdict"
	fi
	fail "$1: mm0-rs $3 failed, exit $2"
}

# mmu_pass [PREFIX ...]: a run of ya-elab that writes $o/out.mmu; it has no use for the MMB run's entries
mmu_pass() {
	"$@" "$time" -a -o "$s/T.time" -f "ya-elab-mmu %e" "$lisp" "$o/top.scm" check --out "$o/out.mmu" "${opts[@]}" >"$o/mmu.out" 2>&1
}

# mmu_ahead: with --update the MMU pass starts beside the MMB's, for mmu to wait for, if 24 GB of memory are
# left, enough for both of the largest task; it is a process group of its own, for stop_mmu
mmu_ahead() {
	[[ -n $update && $out_format == mmb ]] && (($(memory_left) >= 24 << 20)) || return 0
	mmu_pass exec setsid &
	mmu_pid=$!
}

# mmu TASK: $o/out.mmu, for a check of the MMU: the converted one, or that of mmu_ahead or of a pass
# now, of which mm0-rs makes the judged MMB
mmu() {
	local code=0
	[[ $out_format != mmu ]] || return 0
	if [[ -n $mmu_pid ]]; then wait "$mmu_pid" || code=$?; else mmu_pass || code=$?; fi
	mmu_pid=
	((code == 0)) || fail "$1: elaboration to MMU: exit $code" "$(grep -m5 'error' "$o/mmu.out")" "$(tail -2 "$o/mmu.out")"
	compare_stripped_mmb "$o/out.mmu" "$o/out.stripped.mmb" || fail "$1: our MMU is not the judged MMB's"
}

# The copy of the roots' tracked files all tasks read: transpiled ones stage in it
if [[ -n $staged ]]; then
	mkdir -p "$s/tree"
	copy_sources "$s/tree"
	ln -s "$PWD/tools" "$PWD/third-party" "$s/tree/"
	w=$s/tree
fi

# The keys right after the copy, for write_key. A change of a file read later that is undone before the end is not seen
if [[ -n $update$key ]]; then
	mkdir "$s/keys"
	for t in "${tasks[@]}"; do
		if [[ $(field "$t" 3) == none ]] && git ls-files --error-unmatch "$(field "$t" 4).scm" &>/dev/null; then
			python3 -I -B $d/keys.py "$lisp" key "$t" >"$s/keys/$t"
		else
			echo "$t: gets no key, its headline is not committed" >&2
		fi
	done
fi

# stage TASK WORK HOW OUT: TASK staged in WORK, a copy of the roots, as HOW of tasks.txt says, a tree
# of its own in OUT; prints the staged tree, exit status 1 when staging fails
stage() {
	local t=$1 w=$2 out=$4
	case $3 in
	none) out=$w ;;
	stage) (cd "$w/$t" && python3 -I -B stage.py >/dev/null) && out=$w || return 1 ;;
	stage-dir) (cd "$w/$t" && rm -rf stage && python3 -I -B stage.py stage >/dev/null) && out=$w || return 1 ;;
	stage-out)
		(cd "$w/$t" && python3 -I stage.py "$out" >/dev/null) || return 1
		(cd "$w" && find "$t" \( -name wip -o -name snap -o -name build -o -name stage \) -prune -o -name '*.mm[01]' -print) |
			while read -r f; do mkdir -p "$out/$(dirname "$f")" && cp "$w/$f" "$out/$f"; done
		;;
	*) return 1 ;;
	esac
	echo "$out"
}

# edited NAME UNIT: the task's tree with control NAME's edits (controls.py) in ct, $o.ctl.NAME, its
# top.scm proving UNIT's library against UNIT.mm0
edited() {
	ct=$o.ctl.$1
	cp -r "$o.ctl" "$ct"
	git ls-files -z -- "${source_roots[@]/%//*.mm0}" | tar -C "$s/tree" --null -T - -cf - | tar -C "$ct" -xf -
	python3 -I -B $d/controls.py edit "$d/$t.controls" "$1" "$ct" || fail "$t: control $1: its edits"
	printf '(import (core file) (core main) (prefix (only (%s) F) top:))\n(define P (proof-file "%s.mm0"))\n(import-unit P top:F)\n(define main (proof-main P))\n' \
		"$(tr / ' ' <<<"$2")" "$2" >"$ct/top.scm"
}

for t in "${tasks[@]}"; do
	head=$(field "$t" 4)
	if [[ -z $test_mode ]] && git ls-files --error-unmatch "$head.scm" &>/dev/null; then
		"$prove" "$head.scm" "$(field "$t" 5)" --allow elab/hello/primitives.allow "${cold[@]}"
		continue
	fi
	: >"$s/T.time"
	o=$s/$t
	mkdir -p "$o"
	fallback=()
	for kind in explicit frozen-proof; do
		[[ ! -e $d/$t.$kind ]] || fallback+=(--$kind "$d/$t.$kind")
	done
	if [[ -n $(git ls-files "$head.scm") ]]; then
		mode=committed
		mm0=$s/tree/$(field "$t" 5)
		lib=$head
		libs=(--root "$head")
		dirs=()
	else
		mode=transpiled
		[[ -z $switch ]] || fail "$t: --switch: $head.scm is not committed"
		tree=$(stage "$t" "$w" "$(field "$t" 3)" "$s/$t.tree") || fail "$t: staging $(field "$t" 3) failed"
		root=$tree/$head.mm1
		mm0=$tree/$(field "$t" 5)
		timed transpile "$transpile" --root "$root" --own "$tree" --out "$o/t" --name t "${fallback[@]}" \
			--report "$o/report.txt" --names "$o/names.txt" >"$o/transpile.log" 2>&1 || fail "$t: transpiler:" "$(tail -3 "$o/transpile.log")"
		lib="t $head"
		mapfile -t libs < <(grep -rohP '\(only \(\K[^()]+(?=\))' "$o/t" | sort -u)
		dirs=(t)
		mapfile -t cands < <(awk '$1 == "file" { print "t/" substr($2, 1, length($2) - 4) ".scm" }' "$o/report.txt" | tac)
	fi
	# The committed libraries also supply the negative source controls
	ln -s "$PWD/elab/core" "$PWD/elab/mm0" "$PWD/elab/out" "$o/"
	bash elab/libraries.sh "$s/tree" "$o" "${libs[@]}" >"$s/T.dirs" || fail "$t: the committed libraries it reaches"
	mapfile -t -O "${#dirs[@]}" dirs <"$s/T.dirs"
	# committed: the headline, then the units it imports, as few others rest on them, then the files of its directory and of its root
	[[ $mode == transpiled ]] ||
		mapfile -t cands < <(cd "$o" && echo "$head.scm" &&
			{ grep -oP '\(only \(\K[^()]+(?=\) F\))' "$head.scm" || true; } | tac | sed 's| |/|g; s|$|.scm|' &&
			for r in "${head%/*}" "${head%%/*}"; do find "$r" -name '*.scm' ! -path "$head.scm" | sort -r; done)
	rel=$(realpath -s --relative-to="$o" "$mm0")
	printf '(import (core file) (core main) (prefix (only (%s) F) top:))\n(define P (proof-file "%s"))\n(import-unit P top:F)\n(define main (proof-main P))\n' \
		"$(tr / ' ' <<<"$lib")" "$rel" >"$o/top.scm"
	if [[ -z $test_mode ]]; then
		"$prove" "$o/top.scm" "$mm0" --allow elab/hello/primitives.allow "${cold[@]}"
		continue
	fi
	cp -r "$o" "$o.bad"
	[[ ! -e $d/$t.controls ]] || cp -r "$o" "$o.ctl"
	mmu_ahead
	code=0
	timed ya-elab "$lisp" "$o/top.scm" check --out "$o/out.$out_format" "${opts[@]}" >"$o/elab.out" 2>&1 || code=$?
	((code == 0)) || fail "$t: elaboration:" "$(grep -m5 'error' "$o/elab.out")" "$(tail -2 "$o/elab.out")"
	summary=$(grep "theorems elaborated" "$o/elab.out" | sed "s|^$o/||")
	"$lisp" elab/mm0-join.scm "$mm0" "$o/joined.mm0" || fail "$t: the .mm0 join failed"
	if [[ -f $d/$t.controls ]]; then
		python3 -IB "$d/controls.py" audit-joined "$d/$t.controls" "$s/tree" "$o/joined.mm0" || fail "$t: joined audit failed"
	fi
	"$lisp" elab/hello-audit.scm "$o/joined.mm0" >"$o/prims" || fail "$t: audit:" "$(tail -3 "$o/prims")"
	diff -u elab/hello/primitives.allow "$o/prims" >&2 || fail "$t: the joined .mm0 trusts other primitives"
	code=0
	t0=$EPOCHREALTIME
	judge "$o/out" "$o/joined.mm0" || code=$?
	awk -v a="$t0" -v b="$EPOCHREALTIME" 'BEGIN { printf "verdict %.2f\n", b - a }' >>"$s/T.time"
	((code != 3)) || rs-failed "$t" 124 "converting our MMU"
	((code == 0)) || fail "$t: verdict: judged $code" "$(cat "$o/out.rs.log" "$o/out.c.log" | tail -n 5)"
	strip_mmb "$o/out" || fail "$t: our MMB cannot be stripped"
	same_again "$o/out" "$lisp" "$o/top.scm" check "${opts[@]}" || fail "$t: the warm ${out_format^^} differs"
	[[ $YA_MMB != ours ]] || compare_stripped_mmb "$o/out.mmu" || fail "$t: our stripped MMB is not mm0-rs's"
	# the verdict .mm0 and our MMB, pinned: the MMB as a cold run made it, and mm0-rs of its MMU
	if [[ -n $update ]]; then
		mmu "$t"
		(cd "$o" && sha256sum joined.mm0 out.stripped.mmb out.mmb) >"$d/$t.sha256"
	fi
	pinned "$o" "$d/$t.sha256" joined.mm0 out.stripped.mmb out.mmb || fail "$t: the joined .mm0 or our MMB is not as pinned"
	# the statements against mm0-rs's: of the same tree, or of the .mm1 tree at --switch's commit
	if [[ $mode == transpiled ]]; then
		mmu "$t"
		timed mm0-rs "${rs[@]}" compile -q "$root" "$o/rs.mmu" >/dev/null || rs-failed "$t" $? "compiling the .mm1 tree"
		"$lisp" elab/mmu-compare.scm "$o/out.mmu" "$o/rs.mmu" "$o/names.txt" >"$o/compare.txt" ||
			fail "$t: statements differ from mm0-rs's:" "$(grep differs "$o/compare.txt" | head -5)"
	elif [[ -n $switch ]]; then
		mmu "$t"
		if [[ ! -d $s/old ]]; then
			mkdir -p "$s/old"
			mapfile -t old_roots < <(git ls-tree --name-only "$switch" -- "${source_roots[@]}")
			git archive "$switch" "${old_roots[@]}" | tar -C "$s/old" -xf -
			ln -s "$PWD/tools" "$PWD/third-party" "$s/old/"
		fi
		read -r _ _ how old _ <<<"$(git show "$switch:$d/tasks.txt" | awk -v t="$t" '$1 == t')"
		[[ -n $how ]] || fail "$t: --switch: not in $d/tasks.txt at $switch"
		tree=$(stage "$t" "$s/old" "$how" "$s/$t.old") || fail "$t: --switch: staging $how failed"
		root=$tree/${old%.mm1}.mm1
		"$transpile" --root "$root" --own "$tree" --out "$o/old" --name t --names "$o/names.txt" >"$o/old.log" 2>&1 ||
			fail "$t: --switch: transpiler:" "$(tail -3 "$o/old.log")"
		timed mm0-rs "${rs[@]}" compile -q "$root" "$o/rs.mmu" >/dev/null || rs-failed "$t" $? "compiling the .mm1 tree at $switch"
		"$lisp" elab/mmu-compare.scm "$o/out.mmu" "$o/rs.mmu" "$o/names.txt" >"$o/compare.txt" ||
			fail "$t: --switch: statements differ from mm0-rs's at $switch:" "$(grep differs "$o/compare.txt" | head -5)"
		grep -qP '^statements total ([1-9]\d*) of \1 equal as mm0-c compares, \1 with the same names and dummy order too$' "$o/compare.txt" ||
			fail "$t: --switch: no statements, or names or dummy order differ from mm0-rs's at $switch:" "$(tail -1 "$o/compare.txt")"
		# and the same declarations: ours, but sorts, are those compared
		diff <(grep -oP '^\((local )?(term|def|axiom|theorem) \K\S+' "$o/out.mmu" | sort) <(awk '{ print $2 }' "$o/names.txt" | sort) >"$o/decls.diff" ||
			fail "$t: --switch: declarations of ours (<) or only of mm0-rs's .mm1 tree at $switch (>):" "$(head -5 "$o/decls.diff")"
		echo "$t: --switch $switch: $(tail -1 "$o/compare.txt")"
	fi
	# the files the joined .mm0's defs name (TASK.controls runs), run
	lap
	: >"$o/runs"
	if [[ $mode == committed && -e $d/$t.controls ]]; then
		while read -r cd cs; do
			[[ $cd != '!' ]] || fail "$t: $d/$t.controls unreadable"
			x=$o/run.$cd
			"$lisp" elab/hello-extract.scm "$o/joined.mm0" --def "$cd" "$x" >/dev/null || fail "$t: run $cd: no octets in the joined .mm0"
			chmod +x "$x"
			code=0
			sandboxed "$x" >"$x.stdout" 2>"$x.stderr" || code=$?
			((code != 124)) || fail "$t: run $cd: no exit in 10 s"
			((code != 153)) || fail "$t: run $cd: it wrote a file or its output"
			[[ $code == "$cs" && ! -s $x.stdout && ! -s $x.stderr ]] || fail "$t: run $cd: exit $code (not $cs), or output"
			echo "run $cd: $(stat -c %s "$x") octets, exit $cs, no output" >>"$o/runs"
		done < <(python3 -I -B $d/controls.py runs "$d/$t.controls" || echo "! controls.py")
	fi
	lap runs
	# the counts, each theorem as elaborated, and the runs
	{
		[[ $mode == committed ]] || cat "$o/report.txt"
		echo "$summary" | sed 's/; [0-9]* unification steps$//' |
			perl -pe 's/: (\d+) theorems elaborated and replay-checked, (\d+) errors, (\d+) theorems from the cache/": " . ($1 + $3) . " theorems elaborated and replay-checked, $2 errors"/e'
		[[ $mode == committed ]] || grep '^statements ' "$o/compare.txt"
		cat "$o/runs"
	} >"$o/expect"
	[[ -z $update ]] || cp "$o/expect" "$d/$t.expect"
	diff -u "$d/$t.expect" "$o/expect" >&2 || fail "$t: counts differ from $d/$t.expect"
	# negative: the last theorem of a file proved by the theorem before it
	lap
	bad=$o.bad
	name=
	for scm in "${cands[@]}"; do
		! name=$(python3 -I -B $d/break.py proof "$bad/$scm" "$bad/$scm.new") || break
	done
	[[ -n $name ]] || fail "$t: negative proof: no file with 2 theorems"
	mv "$bad/$scm.new" "$bad/$scm"
	code=0
	"$lisp" "$bad/top.scm" check "${opts[@]}" >"$bad/elab.out" 2>&1 || code=$?
	[[ $code == 1 ]] && grep -q "error\[\(unify\|sort\|dv\|goals\|unsolved\|arity\|unknown\|unknown-name\|replay\|fuel\|occurs\)\] in $name" "$bad/elab.out" ||
		fail "$t: negative proof: exit $code, $name not rejected" "$(tail -3 "$bad/elab.out")"
	lap "negative proof" "$bad/elab.out"
	# negative: the last theorem of the joined .mm0 stated as the one before it
	python3 -I -B $d/break.py statement "$o/joined.mm0" "$o/bad.mm0" || fail "$t: negative statement: not 2 theorems of 2 statements in the joined .mm0"
	code=0
	"$c" "$o/out.mmb" <"$o/bad.mm0" >"$o/bad.log" 2>&1 || code=$?
	((code == 255)) || fail "$t: negative statement: mm0-c exit $code, not 255"
	lap "negative statement"
	# the task's mutation controls (controls.py): spec edits rejected by mm0-c, source edits by ya-elab
	controls=
	if [[ -e $d/$t.controls ]]; then
		[[ $mode == committed ]] || fail "$t: $d/$t.controls: controls run on committed tasks only"
		mkdir -p "$o/spec"
		n=0
		while read -r cn cf; do
			[[ $cn != '!' ]] || fail "$t: $d/$t.controls unreadable"
			# an unknown token is only a warning, which -q would hide
			"${rs[@]}" compile "$cf" >"$cf.log" 2>&1 && ! grep -qF '(MM0 mode)' "$cf.log" ||
				fail "$t: spec control $cn: the edit is no well-formed .mm0:" "$(grep -m1 -A3 'error\|(MM0 mode)' "$cf.log")"
			code=0
			"$c" "$o/out.mmb" <"$cf" >"$cf.log" 2>&1 || code=$?
			((code == 255)) || fail "$t: spec control $cn: mm0-c exit $code, not 255"
			n=$((n + 1))
		done < <(python3 -I -B $d/controls.py spec "$d/$t.controls" "$o/joined.mm0" "$o/spec" || echo "! controls.py")
		lap spec
		# rejected CULPRIT REASON OUT: in its proof for REASON if given (a statement error there is the edit's .mm0
		# side disagreeing), or with REASON statement as differing from the .mm0
		rejected() {
			if [[ $2 == statement ]]; then
				grep -qE "error\[statement\] in $1:" "$3"
			else
				grep -E "error\[[a-z-]*\] in $1( |:)" "$3" | grep -v 'error\[statement\]' | grep -qF -- "$2"
			fi
		}
		m=0
		python3 -I -B $d/controls.py source "$d/$t.controls" >"$o/source.list" || fail "$t: $d/$t.controls unreadable"
		# all of them run first, YA_LISP_JOBS at a time, each with its exit status in elab.code
		while read -r cn cu _; do
			while (($(jobs -rp | wc -l) >= ${YA_LISP_JOBS:-4})); do wait -n || :; done
			(
				edited "$cn" "$cu"
				code=0
				YA_LISP_JOBS=1 "$lisp" "$ct/top.scm" check "${opts[@]}" >"$ct/elab.out" 2>&1 || code=$?
				echo "$code" >"$ct/elab.code"
			) </dev/null &
		done <"$o/source.list"
		wait
		while read -r cn cu cc why; do
			ct=$o.ctl.$cn
			[[ -s $ct/elab.code ]] || fail "$t: source control $cn did not run"
			code=$(<"$ct/elab.code")
			if [[ $cc == - ]]; then
				# a generator refusing: the library fails with no proof error
				((code != 0)) && ! grep -q 'error\[' "$ct/elab.out" && grep -qF -- "$why" "$ct/elab.out" ||
					fail "$t: source control $cn: exit $code, not refused with: $why" "$(grep -m3 -i error "$ct/elab.out")"
			else
				[[ $code == 1 ]] && rejected "$cc" "$why" "$ct/elab.out" ||
					fail "$t: source control $cn: exit $code, $cc not rejected${why:+ with: $why}" "$(grep -m3 error "$ct/elab.out")"
			fi
			m=$((m + 1))
			lap source "$ct/elab.out"
		done <"$o/source.list"
		controls=", $n spec controls rejected by mm0-c, $m source controls by ya-elab"
		[[ ! -s $o/runs ]] || controls+="; $(paste -sd ';' "$o/runs" | sed 's/;/; /g')"
		# the audit: its script accepts our MMB, and rejects each leak's, elaborated as ya-elab accepts it
		python3 -I -B $d/controls.py audit "$d/$t.controls" >"$o/audit.list" || fail "$t: $d/$t.controls unreadable"
		mapfile -t audit <"$o/audit.list"
		if ((${#audit[@]})); then
			script=$s/tree/${audit[0]}
			code=0
			python3 -I -B "$script" "$o/out.mmb" >"$o/audit.log" 2>"$o/audit.err" || code=$?
			((code == 0)) && grep -qF -- "${audit[1]}" "$o/audit.log" ||
				fail "$t: audit ${audit[0]}: exit $code on our MMB, no '${audit[1]}' on its stdout" "$(tail -3 "$o/audit.err")"
			lap audit
			for line in "${audit[@]:2}"; do
				read -r cn cu cc <<<"$line"
				edited "$cn" "$cu"
				code=0
				"$lisp" "$ct/top.scm" check --out "$ct/out.$out_format" "${opts[@]}" >"$ct/elab.out" 2>&1 || code=$?
				((code == 0)) || fail "$t: leak $cn: ya-elab exit $code" "$(grep -m3 error "$ct/elab.out")"
				[[ $out_format == mmb ]] || convert_mmu "$ct/out" >"$ct/rs.log" 2>&1 || fail "$t: leak $cn: $YA_MMB:" "$(tail -3 "$ct/rs.log")"
				code=0
				python3 -I -B "$script" "$ct/out.mmb" >"$ct/audit.out" 2>"$ct/audit.err" || code=$?
				[[ $code == 1 ]] && grep -qF -- "$cc" "$ct/audit.err" ||
					fail "$t: leak $cn: audit exit $code, no '$cc' on its stderr" "$(tail -3 "$ct/audit.err")"
				lap leak "$ct/elab.out"
			done
			controls+=", $((${#audit[@]} - 2)) leak controls rejected by ${audit[0]}, which accepts our MMB"
		fi
		lap audit
		base=$(python3 -I -B $d/controls.py keeps-base "$d/$t.controls") || fail "$t: $d/$t.controls unreadable"
		if [[ -n $base ]]; then
			git ls-files -z -- "$(dirname "$base")" | tar --null -T - -cf - | tar -C "$s/tree" -xf -
			"$lisp" elab/mm0-join.scm "$s/tree/$base" "$o/keeps.mm0" || fail "$t: the .mm0 join of $base failed"
			kept=$(python3 -I -B $d/controls.py keeps "$d/$t.controls" "$o/joined.mm0" "$o/keeps.mm0" 2>&1) || fail "$t: $kept"
			controls+=", $kept"
		fi
	fi
	[[ ! -e $d/$t.controls ]] || lap keeps
	printf '%s: OK, %s; %s; %s; %s\n' "$t" "$mode" \
		"$(grep -oE '[0-9]+ theorems elaborated|[0-9]+ theorems from the cache' "$o/elab.out" | paste -sd, | sed 's/,/, /')" \
		"$(grep '^cache:' "$o/elab.out" || echo 'no cache')" \
		"$(awk '{ sub("mm0-rs", "mm0-rs compile", $1); printf "%s%s %s s", n++ ? ", " : "", $1, $2 }' "$s/T.time")"
	echo "$t: negative proof $name rejected by ya-elab ($(grep -o "error\[[a-z-]*\] in $name" "$bad/elab.out" | grep -v -m1 statement)), negative statement rejected by mm0-c (exit 255)$controls"
	laps "$t controls"
	[[ ! -e $s/keys/$t ]] || write_key "$t" "$s/keys/$t" "$o"
done
[[ -z $test_mode ]] || laps_total
echo "time: $((SECONDS - start)) s"
echo OK
