#!/usr/bin/env bash
# The result cache of generated theorems (core thm-jobs) on tests/thm-jobs/gen.scm: a run finds the
# theorems of another, whatever its jobs, and one that was killed those of its finished batches; what a
# theorem depends on makes it miss, and nothing else; a damaged entry is made again; every MMB is that of a run
# with no cache and every report of a failure the same
# Usage: thm-cache.sh YA-LISP SCRATCH
set -euo pipefail
lisp=$(realpath "$1")
s=$2/thm-cache
cd "$(dirname "$0")/../.."
mkdir -p "$s/tree"
ln -s "$PWD"/elab/{core,mm0,out,tests} "$s/tree/"
cp elab/tests/thm-jobs/gen.scm "$s/tree/"
# all the theorems a job can take (thm-jobs.sh)
all=1263

fail() {
	printf 'thm-cache: %s\n' "$@" >&2
	exit 1
}

# run NAME CASE JOBS STATUS [OPTION...]: NAME.log, NAME.err and NAME.mmb, with the cache unless plain
run() {
	local name=$1 case=$2 jobs=$3 status=$4 code=0 cache=(--cache "$s/cache")
	shift 4
	[[ $name != plain* ]] || cache=()
	rm -f -- "$s/$name.mmb" "$s/out.mmb"
	(cd "$s/tree" && YA_LISP_JOBS=$jobs "$lisp" gen.scm check --param "$case" --progress 100 --out "$s/out.mmb" "${cache[@]}" "$@") >"$s/$name.log" 2>"$s/$name.err" || code=$?
	[[ $code == "$status" ]] || fail "$name: exit $code" "$(<"$s/$name.log")" "$(<"$s/$name.err")"
	[[ ! -e $s/out.mmb ]] || mv -- "$s/out.mmb" "$s/$name.mmb"
}

# hits NAME: the theorems run NAME took from the cache
hits() { awk '/ from the result cache$/ { n += $(NF - 4) } END { print n + 0 }' "$s/$1.err"; }
expect() { [[ $(hits "$1") == "$2" ]] || fail "$1: $(hits "$1") hits, not $2"; }

run plain good 2 0
run cold good 2 0
expect cold 0
cmp "$s/plain.mmb" "$s/cold.mmb" || fail 'cold: another MMB'
for jobs in 1 2 3; do
	run warm good $jobs 0
	expect warm $all
	cmp "$s/plain.mmb" "$s/warm.mmb" || fail "warm, $jobs jobs: another MMB"
done

# changed CASE HITS: the hits of a changed program on the entries of good
changed() {
	run "plain-$1" "$1" 2 0
	rm -rf -- "$s/cache"
	cp -r -- "$s/kept" "$s/cache"
	run "$1" "$1" 2 0
	expect "$1" "$2"
	cmp "$s/plain-$1.mmb" "$s/$1.mmb" || fail "$1: another MMB"
}
mv -- "$s/cache" "$s/kept"
changed unrelated $all
changed pieces $all
cmp "$s/plain.mmb" "$s/pieces.mmb" || fail 'pieces: another MMB'
# t4's proof, not those of the theorems that cite it
changed proof $((all - 1))
changed statement $((all - 1))
# the def that each d unfolds to: all t, and the u of 3 kinds on them
changed base $((all - 910))

# a def that has the name of a sort
changed nat $all
run plain-nat-changed nat-changed 2 1
run nat-changed nat-changed 2 1
diff <(grep -v '^cache: ' "$s/plain-nat-changed.log") <(grep -v '^cache: ' "$s/nat-changed.log") >&2 || fail 'nat-changed: another report'

# the 1st run of new libraries, which compiles them, and the 2nd, which loads them
rm -rf -- "$s/cache"
for name in compiled loaded; do YA_LISP_CACHE=$s/lisp run $name good 2 0; done
expect compiled 0
expect loaded $all

run fuel good 2 0 --fuel 3999999
expect fuel 0
# the code that makes the jobs
rm -- "$s/tree/core"
cp -r elab/core "$s/tree/core"
run same-code good 2 0
expect same-code $all
printf '# changed\n' >>"$s/tree/core/thm-jobs.scm"
run other-code good 2 0
expect other-code 0
rm -r -- "$s/tree/core"
ln -s "$PWD/elab/core" "$s/tree/core"
cp -- "$lisp" "$s/other-vm"
chmod u+w "$s/other-vm"
printf 'another binary' >>"$s/other-vm"
lisp=$s/other-vm run other good 2 0
expect other 0

# damaged: cut, a byte changed, another entry's content
rm -rf -- "$s/cache"
cp -r -- "$s/kept" "$s/cache"
mapfile -t entries < <(find "$s/cache/elab/theorem" -type f ! -name '.*' | sort)
[[ ${#entries[@]} == "$all" ]] || fail "${#entries[@]} entries"
truncate -s -1 "${entries[0]}"
perl -0777 -pi -e 'substr($_, length($_) - 9, 1) ^= "\x01"' "${entries[1]}"
cp -- "${entries[3]}" "${entries[2]}"
run damaged good 2 0
expect damaged $((all - 3))
cmp "$s/plain.mmb" "$s/damaged.mmb" || fail 'damaged: another MMB'
run repaired good 2 0
expect repaired $all

# killed after its first batch
rm -rf -- "$s/cache"
(cd "$s/tree" && YA_LISP_JOBS=2 exec "$lisp" gen.scm check --param good --progress 100 --out "$s/killed.mmb" --cache "$s/cache") >"$s/killed.log" 2>"$s/killed.err" &
pid=$!
until grep -q ' in jobs, ' "$s/killed.err" || ! kill -0 "$pid" 2>/dev/null; do sleep 0.01; done
kill -9 "$pid" 2>/dev/null || true
wait "$pid" 2>/dev/null || true
run resumed good 2 0
# those of its 512 theorems a job can take
(($(hits resumed) >= 436)) || fail "resumed: $(hits resumed) hits"
cmp "$s/plain.mmb" "$s/resumed.mmb" || fail 'resumed: another MMB'

# a failed theorem is no entry
for case in failed ahead twice sort crash; do
	run "plain-$case" "$case" 2 1
	for name in cold warm; do
		run $name "$case" 2 1
		diff <(grep -v '^cache: ' "$s/plain-$case.log") <(grep -v '^cache: ' "$s/$name.log") >&2 || fail "$case, $name: another report"
		[[ ! -e $s/$name.mmb ]] || fail "$case, $name: an MMB"
	done
	(($(hits warm) > 0)) || fail "$case: no hits"
done

# the sweep when a run ends keeps what another in progress may hold, those used since it started, whatever the
# limit; once none is in progress, killed ones too, the limit holds
entries() { find "$s/cache/elab/theorem" -type f ! -name '.*' | wc -l; }
run warm good 2 0
expect warm $all
held=$(entries)
unused=$s/cache/elab/theorem/00/00/$(printf '%048d' 0)
mkdir -p -- "${unused%/*}"
truncate -s 2M "$unused"
touch -d '3 hours ago' "$unused"
exec {live}<"$s/cache/elab/theorem/.live"
flock -s "$live"
YA_ELAB_CACHE_MIB=0 run beside good 2 0
[[ ! -e $unused ]] || fail 'an unused entry escaped the limit'
[[ $(entries) == "$held" ]] || fail "$(entries) of $held entries left beside a run in progress"
exec {live}<&-
YA_ELAB_CACHE_MIB=1 run swept good 2 0
expect swept $all
(($(find "$s/cache/elab/theorem" -type f ! -name '.*' -printf '%s\n' | awk '{ n += $1 } END { print n + 0 }') <= 1048576)) || fail 'the limit does not hold'
YA_ELAB_CACHE_MIB=0 run swept good 2 0
[[ $(entries) == 0 ]] || fail "$(entries) entries with a limit of 0"

# a .mm0 at a relative path that imports by an absolute one is read again when that file changed
cp elab/tests/steps/logic.mm0 "$s/logic.mm0"
printf 'import "%s/logic.mm0";\n' "$(realpath "$s")" >"$s/tree/model.mm0"
cat >"$s/tree/model.scm" <<'EOF'
(import (core file) (core main) (prefix (tests steps logic) logic:))
(define F (proof-file "model.mm0"))
(import-unit F logic:F)
(define main (proof-main F))
EOF
model() { (cd "$s/tree" && "$lisp" model.scm check --cache "$s/cache") >"$s/model.log" 2>&1; }
model || fail 'an absolute import: rejected' "$(<"$s/model.log")"
sed -i 's,= \$ a /\\ a \$;,= $ a $;,' "$s/logic.mm0"
! model || fail 'an absolute import: its old text taken from the cache'
echo 'thm-cache: hits and misses as expected, every MMB and report as with no cache'
