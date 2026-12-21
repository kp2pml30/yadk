#!/usr/bin/env bash
# The corpus, every tracked .mm0 file: round trip and differential check against mm0-rs, which
# compiles each to .mmb. A file is accepted by both or rejected by both. Accepted: it prints back
# and parses to an equal declaration list, the counts in scope equal mm0-rs's summary, and the
# sort, term and theorem names equal those of the .mmb in order (mm0-rs cannot export some
# accepted files: a def without a value panics its MMB writer; those get counts only). Rejected:
# our error's file and line is among mm0-rs's error locations
# Usage: corpus.sh YA-LISP SCRATCH-DIR
set -euo pipefail
lisp=$1
out=$2
cd "$(dirname "$0")/../.."
source ya-elab/roots.sh

rm -rf "$out/mmb"
mkdir -p "$out/mmb"
git ls-files -z -- "${source_roots[@]/%//*.mm0}" >"$out/files"
xargs -0 -n 1 dirname <"$out/files" | sort -u | (cd "$out/mmb" && xargs mkdir -p)
# mm0-rs jobs: YA_CORPUS_JOBS, else nproc but 1 per 700 MB of the memory left, by the machine and each cgroup above
mm0_jobs() {
	local kb dir limit left n
	kb=$(awk '/^MemAvailable:/ {print $2}' /proc/meminfo)
	dir=/sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup)
	while [[ $dir == /sys/fs/cgroup* ]]; do
		if [[ -r $dir/memory.max && -r $dir/memory.current ]] && limit=$(<"$dir/memory.max") && [[ $limit != max ]]; then
			left=$((limit - $(<"$dir/memory.current")))
			if ((left / 1024 < kb)); then kb=$((left < 0 ? 0 : left / 1024)); fi
		fi
		dir=${dir%/*}
	done
	n=$((kb / (700 * 1024)))
	((n <= $(nproc))) || n=$(nproc)
	echo $((n < 1 ? 1 : n))
}
jobs=${YA_CORPUS_JOBS:-$(mm0_jobs)}
[[ $jobs =~ ^[1-9][0-9]*$ ]] || { echo "corpus: YA_CORPUS_JOBS is $jobs, not a positive integer" >&2; exit 2; }
start=$SECONDS
# shellcheck disable=SC2016
xargs -0 -P "$jobs" -I{} sh -c 'mm0-rs compile "$1" "$2/$1.mmb" >"$2/$1.log" 2>&1 || true' _ {} "$out/mmb" <"$out/files"
echo "corpus: mm0-rs took $((SECONDS - start)) s on $jobs threads"

# mm0-rs verdicts: FILE accepted|rejected|unexported S T A, from its log
: >"$out/rs.txt"
while IFS= read -r -d '' f; do
	log=$(sed 's/\x1b\[[0-9;]*m//g' "$out/mmb/$f.log")
	if grep -q '^error' <<<"$log"; then
		locations=$(grep -A1 '^error' <<<"$log" | grep -- '-->' | sed 's/.*--> *//; s/:[0-9]*$//' | sort -u | tr '\n' ' ')
		printf '%s rejected %s\n' "$f" "$locations" >>"$out/rs.txt"
	else
		counts=$(grep -E '^[0-9]+ sorts, [0-9]+ term/def, [0-9]+ ax/thm$' <<<"$log" | tail -1 | tr -dc '0-9 ' | tr -s ' ')
		[[ -n $counts ]] || { echo "differential: no mm0-rs summary for $f" >&2; exit 1; }
		if grep -q panicked <<<"$log"; then
			rm -f "$out/mmb/$f.mmb"
			printf '%s unexported %s\n' "$f" "$counts" >>"$out/rs.txt"
		else
			printf '%s accepted %s\n' "$f" "$counts" >>"$out/rs.txt"
		fi
	fi
done <"$out/files"

start=$SECONDS
xargs -0 "$lisp" ya-elab/mm0-check.scm --roundtrip --mmb-dir "$out/mmb" <"$out/files" >"$out/ours.txt" || true
echo "corpus: ya-lisp took $((SECONDS - start)) s"

awk '
	NR == FNR {
		verdict[$1] = $2
		if ($2 == "rejected") { for (i = 3; i <= NF; i++) where[$1, $i] = 1 }
		else counts[$1] = $3 " " $4 " " $5
		next
	}
	/^files / { next }
	{
		line = $0
		f = $1; sub(/:.*/, "", f)
		seen[f] = 1
		v = verdict[f]
		if (line ~ /: ok, /) {
			match(line, /in scope [0-9]+ sorts, [0-9]+ terms, [0-9]+ theorems/)
			c = substr(line, RSTART, RLENGTH); gsub(/[^0-9 ]/, "", c); gsub(/ +/, " ", c); sub(/^ /, "", c); sub(/ $/, "", c)
			if (v == "rejected") { bad++; print "accepted here, rejected by mm0-rs: " line }
			else if (c != counts[f]) { bad++; print "counts " c " here, " counts[f] " in mm0-rs: " f }
			else if (v == "accepted" && line !~ /names agree with mm0-rs/) { bad++; print "names not compared: " line }
			else if (v == "accepted") named++
			else unexported++
		} else if (line ~ /error\[/) {
			loc = line; sub(/.*in an import: /, "", loc); split(loc, p, ":"); loc = p[1] ":" p[2]
			if (v != "rejected") { bad++; print "rejected here, accepted by mm0-rs: " line }
			else if (!((f, loc) in where)) { bad++; print "error at " loc ", not among mm0-rs errors: " f }
			else rejected++
		} else { bad++; print "differs: " line }
	}
	END {
		for (f in verdict) if (!(f in seen)) { bad++; print "no result here: " f }
		printf "corpus: %d accepted and round-tripped (%d with names equal to mm0-rs, %d with counts only: mm0-rs cannot export), %d rejected by both at a common line, %d problems\n", named + unexported, named, unexported, rejected, bad
		exit bad > 0
	}
' "$out/rs.txt" "$out/ours.txt"
