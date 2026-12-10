#!/usr/bin/env bash
# Frozen MMU (OWL-frontend.md OFD8): out/frozen/NAME.mmu is made by mm0-rs from a root .mm1 and never
# edited or committed. frozen.lock pins, per library, the root, the SHA-256 of every .mm1 of its import
# closure, the mm0-rs build and the SHA-256 and size of the MMU it makes. freeze.sh remakes every
# library and fails when anything differs from the lock; freeze.sh --update rewrites the lock
set -euo pipefail
cd "$(dirname "$0")/../.."
[[ -e tools/bin/mm0-rs ]] || bash tools/link.sh
export RUST_MIN_STACK=67108864
lock=ya-elab/out/frozen.lock
mkdir -p ya-elab/out/frozen

# the .mm1 files root imports, root first, each once
closure() {
	local -A seen=()
	local todo=("$1") f dir imp
	while ((${#todo[@]})); do
		f=$(realpath --relative-to=. "${todo[0]}")
		todo=("${todo[@]:1}")
		[[ -z ${seen[$f]:-} ]] || continue
		seen[$f]=1
		echo "$f"
		dir=$(dirname "$f")
		while IFS= read -r imp; do
			todo+=("$dir/$imp")
		done < <(sed -n 's/^import "\(.*\)";.*/\1/p' "$f")
	done
}

# every run works in its own directory next to the frozen files, so runs at once do not race and
# the final renames are atomic; the lock names the staged tree ya-elab/out/frozen/stage
new=$(mktemp)
made=$(mktemp -d ya-elab/out/frozen/.run.XXXXXX)
trap 'rm -rf -- "$new" "$made"' EXIT
stage=ya-elab/out/frozen/stage
# M-hello.1's library is staged first: its root is in the staged tree
bash ya-elab/hello/stage.sh "$made/stage" >/dev/null
printf '# out/freeze.sh: per library its root .mm1, the SHA-256 of each .mm1 it imports, the mm0-rs build, the MMU SHA-256 and size\n' >"$new"
rs=$(readlink -f tools/bin/mm0-rs)
while read -r name kind root; do
	[[ $kind == root ]] || continue
	echo "$name root $root" >>"$new"
	root=${root/#$stage\//$made/stage/}
	closure "$root" | while read -r f; do
		echo "$name src $(sha256sum "$f" | cut -d' ' -f1) ${f/#$made\/stage\//$stage/}"
	done >>"$new"
	echo "$name mm0-rs ${rs#/nix/store/}" >>"$new"
	out=$made/$name.mmu
	tools/bin/mm0-rs compile -q "$root" "$out" >/dev/null
	echo "$name mmu $(sha256sum "$out" | cut -d' ' -f1) $(stat -c %s "$out")" >>"$new"
done <"$lock"

# the MMU files replace the frozen ones only when they are what the lock pins
if [[ ${1:-} == --update ]]; then
	cp "$new" "$lock"
	echo "freeze: $lock updated"
elif ! diff -u "$lock" "$new" >&2; then
	echo "freeze: the frozen libraries differ from $lock (sources, mm0-rs or its output); check, then freeze.sh --update" >&2
	exit 1
else
	echo "freeze: $(grep -c '^[^#][^ ]* root ' "$lock") libraries remade, identical to $lock"
fi
for f in "$made"/*.mmu; do
	mv -- "$f" ya-elab/out/frozen/
done
