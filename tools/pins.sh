#!/usr/bin/env bash
# The verdict's tools pinned (tools/pins.lock): the flake must build each at the store path the lock
# names, and tools/bin/NAME is linked to it, so a stale link or a changed build fails the gate.
#   tools/pins.sh [--update | --lock FILE]    --update rewrites the lock from the flake's builds
set -euo pipefail
cd "$(dirname "$0")/.."
lock=tools/pins.lock
[[ ${1:-} != --lock ]] || lock=${2:?--lock takes a file}
mkdir -p tools/bin
new=$(mktemp)
trap 'rm -f -- "$new"' EXIT
printf '# tools/pins.sh: per tool the store path the flake builds it at\n' >"$new"
for name in mm0-c mm0-rs; do
	built=$(nix build --no-link --print-out-paths ".#$name")/bin/$name
	echo "$name ${built#/nix/store/}" >>"$new"
done
if [[ ${1:-} == --update ]]; then
	cp "$new" "$lock"
	echo "pins: $lock updated"
elif ! diff -u "$lock" "$new" >&2; then
	echo "pins: the flake builds other tools than $lock pins; check, then tools/pins.sh --update" >&2
	exit 1
fi
# a link already right is left alone, another is replaced by a rename: gates running at once never
# see a link missing; they resolve it once (readlink -e) and run the store path
while read -r name path; do
	[[ $name != \#* && $(readlink "tools/bin/$name" || true) != "/nix/store/$path" ]] || continue
	ln -sfn "/nix/store/$path" "tools/bin/.$name.$$"
	mv -Tf "tools/bin/.$name.$$" "tools/bin/$name"
done <"$lock"
