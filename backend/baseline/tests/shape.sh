#!/usr/bin/env bash
# The records of a shape of shapes.scm to stdout
# Usage: shape.sh DIR/SHAPE
set -euo pipefail
part=$(mktemp -d)
trap 'rm -rf -- "$part"' EXIT
at=0
while read -r octets times _; do
	tail -c "+$((at + 1))" "$1.pieces" | head -c "$octets" >"$part/unit" || true
	at=$((at + octets)) total=$((octets * times))
	((total > 0)) || continue
	# larger and larger blocks of it
	while ((octets < total && octets < 1 << 20)); do
		cat "$part/unit" "$part/unit" >"$part/two"
		mv "$part/two" "$part/unit"
		octets=$((octets * 2))
	done
	for ((i = 0; i < total / octets; i++)); do cat "$part/unit"; done
	head -c "$((total % octets))" "$part/unit"
done <"$1.plan"
