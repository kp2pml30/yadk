#!/usr/bin/env bash
# Links the flake's pinned mm0 source, mm0-c and mm0-rs to the paths work/*/check.sh expect
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p tools/bin third-party
for p in mm0-c mm0-rs; do
	ln -sfn "$(nix build --no-link --print-out-paths ".#$p")/bin/$p" "tools/bin/$p"
done
src=$(jq -r '.nodes.mm0.locked | "github:\(.owner)/\(.repo)/\(.rev)"' flake.lock)
ln -sfn "$(nix flake prefetch --json "$src" | jq -r .storePath)" third-party/mm0
