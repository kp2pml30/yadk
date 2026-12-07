#!/usr/bin/env bash
# Replay the constructive ISA extension independently of the frontend budget integration.
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
mkdir -p build
b=$(realpath "$(mktemp -d build/n1.XXXXXX)")
printf 'N1 replay: %s\n' "$b"
w=$b/work
python3 -I ../R3.2.3/stage.py "$w"
mkdir -p "$w"/{R3.2.3/x,R3.4a,R3.4b}
cp -r ../R3.2.3/{a64,bk} "$w/R3.2.3/"
cp ../R3.2.3/x/{xiLib,xsLib}.mm{0,1} "$w/R3.2.3/x/"
cp ../R3.4a/a64fwd*.mm{0,1} "$w/R3.4a/"
for f in a64fwd*.mm1; do
    python3 -I ../R2.3/mkmm0.py "$f" "$w/R3.4b/${f%.mm1}.mm0"
    cmp "${f%.mm1}.mm0" "$w/R3.4b/${f%.mm1}.mm0"
    cp "$f" "$w/R3.4b/"
done
T=$(realpath ../../tools/bin)
mod=$w/R3.4b/a64fwdDiff
"$T/mm0-rs" join "$mod.mm0" "$b/joined.mm0"
for flavor in normal stripped; do
    opts=(-W); [[ $flavor == normal ]] || opts+=(-s)
    taskset -c "${MC_CPU:-6}" "$T/mm0-rs" compile "${opts[@]}" "$mod.mm1" "$b/$flavor.mmb" >"$b/$flavor.log" 2>&1
    if grep -iqE 'error|warning|panic|^0 sorts' "$b/$flavor.log"; then echo "Invalid certificate: $b/$flavor.log"; exit 1; fi
    "$T/mm0-c" "$b/$flavor.mmb" <"$b/joined.mm0"
done
echo OK
