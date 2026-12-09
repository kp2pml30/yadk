#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
mkdir -p build
b=$(realpath "$(mktemp -d build/replay.XXXXXX)")
printf 'Fresh replay: %s\n' "$b"
python3 -I stage.py "$b/work"
w=$b/work/R3.4b
mkdir "$w"
for f in *.mm1; do
    python3 -I ../R2.3/mkmm0.py "$f" "$w/${f%.mm1}.mm0"
    cmp "${f%.mm1}.mm0" "$w/${f%.mm1}.mm0"
done
cp ./*.mm1 "$w/"
T=$(realpath ../../tools/bin)
"$T/mm0-rs" join "$w/r34b.mm0" "$b/joined.mm0"
for t in bk_term bkt_termOf bkt_stepJmp r34b_range r34b_terminates r34b_terminatesE r34x_trap r34x_ret r34x_call r34x_deny; do grep -q "^theorem $t\b" "$b/joined.mm0" || { echo "Missing $t"; exit 1; }; done
python3 -I ../R3.2.1/audit.py "$b"
for flavor in normal stripped; do
    opts=(-W); [[ $flavor == normal ]] || opts+=(-s)
    /run/current-system/sw/bin/time -f "compile $flavor: %e s, %M KiB" taskset -c "${MC_CPU:-5}" "$T/mm0-rs" compile "${opts[@]}" "$w/r34b.mm1" "$b/$flavor.mmb" >"$b/$flavor.log"
    "$T/mm0-c" "$b/$flavor.mmb" <"$b/joined.mm0"
    for spec in "$b"/negative/*.mm0; do
        rc=0; "$T/mm0-c" "$b/$flavor.mmb" <"$spec" >"$spec.$flavor.log" 2>&1 || rc=$?
        [[ $rc == 255 ]] || { echo "Unexpected control result $rc: $spec"; exit 1; }
    done
done
printf 'OK\n'
