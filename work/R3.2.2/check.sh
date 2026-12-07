#!/usr/bin/env bash
# Fresh replay of R3.2.2: stage, regenerate, compile, join, audit, stock mm0-c, controls, materialize and run `sum`
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
T=$(realpath ../../tools/bin)
mkdir -p build
b=$(realpath "$(mktemp -d build/replay.XXXXXX)")
printf 'Fresh replay: %s\n' "$b"
python3 -I stage.py "$b/work"
shopt -s globstar nullglob
libs=("$b"/work/R0.2b/**/*.mm{0,1}); ((${#libs[@]} > 0))
for src in "${libs[@]}"; do cmp "$src" "../R0.2b/${src#"$b/work/R0.2b/"}"; done
printf '%s R0.2b files byte-identical to the single library copy\n' "${#libs[@]}"
mods=(a64/*.mm1 bk/*.mm1 sum/*.mm1 r322.mm1)
if grep -nwE 'sorry|axiom' "${mods[@]}"; then echo 'Unfinished proof or extra axiom'; exit 1; fi

# Generated and public files reproduce from their sources
python3 -I sum/emit.py "$b/sum.ref" > /dev/null
python3 -I sum/genelf.py "$b/sum.ref" "$b/elf.mm1"
cmp sum/elf.mm1 "$b/elf.mm1"
python3 -I sum/gen/gen.py "$b/image.mm1"
cmp sum/image.mm1 "$b/image.mm1"
for f in "${mods[@]}"; do
  python3 -I ../R2.3/mkmm0.py "$f" "$b/gen.mm0"
  cmp "${f%.mm1}.mm0" "$b/gen.mm0"
done
echo 'sum/elf.mm1, sum/image.mm1 and the public .mm0 interfaces match their sources'

w=$b/work/R3.2.2
mkdir -p "$w"
cp -r a64 bk sum "$w/"; cp r322.mm1 r322.mm0 "$w/"
for flavor in normal stripped; do
  opts=(-W); [[ $flavor == normal ]] || opts+=(-s)
  /run/current-system/sw/bin/time -f "compile $flavor: %e s, %M KiB" \
    "$T/mm0-rs" compile "${opts[@]}" "$w/r322.mm1" "$b/$flavor.mmb" > "$b/$flavor.compile.log" 2>&1 ||
    { printf 'Compile failed: %s\n' "$b/$flavor.compile.log"; grep -v '^elab' "$b/$flavor.compile.log" | tail -20; exit 1; }
  grep -v '^elab' "$b/$flavor.compile.log" | tail -1
done
"$T/mm0-rs" join "$w/r322.mm0" "$b/joined.mm0"
python3 -I ../R3.2.1/audit.py "$b"
for flavor in normal stripped; do
  /run/current-system/sw/bin/time -f "mm0-c $flavor: %e s, %M KiB" "$T/mm0-c" "$b/$flavor.mmb" < "$b/joined.mm0"
done

# Statement controls (audit.py) and altered payloads (alter.py) are rejected
python3 -I alter.py "$b/joined.mm0" "$b/negative"
for f in "$b"/negative/*.mm0; do
  for flavor in normal stripped; do
    rc=0; "$T/mm0-c" "$b/$flavor.mmb" < "$f" > "${f%.mm0}.$flavor.log" 2>&1 || rc=$?
    [[ $rc == 255 ]] || { printf 'Unexpected checker exit %s: %s (%s)\n' "$rc" "$f" "$flavor"; exit 1; }
  done
  printf 'Rejected %s (exit 255, both flavors)\n' "${f##*/}"
done

# Materialize the octets named by the checked `sx_compile`, compare with the reference emitter, run, compare the status
x=$b/run; mkdir "$x"
python3 -I extract.py "$b/joined.mm0" sx_compile 'sx_L' "$x/sum"
cmp "$x/sum" "$b/sum.ref"
grep -qxF 'theorem sx_runs (p r tr bit: set): $ x_start sx_elf p -> x_state sx_elf p r -> a64_run sx_elf p r tr bit -> zEmpty tr /\ bit = u1 $;' \
  <(python3 -I -c 'import sys, re; sys.path.insert(0, "."); import extract; print("\n".join(extract.statements(open(sys.argv[1]).read())))' "$b/joined.mm0")
echo 'sx_runs predicts exit status 1 (u1)'
chmod +x "$x/sum"
rc=0; "$x/sum" > "$x/sum.stdout" 2> "$x/sum.stderr" || rc=$?
[[ $rc == 1 && ! -s $x/sum.stdout && ! -s $x/sum.stderr ]] || { printf 'sum: exit %s\n' "$rc"; exit 1; }
printf 'sx_compile: %s octets = reference emitter, run exits %s, no output\n' "$(wc -c < "$x/sum")" "$rc"

# The byte gate rejects an altered file, an altered payload and a stale endpoint
gate() { python3 -I extract.py "$1" sx_compile 'sx_L' "$x/gate.bin" && cmp "$x/gate.bin" "$2"; }
expect_fail() { local label=$1; shift; if "$@" > /dev/null 2>&1; then echo "Not rejected: $label"; exit 1; fi; echo "Rejected: $label"; }
gate "$b/joined.mm0" "$b/sum.ref" > /dev/null
# octet 562 is the immediate 6 of `done`'s constant; 7 makes the file exit 0
cp "$x/sum" "$x/sum.flipped"; printf '\x07' | dd of="$x/sum.flipped" bs=1 seek=562 conv=notrunc status=none
rc=0; chmod +x "$x/sum.flipped"; "$x/sum.flipped" || rc=$?; [[ $rc == 0 ]]
expect_fail 'file with a changed octet (exits 0) vs the checked endpoint' gate "$b/joined.mm0" "$x/sum.flipped"
python3 -I extract.py "$b/negative/payload-sum.mm0" sx_compile 'sx_L' "$x/payload.bin" > /dev/null
[[ $(cmp -l "$x/payload.bin" "$b/sum.ref" | wc -l) == 1 ]]
expect_fail 'altered sx_elf payload (byte gate)' gate "$b/negative/payload-sum.mm0" "$b/sum.ref"
wc -c "$b"/{normal.mmb,stripped.mmb,joined.mm0}
echo OK
