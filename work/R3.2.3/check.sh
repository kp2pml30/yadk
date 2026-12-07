#!/usr/bin/env bash
# Fresh replay of R3.2.3: stage, regenerate, compile, join, audit, stock mm0-c, controls, materialize and run fe_xProg
# One compile peaks near 20 GB: the whole replay holds build/xmain.lock, compiles run on CPU MC_CPU (default 0)
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
T=$(realpath ../../tools/bin)
mkdir -p build
exec 9> build/xmain.lock
flock 9
b=$(realpath "$(mktemp -d build/replay.XXXXXX)")
printf 'Fresh replay: %s\n' "$b"
python3 -I stage.py "$b/work"
shopt -s globstar nullglob
libs=("$b"/work/R0.2b/**/*.mm{0,1}); ((${#libs[@]} > 0))
for src in "${libs[@]}"; do cmp "$src" "../R0.2b/${src#"$b/work/R0.2b/"}"; done
printf '%s R0.2b files byte-identical to the single library copy\n' "${#libs[@]}"
mods=(a64/*.mm1 bk/*.mm1 x/*.mm1 r323.mm1)
if grep -nwE 'sorry|axiom' "${mods[@]}"; then echo 'Unfinished proof or extra axiom'; exit 1; fi

# Exercise the compare slots absent from the unchanged fe_xProg fixture.
python3 -IB gen/test_ltu.py

# Generated and public files reproduce from their sources
python3 -I gen/genelf.py "$b/elf.mm1"
cmp x/elf.mm1 "$b/elf.mm1"
python3 -I gen/xsgen.py "$b/xsGen.mm1" > /dev/null
cmp x/xsGen.mm1 "$b/xsGen.mm1"
XS_SLOTS=1 XS_DATA=1 XS_CHAIN=1 python3 -I gen/genimg.py "$b/image.mm1" > /dev/null
cmp x/image.mm1 "$b/image.mm1"
for f in "${mods[@]}"; do
  python3 -I ../R2.3/mkmm0.py "$f" "$b/gen.mm0"
  cmp "${f%.mm1}.mm0" "$b/gen.mm0"
done
printf 'x/elf.mm1, x/xsGen.mm1, x/image.mm1 and the %s public .mm0 interfaces match their sources\n' "${#mods[@]}"

w=$b/work/R3.2.3
mkdir -p "$w"
cp -r a64 bk x "$w/"; cp r323.mm1 r323.mm0 "$w/"
for flavor in normal stripped; do
  opts=(-W); [[ $flavor == normal ]] || opts+=(-s)
  /run/current-system/sw/bin/time -f "compile $flavor: %e s, %M KiB" timeout 3600 taskset -c "${MC_CPU:-0}" \
    "$T/mm0-rs" compile "${opts[@]}" "$w/r323.mm1" "$b/$flavor.mmb" > "$b/$flavor.compile.log" 2>&1 ||
    { printf 'Compile failed: %s\n' "$b/$flavor.compile.log"; grep -v '^elab' "$b/$flavor.compile.log" | tail -20; exit 1; }
  if grep -qi panic "$b/$flavor.compile.log"; then echo "mm0-rs panicked: $b/$flavor.compile.log"; exit 1; fi
  grep -v '^elab' "$b/$flavor.compile.log" | tail -1
done
"$T/mm0-rs" join "$w/r323.mm0" "$b/joined.mm0"
python3 -I ../R3.2.1/audit.py "$b"
for flavor in normal stripped; do
  /run/current-system/sw/bin/time -f "mm0-c $flavor: %e s, %M KiB" "$T/mm0-c" "$b/$flavor.mmb" < "$b/joined.mm0"
done

# Altered payload: the budget-8 image built over the budget-7 data cells
sed '/^def xc_elf8:/s/ xc_d8_208)/ xc_d7_208)/' "$b/joined.mm0" > "$b/negative/payload-elf8.mm0"
[[ $(diff "$b/joined.mm0" "$b/negative/payload-elf8.mm0" | grep -c '^>') == 1 ]]

# Statement controls (controls.json via audit.py) and the altered payload are rejected by stock mm0-c
for f in "$b"/negative/*.mm0; do
  for flavor in normal stripped; do
    rc=0; "$T/mm0-c" "$b/$flavor.mmb" < "$f" > "${f%.mm0}.$flavor.log" 2>&1 || rc=$?
    [[ $rc == 255 ]] || { printf 'Unexpected checker exit %s: %s (%s)\n' "$rc" "$f" "$flavor"; exit 1; }
  done
  printf 'Rejected %s (exit 255, both flavors)\n' "${f##*/}"
done

# The checked images: octets from the joined spec equal the reference emitter, and run as xc_e2e8 / xc_e2e7 state
x=$b/run; mkdir "$x"
python3 -I gen/emit.py "$x/ref8" "$x/ref7"
for n in 8 7; do
  python3 -I ../R3.2.2/extract.py "$b/joined.mm0" --def "xc_elf$n" "$x/elf$n"
  cmp "$x/elf$n" "$x/ref$n"
  chmod +x "$x/elf$n"; rc=0; "$x/elf$n" > "$x/out$n" 2>&1 || rc=$?
  want=$([[ $n == 8 ]] && echo 0 || echo 1)
  [[ $rc == "$want" && ! -s $x/out$n ]] || { echo "xc_elf$n exits $rc, expected $want"; exit 1; }
  printf 'xc_elf%s: %s octets = reference emitter, exits %s as xc_e2e%s states\n' "$n" "$(wc -c < "$x/elf$n")" "$rc" "$n"
done

# The byte gate rejects the altered payload
python3 -I ../R3.2.2/extract.py "$b/negative/payload-elf8.mm0" --def xc_elf8 "$x/payload8"
[[ $(cmp -l "$x/payload8" "$x/ref8" | wc -l) == 1 ]] || { echo 'Not rejected: altered xc_elf8 payload (byte gate)'; exit 1; }
echo 'Rejected: altered xc_elf8 payload (byte gate)'
wc -c "$b"/{normal.mmb,stripped.mmb,joined.mm0}
echo OK
