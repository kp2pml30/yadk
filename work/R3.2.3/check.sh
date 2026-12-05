#!/usr/bin/env bash
# Fresh replay of R3.2.3: stage, regenerate, compile, join, audit, stock mm0-c, controls, materialize and run fe_xProg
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
mods=(a64/*.mm1 bk/*.mm1 x/*.mm1 r323.mm1)
if grep -nwE 'sorry|axiom' "${mods[@]}"; then echo 'Unfinished proof or extra axiom (open stubs listed above)'; exit 1; fi

# Generated files reproduce from their sources
if [[ -f gen/genelf.py ]]; then
  python3 -I gen/genelf.py "$b/elf.mm1"; cmp x/elf.mm1 "$b/elf.mm1"
fi
for f in "${mods[@]}"; do
  python3 -I ../R2.3/mkmm0.py "$f" "$b/gen.mm0"
  [[ ! -f ${f%.mm1}.mm0 ]] || cmp "${f%.mm1}.mm0" "$b/gen.mm0"
done

w=$b/work/R3.2.3
mkdir -p "$w"
cp -r a64 bk x "$w/"; cp r323.mm1 "$w/"; [[ -f r323.mm0 ]] && cp r323.mm0 "$w/"
for flavor in normal stripped; do
  opts=(-W); [[ $flavor == normal ]] || opts+=(-s)
  /run/current-system/sw/bin/time -f "compile $flavor: %e s, %M KiB" timeout 3600 taskset -c 0 \
    "$T/mm0-rs" compile "${opts[@]}" "$w/r323.mm1" "$b/$flavor.mmb" > "$b/$flavor.compile.log" 2>&1 ||
    { printf 'Compile failed: %s\n' "$b/$flavor.compile.log"; grep -v '^elab' "$b/$flavor.compile.log" | tail -20; exit 1; }
  if grep -qi panic "$b/$flavor.compile.log"; then echo "mm0-rs panicked: $b/$flavor.compile.log"; exit 1; fi
  grep -v '^elab' "$b/$flavor.compile.log" | tail -1
done
"$T/mm0-rs" join "$w/r323.mm0" "$b/joined.mm0"
python3 -I ../R3.2.1/audit.py "$b"
for flavor in normal stripped; do "$T/mm0-c" "$b/$flavor.mmb" < "$b/joined.mm0"; done

# Statement controls are rejected by stock mm0-c
for f in "$b"/negative/*.mm0; do
  for flavor in normal stripped; do
    rc=0; "$T/mm0-c" "$b/$flavor.mmb" < "$f" > "${f%.mm0}.$flavor.log" 2>&1 || rc=$?
    [[ $rc == 255 ]] || { printf 'Unexpected checker exit %s: %s (%s)\n' "$rc" "$f" "$flavor"; exit 1; }
  done
  printf 'Rejected %s\n' "${f##*/}"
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
  printf 'xc_elf%s: %s octets, exits %s as xc_e2e%s states\n' "$n" "$(wc -c < "$x/elf$n")" "$rc" "$n"
done
echo OK
