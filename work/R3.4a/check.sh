#!/usr/bin/env bash
# Fresh replay of R3.4a: stage, regenerate interfaces, compile, join, audit, stock mm0-c, controls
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
mods=(*.mm1)
if grep -nE '^\s*(axiom|term|sort)\b|\bsorry\b' "${mods[@]}"; then echo 'Unfinished proof or extra primitive'; exit 1; fi
for f in "${mods[@]}"; do
  python3 -I ../R2.3/mkmm0.py "$f" "$b/gen.mm0"
  cmp "${f%.mm1}.mm0" "$b/gen.mm0"
done
printf 'The %s public .mm0 interfaces match their sources\n' "${#mods[@]}"
python3 -I tmplgen.py "$b/tmplGen.mm1" > /dev/null
cmp tmplGen.mm1 "$b/tmplGen.mm1"
echo 'tmplGen.mm1 matches its generator'

w=$b/work/R3.4a
mkdir -p "$w"
cp ./*.mm1 ./*.mm0 "$w/"
for flavor in normal stripped; do
  opts=(-W); [[ $flavor == normal ]] || opts+=(-s)
  /run/current-system/sw/bin/time -f "compile $flavor: %e s, %M KiB" timeout 3600 taskset -c "${MC_CPU:-0}" \
    "$T/mm0-rs" compile "${opts[@]}" "$w/r34a.mm1" "$b/$flavor.mmb" > "$b/$flavor.compile.log" 2>&1 ||
    { printf 'Compile failed: %s\n' "$b/$flavor.compile.log"; grep -v '^elab' "$b/$flavor.compile.log" | tail -20; exit 1; }
  if grep -qiE 'panic|warning|error' "$b/$flavor.compile.log"; then echo "mm0-rs complained: $b/$flavor.compile.log"; exit 1; fi
  grep -v '^elab' "$b/$flavor.compile.log" | tail -1
  if grep -q '^0 sorts' "$b/$flavor.compile.log"; then echo "Empty certificate: $b/$flavor.compile.log"; exit 1; fi
done
"$T/mm0-rs" join "$w/r34a.mm0" "$b/joined.mm0"
for t in r34_halt r34_sep r34_prog r34_lookup r34_templateOk r34_srcOk r34_tOkCall r34_tOkBr0 r34_dataOk r34_start \
  r34_deep r34_room r34_progV r34_simGen r34_declsOk r34_arity r34_src r34_okI r34_wr r34_accept r34_immsValid r34e_fin \
  r34e_one r34_expNat r34_acceptR r34_refines r34_e2e \
  r34f_listing r34f_total r34f_cellCount r34f_inputs r34f_accept r34f_state r34f_trap r34f_headline \
  a64f_store64 a64f_move a64f_load a64f_store a64f_bankSet a64f_advance r34fr_write r34fr_read r34fr_run r34fr_headAt \
  r34fr_closed; do grep -q "^theorem $t\b" "$b/joined.mm0" || { echo "Missing $t"; exit 1; }; done
python3 -I ../R3.2.1/audit.py "$b"
for flavor in normal stripped; do
  /run/current-system/sw/bin/time -f "mm0-c $flavor: %e s, %M KiB" "$T/mm0-c" "$b/$flavor.mmb" < "$b/joined.mm0"
done

# An extra axiom in the spec
{ cat "$b/joined.mm0"; printf 'axiom r34_extra: $ F. $;\n'; } > "$b/negative/extra-axiom.mm0"

# Statement controls (controls.json via audit.py) and the extra axiom are rejected by stock mm0-c
for f in "$b"/negative/*.mm0; do
  for flavor in normal stripped; do
    rc=0; "$T/mm0-c" "$b/$flavor.mmb" < "$f" > "${f%.mm0}.$flavor.log" 2>&1 || rc=$?
    [[ $rc == 255 ]] || { printf 'Unexpected checker exit %s: %s (%s)\n' "$rc" "$f" "$flavor"; exit 1; }
  done
  printf 'Rejected %s (exit 255, both flavors)\n' "${f##*/}"
done
wc -c "$b"/{normal.mmb,stripped.mmb,joined.mm0}
echo OK
