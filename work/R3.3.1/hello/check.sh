#!/usr/bin/env bash
# Closed evaluation of the ELF writer on two fixtures: regenerate, compile, join, stock mm0-c, byte comparison
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
T=$(realpath ../../../tools/bin)
time=/run/current-system/sw/bin/time
out=../../M-hello.0/out
b=build
rm -rf "$b"; mkdir -p "$b"

python3 -I gen.py "$b"
cmp hello.mm0 "$b/hello.mm0"
cmp hello.mm1 "$b/hello.mm1"
echo 'Generator is deterministic and matches the checked-in hello.mm0/hello.mm1'

for flavor in normal stripped; do
  opts=(-W); [[ $flavor == normal ]] || opts+=(-s)
  $time -f "mm0-rs compile $flavor: %e s, %M KiB" -o "$b/$flavor.time" \
    "$T/mm0-rs" compile "${opts[@]}" hello.mm1 "$b/$flavor.mmb" > "$b/$flavor.compile.log" 2>&1 ||
    { echo "Compile failed: $b/$flavor.compile.log"; tail -20 "$b/$flavor.compile.log"; exit 1; }
  cat "$b/$flavor.time"
done
"$T/mm0-rs" join hello.mm0 "$b/joined.mm0"
for th in 'wr_helloOk: $ wr_ok wr_helloT wr_helloV wr_helloF (Tb0 (Tb0 (Tb0 (Tb1 mz)))) wr_helloD $' \
  'wr_helloImage: $ wr_image wr_helloT wr_helloV wr_helloF (Tb0 (Tb0 (Tb0 (Tb1 mz)))) wr_helloD = wr_helloElf $' \
  'wr_twoOk: $ wr_ok wr_twoT wr_twoV wr_twoF (Tb1 (Tb0 (Tb1 (Tb1 mz)))) wr_twoD $' \
  'wr_twoImage: $ wr_image wr_twoT wr_twoV wr_twoF (Tb1 (Tb0 (Tb1 (Tb1 mz)))) wr_twoD = wr_twoElf $'; do
  grep -Fqx "theorem $th;" "$b/joined.mm0" || { echo "Missing statement: $th"; exit 1; }
done
echo 'Joined spec states wr_ok and wr_image for N = 8 and N = 13'

for pair in hello:wr_helloElf two-writes:wr_twoElf; do
  python3 -I ../../M-hello.0/emit.py "../../M-hello.0/fixtures/${pair%%:*}.yair" "$b/${pair%%:*}.emit"
  cmp "$b/${pair%%:*}.emit" "$out/${pair%%:*}"
  python3 -I flatten.py "$b/joined.mm0" "${pair#*:}" "$b/${pair%%:*}.elf"
  cmp "$b/${pair%%:*}.elf" "$out/${pair%%:*}"
  echo "Flattened ${pair#*:} equals M-hello.0/out/${pair%%:*} ($(wc -c < "$b/${pair%%:*}.elf") octets)"
done

python3 -I - "$b/joined.mm0" "$b/wrong.mm0" <<'PY'
import re, sys
spec = open(sys.argv[1]).read()
(m,) = re.finditer(r'def wr_helloElf: class = \$[^$]*\$;', spec)
newline = '(bytes_one (Tb0 (Tb1 (Tb0 (Tb1 mz)))))'
i = spec.rindex(newline, m.start(), m.end())
open(sys.argv[2], 'w').write(spec[:i] + newline.replace('Tb0', 'Tb1', 1) + spec[i + len(newline):])
PY
python3 -I flatten.py "$b/wrong.mm0" wr_helloElf "$b/wrong.elf"
[[ $(cmp -l "$b/wrong.elf" "$out/hello" | wc -l) == 1 ]]
echo 'Control spec differs from the hello image in exactly one octet'

stubs=$(cat ../writer/*.mm1 | grep -c '^axiom' || true)
if ((stubs)); then
  echo "mm0-c not run: $stubs axiom stubs remain in writer/*.mm1"
  echo INCOMPLETE
  exit 1
fi
for flavor in normal stripped; do
  $time -f "mm0-c $flavor: %e s, %M KiB" -o "$b/$flavor.check.time" \
    "$T/mm0-c" "$b/$flavor.mmb" < "$b/joined.mm0" > "$b/$flavor.check.log" 2>&1 ||
    { echo "mm0-c rejected $flavor: $b/$flavor.check.log"; head -20 "$b/$flavor.check.log"; exit 1; }
  cat "$b/$flavor.check.time"
done
for flavor in normal stripped; do
  rc=0; "$T/mm0-c" "$b/$flavor.mmb" < "$b/wrong.mm0" > "$b/wrong.$flavor.log" 2>&1 || rc=$?
  [[ $rc == 255 ]] || { echo "Unexpected mm0-c exit $rc on the changed-octet spec ($flavor)"; exit 1; }
  echo "Changed-octet spec rejected by mm0-c on $flavor (exit $rc)"
done
wc -c hello.mm0 hello.mm1 "$b"/{normal,stripped}.mmb "$b/joined.mm0"
echo OK
