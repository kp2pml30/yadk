#!/usr/bin/env bash
# Run with bash from repository root; all new files stay beside this script.
set -eu -o pipefail
A=$(dirname "$(realpath "$0")"); W=.local/work; E=.local/third-party/mm0/examples; B=.local/tools/bin
pin=463a7d6e4f4791313dedcfd737053dcf2cc07b466371e263c38a994c6fb72052
printf '%s  %s\n' "$pin" "$E/peano.mm0" 13fd383aa02e434cba1350e9a8f12c440b5114d22f26506fece4aecdf1370079 "$E/peano.mm1" | sha256sum -c -
check() { "$B/mm0-c" "$1" < "$2"; printf '%s -> accepted (%s B)\n' "$1" "$(stat -c %s "$1")"; }
check "$W/R0.1/src/examples/peano.mmb" "$E/peano.mm0"
"$B/mm0-rs" join "$E/x86.mm0" "$A/x86.join.mm0"
check "$W/R0.1/src/examples/x86.mmb" "$A/x86.join.mm0"
check "$W/R0.3/fast/fast.mmb" "$W/R0.3/fast/fast.mm0"
check "$W/R1.2-design/example/proof.mmb" "$W/R1.2-design/example/expected.mm0"
check "$W/R1.2-framing2/integrated/bridge.mmb" "$W/R1.2-framing2/integrated/joined.mm0"
check "$W/R0.5-pa/out/release/program.mmb" "$W/R0.5-pa/out/release/joined.mm0"
check "$W/R2.2-slice/out/release/slice.mmb" "$W/R2.2-slice/out/release/joined.mm0"
# Re-elaborate a real R0.4 proof body. Take the reference theorem independently of its MM1.
cp "$E/peano.mm1" "$A/peano.mm1"
printf '%s\n' 'import "peano.mm1";' 'pub theorem r04neutral (a: nat): $ (a + 0) * 1 = a $ =' > "$A/sample.mm1"
printf "'" >> "$A/sample.mm1"
cat "$W/R0.4/runs/final/neutral/attempt-01/workspace/proof.mm1" >> "$A/sample.mm1"
printf ';\n' >> "$A/sample.mm1"
cat "$E/peano.mm0" "$W/R0.4/examples/neutral.mm0" > "$A/sample.mm0"
"$B/mm0-rs" compile --cache=false -W -s "$A/sample.mm1" "$A/sample.mmb"
check "$A/sample.mmb" "$A/sample.mm0"
{ cat "$E/peano.mm0"; printf '%s\n' 'theorem r04neutral (a: nat): $ (a + 0) * 1 = 0 $;'; } > "$A/wrong.mm0"
rc=0; "$B/mm0-c" "$A/sample.mmb" < "$A/wrong.mm0" > "$A/wrong.log" 2>&1 || rc=$?
printf 'Changed RHS rejected: %d\n' "$rc"; test "$rc" -eq 255
