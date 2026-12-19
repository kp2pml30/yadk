#!/usr/bin/env bash
# The compiler's stages one by one through `ya-prove sx` on the octet example: run.sh NAME..., NAME a runner
# st/NAME.scm (entry fits fin blocks over module.in; tabs data compile over invocation.in: module, args, B, K).
# Needs sx-cmd's `ya-prove sx`; YA_PROVE as in work/SX/eval/check.sh. Each run under a 4 GB scope (MEM),
# timeout TIMEOUT (3600 s); its log, result and kept steps in OUT (TMPDIR/sx-st)
set -uo pipefail
cd "$(dirname "$0")/../../../.."
prove=${YA_PROVE:-$(nix build --no-link --print-out-paths .#ya-prove)/bin/ya-prove}
time=$(nix build --no-link --print-out-paths nixpkgs#time)/bin/time
out=${OUT:-${TMPDIR:-/var/tmp}/sx-st}
st=work/SX/cmd/st
mkdir -p "$out"
for n in "$@"; do
	case $n in tabs | data | compile) in=$st/invocation.in ;; *) in=$st/module.in ;; esac
	systemd-run --user --scope -q -p MemoryMax="${MEM:-4G}" -p MemorySwapMax=0 env YA_LISP_JOBS="${YA_LISP_JOBS:-4}" \
		timeout "${TIMEOUT:-3600}" "$time" -f "sx: wall %e s, peak %M KB" \
		"$prove" sx "$st/$n.scm" "$in" "$out/$n.out" --keep "$out/k$n" >"$out/$n.log" 2>&1
	echo "$n exit $?"
	grep -E '^sx: |rror' "$out/$n.log" | cut -c1-300
done
