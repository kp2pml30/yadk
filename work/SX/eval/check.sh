#!/usr/bin/env bash
# The evaluator's gate: tests/basic and tests/rec proved by ya-prove (mm0-c judges the MMB), then the
# negative controls, each rejected for its reason: a wrong value in the .mm0, the honest proof under a
# wrong claimed value (tests/bad-result), a goal whose expected value is wrong (tests/bad-claim).
# YA_PROVE is the ya-prove to run, else the flake's
set -euo pipefail
cd "$(dirname "$0")/../../.."
prove=${YA_PROVE:-$(nix build --no-link --print-out-paths .#ya-prove)/bin/ya-prove}
t=work/SX/eval/tests
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT

for u in basic rec reuse; do
	"$prove" "$t/$u.scm" "$t/$u.mm0" >"$s/$u" 2>&1 || { cat "$s/$u" >&2; echo "FAIL: $u" >&2; exit 1; }
	echo "ok: $u"
done

# rejected NAME REASON COMMAND ...: COMMAND fails and its output has REASON
rejected() {
	local name=$1 reason=$2
	shift 2
	if "$@" >"$s/$name" 2>&1; then
		echo "FAIL: control $name accepted" >&2
		exit 1
	fi
	grep -qF -- "$reason" "$s/$name" || { cat "$s/$name" >&2; echo "FAIL: control $name rejected for another reason" >&2; exit 1; }
	echo "ok: control $name rejected"
}

sed "s|import \"fns.mm0\"|import \"$PWD/$t/fns.mm0\"|; s|= sx_B0 (sx_B1 sx_Z) \\$;|= sx_B1 (sx_B1 sx_Z) \$;|" "$t/basic.mm0" >"$s/basic.mm0"
! cmp -s "$t/basic.mm0" "$s/basic.mm0" || { echo "FAIL: spec control unchanged" >&2; exit 1; }
rejected spec 'error[statement] in ev_dbl' "$prove" "$t/basic.scm" "$s/basic.mm0"
rejected result 'error[unify] in ev_dbl' "$prove" "$t/bad-result.scm" "$t/bad.mm0"
rejected claim "sx-eval: 'ev_dbl" "$prove" "$t/bad-claim.scm" "$t/bad.mm0"
echo OK
