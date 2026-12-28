#!/usr/bin/env bash
# The SX compiler, SX to an amd64 ELF (bootstrap/sx-compiler/src/sx): each program of elab/tests/sx/sxc.scm runs on the
# CPU and exits 0 when it computed what ya-lisp does, 1 on a wrong expected value, and faults when its arena is too small
# Usage: sxc.sh YA-ELAB SCRATCH
set -euo pipefail
source "$(dirname "$0")/../limited.sh"
limit_script 8G "$@"
lisp=$(realpath "$1")
s=$(realpath "$2")/sxc
cd "$(dirname "$0")/../.."
mkdir -p "$s"

"$lisp" -I . -I elab elab/tests/sx/sxc-export.scm
"$lisp" -I . -I elab/tests/sx elab/tests/sx/sxc.scm "$s" >"$s/cases" || { cat "$s/cases" >&2; exit 1; }
n=0 full= right=
while read -r name want _; do
	chmod +x "$s/$name.elf"
	got=0
	bash -c 'ulimit -c 0; timeout 10 "$1"; exit $?' sxc "$s/$name.elf" 2>"$s/$name.log" || got=$?
	if [[ $want == sweep ]]; then
		# right until the arena is full, and then it faults
		[[ $got != 139 || -z $right ]] || full=139
		[[ $got != 0 ]] || right=1
		want=${full:-0}
	fi
	[[ $got == "$want" ]] || { echo "sxc: $name: exit $got, not $want" >&2; exit 1; }
	((++n))
done <"$s/cases"
[[ -n $full ]] || { echo "sxc: no arena full in the sweep" >&2; exit 1; }
((n >= 26)) || { echo "sxc: only $n cases" >&2; exit 1; }

# the command, and its YAIR for cmd/yaircc.sh: cmd/yair.scm takes it and the backend's source check holds on it
rm -f -- "$s/len.elf"
YA_ELAB=$lisp cmd/sxcc.sh cmd/sx/len.scm len main "$s/len.elf" 5 "$s/len.yair"
"$s/len.elf" || { echo "sxc: len: exit $?" >&2; exit 1; }
"$lisp" -I . cmd/yair.scm "$s/len.yair" "$s/len.term"
"$lisp" -I . elab/tests/sx/cc/src.scm "$s/len.term" || { echo "sxc: len: the source check" >&2; exit 1; }
if YA_ELAB=$lisp cmd/sxcc.sh cmd/sx/len.scm len main "$s/small.elf" 3 2>"$s/small.log"; then
	echo "sxc: 2^3 cells accepted" >&2; exit 1
fi
grep -q 'need more than 2^K cells' "$s/small.log" || { cat "$s/small.log" >&2; exit 1; }
echo "sxc: OK, $n programs"
