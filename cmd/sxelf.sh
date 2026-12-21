#!/usr/bin/env bash
# SX to an amd64 ELF by way of the bottom subset, untrusted: FUNCTION, of the define-sx PROGRAM that the library LIB.scm
# exports, takes the octets of stdin, a (List Nat), and gives (ok L), L the octets for stdout, or 'err. LIB.scm is named by
# its path from this repository's root. The ELF exits 0 when all is written, 1 on 'err, 2 when its arena of 2^K octets is
# full, 3 when a system call fails
# Usage: sxelf.sh LIB.scm PROGRAM FUNCTION OUT.elf [K [INPUT]]
# K defaults to 32: memory is taken as it is used. INPUT gets the program as the compiler reads it: the ELF of
# bootstrap/sx-compiler/src/sx/main.scm sx-top-main sxc-main turns it into OUT.elf
# YA_ELAB: the ya-elab to run, else the flake's. Exit 1 refused, 2 usage
set -euo pipefail
(($# >= 4 && $# <= 6)) || { sed -n 's/^# Usage: /usage: /p' "${BASH_SOURCE[0]}" >&2; exit 2; }
root=$(realpath "$(dirname "${BASH_SOURCE[0]}")/..")
lib=$(realpath --relative-to="$root" -e -- "$1") program=$2 function=$3
out=$(realpath -m -- "$4") k=${5:-32} input=${6:+$(realpath -m -- "$6")}
[[ $lib == *.scm && $lib != ../* ]] || { echo "sxelf: $1 is not a .scm of $root" >&2; exit 2; }
[[ -z ${YA_ELAB:-} ]] || YA_ELAB=$(realpath -e -- "$YA_ELAB")
cd "$root"
lisp=${YA_ELAB:-$(nix build --no-link --print-out-paths .#ya-elab)/bin/ya-elab}
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
lib=${lib%.scm}
printf '(import (owl toplevel) (cmd sxelf) (only (%s) %s))\n(define (main sys) (sxelf sys %s (quote %s)))\n' \
	"${lib//\// }" "$program" "$program" "$function" >"$s/main.scm"
"$lisp" -I . "$s/main.scm" "$out" "$k" ${input:+"$input"}
chmod +x "$out"
