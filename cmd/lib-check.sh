#!/usr/bin/env bash
# lib-check.sh YA-ELAB MM0-C LIB: whether the lib proves the statements that it has in it
set -euo pipefail
root=$(dirname "$(dirname "$(realpath "$0")")")
mm0=$(mktemp)
trap 'rm -f -- "$mm0"' EXIT
"$1" -I "$root" "$root/cmd/lib.scm" part mm0 "$3" "$mm0"
"$2" "$3" <"$mm0"
