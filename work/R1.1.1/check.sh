#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export RUST_MIN_STACK=67108864 PYTHONDONTWRITEBYTECODE=1
mkdir -p build
root=$(pwd -P)/build
[[ $(realpath -e build) == "$root" ]]
b=$(mktemp -d "$root/replay.XXXXXX")
cleanup() {
  [[ $(realpath -e -- "${b:?}") == "$b" && ${b%/*} == "$root" && ${b##*/} =~ ^replay\.[[:alnum:]]{6}$ ]] || return 1
  rm -r -- "$b"
}
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
echo "Fresh output directory: $b"
shopt -s globstar nullglob
# R2.3 is committed as .scm since its switch: its .mm0 and .mm1 files at its switch commit
sw=$(<../R2.3/switch.sha)
listed=$(git ls-tree -r --name-only "$sw" -- ../R2.3/lib ../R2.3/yair)
mapfile -t libs < <(grep '^\.\./R2\.3/lib/.*\.mm[01]$' <<<"$listed")
mapfile -t yair < <(grep '^\.\./R2\.3/yair/.*\.mm[01]$' <<<"$listed")
((${#libs[@]} > 0 && ${#yair[@]} > 0))
for f in "${libs[@]}"; do cmp <(git show "$sw:./$f") "../R0.2b/${f#../R2.3/lib/}"; done
for f in "${yair[@]}"; do
  case ${f##*/} in
    base.mm*) cmp <(git show "$sw:./$f" | sed 's,\.\./lib/pairs,../../R0.2b/pairs,g') "yair/${f##*/}" ;;
    *) cmp <(git show "$sw:./$f") "yair/${f##*/}" ;;
  esac
done
printf 'Matched %d shared library files; unchanged YAIR modulo imports\n' "${#libs[@]}"
python3 -c 'import tags; print(tags.generate(), end="")' > "$b/tags.mm1"
python3 -c 'import widths; print(widths.emit(), end="")' > "$b/widths.mm1"
cmp tags.mm1 "$b/tags.mm1"
cmp widths.mm1 "$b/widths.mm1"
for m in tags widths power byte elementary model; do
  python3 ../R2.3/mkmm0.py "$m.mm1" "$b/$m.mm0"
  cmp "$m.mm0" "$b/$m.mm0"
done
python3 timecheck.py "$b"
test "$(grep -c '^axiom' "$b/model.flat.mm0")" = 23
if grep -wE 'ax_ac|sorry' "$b/model.flat.mm0"; then exit 1; fi
python3 audit.py "$b"
rc=0
../../tools/bin/mm0-c "$b/model.mmb" < "$b/false-bool.mm0" > "$b/false-bool.log" 2>&1 || rc=$?
test "$rc" = 255 || { echo "false Boolean law: unexpected checker exit $rc" >&2; exit 1; }
# Publish the checked pair together; simultaneous replays can share the same generation.
(
  flock -x 9
  files=(model.mmb model.flat.mm0 false-bool.mm0 false-bool.log)
  id=$(cd "$b" && sha256sum model.mmb model.flat.mm0 | sha256sum | cut -d' ' -f1)
  [[ $id =~ ^[0-9a-f]{64}$ ]]
  dir="$root/cert-$id"
  if [[ -e "$dir" ]]; then
    [[ $(realpath -e -- "$dir") == "$dir" && -d "$dir" ]]
    for f in "${files[@]}"; do cmp "$b/$f" "$dir/$f"; done
  else
    mkdir "$b/cert"
    for f in "${files[@]}"; do cp "$b/$f" "$b/cert/"; done
    [[ $(realpath -e -- "$b/cert") == "$b/cert" && $(realpath -m -- "$dir") == "$dir" ]]
    mv -T -- "$b/cert" "$dir"
  fi
  if [[ -L "$root/latest" ]]; then
    [[ $(realpath -e -- "$root/latest") =~ ^"$root"/cert-[0-9a-f]{64}$ ]]
  else
    [[ ! -e "$root/latest" ]]
  fi
  ln -sfT -- "${dir##*/}" "$root/latest"
) 9<"$root"
echo 'Certificate: build/latest/{model.flat.mm0,model.mmb,false-bool.mm0,false-bool.log}'
echo "23 audited axioms; false Boolean law rejected (exit $rc)"
echo OK
