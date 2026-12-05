#!/usr/bin/env bash
# Print theorem/def headers in the import closure of the given .mm1 files (proof search aid).
set -euo pipefail
declare -A seen; order=()
visit() { local f; f=$(realpath "$1"); [[ -n ${seen[$f]:-} ]] && return; seen[$f]=1
  local d; d=$(dirname "$f")
  while read -r imp; do visit "$d/$imp"; done < <(sed -n 's/^import "\(.*\)";.*/\1/p' "$f")
  order+=("$f"); }
for a in "$@"; do visit "$a"; done
for f in "${order[@]}"; do
  perl -0ne 'my $F=shift @ARGV // ""; while (/^((?:pub |local )?(?:theorem|def|axiom|term) .*?(?:\$\s*=|\$;|;\s*$))/msg) { my $s=$1; $s=~s/\s+/ /g; print "'"${f#*/work/}"': $s\n"; }' "$f"
done
