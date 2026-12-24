#!/usr/bin/env bash
# The SHA-256 of all files that the compiler is made from: the imports of main.scm and compile.scm, and what those read. A compiler
# built before is that of the sources if this is the same
set -euo pipefail
cd "$(dirname "$0")/../../.."
declare -A seen=()
queue=(frontend/lisp/self/{main,compile}.scm)
while ((${#queue[@]})); do
	file=${queue[0]} queue=("${queue[@]:1}")
	# libraries of ya-lisp itself are not here
	[[ -z ${seen[$file]:-} && -f $file ]] || continue
	seen[$file]=1
	while read -r library; do queue+=("${library// //}.scm"); done \
		< <(grep -oE '\((backend|bootstrap|elab|frontend|logic|model)( [a-z0-9-]+)+\)' "$file" | tr -d '()')
done
printf '%s\n' "${!seen[@]}" frontend/lisp/self/{nat,main}.core frontend/lisp/lower/runtime.yair | LC_ALL=C sort | xargs sha256sum --
