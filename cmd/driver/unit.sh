# Sourced by sx.sh and prem.sh, after roots.sh. write_unit DIR TREE PATH: the claim and proof program of DIR as the unit
# PATH under a root of TREE, for other units to import: PATH.mm0 the claim with its imports relative to it, PATH.scm the
# library (named as roots.sh says) whose F is the proof program's file value. Its declarations keep their names: 2 such
# units of 1 command do not import together
write_unit() {
	local dir=$1 tree=$2 path=$3 rel lib line body imports target
	rel=${path#"$tree"/}
	[[ $path == "$tree/$rel" && $(source_tree "$path") == "$tree" && $rel =~ ^[A-Za-z0-9_.+/-]+$ ]] || { echo "unit: $path is not a library path under a root of $tree" >&2; return 1; }
	lib=${rel//\// }
	mkdir -p -- "$(dirname "$path")" || return 1
	: >"$path.mm0" || return 1
	while IFS= read -r line; do
		if [[ $line =~ ^import\ \"(/[^\"]*)\"\;$ ]]; then
			target=$(realpath -m --relative-to="$(dirname "$path")" -- "${BASH_REMATCH[1]}") || return 1
			line="import \"$target\";"
		fi
		printf '%s\n' "$line" >>"$path.mm0" || return 1
	done <"$dir/claim.mm0"
	mapfile -t body <"$dir/proof.scm" || return 1
	[[ ${body[0]} == '(import '*')' && ${body[1]} == '(define P (proof-file "claim.mm0"))' && ${body[-1]} == '(define main (proof-main P))' ]] ||
		{ echo "unit: $dir/proof.scm is not a generated proof program" >&2; return 1; }
	imports=${body[0]#'(import '}
	imports=${imports%')'}
	{
		printf '(define-library (%s)\n\t(import %s)\n\t(export F)\n\t(begin\n\t\t(define F (unit "%s"))\n' "$lib" "$imports" "$rel"
		for line in "${body[@]:2:${#body[@]}-3}"; do
			[[ $line =~ ^\((def|theorem|import-unit|generate)\ P\ (.*)$ ]] && line="(${BASH_REMATCH[1]} F ${BASH_REMATCH[2]}"
			printf '%s\n' "$line"
		done
		printf '))\n'
	} >"$path.scm" || return 1
}
