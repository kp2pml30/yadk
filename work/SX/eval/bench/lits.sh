# The .mm0 of the units of bench/lits.scm, for bench.sh and check.sh; d is work/SX/eval from the root

# nest HEAD N LEAF: HEAD (HEAD (.. LEAF)), N deep
nest() { awk -v h="$1" -v n="$2" -v l="$3" 'BEGIN { for (i = 0; i < n; i++) printf "%s (", h; printf "%s", l; for (i = 0; i < n; i++) printf ")" }'; }

# goal FAMILY N: the .mm0 of bench/FAMILYN
goal() {
	case $1 in
	inc) printf 'import "%s";\ntheorem inc%s: $ nat_inc (%s) = %s $;\n' "$PWD/$d/tests/pilot.mm0" "$2" "$(nest sx_B1 "$2" sx_Z)" \
		"$(nest sx_B0 "$2" 'sx_B1 sx_Z')" ;;
	dbl) local x n=$2 c=1024 i prev=sx_Z
		printf 'import "%s";\n' "$PWD/$d/tests/fns.mm0"
		if ((n <= 8192)); then
			x=$(nest sx_B1 "$n" sx_Z)
		else
			# defs dbl_cI of bench/lits.scm: the first takes the rest, the others c nodes each
			for ((i = 1; n > 0; i++)); do
				local m=$((i == 1 ? $2 - c * (($2 - 1) / c) : c))
				printf 'def dbl_c%s: class = $ %s $;\n' "$i" "$(nest sx_B1 "$m" "$prev")"
				prev=dbl_c$i n=$((n - m))
			done
			x=$prev
		fi
		printf 'theorem dbl%s: $ nat_dbl (%s) = sx_B0 (%s) $;\n' "$2" "$x" "$x" ;;
	isqrt) printf 'import "%s";\ntheorem isqrt%s: $ isqrt (%s) = %s $;\n' "$PWD/$d/tests/pilot.mm0" "$2" "$(nest sx_B1 "$2" sx_Z)" \
		"$(nest sx_B1 $(($2 / 2)) sx_Z)" ;;
	# the unit's own .mm0 (cc/mm0.scm), its imports from where it is
	tmpl) sed "s|^import \"\\.\\./|import \"$PWD/$d/tests/../|" "$d/tests/tmpl.mm0" ;;
	pad) printf 'import "%s";\ntheorem pad%s: $ list_take_pad sx_Nil (%s) sx_Z = %s $;\n' "$PWD/$d/bench/padbase.mm0" "$2" \
		"$(nest sx_B0 "$2" 'sx_B1 sx_Z')" "$(nest 'sx_Cons sx_Z' $((1 << $2)) sx_Nil)" ;;
	cdbl) printf 'import "%s";\ntheorem cdbl%s: $ dbl (%s) = %s $;\n' "$PWD/$d/tests/crec.mm0" "$2" "$(nest ms "$2" mz)" \
		"$(nest ms $(($2 * 2)) mz)" ;;
	esac
}
