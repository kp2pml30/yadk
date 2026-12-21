#!/usr/bin/env bash
# The certified compiler of the WASM subset of work/SX/cmd/wasm.scm: IN.wasm → OUT.elf with a theorem mm0-c checked
#   1. decode   IN.wasm → term.in (wasm.scm, untrusted): the SX module, then Args B K. The theorem is about this
#               text's term, not about IN.wasm's bytes: audit it
#   2. premises `ya-prove sx-prem` on the module: ws_valid, fg_room, fg_stk, K < 32; with --decoders the decoders
#               and the types of the inputs (both skipped by --no-prem)
#   3. compile  `ya-prove sx work/SX/cmd/cc.scm term.in`: the ELF comes only from the theorem
#               `sx_cmd_result: c_r34_compile M Args B K = ('ok L)` mm0-c accepted, L its octets
# Then it prints the term's path, the theorems and the premises of the main theorem still open. --args are function
# 0's arguments (default none), --budget the call budget B (default 9), --k the table exponent K, 2^K cells a table
# (default 5). On success OUT and DIR (--keep, default OUT.proof: term.in, module.sxv, the proofs and logs of cc/ and
# prem/, dec/) are written, by renames; on failure neither. Exit 1 input refused by the decoder, 2 usage, 3 the prover or
# mm0-c refused. YA_PROVE is the ya-prove to run, else the flake's
#   wasmcc.sh IN.wasm OUT.elf [--args A ...] [--budget B] [--k K] [--keep DIR] [--no-prem]
set -euo pipefail

usage() {
	echo 'usage: wasmcc.sh IN.wasm OUT.elf [--args A ...] [--budget B] [--k K] [--keep DIR] [--no-prem]' >&2
	exit 2
}
(($# >= 2)) || usage
wasm=$1
out=$(realpath -m -- "$2")
shift 2
args=() budget=9 k=5 keep= prem=1
while (($#)); do
	case $1 in
	--args)
		shift
		while (($#)) && [[ $1 != --* ]]; do
			args+=("$1")
			shift
		done
		continue
		;;
	--budget) (($# >= 2)) || usage; budget=$2; shift ;;
	--k) (($# >= 2)) || usage; k=$2; shift ;;
	--keep) (($# >= 2)) || usage; keep=$(realpath -m -- "$2"); shift ;;
	--no-prem) prem= ;;
	*) usage ;;
	esac
	shift
done
error() {
	local code=$1
	shift
	echo "wasmcc: error: $*" >&2
	exit "$code"
}
for n in "$budget" "$k" "${args[@]}"; do
	[[ $n =~ ^(0|[1-9][0-9]{0,19})$ ]] || error 2 "not a natural number below 10^20: $n"
done
keep=${keep:-$out.proof}
[[ ! -e $keep ]] || error 2 "$keep exists"
[[ -f $wasm ]] || error 1 "no file $wasm"
wasm=$(realpath -e -- "$wasm")
[[ -d $(dirname "$keep") ]] || error 2 "no directory $(dirname "$keep")"
root=$(realpath "$(dirname "${BASH_SOURCE[0]}")/../../..")
prove=${YA_PROVE:-$(nix build --no-link --print-out-paths "$root#ya-prove")/bin/ya-prove} || error 3 "no ya-prove"
lisp=${YA_LISP:-$(command -v ya-lisp || nix build --no-link --print-out-paths "$root#ya-lisp")} || error 3 "no ya-lisp"
[[ -n ${YA_LISP:-} || $lisp == */bin/ya-lisp ]] || lisp=$lisp/bin/ya-lisp
rm -f -- "$out"
s=$(mktemp -d "$keep.XXXXXX")
trap 'rm -rf -- "$s"' EXIT

code=0
"$lisp" "$root/work/SX/cmd/wasm.scm" "$wasm" "$s/term.in" "$budget" "$k" "${args[@]}" >&2 || code=$?
((code == 0)) || error "$((code == 2 ? 2 : 1))" "$wasm refused"
# the decoder is untrusted: the compile run's Args B K must be the ones the premise runs get
want=SNil
for ((i = ${#args[@]} - 1; i >= 0; i--)); do want="(SCons ${args[i]} $want)"; done
want="$want $budget $k"
[[ $(tail -n 1 -- "$s/term.in") == "$want" ]] ||
	error 1 "the decoder's Args B K line is not \"$want\": $(tail -n 1 -- "$s/term.in" | head -c 300)"
head -n -1 -- "$s/term.in" >"$s/module.sxv"
decs=(sxp_decMod sxp_decArgs sxp_decB sxp_decK)
tys=(sxp_tyMod sxp_tyArgs sxp_tyB sxp_tyK)
if [[ -n $prem ]]; then
	TREE=$root "$prove" sx-prem "$s/module.sxv" "$budget" "$k" "${args[@]}" --keep "$s/prem" >"$s/prem.log" 2>&1 ||
		{ tail -n 20 "$s/prem.log" >&2; error 3 "the premises of the module were not proved"; }
	TREE=$root "$prove" sx-prem "$s/module.sxv" "$budget" "$k" "${args[@]}" --decoders --keep "$s/dec" >"$s/dec.log" 2>&1 ||
		{ tail -n 20 "$s/dec.log" >&2; error 3 "the decoders and types of the inputs were not proved"; }
fi
"$prove" sx "$root/work/SX/cmd/cc.scm" "$s/term.in" "$s/out.elf" --keep "$s/cc" >"$s/cc.log" 2>&1 ||
	{ tail -n 20 "$s/cc.log" >&2; error 3 "the compile was not proved"; }
[[ -s $s/out.elf ]] || error 3 "ya-prove wrote no ELF"
thm=$(grep -m1 '^theorem sx_cmd_result: [$] c_r34_compile ' "$s/cc/joined.mm0") ||
	error 3 "the judged theorem is not about c_r34_compile"
# args HEAD N: the N arguments after HEAD in the statement on stdin, 1 a line, `(c)` written `c`
args() {
	sed -e ':a' -e 's/(\([A-Za-z0-9_.]*\))/\1/g' -e 'ta' -e 's/  */ /g' | awk -v head="$1 " -v n="$2" '{
		i = index($0, head); if (!i) exit 1
		i += length(head); d = 0; k = 0; a = ""
		for (j = i; j <= length($0) && k < n; j++) {
			c = substr($0, j, 1)
			if (d == 0 && (c == " " || c == ")")) {
				print a; a = ""; k++
				if (c == ")") break
				continue
			}
			if (c == "(") d++; else if (c == ")") d--
			a = a c
		}
		if (k < n) exit 1
	}'
}
pthm=
if [[ -n $prem ]]; then
	pthm=$(grep -m1 '^theorem sxp_premises: ' "$s/prem/joined.mm0") || error 3 "no sxp_premises judged"
	for t in "${decs[@]}" "${tys[@]}"; do
		grep -q "^theorem $t: " "$s/dec/joined.mm0" || error 3 "no $t judged"
	done
	# the compile theorem's M Args B K are the terms whose types and decoders were proved
	got=$(args c_r34_compile 4 <<<"$thm") || error 3 "cannot read the arguments of sx_cmd_result"
	typed=$(for p in "sxp_tyMod sx_isc_Module 1" "sxp_tyArgs sx_isc_Seq 2" "sxp_tyB sx_isNat 1" "sxp_tyK sx_isNat 1"; do
		read -r t h n <<<"$p"
		grep -m1 "^theorem $t: " "$s/dec/joined.mm0" | args "$h" "$n" | tail -n 1
	done) || error 3 "cannot read the terms of the typing theorems"
	[[ $got == "$typed" ]] || error 3 "sx_cmd_result is not about the M Args B K of sxp_tyMod, sxp_tyArgs, sxp_tyB, sxp_tyK"
fi
size=$(wc -c <"$s/out.elf")
mv -T -- "$s" "$keep" || error 3 "cannot write $keep"
trap 'rm -rf -- "$keep"' EXIT
mv -- "$keep/out.elf" "$out" || error 3 "cannot write $out"
trap - EXIT
# the theorem with only its first argument, the module, cut to 60 characters: Args, B, K and the result in full
short() {
	awk '{
		i = index($0, "c_r34_compile ") + 14; d = 0; n = 0
		for (j = i; j <= length($0); j++) {
			c = substr($0, j, 1)
			if (c == "(") d++; else if (c == ")") d--
			else if (c == " " && d == 0) { n = j; break }
		}
		if (n == 0) { print; next }
		m = substr($0, i, n - i)
		if (length(m) > 60) m = substr(m, 1, 60) " ..(" length(m) " characters)"
		print substr($0, 1, i - 1) m substr($0, n)
	}' <<<"$1"
}
echo "wasmcc: term: $keep/term.in (M, Args, B, K of the theorems are its terms, not $wasm's bytes: audit it)"
echo "wasmcc: theorem: $(short "$thm")"
echo "wasmcc:   checked by: mm0-c $keep/cc/proof.mmb < $keep/cc/joined.mm0"
echo "wasmcc: premises proved: ok (sx_head (c_r34_compile M Args B K) = sym_ok), as sx_cmd_result above"
if [[ -n $prem ]]; then
	echo "wasmcc: premises proved: valid room stk K, as ${pthm#theorem } in $keep/prem/joined.mm0"
	echo "wasmcc:   checked by: mm0-c $keep/prem/proof.mmb < $keep/prem/joined.mm0"
	echo "wasmcc: premises proved: typing ${tys[*]}, decode ${decs[*]} (sxb_mod M = sxp_mod's literal, sxb_nats Args, natv B, natv K their numerals), in $keep/dec/joined.mm0"
	echo "wasmcc:   checked by: mm0-c $keep/dec/proof.mmb < $keep/dec/joined.mm0"
else
	echo "wasmcc: premises not proved here: --no-prem"
fi
echo "wasmcc: premises left: of sxtop_final (bootstrap/sx-compiler/top/final.mm0) at M Args B K, not composed here"
if [[ -z $prem ]]; then
	echo "  - typing: sx_isc_Module M, sx_isc_Seq sxt_Nat Args, sx_isNat B, sx_isNat K"
	echo "  - valid: ws_valid (sxb_mod M), fg_room (sxb_mod M) (natv B) (r34_depth (sxb_mod M)), fg_stk (ws_params (fe_fn (sxb_mod M) mz)) (sxb_nats Args), paLT (natv K) u20"
fi
echo "  - fin: c_r34_fin M = sx_Some V (r34-fin returns; the evaluator proves it per run)"
echo "  - slots: A. k (word_below (p4c_total Gl) k -> x_at (p4c_E Gl Gd) k = bk_at (sxb_irl sxb_bytesG (c_p4c_E__at_cv_eq L D)) k), L = sx_pair (c_r34_entry M) (sxb_ap sxc_bfG V), D = c_r34_data M Args B K (the unproved backend bridge)"
echo "wasmcc: then every exiting run of $out emits no event, exits 0 only when WASM function 0 returns on Args within budget B, 1 only when it traps"
echo "wasmcc: wrote $out ($size octets)"
