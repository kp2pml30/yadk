usage() { echo 'usage: ya-prove PROOF.scm MODEL.mm0 [--allow FILE] [--cold] [--errors line|sexp]' >&2; exit 2; }
(($# >= 2)) || usage
out_format=
# shellcheck source=/dev/null
source "$runtime/proof-gate.sh"
proof=$(realpath -e -- "$1")
model=$(realpath -e -- "$2")
shift 2
cache=$(realpath -m -- "${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}")
allow=
errors=line
while (($#)); do
	case $1 in
	--allow) (($# >= 2)) && [[ -z $allow ]] || usage; allow=$(realpath -e -- "$2"); shift ;;
	--cold) cache= ;;
	--errors) [[ ${2-} == line || ${2-} == sexp ]] || usage; errors=$2; shift ;;
	*) usage ;;
	esac
	shift
done
export RUST_MIN_STACK=67108864
s=$(mktemp -d)
trap 'rm -rf -- "$s"' EXIT
absolute=$(realpath "$s")
s=$absolute
python3 "$runtime/prove-input.py" "$proof" "$model" "$s" "$runtime" "$cache" >"$s/layout"
mapfile -d '' -t layout <"$s/layout"
lisp=$(command -v ya-elab)
# shellcheck disable=SC2034
rs=(mm0-rs) ours_limit=()
roots=(-I "$libraries")
for dir in "${layout[@]:2}"; do roots+=(-I "$dir"); done
opts=()
[[ -z $cache ]] || opts=(--cache "$cache")
"$lisp" "${roots[@]}" "${layout[0]}" check --base "${layout[1]}" --errors "$errors" --out "$s/proof.$out_format" "${opts[@]}"
[[ $out_format == mmb ]] || convert_mmu "$s/proof"
"$lisp" "$runtime/mm0-join.scm" "$model" "$s/joined.mm0"
mm0-c "$s/proof.mmb" <"$s/joined.mm0"
if [[ -n $allow ]]; then
	"$lisp" "$runtime/hello-audit.scm" "$s/joined.mm0" >"$s/primitives" || { cat "$s/primitives" >&2; exit 1; }
	diff -u "$allow" "$s/primitives"
fi
echo OK
