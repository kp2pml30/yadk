usage() { echo 'usage: ya-prove PROOF.scm MODEL.mm0 [--allow FILE] [--cold]' >&2; exit 2; }
(($# >= 2)) || usage
# the MMU to MMB step: mm0-rs compile, or with YA_MMB=ours ya-elab/mmu-mmb.scm
case ${YA_MMB:-mm0-rs} in
mm0-rs | ours) ;;
*) echo "YA_MMB is mm0-rs or ours, not $YA_MMB" >&2; exit 2 ;;
esac
proof=$(realpath -e -- "$1")
model=$(realpath -e -- "$2")
shift 2
cache=$(realpath -m -- "${YA_ELAB_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ya-elab}")
allow=
while (($#)); do
	case $1 in
	--allow) (($# >= 2)) && [[ -z $allow ]] || usage; allow=$(realpath -e -- "$2"); shift ;;
	--cold) cache= ;;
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
roots=(-I "$libraries")
for dir in "${layout[@]:2}"; do roots+=(-I "$dir"); done
opts=()
[[ -z $cache ]] || opts=(--cache "$cache")
"$lisp" "${roots[@]}" "${layout[0]}" check --base "${layout[1]}" --out "$s/proof.mmu" "${opts[@]}"
if [[ ${YA_MMB:-mm0-rs} == ours ]]; then
	"$lisp" "$runtime/mmu-mmb.scm" "$s/proof.mmu" "$s/proof.mmb"
else
	mm0-rs compile -q "$s/proof.mmu" "$s/proof.mmb"
fi
"$lisp" "$runtime/mm0-join.scm" "$model" "$s/joined.mm0"
mm0-c "$s/proof.mmb" <"$s/joined.mm0"
if [[ -n $allow ]]; then
	"$lisp" "$runtime/hello-audit.scm" "$s/joined.mm0" >"$s/primitives" || { cat "$s/primitives" >&2; exit 1; }
	diff -u "$allow" "$s/primitives"
fi
echo OK
