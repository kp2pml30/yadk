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
# Until #13, prepare rewrites the private unit sources, publish only after the verdict
python3 "$runtime/prove-tree.py" "$proof" "$model" "$s" "$runtime" "$cache" >"$s/layout"
mapfile -t layout <"$s/layout"
entry=${layout[0]}
root=${entry%/*}
lisp=$(command -v ya-elab)
opts=()
if [[ -n $cache ]]; then
	bash "$runtime/cache.sh" prepare "$lisp" "$root" "$cache" "$s/new" "${layout[@]:1}"
	opts=(--cache "$s/new")
fi
"$lisp" "$entry" check --out "$s/proof.mmu" "${opts[@]}"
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
[[ -z $cache ]] || bash "$runtime/cache.sh" publish "$lisp" "$s/new" "$cache"
echo OK
