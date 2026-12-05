#!/usr/bin/env bash
set -eu
here=$(realpath "$(dirname "$0")"); bin=$(realpath "$here/../../../tools/bin"); export PYTHONDONTWRITEBYTECODE=1 RUST_MIN_STACK=67108864
k=${1:-add1}; pre=guard; [[ -n ${SLIM:-} ]] && pre=slim; d="$here/$pre-$k"; python "$here/guarded.py" "$k" ${SLIM:+--slim}
"$bin/mm0-rs" compile -W -s "$d/word.mm1" "$d/word.mmb"
"$bin/mm0-rs" join "$d/word.mm0" "$d/flat.mm0"
"$bin/mm0-c" "$d/word.mmb" < "$d/flat.mm0"
if [[ $k != base ]]; then
python - "$d" <<'PY'
from pathlib import Path
import re,sys
p=Path(sys.argv[1]); head,tail=(p/'flat.mm0').read_text().rsplit('theorem word',1)
tail,n=re.subn(r'(\S+) \$;',r'(ms \1) $;',tail,count=1);assert n==1
(p/'wrong.mm0').write_text(head+'theorem word'+tail)
PY
if "$bin/mm0-c" "$d/word.mmb" < "$d/wrong.mm0" > "$d/reject.log" 2>&1; then echo 'wrong literal accepted'; exit 2; fi
fi
wc -c "$d/word.mmb"
