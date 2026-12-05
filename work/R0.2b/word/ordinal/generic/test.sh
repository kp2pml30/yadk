set -euo pipefail
export RUST_MIN_STACK=67108864
tool=../../../../../tools/bin
"$tool/mm0-rs" compile -W -s lift.mm1 lift.mmb
"$tool/mm0-rs" join lift.mm0 flat.mm0
"$tool/mm0-c" lift.mmb < flat.mm0
