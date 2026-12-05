#!/usr/bin/env bash
# compile one mm1 file strictly, print diagnostics
cd "$(dirname "$0")/quote"
RUST_MIN_STACK=67108864 ../../../tools/bin/mm0-rs compile -W "$1.mm1" "/tmp/claude-1000/-home-kp2pml30-work-personal-ya-yadk/32f31836-6daa-4d40-a1eb-6643e784244c/scratchpad/$1.mmb" 2>&1 | grep -vE "^(elabbed|elab) " | head -${2:-60}
