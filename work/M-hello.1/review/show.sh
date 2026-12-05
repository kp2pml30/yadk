#!/usr/bin/env bash
# print declarations named $2.. from spec $1
f=$1; shift
for t in "$@"; do awk -v t="$t" '$0 ~ "^(pub |local )?(def|theorem|axiom|term) "t"[ :(]" || $0 ~ "^(pub |local )?(def|theorem|axiom|term) "t"$" {p=1} p {print} p && /;[ ]*(--.*)?$/ {p=0; print "----"}' "$f"; done
