#!/bin/sh
# $ bin/fixpoint.sh SEED OUTPUT: compile owl/ol.scm with SEED, then with each new image, until an image
# compiles itself byte for byte; that image goes to OUTPUT. Reseeding is then cp OUTPUT fasl/init.fasl
set -eu

seed=$1
output=$2
vm=${VM:-bin/vm}
cp "$seed" fasl/boot.fasl
round=1
while :; do
   "$vm" fasl/boot.fasl --bootstrap owl/ol.scm -o fasl/bootp.fasl
   if cmp -s fasl/boot.fasl fasl/bootp.fasl; then
      mv fasl/bootp.fasl "$output"
      rm fasl/boot.fasl
      echo "fixed point after $round rounds: $output"
      exit 0
   fi
   mv fasl/bootp.fasl fasl/boot.fasl
   round=$((round + 1))
   if [ "$round" -gt 10 ]; then
      echo "no fixed point after 10 rounds" >&2
      exit 1
   fi
done
