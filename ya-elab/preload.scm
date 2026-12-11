# The libraries the ya-elab binary has compiled in (flake.nix, ya-lisp --preload): those a proof
# file imports and the ones they import, and the MMB writer of the verdict (mmu-mmb.scm), loaded
# from the sources next to this file

(import (core file) (core mm1) (core cache) (out mmb))
