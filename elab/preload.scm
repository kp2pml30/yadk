# The libraries the ya-elab binary has compiled in (flake.nix, ya-lisp --preload), loaded from the
# sources next to this file: those units import, and all that makes a unit's result (core elab). The
# keys of cached results cover the image, so what cannot change a result stays out of it: (core
# main), what only it imports, and (out link)

(import (core file) (core mm1) (core elab))
