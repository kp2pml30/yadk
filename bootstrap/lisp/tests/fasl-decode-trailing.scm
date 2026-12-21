(import (only (ya fasl) fasl-decode))
(fasl-decode (map list->bytevector '((0 0 42) () (0))))
