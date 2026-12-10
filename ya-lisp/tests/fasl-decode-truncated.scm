(import (only (ya fasl) fasl-decode))
(fasl-decode (list (list->bytevector '(1 1 2 0 0 1 0 13 0))))
