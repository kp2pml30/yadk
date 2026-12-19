# a blob's symbols, interned in 1 call, are the program's
(import (ya fasl))

(define decoded (fasl-decode (fasl-encode (list 'car 'a-symbol (string->symbol "another") '()))))
(print decoded)
(print (eq? (car decoded) 'car))
(print (eq? (cadr decoded) 'a-symbol))
(print (eq? (caddr decoded) 'another))
(print (fasl-decode (fasl-encode '())))
