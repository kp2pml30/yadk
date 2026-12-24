# The octets of a text to the blocks of the dialect
(define-library (frontend lisp push text)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx-compiler src base) (frontend lisp push datum) (frontend lisp push read)
		(frontend lisp push push))
	(export lisp-text lps-text)
	(begin
		(define-sx lisp-text (lisp-read lisp-push)
			(define-fn (lps-text (l (List Nat))) (Option (List LBlock)) (match (lps-read l) (('Some d) (lps-push d)) ('None 'None))))))
