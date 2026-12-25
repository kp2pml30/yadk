# The blocks of ../lower/runtime.yair, as the head and the records that the reader wants in front of a text
# Usage: ya-elab -I elab -I . runtime.scm OUT, from the root of the tree
(import (owl toplevel) (ya sys) (only (frontend sx source eval) from-list) (only (frontend lisp tests runtime) runtime)
	(only (backend baseline tests records) object-block words))

(define (main sys)
	(lets
		# the last block is the start of a program of its own
		((fs (sys-fs sys)) (blocks (reverse (cdr (reverse (from-list (runtime fs))))))
			(records (foldr (λ (c r) (object-block (car c) (cdr c) r)) '() (zip cons (iota 0 1 (length blocks)) blocks))))
		(write-file fs (cadr (command-line sys)) (words (list 1 (length blocks) 1 0 (length records) 0 0 0) records))
		0))
