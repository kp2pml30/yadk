# Written by frontend/myair/tests/loopnotes.scm
(define-library (frontend lisp reader proof loopnotes)
	(import (owl toplevel))
	(export loop-intent)
	(begin
		(define loop-intent '(loop wait-elements ((q bv 64) (R bv 64) (kind bv 64)) (invariant (ways (carry kind is-list is-dotted)))))))
