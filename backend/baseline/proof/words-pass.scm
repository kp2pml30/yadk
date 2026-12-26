# `row-put-words`: a turn, and the end of the list
(define-library (backend baseline proof words-pass)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof passes) pass num-of plus)
		(prefix (only (backend baseline proof passes) F) backend/baseline/proof/passes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/words-pass"))
		(import-unit F backend/baseline/proof/passes:F)
		(define F (pass F 'blr_wordsTurn "row-put-words" "op-put-words" #true '(0 0 0 0 Vv) '((Vv . number)) 'word '("row-put-words+117")
			(list (list "op-put-words" 0 0 0 0 0 (plus 8 'Vv)) '("op-put-octets" 8 0 1 3 4 0) (num-of 4 'Wv) (num-of 3 'Vv))))
		(define F (pass F 'blr_wordsDone "row-put-words" "op-put-words" #false '(0 0 0 0 Vv) '((Vv . number)) #false '() '()))
	))
