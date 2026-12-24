# What a frontend for texts of datums says of its program: the text has a reading that gives it, and all its readings do
(define-library (frontend sx text pass)
	(import (owl toplevel) (only (bootstrap sx pipeline pass) s))
	(export readings)
	(begin
		# FN gives C of the program for the datums; SOUND is its reader's theorem at `what`
		(define (readings fn c sound)
			(let ((is (list 'Lsyl 'Teqeq2 (string->symbol (s c "_eq")))))
				(list
					(λ (p) (s "(E. d (sxt_text (sxd_bytes I) d /\\ " fn " d = " c " " p ") /\\ A. d (sxt_text (sxd_bytes I) d -> " fn " d = " c " " p "))"))
					`(aneqd (!! exeqd d (aneqd (La1i Lbiid) ,is)) (!! aleqd d (imeqd (La1i Lbiid) ,is)))
					sound)))))
