# On a platform the text that a primitive gives ends the program
(define-library (frontend lisp lower proof hosttexts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof primitive) F) frontend/lisp/lower/proof/primitive:)
		(prefix (only (frontend lisp lower proof text) F) frontend/lisp/lower/proof/text:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/hosttexts"))
		(import-unit F frontend/lisp/lower/proof/primitive:F)
		(import-unit F frontend/lisp/lower/proof/text:F)
		(define (every names body) (foldr (λ (x p) `(!! iald ,x ,p)) body names))
		(theorem F lzHostTextI ((U I T P Y C L H M X Z S class) (bound e set))
			"A. e (skv_is e u1 (pr yo_any X) /\\ skv_is e u2 (pr yo_any Z) -> lz_goes U I T P Y C L H M e lzb_55 S) -> lz_saying U I T P Y C L H M X Z S" 'Lid)
		(theorem F lzHostTextsI ((U I T P Y C L W class) (bound h m s z x v set))
			"A. h A. m A. s A. z A. x A. v (lz_tellsText W s v /\\ (lz_world U Y C L h m z /\\ lz_rep Y C h x v) -> lz_saying U I T P Y C L h m x z s) -> lz_texts U I T P Y C L W" 'Lid)
		(define texts "(lz_hasRuntime P /\\ lz_hosts E0 V0 P) /\\ lz_linked Y C L -> lz_texts lz_linuxBuffer I (lz_callStep E0 W) P Y C L W")
		(theorem F lzHostTextsAt ((I P Y C L W E0 V0 class) (bound s v x z h m e set)) texts
			`(Lsyl (!! lzHostTextsI h m s z x v) ,(every '(h m s z x v) `(exp (Lsyl (!! lzHostTextI e) (!! iald e (exp
				(Lsyl (!! lz_sayText s v x z h m) (iand (iand ,(fst (up 1)) ,(pth 'anl 'anr 'anl)) (iand ,(pth 'anl 'anr 'anr) anr))))))))))
		(theorem F pub lz_hostTexts ((I P Y C L W E0 V0 class)) texts (named '(!! lzHostTextsAt q1 q2 q3 q4 q5 q6 q7)))
))
