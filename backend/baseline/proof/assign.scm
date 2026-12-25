# The procedure `assign`: a place gets its 2 words, and inside of a branch the log what they were
(define-library (backend baseline proof assign)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend baseline proof common) field path pre leads-goal ok-goal contract area-of frame-at)
		(prefix (only (backend baseline proof steps) F) backend/baseline/proof/steps:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/assign"))
		(import-unit F backend/baseline/proof/steps:F)
		(define str string-append)
		# what every walk has: the program, the room for the arena at A in M, and the steps N of the rest
		(def F blm_ready ((P L M A N class)) wff #"((yb_layout P L /\ blb_has P) /\ pNat N) /\ blm_area M A blc_size_arena")

		# --The end: the 2 words
		(def F bla_words ((M Q X Y class)) wff #"mem_raw_loadRel M Q u8 X /\ mem_raw_loadRel M (pAdd Q blf_place_value) u8 Y")
		(define F (congr-lemmas F '((bla_words 4 #t))))
		(def F bla_place ((Q class)) class "blm_span (pAdd Q mz) (pAdd Q blc_size_place)")
		(define F
			(contract F "bla_put" "assign+14" '(Q X Y W) '() (leads-goal '("A"))
				(str #"(blm_area M Q blc_size_place /\ (yb_bits u40 X /\ yb_bits u40 Y)) /\ (" (frame-at "assign") #" /\ blm_apart (pAdd A mz) (pAdd A blf_places) (pAdd Q mz) (pAdd Q blc_size_place))")
				(list #"blm_same (bla_place Q) M m /\ bla_words m Q X Y" '(and (blm_same (bla_place Q) M m) (bla_words m Q X Y))
					(λ (ask) `(iand ,(ask 'same) (iand ,((ask 'load) 'Q 0) ,((ask 'load) 'Q 8)))))
				(list
					(list 'params '((at A 0) (at Q 0) X Y)) (list 'changes "(bla_place Q)")
					(list 'bases (list (list 'Q "Q" 'hQ 16 (pre 'anl 'anl))))
					(list 'values (list (list 'X "X" 'hX (pre 'anl 'anr 'anl)) (list 'Y "Y" 'hY (pre 'anl 'anr 'anr)) (list 'W "W" 'hW '(Lsyl blm_loadBits (pre 'anr 'anl)))))
					(list 'loads (list (list 'A (field "assign-frame") 'W (pre 'anr 'anl))))
					(list 'subs (list (list 'Q 0 16 '(La1i (blm_spanHas blm_addSet blm_addSet)))))
					(list 'aparts (list (list 'A 0 (field "places") 'Q 0 16 (pre 'anr 'anr))))
					(list 'keep '((Q 0) (Q 8))))))
))
