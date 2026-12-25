# The procedure `assign`: a place gets its 2 words, and inside of a branch the log what they were
(define-library (backend baseline proof assign)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend baseline proof common) field offset path pre leads-goal ok-goal contract contract-steps area-of frame-at)
		(prefix (only (backend baseline proof steps) F) backend/baseline/proof/steps:))
	(export F put-steps quiet-steps logs-steps)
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
		(define put-way
			(list "bla_put" "assign+14" '(Q X Y W) '() (leads-goal '("A"))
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
		(define F (apply contract (cons F put-way)))
		(define put-steps (apply contract-steps put-way))

		# --The start: no branch is open, or the 2 words of before go to the log, whose free end is C
		(define quiet-way
			(list "bla_quiet" "assign" '(Q X Y Z) '() (ok-goal "assign+14" '("A" "Q" "X" "Y"))
				#"(yb_bits u40 Q /\ (yb_bits u40 X /\ yb_bits u40 Y)) /\ (mem_raw_loadRel M (pAdd A blf_open) u8 Z /\ mem_raw_loadRel M (pAdd A blf_opens) u8 Z)"
				(list "blm_same (blm_span (pAdd A blf_head_frame) (pAdd A blf_assign_frame)) M m" '(blm_same (blm_span (pAdd A (blf_head_frame)) (pAdd A (blf_assign_frame))) M m) (λ (ask) (ask 'same)))
				(list
					(list 'params '((at A 0) Q X Y)) (list 'changes "(blm_span (pAdd A blf_head_frame) (pAdd A blf_assign_frame))")
					(list 'values (list (list 'Q "Q" 'hQ (pre 'anl 'anl)) (list 'X "X" 'hX (pre 'anl 'anr 'anl)) (list 'Y "Y" 'hY (pre 'anl 'anr 'anr)) (list 'Z "Z" 'hZ `(Lsyl blm_loadBits ,(pre 'anr 'anl)))))
					(list 'loads (list (list 'A (field "open") 'Z (pre 'anr 'anl)) (list 'A (field "opens") 'Z (pre 'anr 'anr))))
					(list 'facts (list (list '(eq Z Z) 'yes same))))))
		(define F (apply contract (cons F quiet-way)))
		(define quiet-steps (apply contract-steps quiet-way))
		(define change (offset "blc_size_change"))
		(def F bla_log ((A C class)) class
			"blm_and (blm_span (pAdd A blf_change) (pAdd A blf_changes_end)) (blm_span (pAdd C mz) (pAdd C blc_size_change))")
		(def F bla_change ((M C Q X Y class)) wff
			#"mem_raw_loadRel M C u8 Q /\ (mem_raw_loadRel M (pAdd C blf_change_what) u8 X /\ mem_raw_loadRel M (pAdd C blf_change_value) u8 Y)")
		(define F (congr-lemmas F '((bla_change 5 #t))))
		(define logs-way
			(list "bla_logs" "assign" '(Q C X Y Z O U V) '() (ok-goal "assign+14" '("A" "Q" "X" "Y"))
				(str #"((blm_area M Q blc_size_place /\ blm_area M C blc_size_change) /\ (yb_bits u40 X /\ yb_bits u40 Y)) /\ "
					#"(((mem_raw_loadRel M (pAdd A blf_open) u8 Z /\ mem_raw_loadRel M (pAdd A blf_opens) u8 O) /\ (~ Z = O /\ mem_raw_loadRel M (pAdd A blf_change) u8 C)) /\ "
					#"(bla_words M Q U V /\ (blm_apart (pAdd A mz) (pAdd A blc_size_arena) (pAdd C mz) (pAdd C blc_size_change) /\ blm_apart (pAdd Q mz) (pAdd Q blc_size_place) (pAdd C mz) (pAdd C blc_size_change))))")
				(list #"blm_same (bla_log A C) M m /\ (bla_change m C Q U V /\ mem_raw_loadRel m (pAdd A blf_change) u8 (pAdd C blc_size_change))"
					'(and (blm_same (bla_log A C) M m) (and (bla_change m C Q U V) (mem_raw_loadRel m (pAdd A (blf_change)) (u8) (pAdd C (blc_size_change)))))
					(λ (ask) `(iand ,(ask 'same) (iand (iand ,((ask 'load) 'C 0) (iand ,((ask 'load) 'C 8) ,((ask 'load) 'C 16))) ,((ask 'load) 'A (field "change"))))))
				(list
					(list 'params '((at A 0) (at Q 0) X Y)) (list 'changes "(bla_log A C)")
					(list 'bases (list (list 'Q "Q" 'hQ 16 (pre 'anl 'anl 'anl)) (list 'C "C" 'hC change (pre 'anl 'anl 'anr))))
					(list 'values (list (list 'X "X" 'hX (pre 'anl 'anr 'anl)) (list 'Y "Y" 'hY (pre 'anl 'anr 'anr))
						(list 'Z "Z" 'hZ `(Lsyl blm_loadBits ,(pre 'anr 'anl 'anl 'anl))) (list 'O "O" 'hO `(Lsyl blm_loadBits ,(pre 'anr 'anl 'anl 'anr)))
						(list 'U "U" 'hU `(Lsyl blm_loadBits ,(pre 'anr 'anr 'anl 'anl))) (list 'V "V" 'hV `(Lsyl blm_loadBits ,(pre 'anr 'anr 'anl 'anr)))))
					(list 'loads (list (list 'A (field "open") 'Z (pre 'anr 'anl 'anl 'anl)) (list 'A (field "opens") 'O (pre 'anr 'anl 'anl 'anr))
						(list 'A (field "change") '(at C 0) (pre 'anr 'anl 'anr 'anr)) (list 'Q 0 'U (pre 'anr 'anr 'anl 'anl)) (list 'Q 8 'V (pre 'anr 'anr 'anl 'anr))))
					(list 'subs (list (list 'A (field "change") (+ 8 (field "change")) '(La1i (blm_andLeft (blm_spanHas blm_addSet blm_addSet))))
						(list 'C 0 change '(La1i (blm_andRight (blm_spanHas blm_addSet blm_addSet))))))
					(list 'aparts (list (list 'A 0 (offset "blc_size_arena") 'C 0 change (pre 'anr 'anr 'anr 'anl)) (list 'Q 0 16 'C 0 change (pre 'anr 'anr 'anr 'anr))))
					(list 'facts (list (list '(eq Z O) 'no (pre 'anr 'anl 'anr 'anl))))
					(list 'keep (list '(C 0) '(C 8) '(C 16) (list 'A (field "change")))))))
		(define F (apply contract (cons F logs-way)))
		(define logs-steps (apply contract-steps logs-way))
))
