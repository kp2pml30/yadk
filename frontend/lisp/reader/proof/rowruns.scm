# Whole rows: each is a tree of cases, of which one goes on with the loop or jumps to `unreadable`. What all of them need, and `row-note`
(define-library (frontend lisp reader proof rowruns)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx baseline proof blocks) number-text)
		(only (frontend sx text terms) up fst snd open cases*)
		(only (frontend lisp source fine) add-theorem)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof common) ok-goal words-text)
		(only (backend baseline proof ways) way way-steps needs below-word)
		(only (frontend lisp reader proof lifts) lifted)
		(only (frontend lisp reader proof rowtokens) token-steps)
		(prefix (only (frontend lisp reader proof octetruns) F) frontend/lisp/reader/proof/octetruns:))
	(export F row-classes row-sets row-text whole-text raised add-refusal refusal-steps add-row)
	(begin
		(define F (unit "frontend/lisp/reader/proof/rowruns"))
		(import-unit F frontend/lisp/reader/proof/octetruns:F)
		(define str string-append)
		(define (cat . xs) (string->symbol (apply str xs)))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (lift d p) (if (= d 0) p `(Lsyl ,p ,(up d))))
		(define same '(La1i mEqId))

		# -- The state in front of the row R for the octet a of the class D, and the block with it in STEPS
		(define row-classes '(P L R M A Q I H S N))
		(define state-names '(x y z g j s u o f e c v))
		(define row-sets `(,@state-names k a q b))
		(define (row-text r d) (str "lrt_rowAt P L M A Q I x k y z " r " g j s u o f e c v H a " d))
		(define (block-text block d steps) (str "blp_ok P L R " block " M " (words-text (list "A" "a" d)) " b " steps))
		(define then #"(pNat N /\ (lrwGoesOn P L R M A Q I (ms k) H N b /\ lrwRefuses P L R M A Q N b))")
		(define (whole-text r block most) (str "((" (row-text r "q") #" /\ (pNat S /\ ~ paLT S " (number-text most) #")) /\ " then ") -> " (block-text block "q" "(pAdd S N)")))
		(define F
			(add-theorem F 'lrw_rowClassC '((P L M A Q I H R D E class) (x y z g j s u o f e c v k a set)) (str "D = E -> (" (row-text "R" "D") " <-> " (row-text "R" "E") ")") '(:steps (by congr))))
		(define F
			(add-theorem F 'lrw_wordClassC '((P L R M A N D E J class) (a b set)) (str "D = E -> (" (block-text "J" "D" "N") " <-> " (block-text "J" "E" "N") ")") '(:steps (by congr))))

		# -- A way of T steps is one of S, for S not less than W, which is not less than T
		(theorem F lrwStepsUp ((S W T N class)) #"((pNat S /\ pNat W) /\ ~ paLT S W) /\ ((pNat T /\ ~ paLT W T) /\ pNat N) -> pNat (pAdd S N) /\ ~ paLT (pAdd S N) (pAdd T N)" (proof (by lia :cert (#false ((1 1) (0 1))))))
		(define F
			(add-theorem F 'lrw_rowRaise `((P L R M A Q I H S W T N D J U class) (,@state-names k a b set) (bound g1 i1 set) (hM "xSet M"))
				(str (row-text "U" "D") #" /\ (((pNat S /\ pNat W) /\ ~ paLT S W) /\ ((pNat T /\ ~ paLT W T) /\ pNat N)) -> " (block-text "J" "D" "(pAdd T N)") " -> " (block-text "J" "D" "(pAdd S N)"))
				(let ((octet (on 'anl 'anr 'anr)))
					`(Lsyl (!! blr_upto g1 i1 hM) (iand (Lsyl blr_args3 (iand (Lsyl anl (Lsyl lrc_readyNats ,(on 'anl 'anl 'anl 'anl 'anl 'anl))) (iand ,(pth octet 'anl 'anl) ,(pth octet 'anr 'anl)))) (Lsyl lrwStepsUp anr))))))
		# from OK, a way of T steps in front of the state ROW, the same block in S steps, by SIZE for `pNat S /\ ~ paLT S MOST`
		(define (raised ok row size nat-n t most)
			`(Lmpd ,ok (Lsyl (!! lrw_rowRaise g1 i1 hM) (iand ,row (iand (iand (iand ,(fst size) (La1i ,(bkM-nat most))) ,(snd size)) (iand (La1i (iani ,(bkM-nat t) ,(le t most))) ,nat-n))))))

		# -- A check that fails, for the reason U
		(define F (lifted F 'lrw_refusesTo '(P L R M A Q N) '((b set)) '((m D) (u U)) (λ (m u) (str "lrwRefuses P L R M A Q N b -> lrwRefusesAt P L R M A Q N " m " " u " b")) 'lrwRefusesSet))
		(define (refusal-way name block d reason items)
			(list name block `((in "lrw_ready" "reader") (word C) ,@(if d '() '((word D))) ,@items) `((at A 0) C ,(or d 'D)) '() '(still) '() (ok-goal "unreadable" (list "A" (number-text reason)))))
		(define (refusal-steps . args) (apply way-steps (apply refusal-way args)))
		# NAME_runs: BLOCK of the row R refuses an octet of the class D, or of any, by GIVEN; the ITEMS of its way have the proofs KEYED for a proof of GIVEN
		(define (add-refusal F name block r d reason items given keyed)
			(let* ((the-way (refusal-way name block d reason items)) (class (if d (number-text d) "q")) (row (on 'anl 'anl)) (octet (pth row 'anr 'anr)) (ready (pth row 'anl 'anl 'anl 'anl 'anl)))
				(add-theorem (apply way (cons F the-way)) (cat name "_runs") `((P L R M A Q I H N class) (,@row-sets set) (bound m1 set) (hM "xSet M"))
					(str "((" (row-text r class) #" /\ " given #") /\ (pNat N /\ lrwRefuses P L R M A Q N b)) -> " (block-text (str "bln_" (mm0-name block)) class (str "(pAdd " (number-text (apply way-steps the-way)) " N)")))
					`(Lsyl (!! ,(cat name "_in") m1 hM) (iand (iand (iand (Lsyl lrwReadyBlocks ,ready) ,(on 'anr 'anl)) (Lsyl lrwStructArea ,ready)) (iand
						(!! iald m1 (exp (mpbid ,(congr 'congr_blp_ok same same same same 'anr same same same)
							,(lift 1 `(Lmpd (iand (Lsyl blm_same0 (La1i tru)) (La1i (iani ,(bkM-nat reason) ,(bkM-lt reason 64)))) (Lsyl (lrw_refusesTo hM ,(num reason)) ,(on 'anr 'anr)))))))
						,(needs (caddr the-way)
							`(((word C) . ,(below-word 256 (pth octet 'anl))) ((word D) . ,(below-word 12 `(iand ,(pth octet 'anr 'anl) (Lsyl lrwClassLow ,(pth octet 'anr 'anr))))) ,@(keyed (on 'anl 'anr))))))))))

		# -- NAME: the row R as `lrw_octetRuns` asks for it, from NAME_whole, its cases with MOST steps; BOUNDS are the bound names of that
		(define (add-row F name r block most bounds)
			(let ((id (str "bln_" (mm0-name block))))
				(add-theorem F name `((P L R A Q I H S class) (b set) (bound m k a q n ,@state-names ,@bounds set) (hA "xSet A"))
					(str "pNat S /\\ ~ paLT S " (number-text most) " -> lrwRowRuns P L R A Q I H S " (number-text r) " " id " b")
					(foldr (λ (x p) `(!! iald ,x ,p))
						`(exp ,(open (on 'anr 'anl) (list state-names `(Lsyl (!! ,(cat (symbol->string name) "_whole") ,@bounds xSetS hA) (iand (iand anr ,(lift 2 'Lid)) ,(lift 1 (on 'anr 'anr)))))))
						'(m k a q n)))))

		# -- `row-note`
		(define high '((fact (ltu C 128) no "~ paLT C u80")))
		(define note-high (list "lrw_noteHigh" "row-note" #false 33 `((fact (eq D 0) no "~ D = mz") ,@high)))
		(define F
			(apply (λ (name block d reason items)
					(add-refusal F name block "u1" d reason items #"(~ q = mz /\ ~ paLT a u80)" (λ (g) `(((fact (eq D 0)) . ,(fst g)) ((fact (ltu C 128)) . ,(snd g))))))
				note-high))
		(define note-ways (list (token-steps "NoteLine") (token-steps "NoteMore") (apply refusal-steps note-high)))
		(define note-most (fold max 0 note-ways))
		(define F
			(add-theorem F 'lrw_rowNoteRuns_whole `((,@row-classes class) (,@row-sets set) (bound m1 c1 g1 i1 set) (hM "xSet M") (hA "xSet A")) (whole-text "u1" "bln_row_note" note-most)
				(let*
					((row (on 'anl 'anl)) (size (on 'anl 'anr)) (nat-n (on 'anr 'anl)) (goes (on 'anr 'anr 'anl)) (refuses (on 'anr 'anr 'anr))
						(up-to (λ (d i row given behind ok) (raised `(Lsyl ,ok (iand (iand ,row ,given) (iand ,(lift d nat-n) ,(lift d behind)))) row (lift d size) (lift d nat-n) (list-ref note-ways i) note-most))))
					(cases* '(La1i em)
						`(mpbird (Lsyl lrw_wordClassC anr) ,(up-to 1 0 `(mpbid (Lsyl lrw_rowClassC anr) ,(lift 1 row)) '(La1i tru) goes '(!! lrw_tokenNoteLineRuns m1 c1 hM hA)))
						(cases* '(La1i em)
							(up-to 2 1 (lift 2 row) '(iand anlr anr) goes '(!! lrw_tokenNoteMoreRuns m1 c1 hM hA))
							(up-to 2 2 (lift 2 row) '(iand anlr anr) refuses '(!! lrw_noteHigh_runs m1 hM)))))))
		(define F (add-row F 'lrw_rowNoteRuns 1 "row-note" note-most '(m1 c1 g1 i1)))
))
