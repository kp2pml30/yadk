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
	(export F row-classes row-sets row-text whole-text literal add-mores raised add-refusal refusal-steps outside-items outside-keyed add-outside add-row)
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

		# -- What takes T steps in front of a row also ends in S steps, which are more
		(define F
			(add-theorem F 'lrw_rowRaise `((P L R M A Q I H S T D J U class) (,@state-names k a b set) (bound g1 i1 set) (hM "xSet M"))
				(str (row-text "U" "D") #" /\ (pNat S /\ ~ paLT S T) -> " (block-text "J" "D" "T") " -> " (block-text "J" "D" "S"))
				(let ((octet (on 'anl 'anr 'anr)))
					`(Lsyl (!! blr_upto g1 i1 hM) (iand (Lsyl blr_args3 (iand (Lsyl anl (Lsyl lrc_readyNats ,(on 'anl 'anl 'anl 'anl 'anl 'anl))) (iand ,(pth octet 'anl 'anl) ,(pth octet 'anr 'anl)))) anr)))))
		# NAME with the number of each of the TEXTS of steps, with N behind them, from 0: MOST and N are not less
		(define (add-mores F name most texts)
			(fold (λ (F i) (add-theorem F (cat name (number->string i)) '((S N class)) (str #"(pNat S /\ ~ paLT S " (number-text most) #") /\ pNat N -> pNat (pAdd S N) /\ ~ paLT (pAdd S N) " (list-ref texts i)) '(:steps (by lia :cert (#false ((0 1))))))) F (iota 0 1 (length texts))))
		# from OK in front of the state ROW the same block in S steps, by the theorem MORE of `add-mores` with SIZE for `pNat S /\ ~ paLT S MOST`
		(define (raised ok row more size nat-n) `(Lmpd ,ok (Lsyl (!! lrw_rowRaise g1 i1 hM) (iand ,row (Lsyl ,more (iand ,size ,nat-n))))))

		# -- A check that fails, for the reason U
		(define (literal t) (str "(pAdd " (number-text t) " N)"))
		(define F (lifted F 'lrw_refusesTo'(P L R M A Q N) '((b set)) '((m D) (u U)) (λ (m u) (str "lrwRefuses P L R M A Q N b -> lrwRefusesAt P L R M A Q N " m " " u " b")) 'lrwRefusesSet))
		(define (refusal-way name block d reason items)
			(list name block `((in "lrw_ready" "reader") (word C) ,@(if d '() '((word D))) ,@items) `((at A 0) C ,(or d 'D)) '() '(still) '() (ok-goal "unreadable" (list "A" (number-text reason)))))
		(define (refusal-steps . args) (apply way-steps (apply refusal-way args)))
		# NAME_runs: BLOCK of the row R refuses an octet of the class D, or of any, by GIVEN, about the classes MORE; the ITEMS of its way have the proofs
		# KEYED for those of GIVEN and that the octet is a word
		(define (add-refusal F name block r d reason items given more keyed)
			(let* ((the-way (refusal-way name block d reason items)) (class (if d (number-text d) "q")) (row (on 'anl 'anl)) (octet (pth row 'anr 'anr)) (ready (pth row 'anl 'anl 'anl 'anl 'anl)))
				(add-theorem (apply way (cons F the-way)) (cat name "_runs") `((P L R M A Q I H N ,@more class) (,@row-sets set) (bound m1 set) (hM "xSet M"))
					(str "((" (row-text r class) #" /\ " given #") /\ (pNat N /\ lrwRefuses P L R M A Q N b)) -> " (block-text (str "bln_" (mm0-name block)) class (str "(pAdd " (number-text (apply way-steps the-way)) " N)")))
					`(Lsyl (!! ,(cat name "_in") m1 hM) (iand (iand (iand (Lsyl lrwReadyBlocks ,ready) ,(on 'anr 'anl)) (Lsyl lrwStructArea ,ready)) (iand
						(!! iald m1 (exp (mpbid ,(congr 'congr_blp_ok same same same same 'anr same same same)
							,(lift 1 `(Lmpd (iand (Lsyl blm_same0 (La1i tru)) (La1i (iani ,(bkM-nat reason) ,(bkM-lt reason 64)))) (Lsyl (lrw_refusesTo hM ,(num reason)) ,(on 'anr 'anr)))))))
						,(needs (caddr the-way)
							`(((word C) . ,(below-word 256 (pth octet 'anl))) ((word D) . ,(below-word 12 `(iand ,(pth octet 'anr 'anl) (Lsyl lrwClassLow ,(pth octet 'anr 'anr))))) ,@(keyed (on 'anl 'anr) (below-word 256 (pth octet 'anl)))))))))))

		# -- The octet C is not in FROM .. TO, which the code sees as `TO - FROM < C - FROM`, modulo 2^64: the items of both cases, and NAME_low and NAME_high with
		# their facts. In the 1st C - FROM goes round
		(define (outside-items from to low?)
			(let ((bits #" /\ (yb_bits u40 C /\ yb_bits u40 V)") (f (number-text from)))
				`((word V) ,(if low? `(fact (sub C ,from) V ,(str "paRem (pAdd V " f ") (pow2 u40) C" bits) wrap) `(fact (sub C ,from) V ,(str "pAdd V " f " = C" bits)))
					(fact (ltu ,(- to from) V) yes ,(str "paLT " (number-text (- to from)) " V")))))
		# the proofs of these items from FACTS, NAME_low or NAME_high
		(define (outside-keyed from to facts) `(((word V) . ,(pth facts 'anl 'anr 'anr)) ((fact (sub C ,from)) . ,(fst facts)) ((fact (ltu ,(- to from) V)) . ,(snd facts))))
		(define (around from) (number-text (- (expt 2 64) from)))
		(define (add-outside F name from to)
			(let* ((f (number-text from)) (round (str "(pAdd C " (around from) ")")) (bits (λ (v) (str #" /\ (yb_bits u40 C /\ yb_bits u40 " v ")"))) (width (number-text (- to from))) (word-nat (λ (p) `(Lsyl anl (Lsyl anr ,p))))
					(F (add-theorem F (cat name "RoundLia") '((C class)) (str "pNat C -> pAdd " round " " f " = pAdd " (number-text (expt 2 64)) #" C /\ paLT " width " " round) '(:steps (by lia))))
					(F (add-theorem F (cat name "SmallLia") '((C class)) (str #"pNat C /\ paLT C " f " -> pNat " round #" /\ paLT " round " u10000000000000000") '(:steps (by lia))))
					(F (add-theorem F (cat name "HighLia") '((C V class)) (str #"((pNat C /\ pNat V) /\ C = pAdd V " f #") /\ paLT " (number-text to) " C -> (pAdd V " f #" = C /\ ~ paLT C V) /\ paLT " width " V") '(:steps (by lia))))
					(F (add-theorem F (cat name "_low") '((C class)) (str #"yb_bits u40 C /\ paLT C " f " -> (paRem (pAdd " round " " f ") (pow2 u40) C" (bits round) #") /\ paLT " width " " round)
						(let ((lia `(Lsyl ,(cat name "RoundLia") ,(word-nat 'anl))))
							`(iand (iand (Lsyl obl_remWrap (iand (mEqTrd ,(fst lia) ,(congr 'congr_pAdd '(opsSym (La1i abp_pow64)) same)) anl)) (iand anl (Lsyl blm_bitsOf (Lsyl ,(cat name "SmallLia") (iand ,(word-nat 'anl) anr))))) ,(snd lia))))))
				(add-theorem F (cat name "_high") '((C V class)) (str #"(yb_bits u40 C /\ (pNat V /\ C = pAdd V " f #")) /\ paLT " (number-text to) " C -> (pAdd V " f " = C" (bits "V") #") /\ paLT " width " V")
					(let ((lia `(Lsyl ,(cat name "HighLia") (iand (iand (iand ,(word-nat (on 'anl 'anl)) ,(on 'anl 'anr 'anl)) ,(on 'anl 'anr 'anr)) anr))))
						`(iand (iand ,(pth lia 'anl 'anl) (iand ,(on 'anl 'anl) (sylc obl_bitsLe ,(on 'anl 'anl) (iand ,(on 'anl 'anr 'anl) ,(pth lia 'anl 'anr))))) ,(snd lia))))))

		# -- NAME: the row R as `lrw_octetRuns` asks for it, from NAME_whole, its cases with MOST steps; BOUNDS are the bound names of that
		(define (add-row F name r block most bounds)
			(let ((id (str "bln_" (mm0-name block))))
				(add-theorem F name `((P L R A Q I H S class) (b set) (bound m0 k a q n ,@state-names ,@bounds set) (hA "xSet A"))
					(str "pNat S /\\ ~ paLT S " (number-text most) " -> lrwRowRuns P L R A Q I H S " (number-text r) " " id " b")
					(foldr (λ (x p) `(!! iald ,x ,p))
						`(exp ,(open (on 'anr 'anl) (list state-names `(Lsyl (!! ,(cat (symbol->string name) "_whole") ,@bounds xSetS hA) (iand (iand anr ,(lift 2 'Lid)) ,(lift 1 (on 'anr 'anr)))))))
						'(m0 k a q n)))))

		# -- `row-note`
		(define high '((fact (ltu C 128) no "~ paLT C u80")))
		(define note-high (list "lrw_noteHigh" "row-note" #false 33 `((fact (eq D 0) no "~ D = mz") ,@high)))
		(define F
			(apply (λ (name block d reason items)
					(add-refusal F name block "u1" d reason items #"(~ q = mz /\ ~ paLT a u80)" '() (λ (g c)`(((fact (eq D 0)) . ,(fst g)) ((fact (ltu C 128)) . ,(snd g))))))
				note-high))
		(define note-ways (list (token-steps "NoteLine") (token-steps "NoteMore") (apply refusal-steps note-high)))
		(define note-most (fold max 0 note-ways))
		(define F (add-mores F "lrwNoteMore" note-most (map literal note-ways)))
		(define F
			(add-theorem F 'lrw_rowNoteRuns_whole `((,@row-classes class) (,@row-sets set) (bound m1 c1 g1 i1 set) (hM "xSet M") (hA "xSet A")) (whole-text "u1" "bln_row_note" note-most)
				(let*
					((row (on 'anl 'anl)) (size (on 'anl 'anr)) (nat-n (on 'anr 'anl)) (goes (on 'anr 'anr 'anl)) (refuses (on 'anr 'anr 'anr))
						(up-to (λ (d i row given behind ok) (raised `(Lsyl ,ok (iand (iand ,row ,given) (iand ,(lift d nat-n) ,(lift d behind)))) row (cat "lrwNoteMore" (number->string i)) (lift d size) (lift d nat-n)))))
					(cases* '(La1i em)
						`(mpbird (Lsyl lrw_wordClassC anr) ,(up-to 1 0 `(mpbid (Lsyl lrw_rowClassC anr) ,(lift 1 row)) '(La1i tru) goes '(!! lrw_tokenNoteLineRuns m1 c1 hM hA)))
						(cases* '(La1i em)
							(up-to 2 1 (lift 2 row) '(iand anlr anr) goes '(!! lrw_tokenNoteMoreRuns m1 c1 hM hA))
							(up-to 2 2 (lift 2 row) '(iand anlr anr) refuses '(!! lrw_noteHigh_runs m1 hM)))))))
		(define F (add-row F 'lrw_rowNoteRuns 1 "row-note" note-most '(m1 c1 g1 i1)))
))
