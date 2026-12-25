# Continuations from what the store has
(define-library (frontend lisp lower proof waits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend lisp source machine) flat)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY set-of-types)
		(prefix (only (frontend lisp lower proof build) F) frontend/lisp/lower/proof/build:)
		(prefix (only (frontend lisp lower proof cont) F) frontend/lisp/lower/proof/cont:)
		(prefix (only (frontend lisp lower proof linked) F) frontend/lisp/lower/proof/linked:)
		(prefix (only (frontend lisp lower proof ends) F) frontend/lisp/lower/proof/ends:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/waits"))
		(import-unit F frontend/lisp/lower/proof/build:F)
		(import-unit F frontend/lisp/lower/proof/cont:F)
		(import-unit F frontend/lisp/lower/proof/linked:F)
		(import-unit F frontend/lisp/lower/proof/ends:F)
		(define V 'xSetS)

		# -- The rows

		(theorem F lzContRowI ((C H I T class) (bound x c q b d k z f u set))
			(flat #"E. x E. c E. q (
				(lz_word H x lz_isCont /\ (lz_slot H x mz c /\ lz_code C q c)) /\ (
					(q = lz_atEnd /\ T = lz_mCont x mz) \/
					E. b E. d ((q = lz_ofBlock b (lz_wants d) /\ T = lz_mCont x (pr b d)) /\ lz_mNames x u1 d e. I) \/
					E. k E. z ((q = lz_atRun /\ T = lz_mCont x (pr lm_kRun k)) /\ (lz_slot H x u1 z /\ lz_mCont z k e. I)) \/
					E. f E. k E. u E. z ((q = lz_atThen /\ T = lz_mCont x (pr (lm_kThen f) k)) /\
						((lz_slot H x u1 u /\ lz_mValue u f e. I) /\ (lz_slot H x u2 z /\ lz_mCont z k e. I))))) -> lz_contRow C H I T") 'Lid)
		(theorem F lzWaitCodeC ((C c class) (q Q class)) #"q = Q -> (lz_code C q c <-> lz_code C Q c)" (proof (by congr)))
		(define (at-code m) (pS (num 1) (num m)))
		# row I of 4 for the code M, with the witnesses NAMES; HEAD proves the word, the slot and the code in the context without q
		(define (row i m names head p)
			`(Lsyl (bi2i lzRowAt) (orrd (orld (Lsyl (!! lzContRowI x c q b d k z f u) ,(ex '(x c)
				(put-as 'q (at-code m) `(iand (iand ,(pth (up 1) head 'anl) (iand ,(pth (up 1) head 'anr 'anl) (mpbird (Lsyl lzWaitCodeC anr) ,(pth (up 1) head 'anr 'anr))))
					,(dis i 4 (ex names p))))))))))
		(define (is-cont v) `(La1i (xSetP ,(num 2) (xSetP ,V ,v))))
		(define head-text (λ (q) (str #"(lz_word H x lz_isCont /\ (lz_slot H x mz c /\ lz_code C " q " c))")))
		(theorem F lzEndOf ((Y C H class) (bound x c q b d k z f u i y set)) (str (head-text "lz_atEnd") " -> lz_cont Y C H x mz")
			`(Lmpd ,(is-cont (num 0)) (!! sx_indI0c y (exp (!! iald i ,(row 0 0 '() 'anl `(iand anr ,(snd (up 1)))))))))
		(theorem F lzRunOf ((Y C H class) (bound x c q b d k z f u i y x1 set))
			(str (head-text "lz_atRun") #" /\ (lz_slot H x u1 z /\ lz_cont Y C H z k) -> lz_cont Y C H x (pr lm_kRun k)")
			`(Lmpd ,(is-cont `(xSetP (xSetP ,(num 6) ,(num 0)) ,V)) (Lmpd ,(snd 'anr) (!! sx_indI1c x1 y (exp (exp (!! iald i (exp ,(row 2 1 '(k z) '(Lsyl anl (Lsyl anl (Lsyl anl anl)))
				`(iand (iand anr ,(at 4 2)) (iand ,(pth (up 4) 'anr 'anl) (Lsyl sktMem (iand ,(at 4 1) ,(at 4 3))))))))))))))
		(theorem F lzThenOf ((Y C H class) (bound x c q b d k z f u i y x1 z1 set))
			(str (head-text "lz_atThen") #" /\ ((lz_slot H x u1 u /\ lz_rep Y C H u f) /\ (lz_slot H x u2 z /\ lz_cont Y C H z k)) -> lz_cont Y C H x (pr (lm_kThen f) k)")
			`(Lmpd ,(is-cont `(xSetP (xSetP ,(num 7) ,V) ,V)) (Lmpd ,(pth 'anr 'anr 'anr) (Lmpd ,(pth 'anr 'anl 'anr)
				(!! sx_indI2c x1 z1 y (exp (exp (exp (!! iald i (exp (exp ,(row 3 2 '(f k u z) '(Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))))
					(let ((in (λ (e p) `(Lsyl sktMem (iand ,(at 6 e) ,(at 6 p))))))
						`(iand (iand anr ,(at 6 3)) (iand (iand ,(pth (up 6) 'anr 'anl 'anl) ,(in 1 4)) (iand ,(pth (up 6) 'anr 'anr 'anl) ,(in 2 5)))))))))))))))))

		# -- The same with what stands in the slots left open, for classes

		(define F (congr-lemmas F '((lz_cont 5 #t) (lz_contIn 6 #t) (lz_codeIn 5 #t) (lm_kThen 1 #f) (lz_slot 4 #t) (lz_code 3 #t))))
		(define rows '(x c q b d k z f u i y))
		(define code-in (λ (q) (str "(lz_word H x lz_isCont /\\ lz_codeIn C H x mz " q ")")))
		(theorem F lzWaitCodeE ((C H X P B class) (bound a set)) #"lz_codeIn C H X P B -> E. a (lz_slot H X P a /\ lz_code C B a)" 'Lid)
		(theorem F lzContInE ((Y C H X P K class) (bound a set)) #"lz_contIn Y C H X P K -> E. a (lz_slot H X P a /\ lz_cont Y C H a K)" 'Lid)
		(theorem F lzEndSet ((Y C H class) (bound x c q b d k z f u i y set)) (str (code-in "lz_atEnd") " -> lz_cont Y C H x mz")
			(uses '(c) '(Lsyl (!! lzWaitCodeE c) anr) `(Lsyl (!! lzEndOf ,@rows) (iand ,(fst 'anl) anr))))
		(theorem F lzRunSet ((Y C H class) (bound x c q b d k z f u i y x1 set)) (str (code-in "lz_atRun") #" /\ lz_contIn Y C H x u1 k -> lz_cont Y C H x (pr lm_kRun k)")
			(uses '(c) `(Lsyl (!! lzWaitCodeE c) ,(snd 'anl)) (uses '(z) '(Lsyl (!! lzContInE z) (Lsyl anr anl))
				`(Lsyl (!! lzRunOf ,@rows x1) (iand (iand ,(pth 'anl 'anl 'anl 'anl) ,(at 2 1)) anr)))))
		(theorem F lzThenSet ((Y C H class) (bound x c q b d k z f u i y x1 z1 set))
			(str (code-in "lz_atThen") #" /\ (lz_repIn Y C H x u1 f /\ lz_contIn Y C H x u2 k) -> lz_cont Y C H x (pr (lm_kThen f) k)")
			(uses '(c) `(Lsyl (!! lzWaitCodeE c) ,(snd 'anl)) (uses '(u) `(Lsyl (!! lzRepInE u) ,(pth 'anl 'anr 'anl)) (uses '(z) `(Lsyl (!! lzContInE z) ,(pth (up 2) 'anr 'anr))
				`(Lsyl (!! lzThenOf ,@rows x1 z1) (iand (iand ,(pth (up 3) 'anl 'anl) ,(at 3 1)) (iand ,(at 3 2) anr)))))))
		(theorem F lzEndClass ((Y C H X class) (bound x c q b d k z f u i y set) (hX #"xSet X")) #"lz_word H X lz_isCont /\ lz_codeIn C H X mz lz_atEnd -> lz_cont Y C H X mz"
			`(!! opsUse x (La1i hX) ,(renamed '((x . anr)) (λ (lf rl eq) (lf '(lz_cont Y C H x mz)
				`(Lsyl (!! lzEndSet ,@rows) ,(rl '(and (lz_word H x lz_isCont) (lz_codeIn C H x mz lz_atEnd)) 'anl)))))))
		(theorem F lzRunClass ((Y C H X K class) (bound x c q b d k z f u i y x1 set) (hX #"xSet X") (hK #"xSet K"))
			#"(lz_word H X lz_isCont /\ lz_codeIn C H X mz lz_atRun) /\ lz_contIn Y C H X u1 K -> lz_cont Y C H X (pr lm_kRun K)"
			(wits '((x hX) (k hK)) (renamed `((x . ,(at 2 1)) (k . anr)) (λ (lf rl eq) (lf '(lz_cont Y C H x (pr lm_kRun k))
				`(Lsyl (!! lzRunSet ,@rows x1) ,(rl '(and (and (lz_word H x lz_isCont) (lz_codeIn C H x mz lz_atRun)) (lz_contIn Y C H x u1 k)) (up 2))))))))
		(theorem F lzThenClass ((Y C H X F K class) (bound x c q b d k z f u i y x1 z1 set) (hX #"xSet X") (hF #"xSet F") (hK #"xSet K"))
			#"(lz_word H X lz_isCont /\ lz_codeIn C H X mz lz_atThen) /\ (lz_repIn Y C H X u1 F /\ lz_contIn Y C H X u2 K) -> lz_cont Y C H X (pr (lm_kThen F) K)"
			(wits '((x hX) (f hF) (k hK)) (renamed `((x . ,(at 3 1)) (f . ,(at 3 2)) (k . anr)) (λ (lf rl eq) (lf '(lz_cont Y C H x (pr (lm_kThen f) k))
				`(Lsyl (!! lzThenSet ,@rows x1 z1) ,(rl '(and (and (lz_word H x lz_isCont) (lz_codeIn C H x mz lz_atThen)) (and (lz_repIn Y C H x u1 f) (lz_contIn Y C H x u2 k))) (up 3))))))))
		(theorem F pub lz_endIs ((Y C H X class) (hX #"xSet X")) #"lz_word H X lz_isCont /\ lz_codeIn C H X mz lz_atEnd -> lz_cont Y C H X mz" `(!! lzEndClass ,@rows hX))
		(theorem F pub lz_runIs ((Y C H X K class) (hX #"xSet X") (hK #"xSet K"))
			#"(lz_word H X lz_isCont /\ lz_codeIn C H X mz lz_atRun) /\ lz_contIn Y C H X u1 K -> lz_cont Y C H X (pr lm_kRun K)" `(!! lzRunClass ,@rows x1 hX hK))
		(theorem F pub lz_thenIs ((Y C H X F K class) (hX #"xSet X") (hF #"xSet F") (hK #"xSet K"))
			#"(lz_word H X lz_isCont /\ lz_codeIn C H X mz lz_atThen) /\ (lz_repIn Y C H X u1 F /\ lz_contIn Y C H X u2 K) -> lz_cont Y C H X (pr (lm_kThen F) K)"
			`(!! lzThenClass ,@rows x1 z1 hX hF hK))

		# -- The outermost one
		(theorem F lzEndCode ((C class) (bound q set)) #"lz_codesOf C -> (pr lz_atEnd q e. C <-> q = lz_finishBlock)" '(Lsyl anl (!! eal q)))
		(theorem F lzElCodeC ((B Q C class) (q set)) #"q = Q -> (pr B q e. C <-> pr B Q e. C)" (proof (by congr)))
		(theorem F lzCodeAt ((C B Q class) (bound q set) (hQ #"xSet Q")) #"pr B Q e. C -> lz_code C B (yo_ofCode lz_sig Q)"
			(put-as 'q 'hQ '(iand (mpbird (Lsyl lzElCodeC anr) anl) (Lsyl xEq2 (Lsyl xEq2 (opsSym anr))))))
		(theorem F lzWaitCodeI ((C H X P B Z class) (bound a set) (hZ #"xSet Z")) #"lz_slot H X P Z /\ lz_code C B Z -> lz_codeIn C H X P B"
			(put-as 'a 'hZ (renamed '((a . anr)) (λ (lf rl eq) (rl '(and (lz_slot H X P a) (lz_code C B a)) 'anl)))))
		(theorem F lzEndHere ((C class) (bound q set)) #"lz_codesOf C -> pr lz_atEnd lz_finishBlock e. C"
			(wits `((q ,(num 5))) `(mpbid (Lsyl lzElCodeC anr) (mpbird (Lsyl (!! lzEndCode q) anl) anr))))
		(theorem F lzEndOpen ((Y C H X class) (bound x set)) #"xSet X /\ (lz_word H X lz_isCont /\ lz_codeIn C H X mz lz_atEnd) -> lz_cont Y C H X mz"
			`(!! opsUse x anl ,(renamed '((x . anr)) (λ (lf rl eq) (lf '(lz_cont Y C H x mz)
				`(Lsyl (lz_endIs ,V) ,(rl '(and (lz_word H x lz_isCont) (lz_codeIn C H x mz lz_atEnd)) (snd 'anl))))))))
		(theorem F lzFinishIs ((Y C H O R B S D class) (bound x q a set))
			(flat #"(skv_obj H O R B S D /\ lz_codesOf C) /\ ((paLT mz R /\ skv_is S mz (yo_ofCode lz_types3 lz_finishBlock)) /\ mem_raw_loadRel D mz u8 lz_isCont) ->
				lz_cont Y C H (yo_ofObj O) mz")
			`(Lsyl (!! lzEndOpen x) (iand (Lsyl abpD_prSet ,(pth 'anl 'anl 'anl 'anl))
				(iand (Lsyl lz_objectWord (iand ,(fst 'anl) ,(snd 'anr)))
					(Lsyl (!! lzWaitCodeI a ,(pS (num 0) (set-of-types (list ANY ANY ANY)) (num 5)))
						(iand (Lsyl lz_objectSlot (iand ,(fst 'anl) ,(fst 'anr))) (Lsyl (!! lzCodeAt q ,(num 5)) (Lsyl (!! lzEndHere q) ,(snd 'anl)))))))))
		(theorem F pub lz_finishIs ((Y C H O R B S D class))
			(flat #"(skv_obj H O R B S D /\ lz_codesOf C) /\ ((paLT mz R /\ skv_is S mz (yo_ofCode lz_types3 lz_finishBlock)) /\ mem_raw_loadRel D mz u8 lz_isCont) ->
				lz_cont Y C H (yo_ofObj O) mz")
			'(!! lzFinishIs x q a))

		(theorem F lzRunCode ((C class) (bound q set)) #"lz_codesOf C -> (pr lz_atRun q e. C <-> q = lz_runBlock)" '(Lsyl (Lsyl anl anr) (!! eal q)))
		(theorem F lzThenCode ((C class) (bound q set)) #"lz_codesOf C -> (pr lz_atThen q e. C <-> q = lz_thenBlock)" '(Lsyl (Lsyl anr anr) (!! eal q)))
		(define (here n rule)
			(named `(Lsyl (!! lzCodeAt q1 ,(num n)) (!! opsUse q1 (La1i ,(num n)) (mpbid (Lsyl lzElCodeC anr) (mpbird (Lsyl (!! ,rule q1) anl) anr))))))
		(theorem F pub lz_runHere ((C class)) #"lz_codesOf C -> lz_code C lz_atRun (yo_ofCode lz_types3 lz_runBlock)" (here 31 'lzRunCode))
		(theorem F pub lz_thenHere ((C class)) #"lz_codesOf C -> lz_code C lz_atThen (yo_ofCode lz_types3 lz_thenBlock)" (here 35 'lzThenCode))
		))
