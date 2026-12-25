# The log of changes inside of branches: what a place had when the log was at a mark, without a list of the open branches
#
# `K` changes from the mark `C` on. A place had the words of the first change to it, and has them still if there is none
(define-library (backend baseline proof undo)
	(import (owl toplevel)
		(core file)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(prefix (only (backend baseline proof assign) F) backend/baseline/proof/assign:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/undo"))
		(import-unit F backend/baseline/proof/assign:F)
		(define str string-append)

		(def F blu_at ((C I class)) class "pAdd C (pMul blc_size_change I)")
		(def F blu_entry ((M C I P X Y class)) wff
			#"mem_raw_loadRel M (pAdd (blu_at C I) blf_change_place) u8 P /\ (mem_raw_loadRel M (pAdd (blu_at C I) blf_change_what) u8 X /\ mem_raw_loadRel M (pAdd (blu_at C I) blf_change_value) u8 Y)")
		(define F (congr-lemmas F '((blu_entry 6 #t))))
		# change I is of another place
		(def F blu_miss ((M C I Q class) (dummy p x y set)) wff #"E. p E. x E. y (blu_entry M C I p x y /\ ~ p = Q)")
		(define F (congr-lemmas F '((blu_miss 4 #t))))
		(def F blu_none ((M C K Q class) (dummy j set)) wff #"A. j ((pNat j /\ paLT j K) -> blu_miss M C j Q)")
		(def F blu_had ((M C K Q X Y class) (dummy i set)) wff
			#"(blu_none M C K Q /\ bla_words M Q X Y) \/ E. i (((pNat i /\ paLT i K) /\ blu_entry M C i Q X Y) /\ blu_none M C i Q)")
		(def F blu_kept ((M N C K class) (dummy i p x y set)) wff
			#"A. i ((pNat i /\ paLT i K) -> A. p A. x A. y (blu_entry M C i p x y -> blu_entry N C i p x y))")

		# --Numbers
		(theorem F blu_ltOr ((J K class)) #"((pNat J /\ pNat K) /\ paLT J (ms K)) /\ ~ paLT J K -> J = K"
			(let ((j (pth 'Lid 'anl 'anl 'anl 'anl)) (k (pth 'Lid 'anl 'anl 'anl 'anr)))
				`(Lmpd (sylc ordSuccBound ,(pth 'Lid 'anl 'anl 'anl)(Lsyl anr anl)) (eord
					(exp (mpbid (sylc pPeano2 ,j ,k) anr))
					(exp (sylc absurd anlr (mpbid (sylc ordSucc ,j ,k) anr)))))))
		(theorem F blu_ltUp ((J K class)) #"(pNat J /\ pNat K) /\ paLT J K -> paLT J (ms K)" (proof (by lia :cert ((0 1)))))
		(theorem F blu_ltSelf ((K class)) "pNat K -> paLT K (ms K)" (proof (by lia)))
		(theorem F blu_ltLe ((J I K class)) #"((pNat J /\ pNat I) /\ pNat K) /\ (paLT J I /\ ~ paLT K I) -> paLT J K" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blu_ltNot ((I K class)) #"(pNat I /\ pNat K) /\ paLT I K -> ~ paLT K I" (proof (by lia :cert ((0 1)))))
		(theorem F blu_leSelf ((K class)) "pNat K -> ~ paLT K K" (proof (by lia)))
		(theorem F blu_ltNone ((J class)) "pNat J -> ~ paLT J mz" (proof (by lia)))

		# --Words are unique
		(define (once p q) `(sylc abp_mvLdU ,p ,q))
		(theorem F blu_wordsOnce ((M Q X Y U W class)) #"bla_words M Q X Y /\ bla_words M Q U W -> X = U /\ Y = W"
			`(iand ,(once 'anll 'anrl) ,(once 'anlr 'anrr)))
		(theorem F blu_entryOnce ((M C I P X Y Q U W class)) #"blu_entry M C I P X Y /\ blu_entry M C I Q U W -> P = Q /\ (X = U /\ Y = W)"
			`(iand ,(once 'anll 'anrl) (iand ,(once (pth 'Lid 'anl 'anr 'anl) (pth 'Lid 'anr 'anr 'anl)) ,(once (pth 'Lid 'anl 'anr 'anr) (pth 'Lid 'anr 'anr 'anr)))))

		# --Changes of other places
		(theorem F blu_missOne ((M C I P X Y Q class) (hP "xSet P") (hX "xSet X") (hY "xSet Y")) #"blu_entry M C I P X Y /\ ~ P = Q -> blu_miss M C I Q"
			(named (put-names '() '((p hP) (x hX) (y hY))
				(λ (lf eq) (lf '(and (blu_entry M C I p x y) (not (= p Q))) 'Lid)))))
		(theorem F blu_missIs ((M C I P X Y Q class)) #"blu_miss M C I Q /\ blu_entry M C I P X Y -> ~ P = Q"
			(named '(imp (!! eex p (!! eex x (!! eex y (exp (mpbid (Lsyl noteq (Lsyl Teqeq1 (Lsyl anl (Lsyl blu_entryOnce (iand anll anr))))) anlr))))))))
		(theorem F blu_keptAt ((M N C K I Q X Y class) (bound i p x y set) (hI "xSet I") (hQ "xSet Q") (hX "xSet X") (hY "xSet Y"))
			#"blu_kept M N C K /\ (pNat I /\ paLT I K) -> blu_entry M C I Q X Y -> blu_entry N C I Q X Y"
			(of-names '((i hI) (p hQ) (x hX) (y hY))
				'(imp (and (blu_kept M N C K) (and (pNat i) (paLT i K))) (imp (blu_entry M C i p x y) (blu_entry N C i p x y)))
				'(Lsyl (!! eal y) (Lsyl (!! eal x) (Lsyl (!! eal p) (imp (!! eal i)))))))
		(theorem F blu_missKept ((M N C K I Q class) (hI "xSet I")) #"blu_kept M N C K /\ (pNat I /\ paLT I K) -> blu_miss M C I Q -> blu_miss N C I Q"
			(named '(!! eximd p (!! eximd x (!! eximd y (anim1d (!! blu_keptAt i2 p2 x2 y2 hI xSetS xSetS xSetS)))))))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define F (congr-lemmas F '((blu_none 4 #t))))
		(theorem F blu_noneKept ((M N C K I Q class) (bound j set)) #"(blu_kept M N C K /\ pNat K) /\ (pNat I /\ ~ paLT K I) -> blu_none M C I Q -> blu_none N C I Q"
			(let ((g (λ xs (apply on (append '(anl anl) xs)))))
				(named `(exp (!! iald j (exp ,(mps '(blu_missKept xSetS)
					`(iand ,(g 'anl 'anl) (iand anrl (Lsyl blu_ltLe (iand (iand (iand anrl ,(g 'anr 'anl)) ,(g 'anl 'anr)) (iand anrr ,(g 'anr 'anr))))))
					`(Lmpd anr (Lsyl (!! eal j) anlr)))))))))
		(theorem F blu_noneMore ((M C K Q class) (bound j set)) #"pNat K /\ (blu_none M C K Q /\ blu_miss M C K Q) -> blu_none M C (ms K) Q"
			(let ((g (λ xs (apply on (append '(anl anl) xs)))) (j (λ xs (apply on (append '(anl anr) xs)))))
				(named `(!! iald j (exp (casesd
					(exp (Lmpd (iand ,(j 'anl) anr) (Lsyl (!! eal j) ,(g 'anr 'anl))))
					(exp (mpbird ,(congr 'congr_blu_miss same same `(Lsyl blu_ltOr (iand (iand (iand ,(j 'anl) ,(g 'anl)) ,(j 'anr)) anr)) same) ,(g 'anr 'anr)))))))))
		(theorem F blu_noneLess ((M C K Q class) (bound j set)) #"pNat K /\ blu_none M C (ms K) Q -> blu_none M C K Q /\ blu_miss M C K Q"
			(named `(iand
				(!! iald j (exp (Lmpd (iand anrl (Lsyl blu_ltUp (iand (iand anrl anll) anrr))) (Lsyl (!! eal j) anlr))))
				(!! opsUseNat j anl (mpbid ,(congr 'congr_blu_miss same same 'anrr same)
					(Lmpd (iand (mpbird (Lsyl obl_natC anrr) anll) (mpbird ,(congr 'congr_paLT 'anrr same) (Lsyl blu_ltSelf anll))) (Lsyl (!! eal j) anlr)))))))
		(theorem F blu_noneAny ((M C Q class) (bound j set)) "T. -> blu_none M C mz Q" (named '(!! iald j (exp (Lmpd anrr (Lsyl absurd (Lsyl blu_ltNone anrl)))))))

		# --1 change more, and 1 undone. `had` at the place Q, where the change is of P
		(define keeps #"(~ P = Q -> bla_words M Q X Y -> bla_words N Q X Y)")
		(theorem F pub blu_hadMore ((M N C K P U W Q X Y class) (bound i set) (hK "xSet K") (hP "xSet P") (hU "xSet U") (hW "xSet W") (hQ "xSet Q") (hX "xSet X") (hY "xSet Y"))
			(str #"(pNat K /\ blu_kept M N C K) /\ (blu_entry N C K P U W /\ (bla_words M P U W /\ " keeps #")) -> blu_had M C K Q X Y -> blu_had N C (ms K) Q X Y")
			(let* ((g (λ xs (apply on (append '(anl anl) xs)))) (nat (g 'anl 'anl))
					(none (λ (kept nat p) (mps 'blu_noneKept `(iand (iand ,kept ,nat) (iand ,nat (Lsyl blu_leSelf ,nat))) p)))
					(once `(Lsyl blu_wordsOnce (iand (mpbid ,(congr 'congr_bla_words same 'anr same same) ,(g 'anr 'anr 'anl)) ,(on 'anl 'anr 'anr)))))
				(named `(eord
					(exp (casesd
						(exp (orrd ,(put-names '() '((i hK)) (λ (lf eq)
							(lf '(and (and (and (pNat i) (paLT i (ms K))) (blu_entry N C i Q X Y)) (blu_none N C i Q))
								`(iand (iand (iand ,nat (Lsyl blu_ltSelf ,nat)) (mpbid ,(congr 'congr_blu_entry same same same 'anr (fst once) (snd once)) ,(g 'anr 'anl)))
									,(none (g 'anl 'anr) nat (on 'anl 'anr 'anl))))))))
						(exp (orld (iand
							(Lsyl blu_noneMore (iand ,nat (iand ,(none (g 'anl 'anr) nat (on 'anl 'anr 'anl)) (Lsyl (blu_missOne hP hU hW) (iand ,(g 'anr 'anl) anr)))))
							(Lmpd ,(on 'anl 'anr 'anr) (Lmpd anr ,(g 'anr 'anr 'anr))))))))
					(exp (orrd (imp (!! eximd i (exp
						,(let* ((nat (on 'anl 'anl 'anl)) (kept (on 'anl 'anl 'anr)) (i (on 'anr 'anl 'anl 'anl)) (lt (on 'anr 'anl 'anl 'anr)))
							`(iand (iand (iand ,i (Lsyl blu_ltUp (iand (iand ,i ,nat) ,lt)))
									,(mps '(!! blu_keptAt i2 p2 x2 y2 xSetS hQ hX hY) `(iand ,kept (iand ,i ,lt)) (on 'anr 'anl 'anr)))
								,(mps 'blu_noneKept `(iand (iand ,kept ,nat) (iand ,i (Lsyl blu_ltNot (iand (iand ,i ,nat) ,lt)))) (on 'anr 'anr)))))))))))))
		(theorem F pub blu_hadLess ((M N C K P U W Q X Y class) (bound i set) (hQ "xSet Q") (hX "xSet X") (hY "xSet Y"))
			(str #"(pNat K /\ blu_kept M N C K) /\ (blu_entry M C K P U W /\ (bla_words N P U W /\ " keeps #")) -> blu_had M C (ms K) Q X Y -> blu_had N C K Q X Y")
			(let* ((g (λ xs (apply on (cons 'anl xs)))) (nat (g 'anl 'anl)) (kept (g 'anl 'anr))
					(less `(Lsyl blu_noneLess (iand ,nat ,(on 'anr 'anl))))
					(none (λ (kept nat p) (mps 'blu_noneKept `(iand (iand ,kept ,nat) (iand ,nat (Lsyl blu_leSelf ,nat))) p))))
				(named `(eord
					(exp (orld (iand ,(none kept nat (fst less)) (Lmpd ,(on 'anr 'anr) (Lmpd (Lsyl blu_missIs (iand ,(snd less) ,(g 'anr 'anl))) ,(g 'anr 'anr 'anr))))))
					(!! opsElim i (exp
						,(let* ((g (λ xs (apply on (append '(anl anl) xs)))) (nat (g 'anl 'anl)) (kept (g 'anl 'anr)) (it (λ xs (apply on (append '(anl anr) xs))))
								(i (it 'anl 'anl 'anl)) (is `(Lsyl blu_ltOr (iand (iand (iand ,i ,nat) ,(it 'anl 'anl 'anr)) anr)))
								(once `(Lsyl blu_entryOnce (iand ,(g 'anr 'anl) (mpbid ,(congr 'congr_blu_entry same same is same same same) ,(it 'anl 'anr))))))
							`(casesd
								(exp (orrd (Lsyl (!! iex i)
									(iand (iand (iand ,i anr) ,(mps '(!! blu_keptAt i2 p2 x2 y2 xSetS hQ hX hY) `(iand ,kept (iand ,i anr)) (it 'anl 'anr)))
										,(mps 'blu_noneKept `(iand (iand ,kept ,nat) (iand ,i (Lsyl blu_ltNot (iand (iand ,i ,nat) anr)))) (it 'anr))))))
								(exp (orld (iand ,(none kept nat `(mpbid ,(congr 'congr_blu_none same same is same) ,(it 'anr)))
									(mpbid ,(congr 'congr_bla_words same (fst once) (fst (snd once)) (snd (snd once))) ,(g 'anr 'anr 'anl)))))))))))))
		# --At the mark
		(theorem F pub blu_hadNow ((M C Q X Y class) (bound i set)) "blu_had M C mz Q X Y <-> bla_words M Q X Y"
			(named '(ibii
				(eori anr (!! eex i (sylc absurd (Lsyl blu_ltNone (Lsyl anl anll)) (Lsyl anr anll))))
				(orld (iand (La1i (ax_mp tru blu_noneAny)) Lid)))))
))
