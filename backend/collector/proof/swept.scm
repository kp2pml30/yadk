# What the stores of a sweep keep
(define-library (backend collector proof swept)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V mps elim)
		(prefix (only (backend collector proof spans) F) backend/collector/proof/spans:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/swept"))
		(import-unit F backend/collector/proof/spans:F)
		(define str string-append)
		(define eight `(La1i ,(bkM-nat 8)))
		(def F cgm_swept ((M W L A F O P T E J V N Q D R Z I u w class)) wff
			#"cgm_both M W O P T E D (pAdd (pMul u8 R) u8) u w /\ (cgc_sent w L F J V N /\ cgc_sweep w L A F Q D Z I)")
		(def F cgm_wide ((O P T E J V N Q D R Z class)) wff
			#"(((pNat O /\ pNat P) /\ (pNat T /\ pNat E)) /\ ((pNat Q /\ pNat D) /\ (pNat R /\ (pNat J /\ pNat N)))) /\ (cgc_fills V N /\ cgc_fills Z R)")
		(def F cgm_spot ((O P T E J N Q D R B class)) wff
			#"pNat B /\ (cgm_inside O P T E B /\ (obl_clear J (pMul u8 N) B u8 /\ (obl_clear Q (pMul u8 R) B u8 /\ obl_clear D (pMul u8 R) B u8)))")
		(define (swept i u w) (str "cgm_swept M W L A F O P T E J V N Q D R Z " i " " u " " w))
		(define wide "cgm_wide O P T E J V N Q D R Z")
		(define (spot b) (str "cgm_spot O P T E J N Q D R " b))

		# from proofs of `cgm_wide` and of what is written where, those that the lemmas on a store ask for
		(define (halves p) (pth p 'anl 'anl))
		(define (part p . path) (apply pth (append (list p 'anl 'anr) path)))
		(define (window p) `(iand ,(part p 'anl 'anr) (sylc pAddNat (sylc pMulNat ,eight ,(part p 'anr 'anl)) ,eight)))
		(define (sent-kept sent p at clear store)
			(mps 'cgm_sentStore `(iand ,sent ,(pth p 'anr 'anl)) `(iand (iand ,(part p 'anr 'anr) ,at) ,clear) store))

		(theorem F pub cgm_sweptFar ((M W L A F O P T E J V N Q D R Z I B X class) (u w v set) (bound z set))
			(str (swept "I" "u" "w") " /\\ (" wide " /\\ " (spot "B") #") -> mem_raw_storeRel w B u8 X v -> E. z (mem_raw_storeRel u B u8 X z /\ " (swept "I" "z" "v") ")")
			(let* ((s (λ (d . path) (apply pth (append (list (up d) 'anl 'anl) path)))) (w (λ (d) (pth (up d) 'anl 'anr 'anl))) (b (λ (d . path) (apply pth (append (list (up d) 'anl 'anr 'anr) path)))) (store (λ (d) (snd (up d)))))
				`(exp (Lmpd ,(mps '(!! cgm_bothStore z) (s 0 'anl) `(iand (iand ,(halves (w 0)) ,(window (w 0))) (iand ,(b 0 'anl) (orrd ,(b 0 'anr 'anl)))) (store 0))
					(!! eximd z (exp (iand anrl (iand anrr (iand
						,(sent-kept (s 1 'anr 'anl) (w 1) (b 1 'anl) (b 1 'anr 'anr 'anl) (store 1))
						,(mps 'cgc_sweepStore `(iand ,(s 1 'anr 'anr) ,(pth (w 1) 'anr 'anr)) `(iand (iand ,(part (w 1) 'anl) (iand ,(part (w 1) 'anr 'anl) ,(b 1 'anl))) ,(b 1 'anr 'anr 'anr)) (store 1)))))))))))
		(theorem F pub cgm_sweptNew ((M W L A F O P T E J V N Q D R Z I B1 B2 B3 X1 X2 X3 class) (u w a b c set) (bound x y z set))
			(str (swept "I" "u" "w") " /\\ (" wide " /\\ (" (spot "B1") " /\\ (" (spot "B2") " /\\ " (spot "B3") "))) -> "
				#"mem_raw_storeRel w B1 u8 X1 a /\ (mem_raw_storeRel a B2 u8 X2 b /\ mem_raw_storeRel b B3 u8 X3 c) -> "
				#"E. x E. y E. z ((mem_raw_storeRel u B1 u8 X1 x /\ (mem_raw_storeRel x B2 u8 X2 y /\ mem_raw_storeRel y B3 u8 X3 z)) /\ " (swept "I" "z" "c") ")")
			(let* ((w (λ (d) (pth (up d) 'anl 'anr 'anl))) (b (λ (d . path) (apply pth (append (list (up d) 'anl 'anr 'anr) path)))) (store (λ (d . path) (apply pth (append (list (up d) 'anr) path))))
					(far (λ (z d s b st) (mps `(!! cgm_sweptFar ,z) `(iand ,s (iand ,(w d) ,b)) st))))
				`(exp (Lmpd ,(far 'x 0 'anll (b 0 'anl) (store 0 'anl)) (!! eximd x (exp
					(Lmpd ,(far 'y 1 'anrr (b 1 'anr 'anl) (store 1 'anr 'anl)) (!! eximd y (exp
						(Lmpd ,(far 'z 2 'anrr (b 2 'anr 'anr) (store 2 'anr 'anr)) (!! eximd z (exp
							(iand (iand ,(fst (at 3 1)) (iand ,(fst (at 3 2)) anrl)) anrr)))))))))))))
		(theorem F pub cgm_sweptMore ((M W L A F O P T E J V N Q D R Z I Y K u w class) (bound n set))
			(str (swept "I" "u" "w") #" /\ ~ E. n pr Y n e. F -> cgm_swept M W L A (yb_set F Y K) O P T E J V N Q D R Z I u w")
			(named '(iand (Lsyl anl anl) (iand (Lsyl cgm_sentMore (iand (Lsyl (Lsyl anl anr) anl) (Lsyl (!! cgs_moreSet n o x) anr)))
				(Lsyl (!! cgc_sweepMore n) (iand (Lsyl (Lsyl anr anr) anl) anr))))))

		# --The slot J
		(theorem F cgm_slotIn_ ((D R class) (j set)) #"(pNat D /\ pNat R) /\ word_below R j -> (pNat (pAdd D (pMul u8 j)) /\ pNat u8) /\ (~ paLT (pAdd D (pMul u8 j)) D /\ ~ paLT (pAdd D (pAdd (pMul u8 R) u8)) (pAdd (pAdd D (pMul u8 j)) u8))"
			(proof (by lia :cert (#false (#false ((0 8)))))))
		(theorem F cgm_slotIn ((D R class) (j set)) #"(pNat D /\ pNat R) /\ word_below R j -> obl_within (pAdd D (pMul u8 j)) u8 D (pAdd (pMul u8 R) u8)" 'cgm_slotIn_)
		(theorem F pub cgm_sweptPut ((M W L A F O P T E J V N Q D R Z class) (u w v j a h set) (bound z set))
			(str "(" (swept "j" "u" "w") " /\\ " wide #") /\ ((pr j a e. Z /\ obl_any L F a h) /\ ((Q = D \/ obl_clear Q (pMul u8 R) D (pMul u8 R)) /\ obl_clear J (pMul u8 N) (pAdd D (pMul u8 j)) u8)) -> "
				#"mem_raw_storeRel w (pAdd D (pMul u8 j)) u8 h v -> E. z (mem_raw_storeRel u (pAdd D (pMul u8 j)) u8 h z /\ " (swept "(ms j)" "z" "v") ")")
			(let* ((s (λ (d . path) (apply pth (append (list (up d) 'anl 'anl 'anl) path)))) (w (λ (d) (pth (up d) 'anl 'anl 'anr))) (c (λ (d . path) (apply pth (append (list (up d) 'anl 'anr) path)))) (store (λ (d) (snd (up d))))
					(in (λ (d) `(Lsyl cgm_slotIn (iand (iand ,(part (w d) 'anl 'anr) ,(part (w d) 'anr 'anl)) (Lsyl cgs_belowOf (iand ,(pth (w d) 'anr 'anr) ,(c d 'anl 'anl))))))) (at-slot (λ (d) (pth (in d) 'anl 'anl))))
				`(exp (Lmpd ,(mps '(!! cgm_bothStore z) (s 0 'anl) `(iand (iand ,(halves (w 0)) ,(window (w 0))) (iand ,(at-slot 0) (orld ,(in 0)))) (store 0))
					(!! eximd z (exp (iand anrl (iand anrr (iand
						,(sent-kept (s 1 'anr 'anl) (w 1) (at-slot 1) (c 1 'anr 'anr) (store 1))
						,(mps 'cgc_sweepNext `(iand ,(s 1 'anr 'anr) ,(pth (w 1) 'anr 'anr)) `(iand (iand ,(part (w 1) 'anl) (iand ,(part (w 1) 'anr 'anl) ,(c 1 'anl 'anl))) ,(c 1 'anr 'anl))
							`(iand ,(c 1 'anl 'anr) ,(store 1))))))))))))
		))
