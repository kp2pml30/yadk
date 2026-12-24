# A store of the collector as one of the output, and what it keeps
(define-library (backend collector proof both)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-mul)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof turns) F) backend/collector/proof/turns:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/both"))
		(import-unit F backend/collector/proof/turns:F)
		(define str string-append)
		(define eight `(La1i ,(bkM-nat 8)))
		(define page `(La1i ,(bkM-nat 65536)))
		(define F (congr-lemmas F '((cgm_both 7 #t))))

		# --The octets of the first page
		(define where #"((pNat B /\ (pNat D /\ pNat N)) /\ (pNat Q /\ (obl_within Q u8 D N \/ cgc_off Q u8 B (pAdd B u10000))))")
		(theorem F cgm_winIn_ ((D N Q I class)) #"((pNat D /\ pNat N) /\ obl_within Q u8 D N) /\ (pNat I /\ (~ paLT I Q /\ paLT I (pAdd Q u8))) -> ~ paLT I D /\ paLT I (pAdd D N)"
			(proof (by lia :cert (((0 1) (2 1)) ((3 1) (1 1))))))
		(theorem F cgm_winPast_ ((B Q I class)) #"((pNat B /\ pNat Q) /\ ~ paLT Q (pAdd B u10000)) /\ (pNat I /\ ~ paLT I Q) -> ~ paLT I (pAdd B u10000)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F cgm_winLow_ ((B Q I class)) #"((pNat B /\ pNat Q) /\ ~ paLT B (pAdd Q u8)) /\ (pNat I /\ ~ paLT I B) -> ~ paLT I (pAdd Q u8)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F cgm_notIn ((B D N Q class) (i set)) (str where #" /\ (seq_win B u10000 i /\ ~ seq_win D N i) -> ~ seq_win Q u8 i")
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (nat (λ (d . path) (apply g (append (list d 'anl 'anl) path)))) (nat-q (λ (d) (g d 'anl 'anr 'anl)))
					(in-q (λ (d) `(Lsyl cgr_winNat (iand ,(nat-q d) ,(at d 1))))) (in-b (λ (d) `(Lsyl cgr_winNat (iand ,(nat d 'anl) ,(g d 'anr 'anl))))))
				`(casesd (exp (Lmpd ,(g 1 'anl 'anr 'anr) (eord
						(exp (sylc absurd ,(g 2 'anr 'anr) (Lsyl cgr_winI (iand (iand ,(nat 2 'anr 'anl) (iand ,(fst (in-q 2)) ,(nat 2 'anr 'anr)))
							(Lsyl cgm_winIn_ (iand (iand ,(nat 2 'anr) anr) ,(in-q 2)))))))
						(exp (Lmpd anr (eord
							(exp (sylc absurd (Lsyl cgm_winPast_ (iand (iand (iand ,(nat 3 'anl) ,(nat-q 3)) anr) (iand ,(fst (in-q 3)) ,(pth (in-q 3) 'anr 'anl)))) ,(pth (in-b 3) 'anr 'anr)))
							(exp (sylc absurd (Lsyl cgm_winLow_ (iand (iand (iand ,(nat 3 'anl) ,(nat-q 3)) anr) (iand ,(fst (in-b 3)) ,(pth (in-b 3) 'anr 'anl)))) ,(pth (in-q 3) 'anr 'anr)))))))))
					(exp anr))))
		(theorem F cgm_keptStore ((W B D N Q X U V class) (bound i b set))
			(str "(cgm_kept W U B D N /\\ " where #") /\ mem_raw_storeRel U Q u8 X V -> cgm_kept W V B D N")
			(named (all '(i b) `(exp (bitrd (bitrd (Lsyl cgc_atC ,(pth 'anl 'anr 'anr 'anr)) (Lsyl seq_writeOut (Lsyl (!! cgm_notIn) (iand ,(pth 'anl 'anl 'anr) anr))))
				,(mps (inst '(i b)) (pth 'anl 'anl 'anl) 'anr))))))
		(theorem F pub cgm_bothStore ((M W B D N Q X class) (u w v set) (bound z set))
			(str "cgm_both M W B D N u w -> " where #" -> mem_raw_storeRel w Q u8 X v -> E. z (mem_raw_storeRel u Q u8 X z /\ cgm_both M W B D N z v)")
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (split (λ (d) `(Lsyl obl_splitSym ,(g (+ d 2) 'anl)))) (nat-q (λ (d) (g (+ d 1) 'anr 'anr 'anl))) (st (λ (d . path) (apply g (cons d (cons 'anr path)))))
					(readable (λ (d) (st d 'anl 'anr))))
				`(exp (exp (Lmpd ,(mps `(!! abp_storeSet z ,V) (nat-q 0) `(iand (iand ,(st 0 'anl 'anl) ,(mps 'obl_readable `(iand ,(split 0) ,(nat-q 0)) (readable 0))) ,(st 0 'anr 'anl)))
					(!! eximd z (exp (iand anr (iand
						(mpbird ,(congr 'congr_obl_split same same (st 1 'anr 'anr)) (Lsyl obl_splitSym (Lsyl anr ,(mps 'obl_storeIn `(iand ,(split 1) ,(nat-q 1)) (readable 1) 'anr))))
						(Lsyl (!! cgm_keptStore i b) (iand (iand ,(g 3 'anr) ,(g 2 'anr)) ,(st 1))))))))))))
		(theorem F pub cgm_storeSome ((Q X class) (w set) (bound z set)) #"pNat Q /\ mem_raw_readable w Q u8 -> yb_bits u40 X -> E. z mem_raw_storeRel w Q u8 X z"
			`(exp ,(mps `(!! abp_storeSet z ,V) 'anll `(iand (iand (orrd ,same) anlr) (Lsyl cgw_bits anr)))))

		# --What is sent
		(theorem F pub cgm_sentStore ((U L F D Z N Q X U2 class))
			#"cgc_sent U L F D Z N /\ cgc_fills Z N -> ((pNat D /\ pNat N) /\ pNat Q) /\ obl_clear D (pMul u8 N) Q u8 -> mem_raw_storeRel U Q u8 X U2 -> cgc_sent U2 L F D Z N"
			(let ((g (λ (d . path) (apply pth (cons (up d) path)))))
				(named `(exp (exp ,(all '(i x) `(exp ,(mps '(!! cgs_exKeep y)
					`(iand (Lsyl cgs_farSlot (iand (iand ,(mps '(!! cgs_fillsBelow i x) (g 3 'anr) 'anrl) ,(g 2 'anr 'anl 'anl)) (iand ,(g 2 'anr 'anl 'anr) ,(g 2 'anr 'anr)))) anlr)
					(mps (inst '(i x)) (g 3 'anl) 'anr)))))))))
		(theorem F pub cgm_sentMore ((U L F K D Z N class)) #"cgc_sent U L F D Z N /\ obl_more F K -> cgc_sent U L K D Z N"
			(named (all '(i x) `(exp (Lmpd ,(mps (inst '(i x)) 'anll 'anr) (!! eximd y (exp (iand ,(mps 'obl_valMore '(Lsyl anr anll) 'anrl) anrr))))))))

		# --Where the page is
		(theorem F cgm_pageOff_ ((B O Q class)) #"((pNat B /\ pNat O) /\ ~ paLT O (pAdd B u10000)) /\ obl_within Q u8 B u10000 -> ~ paLT O (pAdd Q u8)" (proof (by lia :cert ((2 1) (0 1)))))
		(theorem F cgm_offPage_ ((B O Q class)) #"((pNat B /\ pNat O) /\ ~ paLT O (pAdd B u10000)) /\ (pNat Q /\ ~ paLT Q O) -> ~ paLT Q (pAdd B u10000)" (proof (by lia :cert ((0 1) (1 1)))))
		(define (old d) `(iand (iand ,(pth (up d) 'anl 'anl 'anl) ,(pth (up d) 'anl 'anl 'anr 'anl)) ,(pth (up d) 'anr 'anl 'anr 'anl)))
		(define (new d) `(iand (iand ,(pth (up d) 'anl 'anl 'anl) ,(pth (up d) 'anl 'anr 'anl)) ,(pth (up d) 'anr 'anl 'anr 'anr)))
		(theorem F pub cgm_pageOff ((B O P T E Q class)) #"cgm_sides B O P T E -> obl_within Q u8 B u10000 -> cgc_off Q u8 O P /\ cgc_off Q u8 T E"
			`(exp (iand (orrd (Lsyl cgm_pageOff_ (iand ,(old 1) anr))) (orrd (Lsyl cgm_pageOff_ (iand ,(new 1) anr))))))
		(theorem F pub cgm_offPage ((B O P T E Q class)) #"cgm_sides B O P T E -> pNat Q /\ (~ paLT Q O \/ ~ paLT Q T) -> cgc_off Q u8 B (pAdd B u10000)"
			`(exp (Lmpd anrr (eord (exp (orld (Lsyl cgm_offPage_ (iand ,(old 2) (iand (Lsyl anl anlr) anr))))) (exp (orld (Lsyl cgm_offPage_ (iand ,(new 2) (iand (Lsyl anl anlr) anr)))))))))
		(theorem F pub cgm_readIn ((M Q N A class)) #"mem_raw_readable M Q N /\ (pNat Q /\ pNat N) -> obl_within A u8 Q N -> mem_raw_readable M A u8"
			`(exp ,(mps 'abp_winRead (pth 'anl 'anr 'anl) (pth 'anr 'anl 'anl) eight (pth 'anr 'anr 'anl) (pth 'anr 'anr 'anr) (pth 'anl 'anl))))
		))
