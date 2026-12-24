# What a memory keeps that differs from another one only in 1 window
(define-library (backend collector proof elsewhere)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof outside) F) backend/collector/proof/outside:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/elsewhere"))
		(import-unit F backend/collector/proof/outside:F)
		(define str string-append)
		(define zero `(La1i ,(bkM-nat 0)))
		(define n8 `(La1i ,(bkM-nat 8)))
		(define kept #"(cgm_kept W V mz mz mz mz D N /\ (pNat D /\ pNat N))")

		# --Windows
		(theorem F pub cgpk_slice ((W V D N Q K class)) (str kept #" /\ ((pNat Q /\ pNat K) /\ obl_clear D N Q K) -> bytes_slice V Q K = bytes_slice W Q K")
			(let ((none `(orld (Lsyl ordZeroLeast ,(pth 'anr 'anl 'anl)))))
				`(Lsyl cgu_sliceSame (Lsyl cgu_keptSame (iand anll
					(iand (iand (iand (iand (iand ,zero ,zero) (iand ,zero ,zero)) anlr) anrl) (iand (iand ,none ,none) anrr)))))))
		(theorem F pub cgpk_word ((W V D N Q X class)) (str kept #" /\ (pNat Q /\ obl_clear D N Q u8) -> cgc_word W Q X -> cgc_word V Q X")
			`(bi2d (Lsyl cgu_loadC (Lsyl cgpk_slice (iand anl (iand (iand anrl ,n8) anrr))))))
		(theorem F pub cgpk_read ((W V D N Q K class)) (str kept #" /\ (pNat Q /\ obl_clear D N Q K) -> mem_raw_readable W Q K -> mem_raw_readable V Q K")
			`(exp (mpbird (Lsyl cgu_readC (Lsyl cgpk_slice (iand anll (iand (iand (Lsyl anrl anl) (Lsyl bytes_nat anr)) (Lsyl anrr anl))))) anr)))
		(theorem F pub cgpk_space ((W V D N Q K class)) (str kept #" /\ obl_clear D N Q K -> obl_space W Q K -> obl_space V Q K")
			(let ((sames '(Lsyl cgpk_slice (iand anll (iand anrl anlr)))))
				`(exp (iand anrl (iand (mpbird (Lsyl cgu_readC ,sames) (Lsyl anl anrr)) (mEqTrd ,sames (Lsyl anr anrr)))))))

		# --1 object
		(theorem F cgpk_slotsAll_ ((V R B U N class)) #"obl_region V R B U N -> (pNat U /\ pNat (pMul u8 R)) /\ (~ paLT U U /\ ~ paLT (pAdd U N) (pAdd U (pMul u8 R)))"
			(proof (by lia :cert (#false (#false ((0 1) (1 -1)))))))
		(theorem F cgpk_slotsAll ((V R B U N class)) #"obl_region V R B U N -> obl_within U (pMul u8 R) U N" 'cgpk_slotsAll_)
		(define off (str "(" kept #" /\ obl_off O R B D N)"))
		(theorem F cgpk_inside ((W V D N O R B U M Q K class) (bound u n set))
			(str "(" off #" /\ obl_region O R B U M) /\ (obl_clear U M D N /\ obl_within Q K U M) -> bytes_slice V Q K = bytes_slice W Q K")
			`(Lsyl cgpk_slice (iand ,(pth 'anl 'anl 'anl) (iand (Lsyl anl anrr)
				,(mps 'obl_offIn '(iand anlr anrr) `(iand ,(pth 'anl 'anl 'anl 'anr) anrl))))))
		# In a context with OFF at BASE and the region at REG, a window that WITHIN gives
		(define (inside base reg within) `(Lsyl cgpk_inside (iand (iand ,base ,reg) (iand ,(mps '(!! obl_offAt u n) `(Lsyl anr ,base) reg) ,within))))
		(theorem F cgpk_body ((W V D N L A O R B S X class) (bound u n i x q y set)) (str off " -> obl_body W L A O R B S X -> obl_body V L A O R B S X")
			(let ((read (λ (all-of had) `(mpbird (Lsyl cgu_readC ,(inside 'anll 'anrl `(Lsyl ,all-of anrl))) ,(pth 'anr 'anr had)))))
				(named `(exp (Lmpd ,(pth 'anr 'anl) ,(elim '(u n) `(iand
					,(ex '(u n) `(iand anrl (iand ,(read 'cgpk_slotsAll 'anl) ,(read 'obl_octetsAll 'anr))))
					(iand ,(all '(i x q) `(exp (exp (exp (Lmpd ,(mps '(!! obl_slotsAt i x q y) (pth (up 4) 'anr 'anr 'anl) (at 3 1) (at 3 2) 'anr)
							(!! eximd y (anim2d (bi2d (Lsyl cgu_loadC ,(inside (pth (up 4) 'anl) (pth (at 4 1) 'anl)
								(mps 'obl_slotIn (pth (at 4 1) 'anl) 'anr (at 4 2))))))))))))
						(mEqTrd ,(inside 'anll 'anrl '(Lsyl obl_octetsAll anrl)) ,(pth 'anl 'anr 'anr 'anr))))))))))
		(theorem F cgpk_head ((W V D N L A O R B S X H class) (bound u n q set))
			(str "(" off #" /\ (obl_body W L A O R B S X /\ ~ O = mz)) -> cgc_headAt W O H -> cgc_headAt V O H")
			(let* ((reg (pth (at 2 2) 'anl)) (g (λ path (apply pth (cons (up 3) path)))) (reg3 (pth (at 3 2) 'anl))
					(nq (mps 'cgc_headNat `(iand ,(pth reg3 'anl 'anl 'anl) ,(g 'anr 'anr)) 'anrl)))
				(named `(exp (Lmpd ,(pth 'anl 'anr 'anl 'anl) ,(elim '(u n) `(Lmpd anlr (!! eximd q (exp (iand anrl
					(mpbird (Lsyl cgu_loadC ,(inside (g 'anl) reg3 (mps 'cgc_headIn reg3 `(iand ,nq anrl)))) anrr)))))))))))

		# --All objects
		(theorem F cgpk_offBehind_ ((U D N T class)) #"((pNat U /\ (pNat D /\ pNat N)) /\ pNat T) /\ (~ paLT U T /\ ~ paLT T (pAdd D N)) -> ~ paLT U (pAdd D N)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgpk_off ((I T G D N class) (bound v r b s d u n m c k t set))
			#"cgc_apart I T G -> cgc_obj I v r b s d -> (pNat D /\ pNat N) /\ (pNat T /\ ~ paLT T (pAdd D N)) -> obl_off v r b D N"
			(let* ((reg (λ (d) (at d 3))) (nats (λ (d . path) (apply pth (append (list (reg d) 'anl) path)))) (nc '(Lsyl cgc_roundNat anr))
					(to `(mpbird ,(congr 'congr_obl_region same same same same '(Lsyl anr anr)) ,(mps 'cgc_regionTo (reg 5) `(Lsyl cgc_roundNat ,(at 5 4)))))
					(in (mps '(!! cgc_apartAt v r b s d u m) (up 5) `(iand ,(at 5 1) (Lsyl (!! iex c) (iand ,(at 5 4) ,to))))))
				(named `(exp (exp ,(all '(u n) `(exp (Lmpd (Lsyl (!! cgc_roundOf c k t) ,(nats 3 'anr 'anl)) ,(elim '(c)
					`(!! opsUseNat m (sylc pAddNat (sylc pAddNat (sylc pMulNat ,n8 ,(nats 4 'anl 'anr)) ,n8) ,nc)
						(orrd (Lsyl cgpk_offBehind_ (iand (iand (iand ,(nats 5 'anr 'anr 'anl) ,(pth (at 5 2) 'anl)) ,(pth (at 5 2) 'anr 'anl))
							(iand ,(fst in) ,(pth (at 5 2) 'anr 'anr)))))))))))))))
		(theorem F cgpk_no ((p wff)) #"~ (~ p /\ p)" '(ax_mp tru (mtd (La1i (notnot1 tru)) (exp (sylc absurd anrl anrr)))))
		(theorem F cgpk_below_ ((I D N E class)) #"((pNat I /\ (pNat D /\ pNat N)) /\ pNat E) /\ (paLT I (pAdd D N) /\ ~ paLT E (pAdd D N)) -> paLT I E" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F cgpk_under ((W V D N class) (bound i b set)) (str kept #" /\ ~ paLT u800000000000 (pAdd D N) -> obl_under W -> obl_under V")
			(let* ((g (λ path (apply pth (cons (up 3) path)))) (in `(Lsyl cgr_winNat (iand ,(g 'anl 'anr 'anl) anr))))
				(named `(exp ,(all '(i) `(exp (casesd
					(exp (Lsyl cgpk_below_ (iand (iand (iand ,(fst in) ,(g 'anl 'anr)) (La1i ,(bkM-nat (expt 2 47)))) (iand ,(pth in 'anr 'anr) ,(g 'anr)))))
					(exp ,(mps '(!! obl_underOf i b) (at 3 1) `(mpbid
						(Lsyl (!! exeqd b ,(mps '(!! cgu_keptAt i b) 'anl '(iand (La1i (iani cgpk_no cgpk_no)) anr))) (iand ,(pth (up 3) 'anl 'anl) anr)) anlr))))))))))
		(theorem F pub cgpk_rest ((W V D N L C A I T G class))
			(str kept #" /\ ((pNat T /\ ~ paLT T (pAdd D N)) /\ ~ paLT u800000000000 (pAdd D N)) -> cgc_rest W L C A I T G -> cgc_rest V L C A I T G")
			(let* ((facts (λ (d . path) (apply pth (cons (up d) (cons 'anr (cons 'anl path)))))) (g (λ path (apply pth (cons (up 2) path))))
					(olds (mps '(!! cgc_oldsAt v r b s d h n) (pth (up 1) 'anr 'anr) 'anr))
					(clear (mps '(!! cgpk_off v r b s d u n m c k t) (facts 1 'anr 'anl) 'anr `(iand ,(g 'anl 'anr) ,(g 'anr 'anl)))) (out `(iand ,(g 'anl) ,clear)))
				(named `(exp (iand
					(iand ,(facts 0 'anl) (iand ,(facts 0 'anr 'anl) ,(mps '(!! cgpk_under i b) `(iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anr)) (facts 0 'anr 'anr))))
					,(all '(v r b s d) `(exp (iand ,(mps '(!! cgpk_body u n i x q y) out (fst olds))
						(Lmpd ,(snd olds) (!! eximd h (anim1d (Lsyl (!! cgpk_head u n q) (iand ,out (iand ,(fst olds) (Lsyl anl anr)))))))))))))))
		))
