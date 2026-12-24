# The objects of an arena without a window that none of them uses
(define-library (backend collector proof spare)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym)
		(only (backend collector proof cells) eight)
		(prefix (only (backend collector proof moved) F) backend/collector/proof/moved:)
		(prefix (only (backend collector proof clear) F) backend/collector/proof/clear:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/spare"))
		(import-unit F backend/collector/proof/moved:F)
		(import-unit F backend/collector/proof/clear:F)
		(define str string-append)
		(define cut "(seq_write W Z mz K)")
		(define part #"obl_clear Z K u (pMul u8 r) /\ obl_clear Z K v b")
		(def F cga_spare ((I Z K class) (dummy v r b s d u n set)) wff
			(str #"A. v A. r A. b A. s A. d A. u A. n (cgc_obj I v r b s d /\ obl_region v r b u n -> " part ")"))
		(theorem F cga_spareAt ((I Z K class) (bound v r b s d u n set)) (str #"cga_spare I Z K -> cgc_obj I v r b s d /\ obl_region v r b u n -> " part)
			(named (inst '(v r b s d u n))))

		# -- Windows with the same octets
		(theorem F cga_sameRead ((U M P N class)) #"bytes_slice U P N = bytes_slice M P N -> mem_raw_readable M P N -> mem_raw_readable U P N" '(exp (mpbird (Lsyl xSeqC anl) anr)))
		(theorem F cga_sameSpace ((U M P N class)) #"bytes_slice U P N = bytes_slice M P N -> obl_space M P N -> obl_space U P N"
			'(exp (iand (Lsyl anl anr) (iand (mpbird (Lsyl xSeqC anl) (Lsyl anl (Lsyl anr anr))) (mEqTrd anl (Lsyl anr (Lsyl anr anr)))))))
		(theorem F cga_sameWord ((U M P X class)) #"bytes_slice U P u8 = bytes_slice M P u8 -> cgc_word M P X -> cgc_word U P X"
			`(exp (iand (iand ,(pth 'anr 'anl 'anl) (mpbird (Lsyl xSeqC anl) ,(pth 'anr 'anl 'anr))) (iand ,(pth 'anr 'anr 'anl) (mEqTrd anl ,(pth 'anr 'anr 'anr))))))

		# -- 1 object
		(theorem F cga_slotIn_ ((V R B U N I Q class)) #"obl_region V R B U N -> obl_slotAt V I Q /\ paLT I R -> (pNat Q /\ pNat u8) /\ (~ paLT Q U /\ ~ paLT (pAdd U (pMul u8 R)) (pAdd Q u8))"
			(proof (by lia :cert (#false (((0 1) (2 -1) (3 8)) ((2 1) (0 -1)))))))
		(theorem F cga_slotsNat ((V R B U N class)) #"obl_region V R B U N -> pNat U /\ pNat (pMul u8 R)"
			`(iand (Lsyl anl obl_regionNat) (sylc pMulNat ,eight (Lsyl anr (Lsyl anl anl)))))
		(theorem F cga_octetsNat ((V R B U N class)) #"obl_region V R B U N -> pNat V /\ pNat B" '(iand (Lsyl anl (Lsyl anl anl)) (Lsyl anl (Lsyl anr anl))))
		(theorem F cga_slotOff ((V R B U N I Q Z K class))
			#"((pNat Z /\ pNat K) /\ obl_region V R B U N) /\ (obl_slotAt V I Q /\ paLT I R) -> obl_clear Z K U (pMul u8 R) -> obl_clear Z K Q u8"
			`(exp ,(mps 'obl_clearIn '(iand (Lsyl anl anll) (Lsyl cga_slotsNat (Lsyl anr anll))) '(Lsyl obl_withinAll (Lsyl anl anll))
				(mps 'cga_slotIn_ '(Lsyl anr anll) 'anlr) 'anr)))
		(theorem F cga_bodyCut ((W L A H Z K class) (bound v r b s d u n i x q y set))
			(str #"((pNat Z /\ pNat K) /\ cga_spare H Z K) /\ cgc_obj H v r b s d -> obl_body W L A v r b s d -> obl_body " cut " L A v r b s d")
			(let* ((g (λ (d . path) (apply pth (cons (up (+ d 1)) path)))) (reg (λ (d) (fst (at (+ d 1) 1)))) (holds (λ (d) (snd (at (+ d 1) 1))))
					(off (λ (d) (mps '(!! cga_spareAt v r b s d u n) (g d 'anl 'anl 'anr) `(iand ,(g d 'anl 'anr) ,(reg d)))))
					(body (λ (d) `(Lsyl anr ,(up (+ d 1))))) (nz (λ (d) (g d 'anl 'anl 'anl)))
					(slice (λ (d nat clear) (mps 'abp_sliceKeep (fst (nz d)) nat clear)))
					(slots-nat (λ (d) `(Lsyl cga_slotsNat ,(reg d)))) (octets-nat (λ (d) `(Lsyl cga_octetsNat ,(reg d)))))
				`(exp (Lmpd (Lsyl anl anr) ,(elim '(u n) `(iand
					,(put-names '() `((u1 ,V) (n1 ,V)) (λ (lf eq) (lf '(and (obl_region v r b u1 n1) (obl_holds (seq_write W Z (mz) K) v r b u1))
						`(iand anrl (iand ,(mps 'cga_sameRead (slice 0 (fst (slots-nat 0)) (fst (off 0))) (fst (holds 0)))
							,(mps 'cga_sameRead (slice 0 (fst (octets-nat 0)) (snd (off 0))) (snd (holds 0))))))))
					(iand
						(!! iald i (!! iald x (!! iald q (exp (exp (exp (Lmpd
							,(mps '(!! obl_slotsAt i x q y) (pth (body 3) 'anr 'anl) (at 4 2) (at 4 3) 'anr)
							(!! eximd y (anim2d ,(mps 'cga_sameWord (slice 3 '(Lsyl anr (Lsyl anl anr))
								(mps 'cga_slotOff `(iand (iand ,(nz 3) ,(reg 3)) (iand anr ,(at 4 2))) (fst (off 3))))))))))))))
						(mEqTrd ,(slice 0 (fst (octets-nat 0)) (snd (off 0))) ,(pth (body 0) 'anr 'anr)))))))))
		(theorem F cga_addrSame ((I A class) (bound o w e set)) #"cgc_addrs I A -> pr o w e. A -> o = w /\ E. e pr o e e. I"
			(named `(Lsyl Lbi1 (Lsyl ,(inst '(o w)) anr))))
		(define given #"((pNat Z /\ pNat K) /\ (cgc_addrs H A /\ cga_spare H Z K)) /\ obl_clear Z K P N")
		(theorem F cga_cellCut ((W L A H P N Z K class) (bound o k r b s d v u n i x q y e set))
			(str "(" given #") /\ yo_has H o k r b s d -> obl_cell W L A P N o r b s d -> obl_cell " cut " L A P N o r b s d")
			(named `(exp (Lmpd anr (eord (exp (orld anr)) (exp (orrd (iand anrl (Lmpd anrr (!! eximd v (exp (iand anrl (iand
					,(mps '(!! cga_bodyCut v r b s d u n i x q y) `(iand (iand ,(pth (up 3) 'anl 'anl 'anl) ,(pth (up 3) 'anl 'anl 'anr 'anr))
						(mpbid ,(congr 'congr_cgc_obj same (fst (mps '(!! cga_addrSame o v e) (pth (up 3) 'anl 'anl 'anr 'anl) 'anrl)) same same same same)
							(Lsyl cgs_objI (iand (Lsyl anl anlr) ,(pth (up 3) 'anr))))) '(Lsyl anl anrr))
					(Lsyl anr anrr))))))))))))))
		(theorem F pub cga_heapCut ((W L A H P N Z K class)) (str given " -> obl_heap W L A H P N -> obl_heap " cut " L A H P N")
			(named `(exp (iand
				(iand ,(mps 'cga_sameSpace (mps 'abp_sliceKeep (pth 'anl 'anl 'anl 'anl) (pth 'anr 'anl 'anl 'anl 'anl) '(Lsyl anr anl)) (pth 'anr 'anl 'anl))
					(iand ,(pth 'anr 'anl 'anr 'anl) ,(all '(o k r b s d) `(exp ,(mps '(!! cga_cellCut o k r b s d v u n i x q y e) '(iand anll anr)
						(mps '(!! obl_cellsAt o k r b s d) (pth 'anlr 'anl 'anr 'anr) 'anr))))))
				(Lsyl anr anr)))))
		(theorem F pub cga_underCut ((W Z K class)) (str "obl_under W -> obl_under " cut)
			(named '(!! iald i (syl5 (!! eximi b (Lsyl anr (bi1i cga_cutAt))) (!! eal i)))))
		))
