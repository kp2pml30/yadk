# The address of a slot, or of an octet, as the output computes it
(define-library (backend object proof slot)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof temps) F) backend/object/proof/temps:)
		(prefix (only (backend object proof words) F) backend/object/proof/words:)
		(prefix (only (backend object proof access) F) backend/object/proof/access:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/slot"))
		(import-unit F backend/object/proof/temps:F)
		(import-unit F backend/object/proof/words:F)
		(import-unit F backend/object/proof/access:F)
		(define F (congr-lemmas F '((obl_env 6 #t))))
		(define V 'xSetS)
		(define word64 (pS (num 0) (num 64)))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))

		(theorem F obl_readsAt ((L A G P Q Y U X class) (t set)) #"obl_reads L A G P Q Y U X -> obl_env L A G t P Q -> yb_at t Y U X"
			`(exp (!! opsUse g (La1i ,V) (sylc xElR anr ,(mps '(!! eal g) 'anll
				`(mpbird (Lsyl congr_obl_env (iand ,same (iand ,same (iand ,same (iand anr (iand ,same ,same)))))) anlr))))))
		(theorem F pub obl_readsObj ((W L A H M N G P Q class) (a set) (bound o v set))
			#"obl_heap W L A H M N -> yb_at G a yo_any (yo_ofObj o) /\ pr o v e. A -> obl_reads L A G P Q (ms (ms a)) (yb_bv u40) v"
			`(exp (!! iald t (exp (Lmpd ,(mps `(!! obl_envObj w ,V) 'anr '(Lsyl anl anlr)) (!! opsElim w (exp
				(sylc xElL (Lsyl xEq2 (Lsyl xEq2 ,(mps '(!! obl_addrFun o w v) (pth (up 3) 'anr 'anr) (pth 'anr 'anl 'anr) (pth (up 2) 'anr 'anr)))) anrr))))))))

		# --Words that the slot P at Q below V needs
		(theorem F obl_ltLe ((M V X class)) #"(pNat M /\ pNat V) /\ pNat X -> ~ paLT V X -> paLT V M -> paLT X M" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F obl_bitsLe ((W V X class)) #"yb_bits W V -> pNat X /\ ~ paLT V X -> yb_bits W X"
			`(exp (iand anll (iand anrl ,(mps 'obl_ltLe '(iand (iand (La1i word_powNat) (Lsyl anl anlr)) anrl) 'anrr '(Lsyl anr anlr))))))
		(theorem F obl_slotBaseLe ((V P Q C class)) #"obl_slotAt V P Q /\ C = pAdd (pMul u8 P) u10 -> ~ paLT V C" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F obl_slotSubV ((V P Q C class)) #"obl_slotAt V P Q /\ C = pAdd (pMul u8 P) u10 -> pAdd Q C = V" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F obl_slotLe ((V P Q class)) #"obl_slotAt V P Q -> ~ paLT V Q" (proof (by lia :cert ((0 1)))))
		(theorem F obl_slotIdxLe ((V P Q I class)) #"obl_slotAt V P Q /\ pAdd P u2 = I -> ~ paLT V I" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F obl_slotTwoLe ((V P Q class)) #"obl_slotAt V P Q -> ~ paLT V u2" (proof (by lia :cert ((0 1)))))
		(theorem F obl_slotTimes ((V P Q I C class)) #"(obl_slotAt V P Q /\ C = pAdd (pMul u8 P) u10) /\ pAdd P u2 = I -> pMul u8 I = C"
			(proof (by lia :cert ((1 -1) (2 -8)))))
		(define base-nat `(sylc pAddNat (sylc pMulNat (La1i ,(bkM-nat 8)) (Lsyl anll anl)) (La1i ,(bkM-nat 16))))
		# the bits of the address, of the count below it, of 2 and of P + 2, all for a word V
		(theorem F obl_slotBits ((V P Q W class)) #"yb_bits W V /\ obl_slotAt V P Q -> yb_bits W Q" '(sylc obl_bitsLe anl (iand (Lsyl (Lsyl anr anl) anr) (Lsyl obl_slotLe anr))))
		(theorem F obl_baseBits ((V P Q C W class)) #"yb_bits W V /\ (obl_slotAt V P Q /\ C = pAdd (pMul u8 P) u10) -> yb_bits W C"
			`(sylc obl_bitsLe anl (iand (mpbird (Lsyl congr_pNat anrr) (Lsyl ,base-nat anr)) (Lsyl obl_slotBaseLe anr))))
		(theorem F obl_twoBits ((V P Q W class)) #"yb_bits W V /\ obl_slotAt V P Q -> yb_bits W u2"
			`(sylc obl_bitsLe anl (iand (La1i ,(bkM-nat 2)) (Lsyl obl_slotTwoLe anr))))
		(theorem F obl_idxBits ((V P Q I W class)) #"yb_bits W V /\ (obl_slotAt V P Q /\ pAdd P u2 = I) -> yb_bits W I"
			`(sylc obl_bitsLe anl (iand (mpbid (Lsyl congr_pNat anrr) (sylc pAddNat (Lsyl (Lsyl anll anl) anr) (La1i ,(bkM-nat 2)))) (Lsyl obl_slotIdxLe anr))))

		# --The subtraction, last in both
		(theorem F obl_slotSub ((P L R L2 A G B E Y J C class) (b m t v p q set) (hY #"xSet Y") (hJ #"xSet J") (hB #"xSet B") (hE #"xSet E") (hC #"xSet C"))
			#"(yb_layout P L /\ obl_env L2 A G t B E) /\ yb_at t mz (yb_bv u40) C -> (obl_reads L2 A G B E Y (yb_bv u40) v /\ yb_bits u40 v) /\ (obl_slotAt v p q /\ C = pAdd (pMul u8 p) u10) -> obl_then (yb_step P L) R L2 A G B E (yb_bv u40) q J m b -> pr (yb_state m t (yb_let mz (yb_sub Y mz) J)) b e. obl_expand (yb_step P L) R"
			`(exp (Lsyl (obl_tmpRun ,(pS (num 1) (num 1) 'hY (num 0)) hJ ,word64 ,V hB hE) (iand anll
				,(mps `(obl_doesSub hY ,(num 0) ,V hC ,V) `(iand ,(mps 'obl_readsAt '(Lsyl anl anrl) '(Lsyl anr anll)) anlr)
					'(iand (Lsyl obl_slotSubV anrr) (iand (Lsyl anr anrl) (Lsyl obl_slotBits (iand (Lsyl anr anrl) (Lsyl anl anrr))))))))))

		# A context is ((the state /\ the layout and the environment) /\ facts) /\ the end, then K levels, each the environment and
		# the name 0 after a step
		(define (fact k . steps) (apply pth (cons (up (+ k 1)) (cons 'anr steps))))
		(define (here k) `(iand ,(pth (up (+ k 2)) 'anr 'anl) ,(if (= k 0) '(Lsyl anr (Lsyl anr anll)) '(Lsyl anl anr))))
		(define now '(Lsyl anr anr))
		(define (reads k p) (mps 'obl_readsAt p (if (= k 0) '(Lsyl anr (Lsyl anr anll)) '(Lsyl anl anr))))
		# the first step, to X by an op as DOES proves it at 0, and one at K; NEXT proves the rest a level deeper
		(define (first f-set j-set x does next)
			(mps `(obl_tmpGoes ,f-set ,j-set ,word64 ,x hB hE) '(Lsyl anl anll) `(iand ,(here 0) ,does) `(!! iald g (exp ,next))))
		(define (run k f-set j-set x does next)
			`(sylc (obl_tmpRun ,f-set ,j-set ,word64 ,x hB hE) (iand ,(here k) ,does) (!! iald ,(list-ref '(g g1 g2) k) (exp ,next))))
		(define (let-set f j) (pS (num 5) (num 0) f j))
		(define const-set (λ (c) (pS (num 0) (num 0) (num 64) c)))
		(define sub-set (pS (num 1) (num 1) 'hY (num 0)))
		(theorem F pub obl_slotKnown ((P L R L2 A G B E Y J C class) (a b m t v p q set) (hY #"xSet Y") (hJ #"xSet J") (hB #"xSet B") (hE #"xSet E") (hC #"xSet C"))
			#"a = yb_state m t (yb_let mz (yb_const u40 C) (yb_let mz (yb_sub Y mz) J)) -> yb_layout P L /\ obl_env L2 A G t B E -> (obl_reads L2 A G B E Y (yb_bv u40) v /\ yb_bits u40 v) /\ (obl_slotAt v p q /\ C = pAdd (pMul u8 p) u10) -> obl_then (yb_step P L) R L2 A G B E (yb_bv u40) q J m b -> obl_goes (yb_step P L) R a b"
			`(exp (exp (exp ,(first (const-set 'hC) (let-set sub-set 'hJ) 'hC
				`(Lsyl (obl_doesConst ,(num 64) hC) (Lsyl obl_baseBits (iand ,(fact 0 'anl 'anr) ,(fact 0 'anr))))
				(mps '(obl_slotSub hY hJ hB hE hC) `(iand ,(here 1) ,now) (fact 1) 'anlr))))))
		# I and C are P + 2 and 8 of them
		(theorem F obl_slotAny1 ((P L R L2 A G B E Y I J class) (a b m t v p q i c set) (hY #"xSet Y") (hI #"xSet I") (hJ #"xSet J") (hB #"xSet B") (hE #"xSet E"))
			#"a = yb_state m t (yb_let mz (yb_const u40 u2) (yb_let mz (yb_add I mz) (yb_let mz (yb_shl (Tb1 u1) mz) (yb_let mz (yb_sub Y mz) J)))) -> yb_layout P L /\ obl_env L2 A G t B E -> ((obl_reads L2 A G B E Y (yb_bv u40) v /\ yb_bits u40 v) /\ (obl_slotAt v p q /\ c = pAdd (pMul u8 p) u10)) /\ (obl_reads L2 A G B E I (yb_bv u40) p /\ pAdd p u2 = i) -> obl_then (yb_step P L) R L2 A G B E (yb_bv u40) q J m b -> obl_goes (yb_step P L) R a b"
			(let* ((after-shl (let-set sub-set 'hJ)) (shl-set (pS (num 1) (num 6) (num 3) (num 0))) (after-add (let-set shl-set after-shl))
					(add-set (pS (num 1) (num 0) 'hI (num 0))) (bits (λ (k) (fact k 'anl 'anl 'anr))) (slot (λ (k) (fact k 'anl 'anr 'anl)))
					(idx (λ (k) (fact k 'anr 'anr))))
				`(exp (exp (exp ,(first (const-set (num 2)) (let-set add-set after-add) (num 2)
					`(Lsyl (obl_doesConst ,(num 64) ,(num 2)) (Lsyl obl_twoBits (iand ,(bits 0) ,(slot 0))))
					(run 1 add-set after-add V
						(mps `(obl_doesAdd hI ,(num 0) ,V ,(num 2) ,V) `(iand ,(reads 1 (fact 1 'anr 'anl)) ,now)
							`(iand ,(idx 1) (Lsyl obl_idxBits (iand ,(bits 1) (iand ,(slot 1) ,(idx 1))))))
						(run 2 shl-set after-shl V
							(mps `(obl_doesShl3 ,(num 0) ,V ,V) `(iand ,now ,(let ((p `(Lsyl obl_idxBits (iand ,(bits 2) (iand ,(slot 2) ,(idx 2)))))) (pth p 'anr 'anl)))
								`(iand (Lsyl obl_slotTimes (iand ,(fact 2 'anl 'anr) ,(idx 2))) (Lsyl obl_baseBits (iand ,(bits 2) ,(fact 2 'anl 'anr)))))
							(mps `(obl_slotSub hY hJ hB hE ,V) `(iand ,(here 3) ,now) (fact 3 'anl) (pth (up 3) 'anr))))))))))
		(theorem F pub obl_slotAny ((P L R L2 A G B E Y I J class) (a b m t v p q set) (hY #"xSet Y") (hI #"xSet I") (hJ #"xSet J") (hB #"xSet B") (hE #"xSet E"))
			#"a = yb_state m t (yb_let mz (yb_const u40 u2) (yb_let mz (yb_add I mz) (yb_let mz (yb_shl (Tb1 u1) mz) (yb_let mz (yb_sub Y mz) J)))) -> yb_layout P L /\ obl_env L2 A G t B E -> (obl_reads L2 A G B E Y (yb_bv u40) v /\ yb_bits u40 v) /\ (obl_slotAt v p q /\ obl_reads L2 A G B E I (yb_bv u40) p) -> obl_then (yb_step P L) R L2 A G B E (yb_bv u40) q J m b -> obl_goes (yb_step P L) R a b"
			(let* ((slot (λ (k) (pth (up k) 'anr 'anr 'anl))) (nat (λ (k) (pth (slot k) 'anl 'anl))))
				`(exp (exp (exp
					(!! opsUseNat i (sylc pAddNat ,(nat 1) (La1i ,(bkM-nat 2))) (!! opsUseNat c (sylc pAddNat (sylc pMulNat (La1i ,(bkM-nat 8)) ,(nat 2)) (La1i ,(bkM-nat 16)))
						,(mps '(obl_slotAny1 hY hI hJ hB hE) (up 5) (pth (up 4) 'anr)
							`(iand (iand ,(pth (up 3) 'anr 'anl) (iand ,(slot 3) (Lsyl anr anr))) (iand ,(pth (up 3) 'anr 'anr 'anr) (opsSym (Lsyl anr anlr))))
							(pth (up 2) 'anr)))))))))
		(theorem F pub obl_octetAt ((P L R L2 A G B E Y I J class) (a b m t v p q set) (hY #"xSet Y") (hI #"xSet I") (hJ #"xSet J") (hB #"xSet B") (hE #"xSet E"))
			#"a = yb_state m t (yb_let mz (yb_add Y I) J) -> yb_layout P L /\ obl_env L2 A G t B E -> (obl_reads L2 A G B E Y (yb_bv u40) v /\ obl_reads L2 A G B E I (yb_bv u40) p) /\ (pAdd v p = q /\ yb_bits u40 q) -> obl_then (yb_step P L) R L2 A G B E (yb_bv u40) q J m b -> obl_goes (yb_step P L) R a b"
			`(exp (exp (exp ,(mps `(obl_tmpGoes ,(pS (num 1) (num 0) 'hY 'hI) hJ ,word64 ,V hB hE) '(Lsyl anl anll)
				`(iand ,(here 0) ,(mps `(obl_doesAdd hY hI ,V ,V ,V) `(iand ,(reads 0 (fact 0 'anl 'anl)) ,(reads 0 (fact 0 'anl 'anr))) (fact 0 'anr))) 'anr)))))))
