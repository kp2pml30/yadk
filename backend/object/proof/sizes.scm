# The numbers of ref_new
(define-library (backend object proof sizes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof room) F) backend/object/proof/room:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/sizes"))
		(import-unit F backend/object/proof/room:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))

		(def F obl_sizes ((P X Y U Q E N J W I H V class)) wff
			#"(((pAdd Y (Tb1 (Tb1 (Tb1 u1))) = U /\ yb_bits u40 U) /\ (((pNat E /\ paLT E u8) /\ pAdd (pMul u8 Q) E = U) /\ yb_bits u40 Q)) /\ ((pAdd X Q = N /\ yb_bits u40 N) /\ (pMul u8 N = J /\ yb_bits u40 J))) /\ (((pAdd X u1 = I /\ yb_bits u40 I) /\ (pMul u8 I = H /\ yb_bits u40 H)) /\ ((obl_region V X Y P (pAdd (pMul u8 (pAdd X u1)) Y) /\ ~ paLT J (pAdd (pMul u8 (pAdd X u1)) Y)) /\ (pNat J /\ (pAdd P H = V /\ (pAdd P J = W /\ yb_bits u40 W)))))")
		(define F (congr-lemmas F '((obl_sizes 12 #t) (obl_high 3 #t))))
		# the numbers are what they are, each below 2^48
		(theorem F obl_sizesFit ((P X Y U Q E N J W I H class))
			#"((pNat P /\ ~ paLT u800000000000 P) /\ ((pNat X /\ paLT X u100000000) /\ (pNat Y /\ paLT Y u100000000))) /\ (pNat Q /\ (pNat E /\ (pAdd (pMul u8 Q) E = U /\ U = pAdd Y (Tb1 (Tb1 (Tb1 u1)))))) -> (N = pAdd X Q /\ (J = pMul u8 N /\ (W = pAdd P J /\ (I = pAdd X u1 /\ H = pMul u8 I)))) -> ((paLT U u1000000000000 /\ paLT Q u1000000000000) /\ (paLT N u1000000000000 /\ paLT J u1000000000000)) /\ (paLT W u1000000000000 /\ (paLT I u1000000000000 /\ paLT H u1000000000000))"
			(proof (by lia :cert ((
					(((1 1) (9 1)) ((0 1) (1 1) (9 1)))
					(((2 1) (8 1) (0 1) (1 1) (9 1)) ((3 1) (2 8) (8 8) (0 1) (1 1) (9 1))))
				(((4 1) (7 1) (3 1) (2 8) (8 8) (0 1) (1 1) (9 1)) (((5 1) (8 1)) ((6 1) (5 8) (8 8))))))))
		(theorem F pub obl_sizesOf ((P X Y class) (bound u q e n j w i h v set))
			#"(pNat P /\ ~ paLT u800000000000 P) /\ ((pNat X /\ paLT X u100000000) /\ (pNat Y /\ paLT Y u100000000)) -> E. u E. q E. e E. n E. j E. w E. i E. h E. v obl_sizes P X Y u q e n j w i h v"
			(let* ((given (λ (d . path) (apply pth (cons (up d) path)))) (quo (λ (d . path) (apply pth (cons (at d 1) path))))
					(nat-p (λ (d) (given d 'anl 'anl))) (nat-x (λ (d) (given d 'anr 'anl 'anl))) (nat-y (λ (d) (given d 'anr 'anr 'anl)))
					(fin (λ (p) `(Lsyl indNatCv ,p))) (nat-q (λ (d) (fin (quo d 'anl 'anl)))) (nat-e (fin (quo 8 'anl 'anr)))
					(const (λ (n) `(La1i ,(bkM-nat n)))) (plus (λ (a b) `(sylc pAddNat ,a ,b))) (times (λ (a b) `(sylc pMulNat ,a ,b)))
					(nat (λ (d i) (fin (fst (at d i))))) (eq (λ (i) (snd (at 8 i))))
					(fit (mps 'obl_sizesFit
						`(iand ,(up 8) (iand ,(nat-q 8) (iand ,nat-e (iand (mEqTrd ,(quo 8 'anr 'anr) (opsSym ,(eq 2))) ,(eq 2)))))
						`(iand ,(eq 3) (iand ,(eq 4) (iand ,(eq 5) (iand ,(eq 6) ,(eq 7)))))))
					(bits (λ (n . path) `(Lsyl obl_bits48 (iand ,n ,(apply pth (cons fit path))))))
					(is (λ (i . path) `(iand (opsSym ,(eq i)) ,(apply bits (cons (nat 8 i) path)))))
					(size (mps 'obl_newSize `(iand (iand ,(nat-p 8) (iand ,(nat-x 8) ,(nat-y 8))) (iand ,(nat-q 8) (iand ,nat-e ,(quo 8 'anr 'anl)))) (quo 8 'anr 'anr)
						`(iand (mEqTrd ,(eq 4) (Lsyl Tmuleq2 ,(eq 3))) (mEqTrd ,(eq 8) (Lsyl Taddeq2 (mEqTrd ,(eq 7) (Lsyl Tmuleq2 ,(eq 6)))))))))
				`(Lmpd (Lsyl (!! obl_quo q1 e1) (iand ,(plus (nat-y 0) (const 15)) (La1i (iani ,(bkM-nat 8) ,(bkM-lt 0 8))))) ,(elim '(q1 e1)
					`(!! opsUseNat u1 ,(plus (nat-y 1) (const 15)) (!! opsUseNat n1 ,(plus (nat-x 2) (nat-q 2)) (!! opsUseNat j1 ,(times (const 8) (nat 3 3))
						(!! opsUseNat w1 ,(plus (nat-p 4) (nat 4 4)) (!! opsUseNat i1 ,(plus (nat-x 5) (const 1)) (!! opsUseNat h1 ,(times (const 8) (nat 6 6))
							(!! opsUseNat v1 ,(plus (nat-p 7) (nat 7 7)) ,(put-names '() (map (λ (n) (list n V)) '(u q e n j w i h v)) (λ (lf is-term)
								(lf '(obl_sizes P X Y u q e n j w i h v) `(iand
									(iand
										(iand ,(is 2 'anl 'anl 'anl)
											(iand (iand (iand ,nat-e ,(quo 8 'anr 'anl)) (mEqTrd ,(quo 8 'anr 'anr) (opsSym ,(eq 2)))) ,(bits (nat-q 8) 'anl 'anl 'anr)))
										(iand ,(is 3 'anl 'anr 'anl) ,(is 4 'anl 'anr 'anr)))
									(iand (iand ,(is 6 'anr 'anr 'anl) ,(is 7 'anr 'anr 'anr))
										(iand ,size (iand ,(nat 8 4) (iand (opsSym ,(eq 8)) ,(is 5 'anr 'anl))))))))))))))))))))

		(theorem F obl_highLow_ ((X C E class)) #"(pNat C /\ pNat E) /\ pAdd (pMul u100000000 C) E = X -> ~ paLT C u100000000 -> ~ paLT X u10000000000000000"
			(proof (by lia :cert ((0 1) (1 4294967296)))))
		(theorem F obl_low48 ((C class)) #"pNat C -> paLT C u100000000 -> paLT C u1000000000000" (proof (by lia :cert ((0 1)))))
		(theorem F pub obl_highOf ((X class) (bound c e set)) #"yb_bits u40 X -> E. c E. e (obl_high X c e /\ (finiteNat c /\ paLT c u100000000))"
			(let ((low `(casesd (exp anr) (exp (sylc absurd (sylc obl_highLow_ (iand (iand (Lsyl indNatCv ,(pth 'anl 'anr 'anl 'anl)) (Lsyl indNatCv ,(pth 'anl 'anr 'anl 'anr))) ,(pth 'anl 'anr 'anr 'anr)) anr)
					(mpbid (La1i (ordLtCongR abp_pow64)) ,(pth 'anl 'anl 'anr 'anr)))))))
				`(Lmpd (Lsyl (!! obl_quo c1 e1) (iand anrl (La1i (iani ,(bkM-nat (expt 2 32)) ,(bkM-lt 0 (expt 2 32)))))) ,(elim '(c1 e1)
					(put-names '() `((c ,V) (e ,V)) (λ (lf eq) (lf '(and (obl_high X c e) (and (finiteNat c) (paLT c (u100000000))))
						`(iand
							(iand (iand (iand (Lsyl indNatCv ,(pth 'anr 'anl 'anr)) ,(pth 'anr 'anr 'anl)) ,(pth 'anr 'anr 'anr))
								(Lsyl obl_bits48 (iand (Lsyl indNatCv ,(pth 'anr 'anl 'anl)) (sylc obl_low48 (Lsyl indNatCv ,(pth 'anr 'anl 'anl)) ,low))))
							(iand ,(pth 'anr 'anl 'anl) ,low)))))))))
		(theorem F obl_highSum48 ((C D class)) #"(pNat C /\ paLT C u100000000) /\ (pNat D /\ paLT D u100000000) -> pNat (pAdd C D) /\ paLT (pAdd C D) u1000000000000"
			(proof (by lia :cert (#false ((1 1) (0 1))))))
		(theorem F obl_zeroOf ((A class)) #"pNat A -> ~ paLT mz A -> A = mz" '(exp (casesd (exp anr) (exp (sylc absurd anlr (sylc ordNonzero anll anr))))))
		(theorem F obl_zeroSum ((X Y class)) #"X = mz /\ Y = mz -> ~ paLT mz (pAdd X Y)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F pub obl_highSum ((C D class)) #"(pNat C /\ paLT C u100000000) /\ (pNat D /\ paLT D u100000000) -> yb_bits u40 (pAdd C D)" '(Lsyl obl_bits48 obl_highSum48))
		(theorem F obl_highSome_ ((X Y C D E I class)) #"((pNat C /\ pNat D) /\ (pNat E /\ pNat I)) /\ (pAdd (pMul u100000000 C) E = X /\ pAdd (pMul u100000000 D) I = Y) -> paLT mz (pAdd C D) -> paLT mz (pAdd X Y)"
			(proof (by lia :cert ((0 1) (1 1) (2 4294967296)))))
		(theorem F obl_highNone_((X Y C D E I class)) #"((pNat C /\ pNat D) /\ ((pNat E /\ paLT E u100000000) /\ (pNat I /\ paLT I u100000000))) /\ (pAdd (pMul u100000000 C) E = X /\ pAdd (pMul u100000000 D) I = Y) -> pAdd C D = mz -> paLT X u100000000 /\ paLT Y u100000000"
			(proof (by lia :cert (((0 -1) (2 4294967296) (3 1)) ((1 -1) (2 4294967296) (4 1))))))
		(theorem F pub obl_highSome ((X Y C D E I class)) #"(obl_high X C E /\ pNat C) /\ (obl_high Y D I /\ pNat D) -> X = mz /\ Y = mz -> pAdd C D = mz"
			`(exp (sylc obl_zeroOf (sylc pAddNat ,(pth 'anl 'anl 'anr) ,(pth 'anl 'anr 'anr)) (mtd (Lsyl obl_zeroSum anr)
				(Lsyl obl_highSome_ (Lsyl (iand (iand (iand anlr anrr) (iand ,(pth 'anl 'anl 'anl 'anl 'anl) ,(pth 'anr 'anl 'anl 'anl 'anl)))
					(iand ,(pth 'anl 'anl 'anl 'anr) ,(pth 'anr 'anl 'anl 'anr))) anl))))))
		(theorem F pub obl_highNone ((X Y C D E I class)) #"(obl_high X C E /\ pNat C) /\ (obl_high Y D I /\ pNat D) -> pAdd C D = mz -> paLT X u100000000 /\ paLT Y u100000000"
			`(Lsyl obl_highNone_ (iand (iand (iand anlr anrr) (iand ,(pth 'anl 'anl 'anl 'anl) ,(pth 'anr 'anl 'anl 'anl)))
				(iand ,(pth 'anl 'anl 'anl 'anr) ,(pth 'anr 'anl 'anl 'anr)))))
		(theorem F obl_noneLt ((X Y class)) #"pNat X /\ pNat Y -> pAdd X Y = mz -> ~ paLT mz X /\ ~ paLT mz Y" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F pub obl_noneOf ((X Y class)) #"pNat X /\ pNat Y -> pAdd X Y = mz -> X = mz /\ Y = mz"
			`(exp (Lmpd (imp obl_noneLt) (exp (iand (sylc obl_zeroOf (Lsyl anl anll) anrl) (sylc obl_zeroOf (Lsyl anr anll) anrr))))))
		))
