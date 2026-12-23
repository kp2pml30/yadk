# Counts and sizes of a new object in the output
(define-library (backend object proof counts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-mul)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof words) F) backend/object/proof/words:)
		(prefix (only (backend object proof moves) F) backend/object/proof/moves:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/counts"))
		(import-unit F backend/object/proof/words:F)
		(import-unit F backend/object/proof/moves:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))

		(define (fun i op . args)
			(let ((names (take '(c d) (length args))))
				(named (dis i 14 (put-names '() (map (λ (n) (list n V)) names) (λ (lf eq) (lf `(= (,op . ,args) (,op . ,names)) same)))))))
		(theorem F obl_funLtu ((a b set)) #"T. -> abp_ybFunOp (yb_ltu a b)" (fun 7 'yb_ltu 'a 'b))
		(theorem F obl_funLshr ((k a set)) #"T. -> abp_ybFunOp (yb_lshr k a)" (fun 11 'yb_lshr 'k 'a))
		(theorem F obl_mulCom ((D Z E X class)) #"(pNat D /\ pNat Z) /\ pAdd (pMul D Z) E = X -> pAdd (pMul Z D) E = X"
			'(mEqTrd (Lsyl Taddeq1 (Dmulcom anlr anll)) anr))
		(define (does f op nat) `(exp (iand (La1i (ax_mp tru ,f)) (iand ,op ,nat))))
		(define w64 (list 'w (num 64)))
		(theorem F congr_finiteNat ((A1 B1 set)) #"A1 = B1 -> (finiteNat A1 <-> finiteNat B1)" '(Lsyl bFin (bi1i mSetEq)))
		(theorem F obl_doesLshr1 ((P L G M class) (a k d w x e z set))
			#"yb_at G a (yb_bv w) x /\ pow2 k = d -> ((pNat e /\ paLT e d) /\ pAdd (pMul z d) e = x) /\ yb_bits w z -> obl_does P L (yb_lshr k a) G M (yb_bv w) z"
			(does 'obl_funLshr
				`(Lsyl abp_opInt (iand (iand ,same (Lsyl anr anr)) (orrd (Lsyl abp_int1Lshr (iand anll
					(!! opsUseNat r (Lsyl anl (Lsyl anl anrl)) ,(put-names '() `((r2 ,V)) (λ (lf eq)
						(lf '(and (and (finiteNat r2) (paLT r2 (pow2 k))) (= (pAdd (pMul z (pow2 k)) r2) x))
							`(iand
								(iand (Lsyl anl anr) (mpbird (Lsyl congr_paLT (iand (Lsyl anr anr) (Lsyl (Lsyl anr anl) anl))) (Lsyl (Lsyl anr (Lsyl anl anrl)) anl)))
								(mEqTrd (Lsyl congr_pAdd (iand (Lsyl Tmuleq2 (Lsyl (Lsyl anr anl) anl)) (Lsyl anr anr))) (Lsyl (Lsyl anr anrl) anl))))))))))))
				'(Lsyl (Lsyl anl anr) (Lsyl anr anr))))
		(theorem F obl_doesLshr2 ((P L G M A K D X E Z class) (hA #"xSet A") (hK #"xSet K") (hD #"xSet D") (hX #"xSet X") (hE #"xSet E") (hZ #"xSet Z"))
			#"yb_at G A (yb_bv u40) X /\ pow2 K = D -> ((pNat E /\ paLT E D) /\ pAdd (pMul Z D) E = X) /\ yb_bits u40 Z -> obl_does P L (yb_lshr K A) G M (yb_bv u40) Z"
			(of-names (cons w64 '((a hA) (k hK) (d hD) (x hX) (e hE) (z hZ)))
				'(imp (and (yb_at G a (yb_bv w) x) (= (pow2 k) d))
					(imp (and (and (and (pNat e) (paLT e d)) (= (pAdd (pMul z d) e) x)) (yb_bits w z)) (obl_does P L (yb_lshr k a) G M (yb_bv w) z)))
				'obl_doesLshr1))
		(theorem F pub obl_doesLshr ((P L G M A K D X E Z class) (hA #"xSet A") (hK #"xSet K") (hD #"pNat D") (hX #"xSet X") (hE #"xSet E") (hZ #"xSet Z"))
			#"yb_at G A (yb_bv u40) X /\ pow2 K = D -> (pNat E /\ paLT E D) /\ pAdd (pMul D Z) E = X -> yb_bits u40 Z -> obl_does P L (yb_lshr K A) G M (yb_bv u40) Z"
			`(exp (exp ,(mps '(obl_doesLshr2 hA hK (xSetN hD) hX hE hZ) 'anll
				'(iand (iand (Lsyl anl anlr) (Lsyl obl_mulCom (iand (iand (La1i hD) (Lsyl (Lsyl anl anr) anr)) (Lsyl anr anlr)))) anr)))))
		(theorem F obl_doesLtu1 ((P L G M class) (a b w x y z set))
			#"yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y -> paLT x y /\ z = u1 \/ ~ paLT x y /\ z = mz -> obl_does P L (yb_ltu a b) G M (yb_bv u1) z"
			(let ((bits `(Lsyl (eor (Lsyl obl_bitOf (orld (iand (La1i (! mEqId z)) anr))) (Lsyl obl_bitOf (orrd (iand (La1i ,(ne 0 1)) anr)))) anr)))
				(does 'obl_funLtu `(Lsyl (obl_opInt ,(num 1) ,V) (iand (iand ,same ,bits) (orld (Lsyl abp_int2Ltu Lid)))) `(Lsyl (Lsyl anl anr) ,bits))))
		(theorem F pub obl_doesLtu ((P L G M A B X Y Z class) (hA #"xSet A") (hB #"xSet B") (hX #"xSet X") (hY #"xSet Y") (hZ #"xSet Z"))
			#"yb_at G A (yb_bv u40) X /\ yb_at G B (yb_bv u40) Y -> paLT X Y /\ Z = u1 \/ ~ paLT X Y /\ Z = mz -> obl_does P L (yb_ltu A B) G M (yb_bv u1) Z"
			(of-names (cons w64 '((a hA) (b hB) (x hX) (y hY) (z hZ)))
				'(imp (and (yb_at G a (yb_bv w) x) (yb_at G b (yb_bv w) y)) (imp (or (and (paLT x y) (= z (u1))) (and (not (paLT x y)) (= z (mz)))) (obl_does P L (yb_ltu a b) G M (yb_bv (u1)) z)))
				'obl_doesLtu1))
		(define (pow-double n p)
			`(Teqtr (word_powAdd ,(bkM-nat 2) ,(bkM-nat n) ,(bkM-nat n))
				(Teqtr (Tmuleq1 ,p) (Teqtr (Tmuleq2 ,p) ,(bkM-mul (expt 2 n) (expt 2 n))))))
		(theorem F pub obl_pow32 () #"pow2 u20 = u100000000" (fold (λ (p n) (pow-double n p)) 'abp_pow1 '(1 2 4 8 16)))
		(theorem F pub obl_quo ((D X class) (bound q e set))
			#"pNat X /\ (pNat D /\ paLT mz D) -> E. q E. e ((finiteNat q /\ finiteNat e) /\ (paLT e D /\ pAdd (pMul D q) e = X))"
			(named `(Lmpd ,(mps '(!! word_remTotal r) 'anrl 'anrr 'anl) (!! opsElim r (exp (Lmpd (Lsyl anr (Lsyl anr anr)) (!! opsElim p (exp
				,(put-names '() `((q ,V) (e ,V)) (λ (lf eq)
					(lf '(and (and (finiteNat q) (finiteNat e)) (and (paLT e D) (= (pAdd (pMul D q) e) X)))
						'(iand (iand anrl (Lsyl anl anlr)) (iand (Lsyl (Lsyl anl anr) anlr)
							(mEqTrd (Lsyl Taddeq1 (Dmulcom (Lsyl anrl anll) (Lsyl indNatCv anrl))) anrr))))))))))))))
		(theorem F obl_below48 ((X class)) #"pNat X -> paLT X u1000000000000 -> paLT X u10000000000000000" (proof (by lia :cert ((0 1)))))
		(theorem F pub obl_bits48 ((X class)) #"pNat X /\ paLT X u1000000000000 -> yb_bits u40 X"
			`(iand (La1i (iani (iani ,(bkM-nat 64) ,(bkM-lt 0 64)) (ordIrrefl ,(bkM-nat 64)))) (iand anl
				(mpbird (La1i (ordLtCongR abp_pow64)) (imp obl_below48)))))
		(theorem F obl_newSize1 ((P X Y Q E J V class))
			#"(pNat P /\ (pNat X /\ pNat Y)) /\ (pNat Q /\ (pNat E /\ paLT E u8)) -> pAdd (pMul u8 Q) E = pAdd Y (Tb1 (Tb1 (Tb1 u1))) -> J = pMul u8 (pAdd X Q) /\ V = pAdd P (pMul u8 (pAdd X u1)) -> (((pNat (pAdd P (pMul u8 (pAdd X u1))) /\ pNat X) /\ (pNat Y /\ (pNat P /\ pNat (pAdd (pMul u8 (pAdd X u1)) Y)))) /\ (pAdd (pAdd P (pMul u8 X)) u8 = V /\ pAdd P (pAdd (pMul u8 (pAdd X u1)) Y) = pAdd V Y)) /\ ~ paLT J (pAdd (pMul u8 (pAdd X u1)) Y)"
			(proof (by lia :cert ((#false (((2 -1)) ((2 -1)))) ((0 -1) (1 -1) (3 1))))))
		(theorem F pub obl_newSize ((P X Y Q E J V class))
			#"(pNat P /\ (pNat X /\ pNat Y)) /\ (pNat Q /\ (pNat E /\ paLT E u8)) -> pAdd (pMul u8 Q) E = pAdd Y (Tb1 (Tb1 (Tb1 u1))) -> J = pMul u8 (pAdd X Q) /\ V = pAdd P (pMul u8 (pAdd X u1)) -> obl_region V X Y P (pAdd (pMul u8 (pAdd X u1)) Y) /\ ~ paLT J (pAdd (pMul u8 (pAdd X u1)) Y)"
			`(exp (exp (Lmpd ,(mps 'obl_newSize1 'anll 'anlr 'anr) (exp
				(iand (iand (iand (iand (mpbird (Lsyl congr_pNat (Lsyl (Lsyl anr anr) anl)) ,(pth 'anr 'anl 'anl 'anl 'anl)) ,(pth 'anr 'anl 'anl 'anl 'anr)) ,(pth 'anr 'anl 'anl 'anr)) ,(pth 'anr 'anl 'anr)) (Lsyl anr anr)))))))
		))
