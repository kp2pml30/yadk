# Sums that wrap around
(define-library (backend object proof wraps)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(prefix (only (backend object proof counts) F) backend/object/proof/counts:)
		(prefix (only (backend object proof syscalls) F) backend/object/proof/syscalls:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/wraps"))
		(import-unit F backend/object/proof/counts:F)
		(import-unit F backend/object/proof/syscalls:F)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define bits-nat '(Lsyl anl anr))

		(theorem F obl_onceMore ((M Z class)) #"pNat M /\ pNat Z -> pAdd (pMul u1 M) Z = pAdd M Z" (proof (by lia)))
		(theorem F obl_remWrap ((T W Z class) (bound q set)) #"T = pAdd (pow2 W) Z /\ yb_bits W Z -> paRem T (pow2 W) Z"
			`(iand (Lsyl (Lsyl anr anr) anr) (!! xPut q ,(num 1) (iand
				(Lsyl obl_natFin (mpbird (Lsyl bNatCong anr) (La1i ,(bkM-nat 1))))
				(mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 anr)) (mEqTrd (Lsyl (Lsyl obl_onceMore (iand (La1i word_powNat) (Lsyl ,bits-nat anr))) anl) (opsSym anll)))))))
		(theorem F obl_doesWrap1 ((P L G M class) (a b w x y z set))
			#"yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y -> pAdd x y = pAdd (pow2 w) z /\ yb_bits w z -> obl_does P L (yb_add a b) G M (yb_bv w) z"
			(named `(exp (iand (La1i (ax_mp tru obl_funAdd)) (iand
				(Lsyl abp_opInt (iand (iand ,same (Lsyl anr anr)) (orld (Lsyl abp_int2Add (iand anl (Lsyl obl_remWrap anr)))))) (Lsyl ,bits-nat anrr))))))
		(theorem F pub obl_doesWrap ((P L G M A B X Y Z class) (hA #"xSet A") (hB #"xSet B") (hX #"xSet X") (hY #"xSet Y") (hZ #"xSet Z"))
			#"yb_at G A (yb_bv u40) X /\ yb_at G B (yb_bv u40) Y -> pAdd X Y = pAdd (pow2 u40) Z /\ yb_bits u40 Z -> obl_does P L (yb_add A B) G M (yb_bv u40) Z"
			(of-names `((w ,(num 64)) (a hA) (b hB) (x hX) (y hY) (z hZ))
				'(imp (and (yb_at G a (yb_bv w) x) (yb_at G b (yb_bv w) y))
					(imp (and (= (pAdd x y) (pAdd (pow2 w) z)) (yb_bits w z)) (obl_does P L (yb_add a b) G M (yb_bv w) z))) 'obl_doesWrap1))

		(define error-is "(((pNat R /\\ pNat E) /\\ (pNat D /\\ pNat Q)) /\\ pNat C) /\\ ((paLT E u1000 /\\ pAdd R E = u10000000000000000) /\\ (pAdd (ms E) D = C /\\ Q = ms D)) -> ")
		(theorem F obl_wrapSum ((C R E D Q class)) (string-append error-is "pAdd R C = pAdd u10000000000000000 Q") (proof (by lia :cert ((2 -1) (0 1) (1 -1)))))
		(theorem F obl_wrapWord ((C R E D Q class)) (string-append "paLT C u1000000000000 -> " error-is "paLT Q u10000000000000000") (proof (by lia :cert ((2 1) (1 1) (3 1)))))
		(theorem F obl_wrapLess ((C R E D Q class)) (string-append "paLT C u1000000000000 -> " error-is "paLT Q R") (proof (by lia :cert ((2 1) (1 1) (3 1) (0 -1)))))
		(theorem F obl_belowSize ((C E class)) #"pNat E /\ pNat C -> paLT u1000 C -> paLT E u1000 -> paLT E C" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F pub obl_errorWraps ((C R class) (bound q set) (hC #"pNat C") (hG #"paLT u1000 C") (hL #"paLT C u1000000000000"))
			#"linux_amd64_error R -> E. q ((pAdd R C = pAdd (pow2 u40) q /\ yb_bits u40 q) /\ paLT q R)"
			(named `(Lmpd anr (!! opsElim e (exp (Lmpd
				,(mps 'obl_belowSize '(iand (word_belowNat (Lsyl anl anrl)) (La1i hC)) '(La1i hG) '(Lsyl anr (Lsyl anl anrl)))
				(!! opsElim d (exp (!! xPut q obl_msSet
					,(let* ((q-nat `(mpbird (Lsyl bNatCong anr) (Lsyl pSuccNat (Lsyl indNatCv ,(fst (at 3 2))))))
							(facts `(iand (iand (iand (iand (Lsyl anl ,(up 3)) (word_belowNat ,(pth (at 3 1) 'anl 'anl))) (iand (Lsyl indNatCv ,(fst (at 3 2))) ,q-nat)) (La1i hC))
								(iand (iand ,(pth (at 3 1) 'anl 'anl 'anr) ,(snd (at 3 1))) (iand ,(snd (at 3 2)) anr)))))
						`(iand (iand (mEqTrd (Lsyl obl_wrapSum ,facts) (La1i (ax_mp (ax_mp abp_pow64 Teqcom) Taddeq1)))
							(Lsyl obl_ltBits (iand ,q-nat (sylc obl_wrapWord (La1i hL) ,facts)))) (sylc obl_wrapLess (La1i hL) ,facts))))))))))))
		))
