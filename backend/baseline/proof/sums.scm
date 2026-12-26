# Ops that few blocks have, for walk.scm: `add` whose sum may be 2^64 and more, by the fact `add-rem`, and `eq` of 2 bits
(define-library (backend baseline proof sums)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(prefix (only (backend baseline proof steps) F) backend/baseline/proof/steps:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/sums"))
		(import-unit F backend/baseline/proof/steps:F)
		(define same '(La1i mEqId))
		(define rem #"paRem (pAdd X Y) (pow2 u40) Z /\ yb_bits u40 Z")
		(theorem F blr_doesAddRem1 ((P L G M class) (a b w x y z set))
			#"yb_at G a (yb_bv w) x /\ yb_at G b (yb_bv w) y -> paRem (pAdd x y) (pow2 w) z /\ yb_bits w z -> obl_does P L (yb_add a b) G M (yb_bv w) z"
			`(exp (iand (La1i (ax_mp tru obl_funAdd)) (iand
				(Lsyl abp_opInt (iand (iand ,same (Lsyl anr anr)) (orld (Lsyl abp_int2Add (iand anl (Lsyl anl anr))))))
				(Lsyl (Lsyl anl anr) (Lsyl anr anr))))))
		(theorem F pub blr_doesAddRem ((P L G M A B X Y Z class) (hA "xSet A") (hB "xSet B") (hX "xSet X") (hY "xSet Y") (hZ "xSet Z"))
			(string-append #"yb_at G A (yb_bv u40) X /\ yb_at G B (yb_bv u40) Y -> " rem " -> obl_does P L (yb_add A B) G M (yb_bv u40) Z")
			(of-names `((w ,(num 64)) (a hA) (b hB) (x hX) (y hY) (z hZ))
				'(imp (and (yb_at G a (yb_bv w) x) (yb_at G b (yb_bv w) y)) (imp (and (paRem (pAdd x y) (pow2 w) z) (yb_bits w z)) (obl_does P L (yb_add a b) G M (yb_bv w) z)))
				'blr_doesAddRem1))
		(theorem F pub blr_doesEqBit ((P L G M A B X Y Z class) (hA "xSet A") (hB "xSet B") (hX "xSet X") (hY "xSet Y") (hZ "xSet Z"))
			#"yb_at G A (yb_bv u1) X /\ yb_at G B (yb_bv u1) Y -> X = Y /\ Z = u1 \/ ~ X = Y /\ Z = mz -> obl_does P L (yb_eq A B) G M (yb_bv u1) Z"
			(of-names `((w ,(num 1)) (a hA) (b hB) (x hX) (y hY) (z hZ))
				'(imp (and (yb_at G a (yb_bv w) x) (yb_at G b (yb_bv w) y)) (imp (or (and (= x y) (= z (u1))) (and (not (= x y)) (= z (mz)))) (obl_does P L (yb_eq a b) G M (yb_bv (u1)) z)))
				'obl_doesEq1))
		(theorem F pub blr_sumRem((X Y class) (bound z set)) #"pNat X /\ pNat Y -> E. z (paRem (pAdd X Y) (pow2 u40) z /\ yb_bits u40 z)"
			`(Lmpd (Lsyl (ax_mp ,(bkM-lt 0 (expt 2 64)) (ax_mp ,(bkM-nat (expt 2 64)) (!! word_remTotal z))) (sylc pAddNat anl anr))
				(!! eximd z (exp (iand (mpbird (Lsyl congr_paRem (iand ,same (iand (La1i blm_pow64) ,same))) anrr)
					(Lsyl blm_bitsOf (iand (Lsyl indNatCv anrl) (Lsyl anl anrr))))))))
		(theorem F pub blr_sumExact ((X Y Z class)) (string-append #"pAdd X Y = Z /\ yb_bits u40 Z -> " rem) '(iand obl_remExact anr))
	))
