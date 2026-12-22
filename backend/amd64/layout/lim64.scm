# The bound of the 8-octet accesses
(define-library (backend amd64 layout lim64)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 layout frame) F) backend/amd64/layout/frame:)
		(only (model amd64 mem sem) bkM-nat bkM-suc))
	(export F)
	(begin
		(define F (unit "backend/amd64/layout/lim64"))
		(import-unit F backend/amd64/layout/frame:F)
		(define n7 (bkM-nat 7))
		(def F p4_lim64 ((Z class) (dummy r set)) class
			#"pThe (pAb r (pAdd (Tb1 (Tb1 u1)) r = Z \/ paLT Z (Tb1 (Tb1 u1)) /\ r = mz))")
		(theorem F pub p4_lim64Cong ((A B class)) #"A = B -> p4_lim64 A = p4_lim64 B"
			(with-dummies (aux1) '(Lsyl wrCode_theCong @ mAbsCond @ aneq2d @ oreqd Teqeq2 @ aneq1d word_ltCongL)))
		(theorem F pub p4_lim64Nat ((Z class)) #"pNat (p4_lim64 Z)"
			(with-dummies (aux1) 'pTheNat))
		(define graph '(oreqd (Lsyl Teqeq1 (Lsyl Taddeq2 (bi2i mSetEq))) (aneq2d (Lsyl Teqeq1 (bi2i mSetEq)))))
		# a sum with 7 is not below 7
		(theorem F p4M_no7 ((Z R class) (P wff)) #"pNat R -> pAdd (Tb1 (Tb1 u1)) R = Z -> paLT Z (Tb1 (Tb1 u1)) -> P"
			`(exp @ exp @ sylc absurd (La1i (ordIrrefl ,n7)) @ bkS_Tsyl3 bkL_leLt (La1i ,n7) (sylc bkL_addLe (La1i ,n7) anll)
				(mpbird (Lsyl word_ltCongL anlr) anr)))
		(theorem F pub p4_lim64Sub ((Z R class)) #"pNat R -> pAdd (Tb1 (Tb1 u1)) R = Z -> p4_lim64 Z = R"
			`(exp @ sylc (!! xi_the aux1 aux2 ,graph) anl @ !! iald aux2 @ exp @ ibid
				(eord
					(exp @ Lmpd (mEqTrd anr (opsSym (Lsyl anr anll))) @ bkS_Tsyl3 word_cancel (Lsyl indNatCv anlr) (Lsyl anl anll) (La1i ,n7))
					(exp @ bkS_Tsyl3 p4M_no7 (Lsyl anl anll) (Lsyl anr anll) (Lsyl anl anr)))
				(exp @ orld @ mEqTrd (Lsyl Taddeq2 anr) (Lsyl anr anll))))
		(theorem F pub p4_lim64Small ((Z class)) #"paLT Z (Tb1 (Tb1 u1)) -> p4_lim64 Z = mz"
			`(sylc (!! xi_the aux1 aux2 ,graph) (La1i pZeroNat) @ !! iald aux2 @ exp @ ibid
				(eord (exp @ bkS_Tsyl3 p4M_no7 (Lsyl indNatCv anlr) anr anll) (exp anrr))
				(exp @ orrd @ iand anll anr)))
		(theorem F p4M_lim64 ((Z class) (bound k set))
			#"pNat Z -> E. k ((finiteNat k /\ pAdd (Tb1 (Tb1 u1)) k = Z) /\ p4_lim64 Z = k) \/ p4_lim64 Z = mz"
			`(Lmpd (sylc word_compare Lid (La1i ,n7)) @ eord
				(exp @ orld @ Lmpd anr @ !! eximd k @ exp @ iand anr @ sylc p4_lim64Sub (Lsyl indNatCv anrl) anrr)
				(exp @ orrd @ Lsyl p4_lim64Small anr)))
		(theorem F pub p4_lim64Le ((Z class)) #"pNat Z -> paLT (p4_lim64 Z) Z \/ p4_lim64 Z = Z"
			(let ((flip `(mEqTrd (Daddcom (Lsyl indNatCv (Lsyl anl anrl)) (La1i ,n7)) (Lsyl anr anrl))))
				`(Lmpd (!! p4M_lim64 aux1) @ eord
					(Lcom12 @ !! eex aux1 @ Lcom12 @ exp @ mpbird
						(oreqd (Lsyl word_ltCongL anrr) (Lsyl Teqeq1 anrr)) @ mpbid
						(oreqd (Lsyl ordLtCongR ,flip) (Lsyl Teqeq2 ,flip))
						(sylc bkL_addLe (Lsyl indNatCv (Lsyl anl anrl)) (La1i ,n7)))
					(exp @ mpbird (oreqd (Lsyl word_ltCongL anr) (Lsyl Teqeq1 anr)) (Lsyl orcom (Lsyl bkS_TzeroLe anl))))))
		(theorem F pub p4_lim64Fit ((Z E class) (bound t set))
			#"pNat Z -> pNat E -> paLT E (p4_lim64 Z) -> E. t (finiteNat t /\ pAdd (pAdd E u8) t = Z)"
			# `shift`: 7 + ((E + 1) + t) = (E + 8) + t
			(let* ((e '(Lsyl anr (Lsyl anl (Lsyl anl anl)))) (shift
					`(mEqTrd (opsSym (Daddass (La1i ,n7) (Lsyl pSuccNat ,e) (Lsyl indNatCv anrl))) @ Lsyl Taddeq1 @
						mEqTrd (Daddcom (La1i ,n7) (Lsyl pSuccNat ,e)) @ mEqTrd (DaddS1 ,e (La1i ,n7)) @
						mEqTrd (opsSym (DaddS2 ,e (La1i ,n7))) (Lsyl Taddeq2 (La1i ,(bkM-suc 7))))))
				`(exp @ exp @ Lmpd (Lsyl (!! p4M_lim64 aux1) anll) @ eord
					(Lcom12 @ !! eex aux1 @ Lcom12 @ exp @
						Lmpd (mpbid (Lsyl ordLtCongR anrr) (Lsyl anr anl)) @ !! eximd t @ exp @ iand anrl @
						mEqTrd (opsSym ,shift) @ mEqTrd (Lsyl Taddeq2 anrr) (Lsyl anr (Lsyl anl (Lsyl anr anl))))
					(exp @ sylc absurd (Lsyl ordZeroLeast (Lsyl anr (Lsyl anl anl))) (mpbid (Lsyl ordLtCongR anr) (Lsyl anr anl))))))))
