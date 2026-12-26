# `or` of 2 numbers without a common bit, by 1 round of `or` over 2 parts
(define-library (frontend lisp lower proof orsum)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof bitdigits) F) frontend/lisp/lower/proof/bitdigits:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/orsum"))
		(import-unit F frontend/lisp/lower/proof/bitdigits:F)
		(define none '(La1i pZeroNat))
		(define no-bit `(sylc absurd (Lsyl lbiNoBit (Lsyl indNatCv ,(fst (pth (up 2) 'anr)))) anr))
		(theorem F losLeft ((W Y class) (bound i set)) "pNat W -> abp_isOr W mz Y Y" `(!! ialda i (ibida (orrd anr) ,(split 'anr no-bit 'anr))))
		(theorem F losRight ((W A class) (bound i set)) "pNat W -> abp_isOr W A mz A" `(!! ialda i (ibida (orld anr) ,(split 'anr 'anr no-bit))))
		(theorem F losOnLeft ((W Y class)) "pNat W -> abp_isOr W mz Y Y" (named '(!! losLeft q1)))
		(theorem F losOnRight ((W A class)) "pNat W -> abp_isOr W A mz A" (named '(!! losRight q1)))
		(theorem F losC((W V A X B Y C Z class)) #"W = V /\ (A = X /\ (B = Y /\ C = Z)) -> (abp_isOr W A B C <-> abp_isOr V X Y Z)" (proof (by congr)))
		(theorem F pub lz_orSum ((W D A X Y R class))
			#"((pNat W /\ pNat D) /\ (pAdd W D = u40 /\ (lz_hasBits W Y /\ pNat A))) /\ (X = pMul A (pow2 W) /\ R = pAdd Y X) -> abp_isOr u40 X Y R"
			(let*
				((w (pth 'anl 'anl 'anl)) (d (pth 'anl 'anl 'anr)) (y (pth 'anl 'anr 'anr 'anl)) (a (pth 'anl 'anr 'anr 'anr)) (p '(La1i word_powNat)) (is-x `(opsSym ,(fst 'anr))))
				`(mpbid (Lsyl losC (iand ,(pth 'anl 'anr 'anl) (iand (mEqTrd (Dadd01 (sylc pMulNat ,a ,p)) ,is-x)
						(iand (mEqTrd (Lsyl Taddeq2 (Dmul01 ,p)) (Dadd02 ,(fst y))) (mEqTrd (Lsyl Taddeq2 ,is-x) (opsSym ,(snd 'anr)))))))
					(Lsyl lz_orRound (iand
						(iand (iand (iand ,w ,d) (iand (iand ,none (Lsyl abw_powPos ,w)) ,y)) (iand ,y (iand (iand ,a ,none) ,a)))
						(iand (Lsyl losOnLeft ,w) (Lsyl losOnRight ,d)))))))
))
