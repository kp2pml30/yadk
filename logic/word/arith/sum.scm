# Order and cancellation of sums
(define-library (logic word arith sum)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic word arith laws) F) logic/word/arith/laws:))
	(export F)
	(begin
		(define F (unit "logic/word/arith/sum"))
		(import-unit F logic/word/arith/laws:F)
		(theorem F pub ordAddL ((A B C class)) #"pNat A -> pNat C -> paLT A B -> paLT (pAdd C A) (pAdd C B)"
			(let* ((nd '(Lsyl bNatCv anrl)) (nc 'anlr) (na 'anll))
				`(exp @ Lcom12 @ !! eex d @ Lcom12 @ exp @ Lsyl (!! iex d) @ iand anrl @
					mEqTrd (DaddS1 (sylc pAddNat ,nc ,na) ,nd) @ mEqTrd (mSuccEqd (Daddass ,nc ,na ,nd)) @
					mEqTrd (opsSym (DaddS2 ,nc (sylc pAddNat ,na ,nd))) @ Taddeq2d @
					mEqTrd (opsSym (DaddS1 ,na ,nd)) anrr)))
		(theorem F pub ordAddNot ((A B class)) #"pNat A -> pNat B -> ~ paLT (pAdd A B) A"
			(let* ((na 'anll) (nb 'anlr) (nd '(Lsyl bNatCv anrl)) (nbd `(sylc pAddNat ,nb ,nd))
					# A + ms (B + d) = A + 0, from ms (A + B) + d = A
					(e `(mEqTrd (DaddS2 ,na ,nbd) @ mEqTrd (mSuccEqd (opsSym (Daddass ,na ,nb ,nd))) @
						mEqTrd (opsSym (DaddS1 (sylc pAddNat ,na ,nb) ,nd)) @ mEqTrd anrr (opsSym (Dadd02 ,na))))
					(zero `(Lmpd ,e @ Lmpd ,na @ sylc word_cancel (Lsyl pSuccNat ,nbd) (La1i pZeroNat))))
				`(exp @ !! nexd d @ Lsyl inot @ exp @ sylc absurd (Lsyl pPeano1 ,nbd) ,zero)))
		(theorem F pub ordDouble ((A B class)) #"pNat A -> pNat B -> paLT A B -> paLT (Tb0 A) (Tb0 B)"
			'(exp @ exp @ Lmpd (mpbid (Lsyl word_ltCongL @ Daddcom anlr anll) (Lmpd anr @ sylc ordAddL anll anlr)) @
				sylc ordTrans (sylc pAddNat anll anll) (Lmpd anr @ sylc ordAddL anll anll)))))
