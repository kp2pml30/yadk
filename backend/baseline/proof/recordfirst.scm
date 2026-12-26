# With an empty stack the next item is a record: it is taken off the input, and the input has room for it
(define-library (backend baseline proof recordfirst)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(only (backend object proof simtac) congr)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof common) offset)
		(prefix (only (backend baseline proof items) F) backend/baseline/proof/items:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/recordfirst"))
		(import-unit F backend/baseline/proof/items:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define with '(xSetP xSetS (xSetP xSetS xSetS)))
		(define made `(xSetP ,with xSetS))
		(define (behind q e) (str "(pAdd (pAdd " q " blc_size_record) (pMul u8 " e "))"))

		# --The record is taken off
		(define (off-of q f e x r) (str "(sx_ind (blt_comesRule M T U B Z Dp) (pr (pr B " (behind q e) ") " r #") /\ (pr mz " f #" e. Dp /\ blt_record M U " q " " f " " e " " x "))"))
		(theorem F blt_recordOffC ((M T U B Z Dp Q F E X R V G H Y W class))
			(str #"((Q = V /\ F = G) /\ (E = H /\ X = Y)) /\ R = W -> (" (off-of "Q" "F" "E" "X" "R") " <-> " (off-of "V" "G" "H" "Y" "W") ")") (proof (by congr)))
		(define taken (str "blt_comes M T U B Z Dp B " (behind "Q" "E") #" R /\ (pr mz F e. Dp /\ blt_record M U Q F E X)"))
		(theorem F pub blt_comesRecord ((M T U B Z Dp Q F E X R class) (hB "xSet B") (hZ "xSet Z") (hQ "xSet Q") (hF "xSet F") (hE "xSet E") (hX "xSet X") (hR "xSet R"))
			(str "blt_comes M T U B Z Dp B Q (pr (blt_with F E X) R) -> " taken)
			(let* ((is (λ (st) `(mEqTrd (opsSym ,(on 'anl 'anl 'anr)) ,st))) (here '(xSetP hB hQ)) (item '(xSetP hF (xSetP hE hX))) (rest `(xSetP ,item hR))
					(place (λ (a q made p) `(xInjD hB hQ ,a ,q (Lsyl anl (xInjD ,here ,rest (xSetP ,a ,q) ,made ,p)))))
					(now (is (on 'anr 'anr))) (back `(Lsyl anr (xInjD ,here ,rest (xSetP hB xSetS) ,made ,now)))
					(parts `(xInjD ,item hR ,with xSetS ,back)) (head `(xInjD hF (xSetP hE hX) xSetS (xSetP xSetS xSetS) (Lsyl anl ,parts))) (words `(xInjD hE hX xSetS xSetS (Lsyl anr ,head)))
					(off `(mpbird (Lsyl blt_recordOffC (iand (iand (iand (Lsyl anr ,(place 'hB 'xSetS made now)) (Lsyl anl ,head)) ,words) (Lsyl anr ,parts)))
						(iand (Lsyl blt_comesAllAt (Lsyl (!! blt_allHad z) (iand (Lsyl (!! blt_comesAllIn z) ,(on 'anl 'anr 'anl)) ,(on 'anr 'anl 'anl)))) ,(on 'anr 'anl 'anr)))))
				(named `(Lmpd (Lsyl (ax_mp blt_comesMono (!! sx_indInv y i z)) anl) (!! opsElim y (impd (exp (!! opsElim i (exp
					(Lmpd (Lsyl (bi1i blt_comesAt) ,(on 'anr 'anr)) (eord
						(exp (sylc absurd (La1i (xPairNe ,item)) (Lsyl anr (xInjD ,here ,rest (xSetP hB hZ) ,(num 0) ,(is 'anr)))))
						(eord
							,(elim '(q f e x r) `(exp (Lsyl (iand (iand anl (La1i (iani hB (iani blm_addSet hR)))) anr) ,off)))
							,(elim '(p q f e x r) `(exp (sylc absurd ,(on 'anr 'anl 'anr 'anl 'anl 'anr)
								(Lsyl blt_onePush (iand ,(on 'anr 'anl 'anr 'anl 'anl 'anl) (opsSym (Lsyl anl ,(place 'blm_addSet 'xSetS made now))))))))))))))))))))

		# --No item is behind the end of the input
		(define ended #"E. a E. q E. o (Y = pr (pr a q) o /\ (pNat Z /\ pNat q -> ~ paLT Z q))")
		(def F local blt_ended ((Z Y class) (dummy a q o set)) wff ended)
		(theorem F blt_endedOut ((Z Y class) (bound a q o set)) (str "blt_ended Z Y -> " ended) 'Lid)
		(theorem F blt_endedC ((Z X Y class)) "X = Y -> (blt_ended Z X <-> blt_ended Z Y)" (proof (by congr)))
		(define (until eq) `(imeqd (aneqd (La1i Lbiid) (Lsyl bNatCong ,eq)) (noteqd ,(congr 'congr_paLT same eq))))
		(theorem F blt_endedS ((Z A Q R class) (bound a q o set)) #"(pNat Z /\ pNat Q -> ~ paLT Z Q) /\ ((a = A /\ q = Q) /\ o = R) -> blt_ended Z (pr (pr A Q) R)"
			(ex '(a q o) `(iand (opsSym (sylc xPairEq (sylc xPairEq ,(on 'anr 'anl 'anl) ,(on 'anr 'anl 'anr)) ,(on 'anr 'anr))) (mpbird ,(until (on 'anr 'anl 'anr)) anl))))
		(theorem F blt_endedPut ((Z A Q R class)) #"(pNat Z /\ pNat Q -> ~ paLT Z Q) /\ (xSet A /\ (xSet Q /\ xSet R)) -> blt_ended Z (pr (pr A Q) R)"
			(named `(!! opsUse a ,(on 'anr 'anl) (!! opsUse q (Lsyl ,(on 'anr 'anr 'anl) anl) (!! opsUse o (Lsyl ,(on 'anr 'anr 'anr) ,(up 2))
				(Lsyl (!! blt_endedS a q o) (iand (Lsyl anl ,(up 3)) (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)))))))))
		(theorem F blt_endedAs ((Z A Q R class) (hA "xSet A") (hQ "xSet Q") (hR "xSet R")) #"blt_ended Z (pr (pr A Q) R) -> pNat Z /\ pNat Q -> ~ paLT Z Q"
			(named `(Lmpd (!! blt_endedOut a q o) ,(elim '(a q o) `(exp (mpbird
				,(until `(Lsyl anr (xInjD hA hQ xSetS xSetS (Lsyl anl (xInjD (xSetP hA hQ) hR (xSetP xSetS xSetS) xSetS ,(on 'anr 'anl))))))
				,(on 'anr 'anr)))))))
		(define size (number-text (offset "blc_size_record")))
		(theorem F blt_beforeNext ((Z Q E class)) (str #"((pNat Q /\ pNat E) /\ pNat Z) /\ ~ paLT Z (pAdd (pAdd Q " size ") (pMul u8 E)) -> ~ paLT Z Q") (proof (by lia :cert ((0 1)))))
		(theorem F blt_nextNat ((Q E class)) (str #"pNat Q /\ pNat E -> pNat " (behind "Q" "E")) `(sylc pAddNat (sylc pAddNat anl (La1i ,(bkM-nat (offset "blc_size_record")))) (sylc pMulNat (La1i ,(bkM-nat 8)) anr)))
		(theorem F blt_recordCount ((M U Q F E X class)) "blt_record M U Q F E X -> pNat E" (named (fst (snd `(Lsyl blm_loadBits ,(on 'anl 'anl 'anl))))))
		(define all-ended "{u | blt_ended Z u}")
		(theorem F blt_endedStep ((M T U B Z Dp class) (i y set) (bound z u o p q f e x r set) (hB "xSet B") (hZ "xSet Z"))
			(str "A. z (z es. i -> z ec. " all-ended #") /\ iterEdge i y (blt_comesRule M T U B Z Dp) -> blt_ended Z y")
			(let ((had `(Lsyl (!! sx_abE u o blt_endedC) (Lsyl (!! blt_allHad z) (iand ,(on 'anl 'anl) ,(on 'anr 'anl 'anl))))) (made-as (λ (p) `(mpbird (Lsyl blt_endedC ,(on 'anr 'anr)) ,p))))
				`(Lmpd (Lsyl (bi1i blt_comesAt) anr) (eord
					(exp (mpbird (Lsyl blt_endedC anr) (Lsyl blt_endedPut (iand (La1i (Lsyl ordIrrefl anl)) (La1i (iani hB (iani hZ ,(num 0))))))))
					(eord
						,(elim '(q f e x r) `(exp ,(made-as `(Lsyl blt_endedPut (iand
							(exp (Lsyl blt_beforeNext (iand (iand (iand anrr (Lsyl blt_recordCount ,(on 'anl 'anr 'anl 'anr 'anr))) anrl)
								(Lmpd (iand anrl (Lsyl blt_nextNat (iand anrr (Lsyl blt_recordCount ,(on 'anl 'anr 'anl 'anr 'anr))))) (Lsyl (blt_endedAs hB blm_addSet xSetS) (Lsyl ,had anl))))))
							(La1i (iani hB (iani xSetS ,made))))))))
						,(elim '(p q f e x r) `(exp ,(made-as `(Lsyl blt_endedPut (iand (Lsyl (blt_endedAs xSetS xSetS xSetS) ,had) (La1i (iani blm_addSet (iani xSetS ,made)))))))))))))
		(theorem F blt_comesEnd ((M T U B Z Dp P Q R class) (hB "xSet B") (hZ "xSet Z") (hP "xSet P") (hQ "xSet Q") (hR "xSet R")) #"blt_comes M T U B Z Dp P Q R -> pNat Z /\ pNat Q -> ~ paLT Z Q"
			(named `(Lsyl (blt_endedAs hP hQ hR) (Lsyl (!! sx_abE u o blt_endedC) (Lsyl (!! sx_indInd2 i y z (exp (Lsyl (bi2i (!! mBeta u (Lsyl blt_endedC (bi2i mSetEq)))) (!! blt_endedStep z u o p q f e x r hB hZ)))) anl)))))
		(theorem F pub blt_recordRoom ((M T U B Z Dp Q F E X R class) (hB "xSet B") (hZ "xSet Z") (hQ "xSet Q") (hF "xSet F") (hE "xSet E") (hX "xSet X") (hR "xSet R"))
			(str #"(pNat Z /\ pNat Q) /\ blt_comes M T U B Z Dp B Q (pr (blt_with F E X) R) -> ~ paLT Z " (behind "Q" "E"))
			(let ((off '(Lsyl (blt_comesRecord hB hZ hQ hF hE hX hR) anr)))
				`(Lmpd (iand ,(on 'anl 'anl) (Lsyl blt_nextNat (iand ,(on 'anl 'anr) (Lsyl blt_recordCount ,(pth off 'anr 'anr))))) (Lsyl (blt_comesEnd hB hZ hB blm_addSet hR) (Lsyl anl ,off)))))
))
