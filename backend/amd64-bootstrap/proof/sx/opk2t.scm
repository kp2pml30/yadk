# What the fits and the typing of an op of 2 operands give: names below 4096, the width at 64 or below it, the type of an operand
(define-library (backend amd64-bootstrap proof sx opk2t)
	(import (owl toplevel)
		(core file)
		(only (backend amd64-bootstrap proof sx lits) lit num nat suc)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend amd64-bootstrap proof sx opkl) F) backend/amd64-bootstrap/proof/sx/opkl:)
		(prefix (only (backend amd64-bootstrap proof sx fop) F) backend/amd64-bootstrap/proof/sx/fop:)
		(prefix (only (backend amd64-bootstrap proof sx tyof) F) backend/amd64-bootstrap/proof/sx/tyof:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/opk2t"))
		(import-unit F backend/amd64-bootstrap/proof/sx/opkl:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/fop:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/tyof:F)
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym p) `(Lsyl Teqcom ,p))
		(define refl '(La1i mEqId))
		(define (h k n) (cond ((= n 1) 'Lid) ((= k n) 'anr) (else `(Lsyl ,(h k (- n 1)) anl))))
		(define (exps n p) (if (<= n 1) p `(exp ,(exps (- n 1) p))))
		(define (lift k p) (if (= k 0) p `(Lsyl ,(lift (- k 1) p) anl)))
		(define (mp* f . ps) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'Lsyl f (car ps)) (cdr ps)))
		(define (s . xs) (apply string-append xs))
		(define (isn n) `(La1i ,(sxb-isnat n)))
		(define (mset p) `(Lsyl (bi2i mSetEq) ,p))
		# a name that fits is below 4096
		(theorem F local abs_ntNm ((Y class)) #"sx_isNat Y -> ab_name Y = sx_True -> paLT (natv Y) u1000"
			(exps 2 `(mpbid (Lsyl ordLtCongR ,(sxb-natv 4096)) (mpbid (sylc sxa_ltV ,(h 1 2) ,(isn 4096)) ,(h 2 2)))))
		(theorem F local abs_ntLtS ((A B class)) #"pNat A -> pNat B -> paLT A (ms B) -> paLT A B \/ A = B"
			'(exp @ exp @ Lmpd (sylc ordSuccBound anll anr) @ eord
				(exp @ orrd @ mpbid (sylc pPeano2 an3l anllr) anr) (exp @ orld @ ordSuccDown an3l anllr anr)))
		(define n64 `(La1i ,(nat 64)))
		(define ne-t `(La1i (mt Teqcom sxa_neTF)))
		# the width, 64 bits or fewer
		(theorem F local abs_ntLo ((N class)) #"sx_isNat N -> nat_lt N (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))) = sx_True -> paLT (natv N) u40"
			(exps 2 `(mpbid (Lsyl ordLtCongR ,(sxb-natv 64)) (mpbid (sylc sxa_ltV ,(h 1 2) ,(isn 64)) ,(h 2 2)))))
		(theorem F local abs_ntNotLt ((N class)) #"sx_isNat N -> nat_lt N (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))) = sx_False -> ~ paLT (natv N) u40"
			(exps 2 `(mtbird (Lsyl ordLtCongR ,(sym (sxb-natv 64)))
				(mtbird (Lsyl bicom (sylc sxa_ltV ,(h 1 2) ,(isn 64))) (mtbird (Lsyl Teqeq1 ,(h 2 2)) ,ne-t)))))
		(theorem F local abs_ntEq64 ((N class))
			#"sx_isNat N -> paLT (natv N) (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))) -> nat_lt N (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))) = sx_False -> natv N = u40"
			(lets ((notlt `(Lsyl abs_ntNotLt ,(h 1 3)))
					(nl (mp* 'abs_ntNotLt (h 1 3) (h 3 3)))
					
					(cases (mp* 'abs_ntLtS `(Lsyl natvNat ,(h 1 3)) n64 `(mpbid (Lsyl ordLtCongR ,(sym `(La1i ,(suc 64)))) ,(h 2 3)))))
				(exps 3 `(Lmpd ,cases (eord (exp (sylc absurd (Lsyl ,nl anl) anr)) (exp anr))))))
		# the facts of the fits of add and sub, and of eq and ltu
		(theorem F local abs_ntFit ((N Y Z G class))
			#"sx_isNat N -> sx_isNat Y -> sx_isNat Z -> sx_isList sxt_Bind G -> bool_and (ab_as N G Y) (bool_and (ab_name Y) (ab_name Z)) = sx_True -> ab_as N G Y = sx_True /\ (paLT (natv Y) u1000 /\ paLT (natv Z) u1000)"
			(lets ((b1 (mp* 'abs_boolT (mp* 'ab_asTy (h 1 5) (h 4 5) (h 2 5)) (h 5 5)))
					(b2 (mp* 'abs_boolT `(Lsyl ab_nameTy ,(h 2 5)) `(Lsyl anr ,b1))))
				(exps 5 `(iand (Lsyl anl ,b1) (iand ,(mp* 'abs_ntNm (h 2 5) `(Lsyl anl ,b2)) ,(mp* 'abs_ntNm (h 3 5) `(Lsyl anr ,b2)))))))
		(theorem F local abs_ntFit2 ((Y Z class))
			#"sx_isNat Y -> sx_isNat Z -> bool_and (ab_name Y) (ab_name Z) = sx_True -> paLT (natv Y) u1000 /\ paLT (natv Z) u1000"
			(lets ((b (mp* 'abs_boolT `(Lsyl ab_nameTy ,(h 1 3)) (h 3 3))))
				(exps 3 `(iand ,(mp* 'abs_ntNm (h 1 3) `(Lsyl anl ,b)) ,(mp* 'abs_ntNm (h 2 3) `(Lsyl anr ,b))))))
		# a name has the type that its width says
		(theorem F local abs_ntExl ((bound x set) (G Q wff) (P (wff x)) (h #"G -> P -> Q")) #"G -> E. x P -> Q"
			'(exp (Lsyl (!! eex x Lid) (Lmpd anr (Lsyl (!! eximd x h) anl)))))
		(define (ty-phi x) (s "((sx_isNat " x " /\\ ab_has E " x " = sx_True) /\\ (I = natv " x " /\\ W = sxd_ty (ab_tlook E " x ")))"))
		(theorem F local abs_ntTyCg ((E I W UU VV class)) (s "UU = VV -> (" (ty-phi "UU") " <-> " (ty-phi "VV") ")") '(:steps (by congr)))
		(theorem F local abs_ntPrCg ((I V T i w class)) #"i = I /\ w = V -> (pr i w e. T <-> pr I V e. T)" '(:steps (by congr)))
		(theorem F local abs_ntBvCg ((A B class)) #"A = B -> sx_bBv A = sx_bBv B" '(:steps (by congr)))
		(theorem F local abs_ntTy ((E Y N class) (i w set) (bound x set))
			#"sx_isNat Y -> sx_isNat N -> ab_has E Y = sx_True -> ab_tlook E Y = sx_bBv N -> i = natv Y -> w = yb_bv (natv N) -> pr i w e. abs_tyOf E"
			(lets ((wEq (tr (h 6 6) (sym (tr `(Lsyl abs_tyCg2 ,(h 4 6)) `(Lsyl sxd_tyBv ,(h 2 6))))))
					(q `(iand (iand ,(h 1 6) ,(h 3 6)) (iand ,(h 5 6) ,wEq)))
					(ex (mp* '(!! abs_klExI x abs_ntTyCg) `(Lsyl sx_indSet ,(h 1 6)) q)))
				(exps 6 `(Lsyl (bi2i (!! abs_tyAt x)) ,ex))))
		(theorem F local abs_ntTyC ((E Y N class))
			#"sx_isNat Y -> sx_isNat N -> ab_has E Y = sx_True -> ab_tlook E Y = sx_bBv N -> pr (natv Y) (yb_bv (natv N)) e. abs_tyOf E"
			(lets ((hs (map (λ (k) (lift 2 (h k 4))) '(1 2 3 4)))
					(pi '(Lsyl anr anl)) (pw 'anr)
					(pr (apply mp* (cons '(!! abs_ntTy x) (append hs (list pi pw))))))
				(exps 4 `(Lmpd (La1i sxd_natvSet) (!! abs_ntExl i1 (exp (Lmpd (La1i (ax_mp sxd_natvSet (ax_mp rec_mzSet sxd_prSet))) (!! abs_ntExl w1 (exp (mpbid (Lsyl abs_ntPrCg (iand ,pi ,pw)) ,pr))))))))))
		(define (bd y) (s "(sx_isNat " y " -> paLT mz (natv (ab_width G " y ")) -> (ab_has E " y " = sx_True /\\ ab_tlook E " y " = sx_bBv (ab_width G " y ")))"))
		(theorem F local abs_ntWtCg ((G E X Z class)) (s "X = Z -> (" (bd "X") " <-> " (bd "Z") ")") '(:steps (by congr)))
		(theorem F local abs_ntWtI ((G E Y class) (bound a set))
			(s "ws_isSet Y -> A. a " (bd "a") " -> " (bd "Y"))
			(lets ((inst `(!! get a (exp (mpbid (Lsyl abs_ntWtCg ,(mset 'anl)) anr)))))
				`(exp (Lmpd anl (!! abs_ntExl a2 (exp (mpbid (Lsyl abs_ntWtCg anr) (Lsyl ,inst (Lsyl anr anl)))))))))
		# the type of the operand of add and sub, from its width and the types of the names of that width
		(theorem F pub abs_ntArg ((N Y G E class) (bound y set))
			(s "sx_isNat N -> sx_isNat Y -> sx_isList sxt_Bind G -> ab_as N G Y = sx_True -> A. y " (bd "y") " -> pr (natv Y) (yb_bv (natv N)) e. abs_tyOf E")
			(lets ((as (mp* 'abs_asT (h 1 5) (h 3 5) (h 2 5) (h 4 5)))
					(eqW `(Lsyl anr ,as)) (pos `(Lsyl anl (Lsyl anl ,as)))
					(inst (mp* 'abs_ntWtI `(Lsyl sx_indSet ,(h 2 5)) (h 5 5)))
					(pos2 `(mpbid (Lsyl ordLtCongR (Lsyl natvEq ,eqW)) ,pos))
					(r `(Lmpd ,pos2 (Lmpd ,(h 2 5) ,inst)))
					(look (tr `(Lsyl anr ,r) `(Lsyl abs_ntBvCg ,(sym eqW)))))
				(exps 5 (mp* 'abs_ntTyC (h 2 5) (h 1 5) `(Lsyl anl ,r) look))))
		(theorem F local abs_ntAsym ((A B class)) #"pNat A -> paLT B A -> ~ paLT A B"
			(exps 2 `(mtd (Lsyl ordIrrefl ,(h 1 2)) (exp ,(mp* 'ordTrans `(Lsyl ,(h 1 2) anl) 'anr `(Lsyl ,(h 2 2) anl))))))
	))
