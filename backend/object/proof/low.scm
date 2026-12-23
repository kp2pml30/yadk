# The lowered types of a list of types, as the machines have them
(define-library (backend object proof low)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend object proof tac)
		(prefix (only (backend object proof eqs) F) backend/object/proof/eqs:)
		(prefix (only (backend object proof types) F) backend/object/proof/types:)
		(prefix (only (bootstrap sx-compiler decode bridge) F) bootstrap/sx-compiler/decode/bridge:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/low"))
		(import-unit F backend/object/proof/eqs:F)
		(import-unit F backend/object/proof/types:F)
		(import-unit F bootstrap/sx-compiler/decode/bridge:F)
		(define V 'xSetS)
		(define n64 "(sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))")

		(def F obl_sig ((S class)) class (string-append "sx_Cons (sx_bBv " n64 ") (sx_Cons (sx_bBv " n64 ") (ol_types S))"))
		(theorem F congr_obl_sig ((A1 B1 class)) #"A1 = B1 -> obl_sig A1 = obl_sig B1"
			`(sylc sx_Cons_eq ,same (sylc sx_Cons_eq ,same ol_typesEq)))
		(theorem F congr_sxd_ty ((A1 B1 class)) #"A1 = B1 -> sxd_ty A1 = sxd_ty B1" 'sxb_trEq)
		(def F obl_low ((T U class) (dummy n t set)) wff
			#"(E. n (T = yb_bv n /\ U = yb_bv n) \/ (T = yo_any /\ U = yb_bv u40)) \/ E. t (sx_isList__OTy t /\ (T = yb_code (sxd_from1 (yod_ty t)) /\ U = yb_code (sxd_from1 (sxd_ty (obl_sig t)))))")

		# T has 1 lowered type: a row for each form of T with U, over the forms of T with W, which are Q in (P /\ low) /\ Q
		(define from-set '(ax_mp sxd_trSet sxd_from1Set))
		(define bv (cons 0 V))
		(define any-ty (cons 2 (num 0)))
		(define code (cons 1 from-set))
		(define tp (pth 'anl 'anl 'anl))
		(define tp2 (pth 'anl 'anl 'anr 'anl))
		(define tq (pth 'anr 'anl))
		(define tq2 (pth 'anr 'anr 'anl))
		(define (clash a b p q)
			`(sylc absurd (La1i (obl_tagNe ,(num (car a)) ,(cdr a) ,(num (car b)) ,(cdr b) ,(ne (car a) (car b)))) (mEqTrd (opsSym ,p) ,q)))
		(define (row at-bv at-any at-code)
			`(exp (Lmpd anr (eord (eord (!! opsElim m (exp ,at-bv)) (exp ,at-any)) (!! opsElim s (exp ,at-code))))))
		(theorem F obl_lowBv ((T U W class) (n set)) #"T = yb_bv n /\ U = yb_bv n -> obl_low T W -> U = W"
			(row `(mEqTrd ,(pth 'anl 'anl 'anr) (mEqTrd (opsSym ,tp) (mEqTrd ,tq (opsSym ,(pth 'anr 'anr))))) (clash bv any-ty tp tq) (clash bv code tp tq2)))
		(theorem F obl_lowAny ((T U W class)) #"T = yo_any /\ U = yb_bv u40 -> obl_low T W -> U = W"
			(row (clash any-ty bv tp tq) `(mEqTrd ,(pth 'anl 'anl 'anr) (opsSym ,(pth 'anr 'anr))) (clash any-ty code tp tq2)))
		(theorem F obl_lowCode ((T U W class) (t set))
			#"sx_isList__OTy t /\ (T = yb_code (sxd_from1 (yod_ty t)) /\ U = yb_code (sxd_from1 (sxd_ty (obl_sig t)))) -> obl_low T W -> U = W"
			(row (clash code bv tp2 tq) (clash code any-ty tp2 tq)
				`(mEqTrd ,(pth 'anl 'anl 'anr 'anr) (mEqTrd (Lsyl (sylc xPairEq ,same (Lsyl sxd_from1Eq (Lsyl congr_sxd_ty (Lsyl congr_obl_sig (Lsyl obl_tysInj Lid)))))
					(iand (iand ,(pth 'anl 'anl 'anl) ,(pth 'anr 'anl))
						(Lsyl obl_sameFrom (Lsyl obl_sameEq ,(snd `(xInjD ,(num 1) ,from-set ,(num 1) ,from-set (mEqTrd (opsSym ,tp2) ,tq2)))))))
					(opsSym ,(pth 'anr 'anr 'anr))))))
		(theorem F pub obl_lowFun ((T U V class)) #"obl_low T U /\ obl_low T V -> U = V"
			'(Lmpd anr (Lsyl (eor (eor (!! eex n obl_lowBv) obl_lowAny) (!! eex t obl_lowCode)) anl)))

		(def F obl_lows ((M N class) (dummy i t u set)) wff
			#"A. i A. t (pr i t e. M -> E. u (obl_low t u /\ pr i u e. N)) /\ A. i A. u (pr i u e. N -> E. t (obl_low t u /\ pr i t e. M))")
		(define F (congr-lemmas F '((obl_low 2 #t) (obl_lows 2 #t))))
		(theorem F congr_sxd_from1 ((A1 B1 class)) #"A1 = B1 -> sxd_from1 A1 = sxd_from1 B1" 'sxd_from1Eq)
		(theorem F pub obl_lowBvI ((N class) (h #"xSet N")) #"obl_low (yb_bv N) (yb_bv N)"
			(named `(ax_mp tru (orld (orld ,(put-names '() '((n h)) (λ (lf eq) (lf '(and (= (yb_bv N) (yb_bv n)) (= (yb_bv N) (yb_bv n))) `(iand ,same ,same)))))))))
		(theorem F obl_lowAnyAt ((bound n t set))
			#"(E. n (yo_any = yb_bv n /\ yb_bv u40 = yb_bv n) \/ (yo_any = yo_any /\ yb_bv u40 = yb_bv u40)) \/ E. t (sx_isList__OTy t /\ (yo_any = yb_code (sxd_from1 (yod_ty t)) /\ yb_bv u40 = yb_code (sxd_from1 (sxd_ty (obl_sig t)))))"
			`(ax_mp tru (orld (orrd (iand ,same ,same)))))
		(theorem F pub obl_lowAnyI () #"obl_low yo_any (yb_bv u40)" '(!! obl_lowAnyAt n t))
		(theorem F pub obl_lowCodeI ((s set)) #"sx_isList__OTy s -> obl_low (yb_code (sxd_from1 (yod_ty s))) (yb_code (sxd_from1 (sxd_ty (obl_sig s))))"
			(named `(orrd ,(put-names '() `((t ,V)) (λ (lf eq)
				(lf '(and (sx_isList__OTy t) (and (= (yb_code (sxd_from1 (yod_ty s))) (yb_code (sxd_from1 (yod_ty t))))
					(= (yb_code (sxd_from1 (sxd_ty (obl_sig s)))) (yb_code (sxd_from1 (sxd_ty (obl_sig t)))))))
					`(iand Lid (iand ,same ,same))))))))
		(theorem F obl_lowsNil ()#"T. -> obl_lows mz mz"
			(let ((half (λ (x) `(!! iald i (!! iald ,x (exp (Lsyl xNone (iand ,same anr))))))))
				`(iand ,(half 't) ,(half 'u))))
		# 1 more type in front, 1 direction: from the name X in a map to Y in the other, which is the set HY at 0; HALF of the
		# hypothesis is for the rest, and LOW gives obl_low from what X and Y are
		(define (lows-half x y hy half low)
			`(!! iald i (!! iald ,x (exp (Lmpd (Lsyl (bi1i (!! sxd_consAt j)) anr) (eord
				(exp (!! xPut ,y ,hy (iand
					(mpbird (Lsyl congr_obl_low ,(low (pth 'anl 'anr 'anr) 'anr)) ,(pth 'anl 'anl 'anl 'anl))
					(mpbird (Lsyl obl_consZero ,(pth 'anl 'anr 'anl)) anr))))
				(!! opsElim j (exp (Lmpd (Lmpd anrr (Lsyl (!! eal ,x) (Lsyl (!! eal j) ,(pth 'anl 'anl 'anr half))))
					(!! eximd ,y (exp (iand anrl (mpbird (Lsyl obl_consUp ,(pth 'anl 'anr 'anl)) anrr)))))))))))))
		(theorem F obl_lowsCons ((V W M N class) (hV #"xSet V") (hW #"xSet W"))
			#"obl_low V W /\ obl_lows M N -> obl_lows (sxd_cons V M) (sxd_cons W N)"
			`(iand ,(lows-half 't 'u 'hW 'anl (λ (x y) `(iand ,x ,y))) ,(lows-half 'u 't 'hV 'anr (λ (x y) `(iand ,y ,x)))))

		# 1 more type in the source list, whose lowered type B the equations of the lowering give
		(define ty-set 'sxd_trSet)
		(theorem F obl_typesStep ((H R B class))
			#"((sx_isOTy H /\ sx_isList__OTy R) /\ (sx_isBTy B /\ sx_isList__BTy (ol_types R))) /\ ((ol_types (sx_Cons H R) = sx_Cons B (ol_types R) /\ obl_low (yod_ty H) (sxd_ty B)) /\ obl_lows (yod_ty R) (sxd_ty (ol_types R))) -> obl_lows (yod_ty (sx_Cons H R)) (sxd_ty (ol_types (sx_Cons H R)))"
			`(mpbird (Lsyl congr_obl_lows (iand (Lsyl (imp yod_tyCons) anll) (mEqTrd (Lsyl congr_sxd_ty ,(pth 'anr 'anl 'anl)) (Lsyl (imp sxd_tyCons) anlr))))
				(Lsyl (obl_lowsCons ,ty-set ,ty-set) (iand ,(pth 'anr 'anl 'anr) anrr))))
		(define list-ty '(Lsyl sx_isList__BTyMem (Lsyl ol_typesTy (Lsyl sx_isList__OTyInst anlr))))
		(theorem F obl_isTy64 () (string-append "sx_isBTy (sx_bBv " n64 ")") `(ax_mp ,(sxb-isnat 64) sx_isBTy_bBv))
		(theorem F obl_ty64 () (string-append "sxd_ty (sx_bBv " n64 ") = yb_bv u40")
			`(ax_mp tru (mEqTrd (La1i (ax_mp ,(sxb-isnat 64) sxd_tyBv)) (Lsyl congr_yb_bv ,(sxb-natv 64)))))
		(theorem F obl_sigTy ((S class)) #"sx_isList__OTy S -> sx_isList__BTy (obl_sig S)"
			'(sylc sx_isList__BTy_Cons (La1i obl_isTy64) (sylc sx_isList__BTy_Cons (La1i obl_isTy64) (Lsyl sx_isList__BTyMem (Lsyl ol_typesTy sx_isList__OTyInst)))))
		# a type H in front of R: B is the lowered type, EV the equation of the lowering, EVS those of the 2 decoders for H and B
		(define (front ty b-ty ev evs low)
			`(Lsyl obl_typesStep (iand (iand (iand ,ty anlr) (iand ,b-ty ,list-ty))
				(iand (iand (Lsyl ,ev (Lsyl sx_isList__OTyInst (sylc sx_isList__OTy_Cons ,ty anlr))) (mpbird (Lsyl congr_obl_low ,evs) ,low)) anr))))
		(define (stepOf h) (string-append "/\\ sx_isList__OTy R) /\\ obl_lows (yod_ty R) (sxd_ty (ol_types R)) -> obl_lows (yod_ty (sx_Cons " h " R)) (sxd_ty (ol_types (sx_Cons " h " R)))"))
		(theorem F obl_frontBv ((N R class)) (string-append "(sx_isNat N " (stepOf "(sx_oBv N)"))
			(front '(Lsyl sx_isOTy_oBv anll) '(Lsyl sx_isBTy_bBv anll) 'obq_typesBv '(iand (Lsyl yod_tyBv anll) (Lsyl sxd_tyBv anll)) '(La1i (obl_lowBvI sxd_natvSet))))
		(theorem F obl_frontAny ((R class)) (string-append "(T. " (stepOf "sx_oAny"))
			(front '(La1i sx_isOTy_oAny) '(La1i obl_isTy64) 'obq_typesAny '(iand (La1i yod_tyAny) (La1i obl_ty64)) '(La1i obl_lowAnyI)))
		(theorem F obl_frontCode ((s set) (R class)) (string-append "(sx_isList__OTy s " (stepOf "(sx_oCodeOf s)"))
			(front '(Lsyl sx_isOTy_oCodeOf anll) '(Lsyl sx_isBTy_bCodeOf (Lsyl obl_sigTy anll)) 'obq_typesCodeOf
				'(iand (Lsyl yod_tyCodeOf anll) (Lsyl sxd_tyCodeOf (Lsyl obl_sigTy anll))) '(Lsyl obl_lowCodeI anll)))
		(theorem F obl_typesCons ((bound a s set) (R class))
			#"(sx_isOTy a /\ sx_isList__OTy R) /\ obl_lows (yod_ty R) (sxd_ty (ol_types R)) -> obl_lows (yod_ty (sx_Cons a R)) (sxd_ty (ol_types (sx_Cons a R)))"
			(let* ((is (λ (e p) `(Lmpd (iand (iand ,p (Lsyl anlr anl)) (Lsyl anr anl)) (La1i ,e))))
					(to (λ (h p) `(mpbird (Lsyl congr_obl_lows (iand (Lsyl congr_yod_ty (sylc sx_Cons_eq ,h ,same)) (Lsyl congr_sxd_ty (Lsyl ol_typesEq (sylc sx_Cons_eq ,h ,same))))) ,p))))
				`(Lmpd (Lsyl (!! obl_tyCases s) anll) (eord (eord
					(exp ,(to 'anr (is 'obl_frontAny '(La1i tru))))
					(!! opsElim s (exp ,(to 'anrr (is 'obl_frontBv 'anrl))))) (!! opsElim s (exp ,(to 'anrr (is 'obl_frontCode 'anrl))))))))
		(def F local obl_typesOk ((X class)) wff #"obl_lows (yod_ty X) (sxd_ty (ol_types X))")
		(theorem F congr_ol_types ((A1 B1 class)) #"A1 = B1 -> ol_types A1 = ol_types B1" 'ol_typesEq)
		(define F (congr-lemmas F '((obl_typesOk 1 #t))))
		(theorem F obl_typesOkNil () #"obl_typesOk sx_Nil"
			'(ax_mp tru (mpbird (Lsyl congr_obl_lows (iand (La1i yod_tyNil)
				(mEqTrd (Lsyl congr_sxd_ty (La1i (ax_mp sx_isList_Nil obq_typesNil))) (La1i sxd_tyNil)))) obl_lowsNil)))
		(theorem F pub obl_typesLow ((S class)) #"sx_isList sxt_OTy S -> obl_lows (yod_ty S) (sxd_ty (ol_types S))"
			'(Lsyl (!! sx_abE w v congr_obl_typesOk) (!! sx_isListInd x l
				(ax_mp obl_typesOkNil (ax_mp sx_Nil_set (!! sx_abI w v congr_obl_typesOk)))
				(exp (exp (sylc (!! sx_abI w v congr_obl_typesOk)(La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set)))
					(Lsyl (!! obl_typesCons x s) (iand (iand (Lsyl sx_isOTy_elE (Lsyl sx_elOf anll)) (Lsyl sx_isList__OTyMem anlr))
						(Lsyl (!! sx_abE w v congr_obl_typesOk) (Lsyl sx_elOf anr))))))))))))
