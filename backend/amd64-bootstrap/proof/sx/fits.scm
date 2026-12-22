# `ab_fits` at each form of body, `ab_fits_all` and `ab_names` at a list, and what a test of them that holds gives
(define-library (backend amd64-bootstrap proof sx fits)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(prefix (only (backend amd64-bootstrap proof export image) F) backend/amd64-bootstrap/proof/export/image:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/fits"))
		(import-unit F backend/amd64-bootstrap/proof/export/image:F)
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym p) `(Lsyl Teqcom ,p))
		(define refl '(La1i mEqId))
		(define (snds k p) (if (= k 0) p `(Lsyl ws_sndEq ,(snds (- k 1) p))))
		(define (ne a b) `(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne a b))))
		(define (head-is p) `(mEqTrd (Lsyl sx_headEq ,p) (La1i sx_headNode)))
		# anything, from G -> sx_False = sx_True
		(define (false-true p)
			`(Lmpd ,(tr (sym '(La1i sx_headNode)) `(Lsyl sx_headEq ,p) '(La1i sx_headNode)) (La1i (ax_mp ,(sx-sym-ne 'False 'True) absurd))))
		(theorem F pub abs_ifT ((p wff) (A class)) #"ws_if p A sx_False = sx_True -> p /\ A = sx_True"
			`(casesd (exp (iand anr ,(tr (sym '(Lsyl ws_ifT anr)) 'anl)))
				(exp ,(false-true (tr (sym '(Lsyl ws_ifF anr)) 'anl)))))
		(theorem F pub abs_boolT ((A B class)) #"sx_isBool A -> bool_and A B = sx_True -> A = sx_True /\ B = sx_True"
			`(exp (Lmpd (Lsyl sx_isBoolInv anl)
				(eord (exp (iand anr ,(tr (sym `(Lsyl ws_ifT ,(head-is 'anr))) '(Lsyl anr anl))))
					(exp ,(false-true (tr (sym `(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 ,(head-is 'anr)) (La1i ,(sx-sym-ne 'False 'True))))) '(Lsyl anr anl))))))))
		(define fx '(La1i ws_fstPr))
		(define sn '(La1i ws_sndPr))
		# N and E of (ws_pr T (ws_pr N E))
		(define nN '(mEqTrd (Lsyl ws_fstEq (La1i ws_sndPr)) (La1i ws_fstPr)))
		(define eE '(mEqTrd (Lsyl ws_sndEq (La1i ws_sndPr)) (La1i ws_sndPr)))
		(define sz '(mpbird (La1i (ax_mp ws_fstPr sx_sizedEq)) (Lsyl anl anl)))
		(define hd `(Lsyl Teqeq1 (Lsyl sx_headEq ,fx)))
		(define (arg k) `(Lsyl ws_fstEq ,(snds k fx)))
		(define (ifc c a b) `(sxn_syl3 ws_ifEq (Lsyl Teqeq1 ,c) ,a ,b))
		(define (nest hds alts) (if (null? (cdr alts)) (car alts) `(sxn_syl3 ws_ifEq ,hd ,(car alts) ,(nest hds (cdr alts)))))
		(define (fits-eq t n e) `(sxn_syl3 ab_fitsEq ,t ,n ,e))
		(define (let-env x f e) `(sylc sx_Cons_eq (sylc sx_bind_eq ,x (sylc ab_tyEq ,f ,e)) ,e))
		(theorem F local abs_fitsStep ((T N E class))
			#"sx_sized T -> ws_isSet T -> ws_isSet N -> ws_isSet E -> ab_fits T N E = ws_if (sx_head T = sym_bLet) (ws_if (bool_and (ab_name (sx_arg1 T)) (ab_fits_op (sx_arg2 T) N E) = sx_True) (ab_fits (sx_arg3 T) N (sx_Cons (sx_bind (sx_arg1 T) (ab_ty (sx_arg2 T) E)) E)) sx_False) (ws_if (sx_head T = sym_bDo) (ws_if (ab_fits_op (sx_arg1 T) N E = sx_True) (ab_fits (sx_arg2 T) N E) sx_False) (ws_if (sx_head T = sym_bBranch) (ws_if (ab_name (sx_arg1 T) = sx_True) (ab_fits__1 (ab_fits (sx_arg2 T) N E) (ab_fits (sx_arg3 T) N E)) sx_False) (ws_if (sx_head T = sym_bJump) (bool_and (nat_lt (sx_arg1 T) N) (ab_args (sx_arg2 T))) (ws_if (sx_head T = sym_bJumpInd) (bool_and (ab_name (sx_arg1 T)) (ab_args (sx_arg2 T))) (ab_name (sx_arg1 T))))))"
			(lets ((rc (λ (a e) (tr '(La1i ab_fits__rc_app) (fits-eq a nN e))))
					(szT '(mpbird (La1i (ax_mp ws_fstPr sx_sizedEq)) (Lsyl anl (Lsyl anl anl)))))
				`(exp (exp (exp ,(tr '(sxn_syl3 ab_fits_eq (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl) anr) `(Lsyl ws_ifT ,szT)
					(nest hd (list
						(ifc `(sylc bool_andEq (Lsyl ab_nameEq ,(arg 1)) (sxn_syl3 ab_fits_opEq ,(arg 2) ,nN ,eE)) (rc (arg 3) (let-env (arg 1) (arg 2) eE)) refl)
						(ifc `(sxn_syl3 ab_fits_opEq ,(arg 1) ,nN ,eE) (rc (arg 2) eE) refl)
						(ifc `(Lsyl ab_nameEq ,(arg 1)) `(sylc ab_fits__1Eq ,(rc (arg 2) eE) ,(rc (arg 3) eE)) refl)
						`(sylc bool_andEq (sylc nat_ltEq ,(arg 1) ,nN) (Lsyl ab_argsEq ,(arg 2)))
						`(sylc bool_andEq (Lsyl ab_nameEq ,(arg 1)) (Lsyl ab_argsEq ,(arg 2)))
						`(Lsyl ab_nameEq ,(arg 1))))))))))
		(define all-heads '(bLet bDo bBranch bJump bJumpInd))
		# ab_fits at a body of form C, under the body's, N's and E's types; then its arguments by NODE
		(define (fits-at c node)
			(lets ((nes (let loop ((hs all-heads) (acc '())) (if (or (null? hs) (eq? (car hs) c)) (reverse acc) (loop (cdr hs) (cons (car hs) acc)))))
					(h1 '(Lsyl anl anl)))
				(trl (append
					(list `(Lmpd (Lsyl sx_indSet anr) (Lmpd (Lsyl sx_indSet (Lsyl anr anl)) (Lmpd (Lsyl sx_indSet ,h1) (Lsyl abs_fitsStep (Lsyl sx_isBTermSized ,h1))))))
					(map (λ (n) `(Lsyl ws_ifF ,(ne c n))) nes)
					(if (eq? c 'bExit) '() '((Lsyl ws_ifT (La1i sx_headNode))))
					(list node)))))
		(define (a k) `(La1i ,(string->symbol (string-append "sx_arg" (number->string k) "Node"))))
		(theorem F pub abs_fitsLet ((X P K N E class))
			#"sx_isBTerm (sx_bLet X P K) -> sx_isNat N -> sx_isList sxt_Bind E -> ab_fits (sx_bLet X P K) N E = ws_if (bool_and (ab_name X) (ab_fits_op P N E) = sx_True) (ab_fits K N (sx_Cons (sx_bind X (ab_ty P E)) E)) sx_False"
			`(exp (exp ,(fits-at 'bLet (ifc `(sylc bool_andEq (Lsyl ab_nameEq ,(a 1)) (sxn_syl3 ab_fits_opEq ,(a 2) ,refl ,refl))
				(fits-eq (a 3) refl (let-env (a 1) (a 2) refl)) refl)))))
		(theorem F pub abs_fitsDo ((P K N E class))
			#"sx_isBTerm (sx_bDo P K) -> sx_isNat N -> sx_isList sxt_Bind E -> ab_fits (sx_bDo P K) N E = ws_if (ab_fits_op P N E = sx_True) (ab_fits K N E) sx_False"
			`(exp (exp ,(fits-at 'bDo (ifc `(sxn_syl3 ab_fits_opEq ,(a 1) ,refl ,refl) (fits-eq (a 2) refl refl) refl)))))
		(theorem F pub abs_fitsBranch ((C U V N E class))
			#"sx_isBTerm (sx_bBranch C U V) -> sx_isNat N -> sx_isList sxt_Bind E -> ab_fits (sx_bBranch C U V) N E = ws_if (ab_name C = sx_True) (ws_if (ab_fits U N E = sx_True) (ab_fits V N E) sx_False) sx_False"
			`(exp (exp ,(fits-at 'bBranch (ifc `(Lsyl ab_nameEq ,(a 1)) `(sylc ab_fits__1Eq ,(fits-eq (a 2) refl refl) ,(fits-eq (a 3) refl refl)) refl)))))
		(theorem F pub abs_fitsJump ((L A N E class))
			#"sx_isBTerm (sx_bJump L A) -> sx_isNat N -> sx_isList sxt_Bind E -> ab_fits (sx_bJump L A) N E = bool_and (nat_lt L N) (ab_args A)"
			`(exp (exp ,(fits-at 'bJump `(sylc bool_andEq (sylc nat_ltEq ,(a 1) ,refl) (Lsyl ab_argsEq ,(a 2)))))))
		(theorem F pub abs_fitsJumpInd ((V A N E class))
			#"sx_isBTerm (sx_bJumpInd V A) -> sx_isNat N -> sx_isList sxt_Bind E -> ab_fits (sx_bJumpInd V A) N E = bool_and (ab_name V) (ab_args A)"
			`(exp (exp ,(fits-at 'bJumpInd `(sylc bool_andEq (Lsyl ab_nameEq ,(a 1)) (Lsyl ab_argsEq ,(a 2)))))))
		(theorem F pub abs_fitsExit ((C N E class))
			#"sx_isBTerm (sx_bExit C) -> sx_isNat N -> sx_isList sxt_Bind E -> ab_fits (sx_bExit C) N E = ab_name C"
			`(exp (exp ,(fits-at 'bExit `(Lsyl ab_nameEq ,(a 1))))))
		(theorem F local abs_fitsAllStep ((B N class))
			#"sx_sized B -> ws_isSet B -> ws_isSet N -> ab_fits_all B N = ws_if (sx_head B = sym_Nil) sx_True (ws_if (ab_fits (sx_arg2 (sx_arg1 B)) N (ab_params (sx_arg1 (sx_arg1 B)) (sx_B1 sx_Z)) = sx_True) (ab_fits_all (sx_arg2 B) N) sx_False)"
			(lets ((a21 `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq ,(arg 1)))))
					(a11 `(Lsyl ws_fstEq (Lsyl ws_sndEq ,(arg 1)))))
				`(exp @ exp ,(tr '(sylc ab_fits_all_eq (Lsyl anr anl) anr) `(Lsyl ws_ifT ,sz)
					`(sxn_syl3 ws_ifEq ,hd ,refl
						,(ifc (fits-eq a21 sn `(sylc ab_paramsEq ,a11 ,refl)) (tr '(La1i ab_fits_all__rc_app) `(sylc ab_fits_allEq ,(arg 2) ,sn)) refl))))))
		(define bl-sized '(ax_mp sxt_BBlockSized sx_isListSized))
		(theorem F pub abs_fitsAllNil ((N class)) #"sx_isNat N -> ab_fits_all sx_Nil N = sx_True"
			(tr `(Lmpd (Lsyl sx_indSet Lid) (Lmpd (La1i sx_Nil_set) (Lsyl abs_fitsAllStep (La1i (ax_mp sx_isList_Nil ,bl-sized)))))
				'(Lsyl ws_ifT (La1i sx_headNode))))
		(theorem F pub abs_fitsAllCons ((Y T R N class))
			#"sx_isList sxt_BBlock (sx_Cons (sx_bBlock Y T) R) -> sx_isNat N -> ab_fits_all (sx_Cons (sx_bBlock Y T) R) N = ws_if (ab_fits T N (ab_params Y (sx_B1 sx_Z)) = sx_True) (ab_fits_all R N) sx_False"
			`(exp ,(tr `(Lmpd (Lsyl sx_indSet anr) (Lmpd (Lsyl sx_indSet anl) (Lsyl abs_fitsAllStep (Lsyl ,bl-sized anl))))
				`(Lsyl ws_ifF ,(ne 'Cons 'Nil))
				(ifc (fits-eq `(mEqTrd (Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (La1i sx_arg1Node)))) (La1i sx_arg2Node)) refl `(sylc ab_paramsEq (mEqTrd (Lsyl ws_fstEq (Lsyl ws_sndEq (La1i sx_arg1Node))) (La1i sx_arg1Node)) ,refl))
					`(sylc ab_fits_allEq (La1i sx_arg2Node) ,refl) refl))))
		(define fx1 '(La1i (ax_mp ws_setSet ws_setSet)))
		(theorem F local abs_namesStep ((X class))
			#"sx_sized X -> ws_isSet X -> ab_names X = ws_if (sx_head X = sym_Nil) sx_True (ws_if (ab_name (sx_arg1 X) = sx_True) (ab_names (sx_arg2 X)) sx_False)"
			`(exp ,(tr '(Lsyl ab_names_eq anr) '(Lsyl ws_ifT anl) `(sxn_syl3 ws_ifEq (La1i Lbiid) ,refl (sxn_syl3 ws_ifEq (La1i Lbiid) (La1i ab_names__rc_app) ,refl)))))
		(define nat-sized '(ax_mp sxt_NatSized sx_isListSized))
		(theorem F pub abs_namesNil () #"ab_names sx_Nil = sx_True"
			`(ax_mp sx_Nil_set ,(tr `(Lmpd Lid (La1i (ax_mp (ax_mp sx_isList_Nil ,nat-sized) abs_namesStep))) '(Lsyl ws_ifT (La1i sx_headNode)))))
		(theorem F pub abs_namesCons ((Y R class))
			#"sx_isList sxt_Nat (sx_Cons Y R) -> ab_names (sx_Cons Y R) = ws_if (ab_name Y = sx_True) (ab_names R) sx_False"
			(tr `(Lmpd (Lsyl sx_indSet Lid) (Lsyl abs_namesStep (Lsyl ,nat-sized Lid)))
				`(Lsyl ws_ifF ,(ne 'Cons 'Nil))
				(ifc `(Lsyl ab_nameEq ,(a 1)) `(Lsyl ab_namesEq ,(a 2)) refl)))))
