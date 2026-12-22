# `ab_code` at each form of body, and `ab_blocks` at a list of blocks
(define-library (backend amd64-bootstrap proof sx code)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(prefix (only (backend amd64-bootstrap proof export image) F) backend/amd64-bootstrap/proof/export/image:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/code"))
		(import-unit F backend/amd64-bootstrap/proof/export/image:F)
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define refl '(La1i mEqId))
		(define (snds k p) (if (= k 0) p `(Lsyl ws_sndEq ,(snds (- k 1) p))))
		(define (ne a b) `(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne a b))))
		(define fx '(La1i ws_fstPr))
		(define sn '(La1i ws_sndPr))
		(define sz '(mpbird (La1i (ax_mp ws_fstPr sx_sizedEq)) (Lsyl anl anl)))
		(define hd `(Lsyl Teqeq1 (Lsyl sx_headEq ,fx)))
		(define (arg k) `(Lsyl ws_fstEq ,(snds k fx)))
		(theorem F local abs_codeStep ((T L class))
			#"sx_sized T -> ws_isSet T -> ws_isSet L -> ab_code T L = ws_if (sx_head T = sym_bLet) (ab_puts (ab_op (sx_arg1 T) (sx_arg2 T)) L (ab_code (sx_arg3 T) L)) (ws_if (sx_head T = sym_bDo) (ab_puts (ab_op sx_Z (sx_arg1 T)) L (ab_code (sx_arg2 T) L)) (ws_if (sx_head T = sym_bBranch) (ab_puts (ab_branch (sx_arg1 T) (ab_size (sx_arg2 T))) L (list_append (ab_code (sx_arg2 T) L) (ab_code (sx_arg3 T) L))) (ab_puts (ab_end T) L sx_Nil)))"
			(lets ((rc (λ (a) (trl (list '(La1i ab_code__rc_app) `(sylc ab_codeEq ,a ,sn))))))
				`(exp @ exp ,(trl (list '(sylc ab_code_eq (Lsyl anr anl) anr) `(Lsyl ws_ifT ,sz)
					`(sxn_syl3 ws_ifEq ,hd (sxn_syl3 ab_putsEq (sylc ab_opEq ,(arg 1) ,(arg 2)) ,sn ,(rc (arg 3)))
						(sxn_syl3 ws_ifEq ,hd (sxn_syl3 ab_putsEq (sylc ab_opEq ,refl ,(arg 1)) ,sn ,(rc (arg 2)))
							(sxn_syl3 ws_ifEq ,hd
								(sxn_syl3 ab_putsEq (sylc ab_branchEq ,(arg 1) (Lsyl ab_sizeEq ,(arg 2))) ,sn (sylc list_appendEq ,(rc (arg 2)) ,(rc (arg 3))))
								(sxn_syl3 ab_putsEq (Lsyl ab_endEq ,fx) ,sn ,refl)))))))))
		# ab_code at a body of form C, typed in the context's first fact, by the heads it is not; then its arguments by NODE
		(define (code-at c nes node)
			(trl (append
				(list '(Lmpd (Lsyl sx_indSet anr) (Lmpd (Lsyl sx_indSet anl) (Lsyl abs_codeStep (Lsyl sx_isBTermSized anl)))))
				(map (λ (n) `(Lsyl ws_ifF ,(ne c n))) nes)
				(if (memq c '(bJump bJumpInd bExit)) '() '((Lsyl ws_ifT (La1i sx_headNode))))
				node)))
		(define (cg k) `(sylc ab_codeEq (La1i ,k) ,refl))
		(define ends '(bLet bDo bBranch))
		(theorem F pub abs_codeLet ((A B C L class))
			#"sx_isBTerm (sx_bLet A B C) -> sx_isLabels L -> ab_code (sx_bLet A B C) L = ab_puts (ab_op A B) L (ab_code C L)"
			`(exp ,(code-at 'bLet '() `((sxn_syl3 ab_putsEq (sylc ab_opEq (La1i sx_arg1Node) (La1i sx_arg2Node)) ,refl ,(cg 'sx_arg3Node))))))
		(theorem F pub abs_codeDo ((B C L class))
			#"sx_isBTerm (sx_bDo B C) -> sx_isLabels L -> ab_code (sx_bDo B C) L = ab_puts (ab_op sx_Z B) L (ab_code C L)"
			`(exp ,(code-at 'bDo '(bLet) `((sxn_syl3 ab_putsEq (sylc ab_opEq ,refl (La1i sx_arg1Node)) ,refl ,(cg 'sx_arg2Node))))))
		(theorem F pub abs_codeBranch ((A U V L class))
			#"sx_isBTerm (sx_bBranch A U V) -> sx_isLabels L -> ab_code (sx_bBranch A U V) L = ab_puts (ab_branch A (ab_size U)) L (list_append (ab_code U L) (ab_code V L))"
			`(exp ,(code-at 'bBranch '(bLet bDo)
				`((sxn_syl3 ab_putsEq (sylc ab_branchEq (La1i sx_arg1Node) (Lsyl ab_sizeEq (La1i sx_arg2Node))) ,refl
					(sylc list_appendEq ,(cg 'sx_arg2Node) ,(cg 'sx_arg3Node)))))))
		(theorem F pub abs_codeJump ((A B L class))
			#"sx_isBTerm (sx_bJump A B) -> sx_isLabels L -> ab_code (sx_bJump A B) L = ab_puts (ab_end (sx_bJump A B)) L sx_Nil"
			`(exp ,(code-at 'bJump ends '())))
		(theorem F pub abs_codeJumpInd ((A B L class))
			#"sx_isBTerm (sx_bJumpInd A B) -> sx_isLabels L -> ab_code (sx_bJumpInd A B) L = ab_puts (ab_end (sx_bJumpInd A B)) L sx_Nil"
			`(exp ,(code-at 'bJumpInd ends '())))
		(theorem F pub abs_codeExit ((A L class))
			#"sx_isBTerm (sx_bExit A) -> sx_isLabels L -> ab_code (sx_bExit A) L = ab_puts (ab_end (sx_bExit A)) L sx_Nil"
			`(exp ,(code-at 'bExit ends '())))
		(theorem F local abs_blocksStep ((B L class))
			#"sx_sized B -> ws_isSet B -> ws_isSet L -> ab_blocks B L = ws_if (sx_head B = sym_Nil) sx_Nil (list_append (ab_code (sx_arg2 (sx_arg1 B)) L) (ab_blocks (sx_arg2 B) L))"
			(lets ((a21 `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq ,(arg 1))))))
				`(exp @ exp ,(trl (list '(sylc ab_blocks_eq (Lsyl anr anl) anr) `(Lsyl ws_ifT ,sz)
					`(sxn_syl3 ws_ifEq ,hd ,refl
						(sylc list_appendEq (sylc ab_codeEq ,a21 ,sn) ,(trl (list '(La1i ab_blocks__rc_app) `(sylc ab_blocksEq ,(arg 2) ,sn))))))))))
		(define bl-sized '(Lsyl (ax_mp sxt_BBlockSized sx_isListSized) anl))
		(theorem F pub abs_blocksNil ((L class)) #"sx_isLabels L -> ab_blocks sx_Nil L = sx_Nil"
			(trl (list `(Lmpd (Lsyl sx_indSet Lid) (Lmpd (La1i sx_Nil_set) (Lsyl abs_blocksStep (La1i (ax_mp sx_isList_Nil (ax_mp sxt_BBlockSized sx_isListSized))))))
				'(Lsyl ws_ifT (La1i sx_headNode)))))
		(theorem F pub abs_blocksCons ((P T R L class))
			#"sx_isList sxt_BBlock (sx_Cons (sx_bBlock P T) R) -> sx_isLabels L -> ab_blocks (sx_Cons (sx_bBlock P T) R) L = list_append (ab_code T L) (ab_blocks R L)"
			`(exp ,(trl (list `(Lmpd (Lsyl sx_indSet anr) (Lmpd (Lsyl sx_indSet anl) (Lsyl abs_blocksStep ,bl-sized)))
				`(Lsyl ws_ifF ,(ne 'Cons 'Nil))
				`(sylc list_appendEq (sylc ab_codeEq (mEqTrd (Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (La1i sx_arg1Node)))) (La1i sx_arg2Node)) ,refl)
					(sylc ab_blocksEq (La1i sx_arg2Node) ,refl))))))))
