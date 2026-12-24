# Lists of moves by their elements
(define-library (backend amd64-baseline proof movelist)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (bootstrap sx rec lind) F) bootstrap/sx/rec/lind:)
		(prefix (only (backend amd64-baseline proof moveeqs) F) backend/amd64-baseline/proof/moveeqs:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/movelist"))
		(import-unit F bootstrap/sx/rec/lind:F)
		(import-unit F backend/amd64-baseline/proof/moveeqs:F)

		(theorem F abl_elEq ((A B T class)) #"A = B -> (A e. T <-> B e. T)" '(:steps (by congr)))
		(theorem F pub abl_listCons ((T X L class)) #"sx_isList T (sx_Cons X L) -> X e. T /\ sx_isList T L"
			(let ((nil (tr (sym '(La1i sx_headNode)) '(Lsyl sx_headEq anr) '(La1i sx_headNode))) (c '(Lsyl anr anr)))
				`(Lmpd sx_isListInv (eord (exp (sylc absurd (La1i ,(sx-sym-ne 'Cons 'Nil)) ,nil))
					(exp (iand (mpbid (La1i (ax_mp sx_arg1Node abl_elEq)) (Lsyl anl ,c)) (mpbid (La1i (ax_mp sx_arg2Node sx_indCong)) (Lsyl anr ,c))))))))
		(theorem F pub abl_listBoth ((G wff) (A B C M class) (bound x set) (h #"G /\ (x e. A /\ x e. B) -> x e. C"))
			#"G -> sx_isList A M /\ sx_isList B M -> sx_isList C M"
			(let ((cg '(imeqd sx_indCong sx_indCong)))
				`(impd ,(by-list cg '(La1i (La1i sx_isList_Nil))
					`(exp (sylc sx_isList_Cons (Lsyl h (iand ,(up 4) (iand (Lsyl sx_elOf ,(at 4 1)) (Lsyl anl (Lsyl abl_listCons anr)))))
						(Lmpd (Lsyl anr (Lsyl abl_listCons anr)) ,(ih cg 4))))))))

		(def F abl_noTo ((I class) (dummy x set)) class #"{x | ~ natv (sx_arg1 x) = I}")
		(def F abl_noFrom ((I class) (dummy x set)) class #"{x | ~ natv (sx_arg2 x) = I}")
		(define to-cg '(noteqd (Teqeq1d (Lsyl natvEq sxx_arg1Eq))))
		(define from-cg '(noteqd (Teqeq1d (Lsyl natvEq sxx_arg2Eq))))
		(theorem F pub abl_noToIs ((I X class)) #"X e. abl_noTo I -> ~ natv (sx_arg1 X) = I" `(!! sx_abE x v ,to-cg))
		(theorem F pub abl_noToI ((I X class)) #"ws_isSet X -> ~ natv (sx_arg1 X) = I -> X e. abl_noTo I" `(!! sx_abI x v ,to-cg))
		(theorem F pub abl_noFromIs ((I X class)) #"X e. abl_noFrom I -> ~ natv (sx_arg2 X) = I" `(!! sx_abE x v ,from-cg))
		(theorem F pub abl_noFromI ((I X class)) #"ws_isSet X -> ~ natv (sx_arg2 X) = I -> X e. abl_noFrom I" `(!! sx_abI x v ,from-cg))

		(theorem F abl_moveArgs ((x set)) #"x ec. sxt_Move -> sx_isNat (sx_arg1 x) /\ sx_isNat (sx_arg2 x)"
			'(Lsyl anr (Lsyl sx_isMoveInv (Lsyl sx_isMove_elE sx_elOf))))
		(theorem F abl_readsNoAll ((D M class))
			#"sx_isNat D -> sx_isList sxt_Move M -> bl_reads M D = sx_False -> sx_isList (abl_noFrom (natv D)) M"
			(let* ((cg '(imeqd (Teqeq1d (sylc bl_readsEq Lid (La1i mEqId))) sx_indCong)) (source `(Lsyl anr (Lsyl abl_moveArgs ,(at 4 1))))
					# bl_reads at the longer list is false, by the last hypothesis, so its first move is not from D
					(is `(mEqTrd (opsSym ,(mp* 'abl_readsCons `(sylc sx_isList_Cons (Lsyl sx_elOf ,(at 4 1)) ,(at 4 2)) `(Lsyl sx_indSet ,(up 4)))) anr))
					(ne `(mtd (La1i obq_neFT) (exp (mEqTrd (opsSym (Lsyl ,is anl)) (Lsyl ws_ifT anr))))))
				(by-list cg '(La1i (La1i sx_isList_Nil))
					`(exp (sylc sx_isList_Cons
						(sylc abl_noFromI (Lsyl sx_elSet (Lsyl sx_elOf ,(at 4 1)))
							(mtd ,ne (exp (mpbird (sylc sxa_eqV (Lsyl ,source anl) ,(up 5)) ,(mp* 'natvInj `(Lsyl ,source anl) (up 5) 'anr)))))
						(Lmpd (mEqTrd (opsSym (Lsyl ws_ifF ,ne)) ,is) ,(ih cg 4)))))))
		(theorem F pub abl_readsNo ((D M class))
			#"sx_isNat D /\ bl_reads M D = sx_False -> sx_isList sxt_Move M -> sx_isList (abl_noFrom (natv D)) M"
			'(exp (Lmpd (Lsyl anr anl) (Lmpd anr (Lsyl abl_readsNoAll (Lsyl anl anl))))))
))
