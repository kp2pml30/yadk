# The moves that are done one after another
(define-library (backend amd64-baseline proof movesort)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof movepar) F) backend/amd64-baseline/proof/movepar:)
		(prefix (only (backend amd64-baseline proof domove) F) backend/amd64-baseline/proof/domove:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/movesort"))
		(import-unit F backend/amd64-baseline/proof/movepar:F)
		(import-unit F backend/amd64-baseline/proof/domove:F)

		(theorem F pub abl_moverTy ((R Z M class)) #"sx_isList (abl_mover R Z) M -> sx_isList sxt_Move M"
			`(Lmpd (iand Lid Lid) (La1i (ax_mp tru (!! abl_listBoth x (Lsyl ,(pth 'anl 'anl) (Lsyl abl_moverIs (Lsyl anl anr))))))))
		(def F abl_rest ((N X V E L T J Z M K class) (dummy s set)) wff #"A. s (abl_par s Z M -> abl_does N X V E L T J s K)")
		(theorem F abl_restCg ((N X V E L T J Z M K R S class))
			#"R = S -> ((abl_par R Z M -> abl_does N X V E L T J R K) <-> (abl_par S Z M -> abl_does N X V E L T J S K))" '(:steps (by congr)))
		(theorem F pub abl_restAt ((N X V E L T J Z M K class) (r set))
			#"abl_rest N X V E L T J Z M K -> abl_par r Z M -> abl_does N X V E L T J r K" '(!! get s (bi1d (Lsyl abl_restCg (bi2i mSetEq)))))
		(theorem F pub abl_doesOf ((N X V E L T J Q R K class)) #"J = Q -> (abl_does N X V E L T J R K <-> abl_does N X V E L T Q R K)" '(:steps (by congr)))
		(theorem F pub abl_restOf ((N X V E L T J Z M Q K class)) #"M = Q -> (abl_rest N X V E L T J Z M K <-> abl_rest N X V E L T J Z Q K)" '(:steps (by congr)))

		# from the registers R, the moves in turn of S, before J, which does the others
		(def F local abl_sorted((N X V E L T J Z S R K class)) wff
			#"abl_rest N X V E L T J Z (sx_arg2 S) K -> abl_does N X V E L T (bl_seq (sx_arg1 S) J) R K")
		(theorem F abl_sortedEq ((N X V E L T J Z S Q R K class)) #"S = Q -> (abl_sorted N X V E L T J Z S R K <-> abl_sorted N X V E L T J Z Q R K)" '(:steps (by congr)))
		(def F local abl_sortAll((N X V E L T J Z M K class) (dummy y q set)) wff
			#"A. y A. q (abl_par2 q Z M y -> abl_sorted N X V E L T J Z (bl_sort M y) q K)")
		(theorem F abl_sortAllEq ((N X V E L T J Z M Q K class)) #"M = Q -> (abl_sortAll N X V E L T J Z M K <-> abl_sortAll N X V E L T J Z Q K)" '(:steps (by congr)))
		(theorem F abl_sortCg ((N X V E L T J Z M K Y U R S class))
			#"Y = U /\ R = S -> ((abl_par2 R Z M Y -> abl_sorted N X V E L T J Z (bl_sort M Y) R K) <-> (abl_par2 S Z M U -> abl_sorted N X V E L T J Z (bl_sort M U) S K))"
			'(:steps (by congr)))
		(theorem F abl_sortAt ((N X V E L T J Z M K Y class) (r set))
			#"abl_sortAll N X V E L T J Z M K /\ ws_isSet Y -> abl_par2 r Z M Y -> abl_sorted N X V E L T J Z (bl_sort M Y) r K"
			'(!! opsUse c anr (mpbid (Lsyl abl_sortCg (iand anr (La1i mEqId)))
				(Lsyl (!! get q (bi1d (Lsyl abl_sortCg (iand (La1i mEqId) (bi2i mSetEq)))))
					(Lsyl (!! get y (bi1d (!! aleqd q (Lsyl abl_sortCg (iand (bi2i mSetEq) (La1i mEqId)))))) (Lsyl anl anl))))))

		(theorem F abl_orFalse ((A B class)) #"sx_isBool A /\ bool_or A B = sx_False -> A = sx_False /\ B = sx_False"
			(let ((head '(mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode))) (or-is '(opsSym (Lsyl anr anl))))
				`(Lmpd (Lsyl sx_isBoolInv anl) (eord
					(exp (sylc absurd (La1i obq_neFT) ,(tr or-is `(Lsyl ws_ifT ,head))))
					(exp (iand anr ,(tr `(opsSym (Lsyl ws_ifF (mtbird (Teqeq1d ,head) (La1i ,(sx-sym-ne 'False 'True))))) '(Lsyl anr anl))))))))
		# J from the registers after the first move, in turn
		(theorem F abl_sortFirst ((N X V E L T J Z class) (x l y r k set) (bound s set))
			#"((ws_isSet J /\ abl_sortAll N X V E L T J Z l k) /\ abl_par2 r Z (sx_Cons x l) y) /\ bool_or (bl_reads l (sx_arg1 x)) (bl_reads y (sx_arg1 x)) = sx_False -> abl_sorted N X V E L T J Z (sx_sorted (sx_Cons x (sx_arg1 (bl_sort l y))) (sx_arg2 (bl_sort l y))) r k"
			(let* ((par (pth 'anl 'anr)) (lists `(Lsyl abl_parLists ,par)) (parts `(Lsyl abl_listCons ,(fst lists))) (m `(Lsyl abl_moverIs ,(fst parts)))
					(xT `(Lsyl ,(pth 'anl 'anl) ,m)) (lT `(Lsyl abl_moverTy ,(snd parts))) (yT `(Lsyl abl_moverTy ,(snd lists)))
					(nums `(Lsyl ,(pth 'anl 'anr 'anl) ,m)) (nD `(Lsyl anl ,(fst nums)))
					(no `(Lsyl abl_orFalse (iand (sylc bl_readsTy ,lT ,nD) anr))) (none (λ (e ty) `(Lmpd ,ty (Lsyl abl_readsNo (iand ,nD ,e)))))
					(q1T `(Lsyl ,(pth 'anr 'anl) (Lsyl sx_isSortedInv (sylc bl_sortTy ,lT ,yT)))))
				`(exp (mpbird (Lsyl abl_doesOf ,(tr '(sylc bl_seqEq (La1i sx_arg1Node) (La1i mEqId))
						(mp* 'abl_seqCons `(sylc sx_isList_Cons (Lsyl ,xT anl) (Lsyl ,q1T anl)) `(Lsyl ,(pth 'anl 'anl 'anl) anl))))
					(!! abl_doMov s (Lsyl ,nums anl)
						(Lmpd (mpbid (Lsyl abl_restOf (La1i sx_arg2Node)) ,(at 2 1))
							(Lmpd (Lsyl abl_parNow (iand (iand (Lsyl ,par ,(up 2)) anr) (iand (Lsyl ,(none (fst no) lT) ,(up 2)) (Lsyl ,(none (snd no) yT) ,(up 2)))))
								(Lsyl abl_sortAt (iand (Lsyl ,(pth 'anl 'anl 'anr) ,(up 2)) (La1i xSetS))))))))))
		(theorem F abl_sortStep ((N X V E L T J Z class) (x l y r k set))
			#"(ws_isSet J /\ abl_sortAll N X V E L T J Z l k) /\ abl_par2 r Z (sx_Cons x l) y -> abl_sorted N X V E L T J Z (bl_sort (sx_Cons x l) y) r k"
			(let* ((lists '(Lsyl abl_parLists anr)) (parts `(Lsyl abl_listCons ,(fst lists))) (yT `(Lsyl abl_moverTy ,(snd lists)))
					(nD `(Lsyl ,(pth 'anl 'anr 'anl 'anl 'anl) (Lsyl abl_moverIs ,(fst parts)))) (full `(Lsyl abl_moverTy ,(fst lists))))
				(with-dummies (s) `(Lmpd (Lsyl sx_isBoolInv (sylc bool_orTy (sylc bl_readsTy (Lsyl abl_moverTy ,(snd parts)) ,nD) (sylc bl_readsTy ,yT ,nD))) (eord
					(exp (mpbird (Lsyl abl_sortedEq ,(mp* 'abl_sortLate `(Lsyl ,full anl) `(Lsyl ,yT anl) 'anr))
						(Lmpd (Lsyl abl_parLate ,(pth 'anl 'anr)) (Lsyl abl_sortAt (iand ,(pth 'anl 'anl 'anr) (La1i (ax_mp xSetS (ax_mp xSetS sx_Cons_set))))))))
					(exp (mpbird (Lsyl abl_sortedEq ,(mp* 'abl_sortNow `(Lsyl ,full anl) `(Lsyl ,yT anl) 'anr)) abl_sortFirst)))))))
		(theorem F abl_sortNone ((N X V E L T J Z class) (y r k set))
			#"ws_isSet J /\ abl_par2 r Z sx_Nil y -> abl_sorted N X V E L T J Z (bl_sort sx_Nil y) r k"
			`(mpbird (Lsyl abl_sortedEq ,(mp* 'abl_sortNil '(La1i sx_isList_Nil) '(Lsyl abl_moverTy (Lsyl anr (Lsyl abl_parLists anr)))))
				(exp (mpbird (Lsyl abl_doesOf ,(tr '(sylc bl_seqEq (La1i sx_arg1Node) (La1i mEqId)) (mp* 'abl_seqNil '(La1i sx_isList_Nil) '(Lsyl anl anl))))
					(Lmpd (Lsyl abl_parNil (Lsyl anr anl)) (Lsyl abl_restAt (mpbid (Lsyl abl_restOf (La1i sx_arg2Node)) anr)))))))
		(theorem F abl_sortIs ((N X V E L T J Z M class) (k set)) #"ws_isSet J -> sx_isList sxt_Move M -> abl_sortAll N X V E L T J Z M k"
			(by-list 'abl_sortAllEq '(!! iald y (!! iald q (exp abl_sortNone)))
				`(!! iald y (!! iald q (exp (Lsyl abl_sortStep (iand (iand ,(up 4) ,(ih 'abl_sortAllEq 4)) anr)))))))
		(theorem F pub abl_sortDoes ((N X V E L T J Z M class) (r k set))
			#"(ws_isSet J /\ abl_par r Z M) /\ abl_rest N X V E L T J Z (sx_arg2 (bl_sort M sx_Nil)) k -> abl_does N X V E L T (bl_seq (sx_arg1 (bl_sort M sx_Nil)) J) r k"
			`(Lmpd anr (Lmpd (Lsyl abl_parOne ,(pth 'anl 'anr)) (Lsyl abl_sortAt
				(iand (sylc abl_sortIs ,(pth 'anl 'anl) (Lsyl abl_moverTy (Lsyl abl_parList ,(pth 'anl 'anr)))) (La1i sx_Nil_set))))))
))
