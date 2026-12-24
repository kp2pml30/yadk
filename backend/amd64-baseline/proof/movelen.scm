# The number of moves that `bl_sort` leaves
(define-library (backend amd64-baseline proof movelen)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(backend amd64-baseline proof tac)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof movevia) F) backend/amd64-baseline/proof/movevia:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/movelen"))
		(import-unit F backend/amd64-baseline/proof/movevia:F)
		(define same '(La1i mEqId))

		(theorem F abl_lenMs ((X M class)) #"sx_isList sxt_Move (sx_Cons X M) -> pNat (natv (list_len M)) /\ natv (list_len (sx_Cons X M)) = ms (natv (list_len M))"
			(let ((lT '(sylc list_lenTy (Lsyl anr abl_listCons) (La1i sxt_MoveSized))))
				`(iand (Lsyl natvNat ,lT) ,(tr '(Lsyl natvEq abl_lenCons) `(Lsyl sxa_incV ,lT)))))
		(def F local abl_few ((M L B class)) wff
			#"sx_isList sxt_Move L -> paLT (pAdd (natv (list_len M)) (natv (list_len L))) B -> paLT (natv (list_len (sx_arg2 (bl_sort M L)))) B")
		(def F local abl_fewAll ((M B class) (dummy y set)) wff #"A. y abl_few M y B")
		(theorem F abl_fewCg ((M L Q B class)) #"L = Q -> (abl_few M L B <-> abl_few M Q B)" '(:steps (by congr)))
		(theorem F abl_fewAllEq ((M Q B class)) #"M = Q -> (abl_fewAll M B <-> abl_fewAll Q B)" '(:steps (by congr)))
		(theorem F abl_fewAt ((M L B class)) #"abl_fewAll M B /\ ws_isSet L -> abl_few M L B"
			'(!! opsUse c anr (mpbid (Lsyl abl_fewCg anr) (Lsyl (!! get y (bi1d (Lsyl abl_fewCg (bi2i mSetEq)))) (Lsyl anl anl)))))
		(theorem F abl_lenLt ((A C B class)) #"A = C -> (paLT (natv (list_len A)) B <-> paLT (natv (list_len C)) B)" '(:steps (by congr)))
		(theorem F abl_fewStep ((B class) (x l y set))
			#"(((sx_isList sxt_Move (sx_Cons x l) /\ abl_fewAll l B) /\ sx_isList sxt_Move y) /\ paLT (pAdd (natv (list_len (sx_Cons x l))) (natv (list_len y))) B) -> paLT (natv (list_len (sx_arg2 (bl_sort (sx_Cons x l) y)))) B"
			(let* ((full (pth 'anl 'anl 'anl)) (yT (pth 'anl 'anr)) (parts `(Lsyl abl_listCons ,full)) (len `(Lsyl abl_lenMs ,full)) (nD `(Lsyl anl (Lsyl abl_moveArgs (Lsyl abl_elAt ,(fst parts)))))
					(late `(sylc sx_isList_Cons ,(fst parts) ,yT)) (nY `(Lsyl natvNat (sylc list_lenTy ,yT (La1i sxt_MoveSized))))
					(sum `(mpbid (Lsyl word_ltCongL ,(tr `(sylc pAddEq ,(snd len) ,same) `(DaddS1 ,(fst len) ,nY))) anr))
					(in (λ (p) `(Lsyl ,p anl))) (all (pth 'anl 'anl 'anr)))
				`(Lmpd (Lsyl sx_isBoolInv (sylc bool_orTy (sylc bl_readsTy ,(snd parts) ,nD) (sylc bl_readsTy ,yT ,nD))) (eord
					(exp (mpbird (Lsyl abl_lenLt (Lsyl sxx_arg2Eq ,(mp* 'abl_sortLate (in full) (in yT) 'anr)))
						(Lmpd (mpbird (Lsyl word_ltCongL ,(in (tr `(sylc pAddEq ,same (Lsyl anr (Lsyl abl_lenMs ,late))) `(DaddS2 ,(fst len) ,nY)))) ,(in sum))
							(Lmpd ,(in late) (Lsyl abl_fewAt (iand ,(in all) (La1i (ax_mp xSetS (ax_mp xSetS sx_Cons_set)))))))))
					(exp (mpbird (Lsyl abl_lenLt ,(tr `(Lsyl sxx_arg2Eq ,(mp* 'abl_sortNow (in full) (in yT) 'anr)) '(La1i sx_arg2Node)))
						(Lmpd ,(in `(Lmpd ,sum (Lmpd (Lsyl ordLtSuccSelf (sylc pAddNat ,(fst len) ,nY)) (Lsyl ordTrans (sylc pAddNat ,(fst len) ,nY)))))
							(Lmpd ,(in yT) (Lsyl abl_fewAt (iand ,(in all) (La1i xSetS)))))))))))
		(theorem F abl_fewNone ((B class) (y set))
			#"sx_isList sxt_Move y -> paLT (pAdd (natv (list_len sx_Nil)) (natv (list_len y))) B -> paLT (natv (list_len (sx_arg2 (bl_sort sx_Nil y)))) B"
			`(bi1d (Lsyl word_ltCongL ,(tr `(sylc pAddEq ,(tr '(Lsyl natvEq (La1i (ax_mp sx_isList_Nil abl_lenNil))) '(La1i natv_Z)) ,same) '(Dadd01 (Lsyl natvNat (sylc list_lenTy Lid (La1i sxt_MoveSized))))
				(sym `(Lsyl natvEq (Lsyl list_lenEq ,(tr `(Lsyl sxx_arg2Eq ,(mp* 'abl_sortNil '(La1i sx_isList_Nil) 'Lid)) '(La1i sx_arg2Node)))))))))
		(theorem F abl_fewIs ((M B class)) #"T. -> sx_isList sxt_Move M -> abl_fewAll M B"
			(by-list 'abl_fewAllEq '(!! iald y (La1i abl_fewNone))
				`(!! iald y (exp (exp (Lsyl abl_fewStep (iand (iand (iand (sylc sx_isList_Cons (Lsyl sx_elOf ,(at 5 1)) ,(at 5 2)) (Lsyl ,(ih 'abl_fewAllEq 3) ,(up 2))) (Lsyl anr anl)) anr)))))))
		(theorem F pub abl_sortLen ((M L B class))
			#"sx_isList sxt_Move M /\ sx_isList sxt_Move L -> paLT (pAdd (natv (list_len M)) (natv (list_len L))) B -> paLT (natv (list_len (sx_arg2 (bl_sort M L)))) B"
			'(Lmpd anr (Lsyl abl_fewAt (iand (Lsyl (ax_mp tru abl_fewIs) anl) (Lsyl sx_indSet anr)))))
))
