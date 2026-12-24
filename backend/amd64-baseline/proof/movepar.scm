# What a list of moves done all at once does to the registers
(define-library (backend amd64-baseline proof movepar)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof movelist) F) backend/amd64-baseline/proof/movelist:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/movepar"))
		(import-unit F backend/amd64-baseline/proof/movelist:F)

		(def F abl_moveOk ((R Z X class)) wff
			#"(X e. sxt_Move /\ ((abl_num (sx_arg1 X) /\ abl_num (sx_arg2 X)) /\ (~ natv (sx_arg1 X) = mz /\ ~ natv (sx_arg2 X) = mz))) /\ (x_reg Z (natv (sx_arg1 X)) = x_reg R (natv (sx_arg2 X)) /\ x_word (x_reg R (natv (sx_arg2 X))))")
		(def F abl_mover ((R Z class) (dummy x set)) class #"{x | abl_moveOk R Z x}")
		(theorem F abl_moveOkEq ((R Z X Y class)) #"X = Y -> (abl_moveOk R Z X <-> abl_moveOk R Z Y)" '(:steps (by congr)))
		(theorem F pub abl_moverIs ((R Z X class)) #"X e. abl_mover R Z -> abl_moveOk R Z X" '(!! sx_abE x v abl_moveOkEq))
		(theorem F pub abl_moverI ((R Z X class)) #"ws_isSet X -> abl_moveOk R Z X -> X e. abl_mover R Z" '(!! sx_abI x v abl_moveOkEq))
		(def F abl_par ((R Z M class) (dummy i set)) wff #"sx_isList (abl_mover R Z) M /\ A. i (sx_isList (abl_noTo i) M -> x_reg Z i = x_reg R i)")
		(def F abl_par2 ((R Z M L class) (dummy i set)) wff
			#"(sx_isList (abl_mover R Z) M /\ sx_isList (abl_mover R Z) L) /\ A. i (sx_isList (abl_noTo i) M /\ sx_isList (abl_noTo i) L -> x_reg Z i = x_reg R i)")

		(theorem F abl_regOf ((R I J class)) #"I = J -> x_reg R I = x_reg R J" '(:steps (by congr)))
		(theorem F abl_wordAt ((A B class)) #"A = B -> (x_word A <-> x_word B)" '(:steps (by congr)))
		(theorem F pub abl_movKeep ((R S J V I class)) #"x_movEffect R S J V /\ (pNat I /\ ~ I = J) -> x_reg S I = x_reg R I"
			`(!! opsUse i (Lsyl abl_natSet (Lsyl anl anr)) ,(tr '(Lsyl abl_regOf (opsSym anr))
				'(Lmpd (mpbird (noteqd (Lsyl Teqeq1 anr)) (Lsyl (Lsyl anr anr) anl)) (Lsyl (!! eal i) (Lsyl (Lsyl anr anl) anl))) '(Lsyl abl_regOf anr))))
		(theorem F pub abl_movHas ((R S J V class)) #"x_movEffect R S J V -> x_reg S J = V" (with-dummies (j) 'anl))
		# the parts of the 2 definitions, without their bound variable
		(theorem F abl_parLists ((R Z M L class)) #"abl_par2 R Z M L -> sx_isList (abl_mover R Z) M /\ sx_isList (abl_mover R Z) L" (with-dummies (i) 'anl))
		(theorem F abl_parList ((R Z M class)) #"abl_par R Z M -> sx_isList (abl_mover R Z) M" (with-dummies (i) 'anl))
		(theorem F pub abl_parNil ((R Z L class)) #"abl_par2 R Z sx_Nil L -> abl_par R Z L"
			'(iand (Lsyl anr abl_parLists) (!! ialda i (Lmpd (iand (La1i sx_isList_Nil) anr) (Lsyl (!! eal i) (Lsyl anr anl))))))
		(theorem F pub abl_parOne ((R Z M class)) #"abl_par R Z M -> abl_par2 R Z M sx_Nil"
			'(iand (iand abl_parList (La1i sx_isList_Nil)) (!! ialda i (Lmpd (Lsyl anl anr) (Lsyl (!! eal i) (Lsyl anr anl))))))
		(theorem F pub abl_parLate ((R Z X M L class)) #"abl_par2 R Z (sx_Cons X M) L -> abl_par2 R Z M (sx_Cons X L)"
			(let ((parts '(Lsyl abl_listCons (Lsyl anl abl_parLists))) (to '(Lsyl abl_listCons (Lsyl anr anr))))
				`(iand (iand ,(snd parts) (sylc sx_isList_Cons ,(fst parts) (Lsyl anr abl_parLists)))
					(!! ialda i (Lmpd (iand (sylc sx_isList_Cons ,(fst to) (Lsyl anl anr)) ,(snd to)) (Lsyl (!! eal i) (Lsyl anr anl)))))))
		# a move that does not read the target of another is the same after that
		(theorem F abl_moverStay ((R S Z J V class) (x set)) #"x_movEffect R S J V /\ (x e. abl_mover R Z /\ x e. abl_noFrom J) -> x e. abl_mover S Z"
			(let* ((m '(Lsyl abl_moverIs (Lsyl anl anr)))
					(same `(Lsyl abl_movKeep (iand anl (iand (Lsyl natvNat (Lsyl anl (Lsyl ,(pth 'anl 'anr 'anl 'anr) ,m))) (Lsyl abl_noFromIs (Lsyl anr anr)))))))
				`(sylc abl_moverI (Lsyl sx_elSet (Lsyl anl anr)) (iand ,(fst m) (iand ,(tr `(Lsyl ,(pth 'anr 'anl) ,m) (sym same))
					(mpbird (Lsyl abl_wordAt ,same) (Lsyl ,(pth 'anr 'anr) ,m)))))))
		(theorem F pub abl_parStep ((R S Z X M L class) (bound i set))
			#"abl_par2 R Z (sx_Cons X M) L /\ x_movEffect R S (natv (sx_arg1 X)) (x_reg R (natv (sx_arg2 X))) -> A. i (sx_isList (abl_noTo i) M /\ sx_isList (abl_noTo i) L -> x_reg Z i = x_reg S i)"
			(let* ((first '(Lsyl anl (Lsyl abl_listCons (Lsyl anl (Lsyl abl_parLists anl)))))
					# in the context /\ no move of M or L is to i, then /\ whether that of X is
					(no `(sylc abl_noToI (Lsyl sx_elSet (Lsyl ,first ,(up 2))) anr))
					(old `(Lmpd (iand (sylc sx_isList_Cons ,no ,(pth 'anl 'anr 'anl)) ,(pth 'anl 'anr 'anr)) (Lsyl (!! eal i) (Lsyl (Lsyl anr anl) ,(up 2))))))
				`(!! ialda i (casesd
					(exp ,(tr '(Lsyl abl_regOf (opsSym anr)) `(Lsyl ,(pth 'anr 'anl) (Lsyl (Lsyl abl_moverIs ,first) ,(up 2)))
						`(opsSym (Lsyl abl_movHas (Lsyl anr ,(up 2)))) '(Lsyl abl_regOf anr)))
					(exp ,(tr old `(opsSym (Lmpd (mtd anr (exp (opsSym anr))) (Lsyl (!! eal i) (Lsyl anr (Lsyl anr ,(up 2))))))))))))
		(theorem F pub abl_parNow((R S Z X M L class))
			#"(abl_par2 R Z (sx_Cons X M) L /\ x_movEffect R S (natv (sx_arg1 X)) (x_reg R (natv (sx_arg2 X)))) /\ (sx_isList (abl_noFrom (natv (sx_arg1 X))) M /\ sx_isList (abl_noFrom (natv (sx_arg1 X))) L) -> abl_par2 S Z M L"
			(let* ((eff (pth 'anl 'anr)) (lists `(Lsyl abl_parLists ,(pth 'anl 'anl)))
					(stay (λ (ok from) `(Lmpd (iand ,ok ,from) (Lsyl (!! abl_listBoth x abl_moverStay) ,eff)))))
				`(iand (iand ,(stay `(Lsyl anr (Lsyl abl_listCons ,(fst lists))) '(Lsyl anl anr)) ,(stay (snd lists) '(Lsyl anr anr))) (Lsyl (!! abl_parStep i) anl))))
))
