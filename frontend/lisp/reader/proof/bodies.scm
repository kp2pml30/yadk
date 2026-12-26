# Each item of the second loop makes a fine body, if the items that a step makes of it do
(define-library (frontend lisp reader proof bodies)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push over) over-classes)
		(only (frontend sx source tac) tset the)
		(only (frontend sx source match) ind-by)
		(only (frontend lisp reader proof fines) env cont value)
		(prefix (only (frontend lisp reader proof owed) F) frontend/lisp/reader/proof/owed:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/bodies"))
		(import-unit F frontend/lisp/reader/proof/owed:F)
		(define (each names p) (foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,p) names))
		(define suc (the '(ms f) 'smMsSet))
		(define (put c n type) (the 'put `(smSetSet ,(tset c) (xSetP ,(tset n) ,(tset type)))))
		(define (new n type) `(Lsyl (lrgPutNewAt ,(tset n) ,(tset type)) (La1i tru)))

		# -- Numbers
		(define limit "(Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1))))))))")
		(define below '(proof (by lia :cert ((0 1)))))
		(theorem F lrgMost ((F class)) #"pNat F /\ paLT F u200 -> paLT F blv_mostNames" below)
		(theorem F lrgMostNext ((F class)) #"pNat F /\ paLT F u200 -> paLT (ms F) blv_mostNames" below)
		(theorem F lrgLowNext ((F class)) #"pNat F /\ ~ paLT u40 F -> paLT (ms F) u100" below)
		(theorem F lrgLowTwice ((F class)) #"pNat F /\ ~ paLT u40 F -> paLT (ms F) u200" below)
		(theorem F lrgUp ((F class)) #"pNat F /\ paLT F u100 -> paLT (ms F) u200" below)
		(define counted (str #"((pNat F /\ pNat M) /\ ~ paLT (pAdd u40 M) F) /\ ~ paLT " limit " M -> "))
		(theorem F lrgFewMost ((F M class)) (str counted "paLT F blv_mostNames") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrgFewNext ((F M class)) (str counted "paLT (ms F) u200") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrgWaitNone ((F class)) #"pNat F /\ ~ paLT u40 F -> ~ paLT (pAdd u40 mz) F" below)
		(theorem F lrgWaitMore ((F M class)) #"(pNat F /\ pNat M) /\ ~ paLT (pAdd u40 M) F -> ~ paLT (pAdd u40 (ms M)) (ms F)" below)
		(theorem F lrgWaitFrame ((M class)) "pNat M -> ~ paLT (pAdd u40 (ms M)) (ms (ms (ms M)))" (proof (by lia)))
		(theorem F lrgFewLess ((M class)) (str #"pNat M /\ ~ paLT " limit " (ms (ms (ms M))) -> ~ paLT " limit " M") below)
		(theorem F lrgFewArgs ((M class)) (str #"pNat M /\ ~ paLT " limit " (ms (ms (ms M))) -> ~ paLT " limit " (ms (ms M))") below)
		(theorem F lrgFew3 () (str "T. -> ~ paLT " limit " (Tb1 u1)") (proof (by lia)))
		(theorem F lrgRowSize ((M class)) "pNat M -> ms (ms (ms M)) = pAdd u1 (ms (ms M))" (proof (by lia)))
		(theorem F lrgRestSize ((M class)) "pNat M -> ms (ms (ms M)) = pAdd M (Tb1 u1)" (proof (by lia)))
		(theorem F lrgFrameSize ((M class)) "pNat M -> ~ paLT (ms (ms (ms M))) (Tb1 u1)" (proof (by lia)))
		(theorem F lrgFewIs ((X class)) "lra_few X -> blv_isFew X" 'Lid)

		# -- The names of a body with 1 more
		(define F
			(fold (over-classes '(C)) F
				(list
					(list 'lrgHoldPut '(f t g k) "lrgHold C g k f -> lrgHold (yb_set C f t) g k (ms f)")
					(list 'lrgCounted '(w m k) #"lra_counts w m /\ lrgVals C w k -> k = m")
					(list 'lrgValsPut '(w x k) #"(pNat k /\ pr x ll_value e. C) /\ lrgVals C w k -> lrgVals C (pr w x) (ms k)"))))
		(define (more type) `(lrgHoldPutAt xSetS ,(tset type) xSetS xSetS))
		(theorem F lrgHoldEnv ((C class) (f g k set)) "lrgHold C g k f -> lrgHold (yb_set C f ll_env) f k (ms f)"
			`(iand (Lsyl anl ,(more env)) (iand ,(new 'f env) (Lsyl anr (Lsyl anr ,(more env))))))
		(theorem F lrgHoldCont ((C class) (f g k set)) "lrgHold C g k f -> lrgHold (yb_set C f ll_cont) g f (ms f)"
			`(iand (Lsyl anl ,(more cont)) (iand (Lsyl anl (Lsyl anr ,(more cont))) ,(new 'f cont))))
		(theorem F lrgSubPut ((C class) (f s set)) #"pNat f /\ lrgUnders C f -> lrgSub C (yb_set C f s)" (each '(x1 t1) 'lrgPutOld))
		(define F (fold (over-classes '(C)) F (list (list 'lrgSubPut '(f s) #"pNat f /\ lrgUnders C f -> lrgSub C (yb_set C f s)"))))
		(theorem F lrgWaitC ((C V F M N class)) #"M = N -> ((lrgVals C V M /\ pNat M) /\ ~ paLT (pAdd u40 M) F <-> (lrgVals C V N /\ pNat N) /\ ~ paLT (pAdd u40 N) F)" (proof (by congr)))
		(theorem F lrgWaitsBy ((C V F M class) (h "xSet M")) #"(lrgVals C V M /\ pNat M) /\ ~ paLT (pAdd u40 M) F -> lrgWaits C V F"
			'(!! xPut m1 h (mpbird (Lsyl lrgWaitC anr) anl)))
		(theorem F lrgWaitsNone ((C F class)) #"pNat F /\ ~ paLT u40 F -> lrgWaits C mz F"
			`(Lsyl (lrgWaitsBy ,(num-set 0)) (iand (iand (La1i lrgValsNil) (La1i ,(nat 0))) lrgWaitNone)))
		(define F
			(fold (over-classes '(W)) F
				(list
					(list 'lrgFineLet '(n c f k t) #"(paLT n blv_mostNames /\ blv_fits W c f t) /\ blv_fine W (ms n) (yb_set c n t) k -> blv_fine W n c (yb_let n f k)")
					(list 'lrgFineBranch '(n c x k j) #"pr x (yb_bv u1) e. c /\ (blv_fine W n c k /\ blv_fine W n c j) -> blv_fine W n c (yb_branch x k j)")
					(list 'lrgFineReturn '(n c k x) #"pr k ll_cont e. c /\ pr x ll_value e. c -> blv_fine W n c (ll_return k x)"))))

		# -- The ops
		(def F local lrgRecAll ((W R class) (dummy j q b set)) wff "A. j A. q A. b (pr j (pr q b) e. R -> blv_closes W q b)")
		(def F local lrgMany ((R class) (dummy m set)) wff #"E. m (blv_isMany m /\ blv_row R mz m)")
		(def F local lrgFrameGood ((C A N class) (dummy p x t set)) wff #"A. p A. x A. t (pr p x e. A /\ pr p t e. blv_frameTypes N -> pr x t e. C)")
		(define fit '(:steps (by decide blv_closes blv_isFew blv_row blv_isFrame lrgMany lrgRecAll lrgFrameGood (sets lpqMsSet))))
		(theorem F lrgFitsConst ((W C class) (v set)) "mz = mz -> blv_fits W C (ll_const v) ll_value" fit)
		(theorem F lrgFitsVar ((W C class) (g i j set)) #"pr g ll_env e. C /\ (lra_few i /\ lra_many j) -> blv_fits W C (ll_var g i j) ll_value" (proof (by decide)))
		(theorem F lrgFitsFalse ((W C class) (x set)) "pr x ll_value e. C -> blv_fits W C (ll_isFalse x) (yb_bv u1)" fit)
		(theorem F lrgFitsClosure ((W C class) (q b g set)) #"pr g ll_env e. C /\ blv_closes W q b -> blv_fits W C (ll_closure q b g) ll_value" fit)
		(theorem F lrgFitsRec ((W C class) (r g set)) #"pr g ll_env e. C /\ (lrgMany r /\ lrgRecAll W r) -> blv_fits W C (ll_rec r g) ll_env" fit)
		(theorem F lrgFitsBind ((W C class) (g x set)) #"pr g ll_env e. C /\ pr x ll_value e. C -> blv_fits W C (ll_bind g x) ll_env" fit)
		(theorem F lrgFitsFrame ((W C class) (b a e set))
			#"(blv_isFew e /\ blv_row a u1 e) /\ (blv_isFrame W b (ms e) /\ lrgFrameGood C a (ms e)) -> blv_fits W C (ll_frame b a) ll_cont" fit)
		(define F
			(fold (over-classes '(W C)) F
				(list
					(list 'lrgFitsConst '(v) "mz = mz -> blv_fits W C (ll_const v) ll_value")
					(list 'lrgFitsFrame '(b a e)
						#"(blv_isFew e /\ blv_row a u1 e) /\ (blv_isFrame W b (ms e) /\ lrgFrameGood C a (ms e)) -> blv_fits W C (ll_frame b a) ll_cont"))))
		(define F (fold (over-classes '(A)) F (list (list 'lrgRowGives '(j e) #"(pNat j /\ pNat e) /\ lrgRow A j (pAdd j e) -> blv_row A j e"))))

		# -- The frame of what is saved
		(define q "(ms (ms (ms j)))")
		(theorem F lrgFrameGoodBy ((C N class) (g k a set)) #"lrgArgs C g k a /\ (pr g ll_env e. C /\ pr k ll_cont e. C) -> lrgFrameGood C a N"
			(each '(p1 x1 t1) `(Lsyl lrgArgTyped (iand (iand (Lsyl lrgArgsSet (iand ,(down (fst 'Lid)) ,(fst 'anr))) ,(down 'anr)) (Lsyl (bi1i lrgFrameAt) ,(snd 'anr))))))
		(theorem F lrgTypedC ((W B T S J K class)) #"T = S /\ J = K -> (pr B (pr T J) e. W <-> pr B (pr S K) e. W)" (proof (by congr)))
		(theorem F lrgIsFrameBy ((W B N class) (h set)) #"(~ paLT N (Tb1 u1) /\ lpg_rest N = blv_frameTypes N) /\ lpg_block W B (lpg_rest N) h -> blv_isFrame W B N"
			`(iand ,(fst 'anl) (!! xPut k1 xSetS (mpbird (Lsyl lrgTypedC (iand ,(sym (down (snd 'anl))) anr)) ,(down (snd 'anr))))))
		(theorem F lrgRestC ((N M class)) "N = M -> (lpg_rest N = blv_frameTypes N <-> lpg_rest M = blv_frameTypes M)" (proof (by congr)))
		(theorem F lrgRestTypes ((M class)) "pNat M -> lpg_rest (ms (ms (ms M))) = blv_frameTypes (ms (ms (ms M)))" '(mpbird (Lsyl lrgRestC lrgRestSize) lrlRestTypes))
		(theorem F lrgBlockFrame ((W B class) (j h set)) (str #"pNat j /\ lpg_block W B (lpg_rest " q ") h -> blv_isFrame W B " q)
			'(Lsyl lrgIsFrameBy (iand (Lsyl (iand lrgFrameSize lrgRestTypes) anl) anr)))
		(theorem F lrgToRowC ((A N M class)) "N = M -> (lrgRow A u1 N <-> lrgRow A u1 M)" (proof (by congr)))
		(define (saved-goes q)
			(str "(lrgRow a u1 " q #" /\ lra_few " q #") /\ (lpg_block W b (lpg_rest " q #") h /\ (lrgArgs C g k a /\ (pr g ll_env e. C /\ pr k ll_cont e. C)))"))
		(theorem F lrgFrameFitsNum ((W C class) (b a g k j h set)) (str #"pNat j /\ (" (saved-goes q) ") -> blv_fits W C (ll_frame b a) ll_cont")
			(let ((n `(Lsyl pSuccNat (Lsyl pSuccNat anl))))
				`(Lsyl (lrgFitsFrameAt xSetS xSetS (ax_mp (ax_mp xSetS lpqMsSet) lpqMsSet))
					(iand
						(iand (iand ,n (Lsyl lrgFewArgs (iand anl ,(snd (snd (fst 'anr))))))
							(Lsyl (lrgRowGivesAt ,(num-set 1) (ax_mp (ax_mp xSetS lpqMsSet) lpqMsSet))
								(iand (iand (La1i ,(nat 1)) ,n) (mpbid (Lsyl lrgToRowC (Lsyl lrgRowSize anl)) ,(fst (fst 'anr))))))
						(iand (Lsyl lrgBlockFrame (iand anl ,(fst (snd 'anr)))) (Lsyl lrgFrameGoodBy ,(snd (snd 'anr))))))))
		(theorem F lrgFrameFitsC ((W C Q P class) (b a g k h set)) (str "Q = P -> (" (saved-goes "Q") " <-> " (saved-goes "P") ")") (proof (by congr)))
		(theorem F lrgFrameFits ((W C class) (b a g k q r j h set))
			#"(lrgSaved C g k a q r j /\ lra_few q) /\ (lpg_block W b (lpg_rest q) h /\ (pr g ll_env e. C /\ pr k ll_cont e. C)) -> blv_fits W C (ll_frame b a) ll_cont"
			(let ((num (fst (fst (fst 'anl)))) (held (snd (fst (fst 'anl)))))
				`(Lsyl lrgFrameFitsNum (iand ,(fst num)
					(mpbid (Lsyl lrgFrameFitsC ,(snd num)) (iand (iand ,(fst held) ,(snd 'anl)) (iand ,(fst 'anr) (iand ,(snd held) ,(snd 'anr)))))))))
		(define F
			(fold (over-classes '(W C)) F
				(list (list 'lrgFrameFits '(b a g k q r j h)
					#"(lrgSaved C g k a q r j /\ lra_few q) /\ (lpg_block W b (lpg_rest q) h /\ (pr g ll_env e. C /\ pr k ll_cont e. C)) -> blv_fits W C (ll_frame b a) ll_cont"))))
		(define two (the 'two 'lraTwoSet))
		(theorem F lrgFrameNone ((W C class) (b g k h f set))
			#"lpg_block W b (lpg_rest (Tb1 u1)) h /\ lrgHold C g k f -> blv_fits W C (ll_frame b (lra_two2 g k)) ll_cont"
			`(Lsyl (lrgFrameFitsAt xSetS lraTwoSet xSetS xSetS ,(num-set 3) ,(num-set 0) ,(num-set 0) xSetS)
				(iand (iand (La1i lrgSavedNone) (iand (La1i ,(nat 3)) (La1i (ax_mp tru lrgFew3)))) (iand anl ,(snd 'anr)))))

		# -- What an op gives with the environment G
		(def F local lrgGivesAt ((W G V C class)) wff "pr G ll_env e. C -> blv_fits W C V ll_value")
		(def F local lrgGives ((W G V class) (dummy c set)) wff "A. c lrgGivesAt W G V c")
		(theorem F lrgGivesAtC ((W G V C D class)) "C = D -> (lrgGivesAt W G V C <-> lrgGivesAt W G V D)" (proof (by congr)))
		(theorem F lrgGivesC ((W G V U class)) "V = U -> (lrgGives W G V <-> lrgGives W G U)" (proof (by congr)))
		(theorem F lrgGivesSet ((W G V class) (c set)) "lrgGives W G V -> lrgGivesAt W G V c" (use-all '(c1) '(c) 'lrgGivesAtC))
		(theorem F lrgVarGives ((W class) (g i j set)) #"lra_few i /\ lra_many j -> lrgGives W g (ll_var g i j)" (each '(c1) '(Lsyl lrgFitsVar (iand anr anl))))
		(theorem F lrgConstGives ((W class) (g v set)) "T. -> lrgGives W g (ll_const v)" (each '(c1) `(Lsyl lrgFitsConst ,refl)))
		(theorem F lrgClosureGives ((W class) (g q b set)) #"blv_isLambda W b /\ lra_takes q -> lrgGives W g (ll_closure q b g)"
			(each '(c1) '(Lsyl lrgFitsClosure (iand anr anl))))

		# -- The bodies. With the names c1, from the next free name h1 on; IS says what the item is, READY what holds for it
		(theorem F lrgFineNC ((W N M C J class)) "N = M -> (blv_fine W N C J <-> blv_fine W M C J)" (proof (by congr)))
		(define (good lemma is body)
			(let ((r `(Lsyl ,lemma (iand ,(down is) anr))))
				`(!! iald c1 (!! iald h1 (exp ,(if (memq lemma '(lrgReadyDo lrgReadyArgs))
					`(mpbird (Lsyl lrgFineNC ,(fst r)) ,(body (fst (snd r)) (snd (snd r)) #false))
					`(mpbird (Lsyl lrgFineNC ,(fst (fst r))) ,(body (fst (snd (fst r))) (snd (snd (fst r))) (snd r)))))))))
		(define (num hold) (fst (fst hold)))
		# the body with the value V of the type T in the name f, then the body J, of the tree K
		(define (let-in v type k most fits rest) `(Lsyl (lrgFineLetAt xSetS xSetS ,(tset v) ,(tset k) ,(tset type)) (iand (iand ,most ,fits) ,rest)))
		# the body of an item by what it says for the names with 1 more
		(define (by-good type said ready) `(Lmpd ,ready (Lsyl (lrgGoodSetAt ,(tset (put 'c1 'f type)) smMsSet) ,said)))
		(define (most hold low) `(Lsyl lrgMost (iand ,(num hold) ,low)))
		(define (gives p env) `(Lmpd ,env (Lsyl lrgGivesSet ,(down p))))
		(define (goes hold) (fst (snd hold)))

		(theorem F lrgOpGood ((W class) (x t g k f v set)) #"x = lra_do t g k f /\ lrgGives W g v -> lrgGood W x (yb_let f v (ll_return k f))"
			(good 'lrgReadyDo 'anl
				(λ (hold low _)
					(let ((after `(Lsyl ,(more value) ,hold)))
						(let-in 'v value '(13 k . f) (most hold low) (gives 'anr (goes hold))
							`(Lsyl (lrgFineReturnAt smMsSet ,(tset (put 'c1 'f value)) xSetS xSetS) (iand ,(snd (snd after)) ,(new 'f value))))))))
		(theorem F lrgCallGood ((W class) (x l t g k f j set)) #"(x = lra_do t g k f /\ ~ paLT u40 f) /\ lrgGood W (lra_args l g k f mz) j -> lrgGood W x j"
			(good 'lrgReadyDo '(Lsyl anl anl)
				(λ (hold low _)
					`(Lmpd (Lsyl (lrgArgsReadyAt xSetS xSetS xSetS xSetS ,(num-set 0)) (iand ,hold (Lsyl lrgWaitsNone (iand ,(num hold) ,(down (snd 'anl))))))
						(Lsyl (lrgGoodSetAt xSetS xSetS) ,(down 'anr))))))
		(theorem F lrgWithGood ((W class) (x t n u a g k f v w j set))
			#"(x = lra_do t g k f /\ ~ paLT u40 f) /\ ((lra_with n u a g k (ms f) f w /\ lrgGives W g v) /\ lrgGood W w j) -> lrgGood W x (yb_let f v j)"
			(good 'lrgReadyDo '(Lsyl anl anl)
				(λ (hold low _)
					(let-in 'v value 'j (most hold low) (gives (snd (fst 'anr)) (goes hold))
						(by-good value (down (snd 'anr))
							`(Lsyl (lrgWithReadyAt xSetS xSetS xSetS xSetS xSetS smMsSet xSetS xSetS)
								(iand ,(down (fst (fst 'anr))) (iand (iand (Lsyl ,(more value) ,hold) (Lsyl lrgLowNext (iand ,(num hold) ,(down (snd 'anl))))) ,(new 'f value)))))))))
		(define (after-frame hold low u said)
			(by-good cont said `(Lsyl (lrgDoReadyAt ,(tset u) xSetS xSetS smMsSet) (iand (Lsyl lrgHoldCont ,hold) ,low))))
		(define frame-tree `(15 4 b . ,two))
		(theorem F lrgFrameWay ((W class) (x t a b g k f h j set))
			#"((x = lra_do t g k f /\ ~ paLT u40 f) /\ lpg_block W b (lpg_rest (Tb1 u1)) h) /\ lrgGood W (lra_do (lra_ex a) g f (ms f)) j -> lrgGood W x (yb_let f (ll_frame b (lra_two2 g k)) j)"
			(good 'lrgReadyDo (fst (fst 'anl))
				(λ (hold low _)
					(let-in frame-tree cont 'j (most hold low) `(Lsyl lrgFrameNone (iand ,(down (snd 'anl)) ,hold))
						(after-frame hold `(Lsyl lrgLowTwice (iand ,(num hold) ,(down (snd (fst 'anl))))) '(0 . a) (down 'anr))))))
		(theorem F lrgCutGood ((W class) (x t b g k f h set))
			(flat #"x = lra_do t g k f /\ lpg_block W b (lpg_rest (Tb1 u1)) h ->
				lrgGood W x (yb_let f (ll_frame b (lra_two2 g k)) (yb_let (ms f) (ll_const lm_nil) (ll_return f (ms f))))")
			(good 'lrgReadyDo 'anl
				(λ (hold low _)
					(let* ((next `(Lsyl lrgHoldCont ,hold)) (c (put 'c1 'f cont)) (last `(Lsyl (lrgHoldPutAt smMsSet ,(tset value) xSetS xSetS) ,next)))
						(let-in frame-tree cont `(5 ,suc (15 0 0 . 0) 13 f . ,suc) (most hold low) `(Lsyl lrgFrameNone (iand ,(down 'anr) ,hold))
							`(Lsyl (lrgFineLetAt smMsSet ,(tset c) ,(tset '(15 0 0 . 0)) ,(tset `(13 f . ,suc)) ,(tset value))
								(iand (iand (Lsyl lrgMostNext (iand ,(num hold) ,low)) (Lsyl (lrgFitsConstAt ,(tset '(0 . 0))) ,refl))
									(Lsyl (lrgFineReturnAt (ax_mp smMsSet lpqMsSet) ,(tset (put c suc value)) xSetS smMsSet)
										(iand ,(snd (snd last)) ,(new suc value))))))))))
		(theorem F lrgRecGood ((W class) (x t u r g k f j set))
			#"(x = lra_do t g k f /\ ~ paLT u40 f) /\ ((lrgMany r /\ lrgRecAll W r) /\ lrgGood W (lra_do u f k (ms f)) j) -> lrgGood W x (yb_let f (ll_rec r g) j)"
			(good 'lrgReadyDo '(Lsyl anl anl)
				(λ (hold low _)
					(let-in '(15 3 r . g) env 'j (most hold low) `(Lsyl lrgFitsRec (iand ,(goes hold) ,(down (fst 'anr))))
						(by-good env (down (snd 'anr))
							`(Lsyl (lrgDoReadyAt xSetS xSetS xSetS smMsSet) (iand (Lsyl lrgHoldEnv ,hold) (Lsyl lrgLowTwice (iand ,(num hold) ,(down (snd 'anl)))))))))))
		(theorem F lrgArmsGood ((W class) (x c e g k f v j h set))
			(flat #"x = lra_arms c e g k f v /\ (lrgGood W (lra_do (lra_ex e) g k (ms f)) j /\ lrgGood W (lra_do (lra_ex c) g k (ms f)) h) ->
				lrgGood W x (yb_let f (ll_isFalse v) (yb_branch f j h))")
			(good 'lrgReadyArms 'anl
				(λ (hold low typed)
					(let*
						((bit '(0 . 1))
							(arm (λ (u said) (by-good bit (down said)
										`(Lsyl (lrgDoReadyAt ,(tset u) xSetS xSetS smMsSet) (iand (Lsyl ,(more bit) ,hold) (Lsyl lrgUp (iand ,(num hold) ,low))))))))
						(let-in '(15 5 . v) bit '(7 f j . h) (most hold `(Lsyl lrgLower (iand ,(num hold) ,low))) `(Lsyl lrgFitsFalse ,typed)
							`(Lsyl (lrgFineBranchAt smMsSet ,(tset (put 'c1 'f bit)) xSetS xSetS xSetS)
								(iand ,(new 'f bit) (iand ,(arm '(0 . e) (fst 'anr)) ,(arm '(0 . c) (snd 'anr))))))))))
		(theorem F lrgNameGood ((W class) (x a t g k f v j set))
			#"x = lra_name a t g k f v /\ lrgGood W (lra_do t f k (ms f)) j -> lrgGood W x (yb_let f (ll_bind g v) j)"
			(good 'lrgReadyName 'anl
				(λ (hold low typed)
					(let-in '(15 6 g . v) env 'j (most hold `(Lsyl lrgLower (iand ,(num hold) ,low))) `(Lsyl lrgFitsBind (iand ,(goes hold) ,typed))
						(by-good env (down 'anr)
							`(Lsyl (lrgDoReadyAt xSetS xSetS xSetS smMsSet) (iand (Lsyl lrgHoldEnv ,hold) (Lsyl lrgUp (iand ,(num hold) ,low)))))))))

		# -- The bodies of calls
		(theorem F lrgFewC ((M N class)) (str "M = N -> (~ paLT " limit " M <-> ~ paLT " limit " N)") (proof (by congr)))
		(theorem F lrgValuesFew ((C class) (w m set)) (str #"lra_values w /\ lrgVals C w m -> ~ paLT " limit " m")
			(open 'anl (list '(k1) `(mpbird (Lsyl lrgFewC (Lsyl lrgCounted (iand ,(fst 'anr) ,(down 'anr)))) ,(snd (snd 'anr))))))
		(def F local lrgWait ((C V F M class)) wff #"(lrgVals C V M /\ pNat M) /\ ~ paLT (pAdd u40 M) F")
		(theorem F lrgCallEnd ((C class) (w h r m set)) (str #"(lra_passes w /\ lpg_order w mz (pr h r)) /\ lrgVals C w m -> pr h ll_value e. C /\ E. e (blv_isFew e /\ blv_values C e r)")
			(open (fst 'anl)
				(list '(k1)
					(let ((calls `(Lsyl lrgCalls (iand (iand ,(down (snd 'anl)) (mpbid (Lsyl lrgValsC (iand ,refl (Lsyl (lrgCountedAt xSetS smMsSet xSetS) (iand ,(fst 'anr) ,(down 'anr))))) ,(down 'anr)))
									,(fst (snd 'anr))))))
						`(iand ,(fst calls) ,(ex '(k1) `(iand (Lsyl lrgFewIs ,(snd 'anr)) ,(snd calls))))))))
		(theorem F lrgEndGood ((W class) (x l g k f w h r set))
			#"x = lra_args l g k f w /\ (lra_passes w /\ lpg_order w mz (pr h r)) -> lrgGood W x (ll_apply h r k)"
			(good 'lrgReadyArgs 'anl
				(λ (hold waits _)
					(open waits
						(list '(m1)
							(let ((end `(Lsyl lrgCallEnd (iand ,(downs 2 'anr) ,(fst (fst 'anr))))))
								(open (snd end)
									(list '(e1) `(Lsyl lrgFineApply (iand (iand ,(downs 2 (snd (snd hold))) ,(down (fst end))) anr))))))))))
		(theorem F lrgArgGood ((W class) (x l d g k f w v j set))
			(flat #"(x = lra_args l g k f w /\ lra_values w) /\ (lrgGives W g v /\ lrgGood W (lra_args d g k (ms f) (pr w f)) j) -> lrgGood W x (yb_let f v j)")
			(good 'lrgReadyArgs '(Lsyl anl anl)
				(λ (hold waits _)
					(open waits
						(list '(m1)
							(let*
								((hold (down hold)) (vals (fst (fst 'anr))) (m (snd (fst 'anr))) (nats `(iand ,(num hold) ,m)) (few `(Lsyl lrgValuesFew (iand ,(downs 2 (snd 'anl)) ,vals)))
									(moved `(Lsyl lrgValsMove (iand (Lsyl (lrgSubPutAt xSetS ,(tset value)) ,(fst hold)) ,vals))))
								(let-in 'v value 'j `(Lsyl lrgFewMost (iand (iand ,nats ,(snd 'anr)) ,few)) `(Lmpd ,(goes hold) (Lsyl lrgGivesSet ,(downs 2 (fst 'anr))))
									(by-good value (downs 2 (snd 'anr))
										`(Lsyl (lrgArgsReadyAt xSetS xSetS xSetS smMsSet (xSetP xSetS xSetS)) (iand (Lsyl ,(more value) ,hold)
											(Lsyl (lrgWaitsBy smMsSet) (iand (iand (Lsyl lrgValsPut (iand (iand ,m ,(new 'f value)) ,moved)) (Lsyl pSuccNat ,m))
												(Lsyl lrgWaitMore (iand ,nats ,(snd 'anr)))))))))))))))
		(theorem F lrgFewQ ((Q M class)) (str #"(pNat M /\ Q = ms (ms (ms M))) /\ lra_few Q -> ~ paLT " limit " M")
			`(Lsyl lrgFewLess (iand ,(fst 'anl) (mpbid (Lsyl lrgFewC ,(snd 'anl)) ,(snd 'anr)))))
		(theorem F lrgArgFrameGood ((W class) (x l a g k f w b p q r h j set))
			(flat #"(x = lra_args l g k f w /\ (lra_few q /\ lpg_saves g k w p q r)) /\ (lpg_block W b (lpg_rest q) h /\ lrgGood W (lra_do (lra_ex a) g f (ms f)) j) ->
				lrgGood W x (yb_let f (ll_frame b p) j)")
			(good 'lrgReadyArgs '(Lsyl anl anl)
				(λ (hold waits _)
					(open waits
						(list '(m1)
							(let*
								((hold (down hold)) (few (downs 2 (fst (snd 'anl)))) (saved `(Lsyl lrgSaves (iand ,(downs 2 (snd (snd 'anl))) ,(fst (fst 'anr)))))
									(counted `(iand (iand (iand ,(num hold) ,(snd (fst 'anr))) ,(snd 'anr)) (Lsyl lrgFewQ (iand ,(fst (fst saved)) ,few)))))
								(let-in '(15 4 b . p) cont 'j `(Lsyl lrgFewMost ,counted) `(Lsyl lrgFrameFits (iand (iand ,saved ,few) (iand ,(downs 2 (fst 'anr)) ,(snd hold))))
									(after-frame hold `(Lsyl lrgFewNext ,counted) '(0 . a) (downs 2 (snd 'anr))))))))))
	))
