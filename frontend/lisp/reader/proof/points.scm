# A dot in a list, and where the loop of its ) begins
(define-library (frontend lisp reader proof points)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend lisp reader proof tails) F) frontend/lisp/reader/proof/tails:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/points"))
		(import-unit F frontend/lisp/reader/proof/tails:F)
		(define (field j) `(ax_mp tru (iand (La1i ,(nat j)) (La1i ,(lt j 4)))))
		(define (pair a b) `(sylc xPairEq ,a ,b))

		(def F lrn_points ((M N B O E class)) wff
			(flat #"((lrn_kept M N B mz O O /\ lrn_kept M N B (ms O) E E) /\ lrn_stays M N B O u1) /\
				(lrn_stays M N B O u2 /\ lrn_slot N B O mz (Tb1 (Tb1 u1)))"))
		(def F lrn_pointed ((N B Q O L E K A J class)) wff #"(K = pr (lr_open mz A) J /\ lrn_some A) /\ lrn_top N B Q O L E (pr (lr_tail A) J)")
		(theorem F lrnAbove ((M N B S E A C Y class))
			#"lrn_kept M N B S E E /\ (((pNat S /\ pNat E) /\ (pNat A /\ pNat C)) /\ (~ paLT A S /\ ~ paLT E C)) -> lrn_kept M N B A C Y"
			`(Lsyl lrnNarrow (iand anl (iand ,(fst 'anr) (iand ,(snd 'anr) (orrd ,(snd (snd 'anr))))))))
		(theorem F lrnLastAbove ((M N B Q class) (v z o e d c set))
			(flat #"(lrn_kept M N B (ms o) e e /\ pNat o) /\ (lrn_seg M B Q v (lrn_at B z) (ms o) z c /\ (lrn_is M B Q z e d /\ lrn_slot M B z u2 mz)) ->
				lrn_seg N B Q v (lrn_at B z) (ms o) z c /\ (lrn_is N B Q z e d /\ lrn_slot N B z u2 mz)")
			(let* ((kept (fst 'anl)) (is (fst (snd 'anr))) (ends `(Lsyl lrn_isEnds ,is)) (z (fst (fst ends))) (e (snd (fst ends))) (z-e (snd ends)) (up-o `(iand ,(snd 'anl) ,(fst 'anr)))
					(up-ends `(Lsyl lrnUpEnds ,up-o)) (mso (fst (fst (fst up-ends)))) (z-o (snd (fst up-ends))) (less '(La1i lrnLessSelf)) (e-z `(Lsyl lrnLtNot (iand (iand ,z ,e) ,z-e))))
				`(iand
					(Lsyl lrnUpStays (iand ,up-o (iand (Lsyl lrnAbove (iand ,kept (iand (iand (iand ,mso ,e) (iand ,mso ,z)) (iand (Lsyl ordIrrefl ,mso) ,e-z)))) ,less)))
					(iand
						(Lsyl lrn_isStays (iand ,is (iand (Lsyl lrnAbove (iand ,kept (iand (iand (iand ,mso ,e) (iand ,z ,e)) (iand ,z-o (Lsyl ordIrrefl ,e))))) ,less)))
						(!! opsUse s1 (La1i lrnSuccSet) (Lsyl lrnNextSlot (iand
							(iand (mpbird (Lsyl lrnKeptFromC anr) ,(down kept)) (iand (iand ,(down z) ,(down e)) (iand (mpbird (noteqd (Lsyl lrnLtRightC anr)) ,(down z-o)) ,(down z-e))))
							,(down (snd (snd 'anr))))))))))

		(theorem F lrnSomeOf ((d c set)) #"lrn_some (lm_pair d c)"
			`(ax_mp tru (!! xPut x1 xSetS (!! xPut a1 xSetS ,(pair refl (pair (sym (at 2 1)) (sym (at 2 2))))))))
		(theorem F lrnPointedC ((N B Q O L E K A J C I class)) #"A = C /\ J = I -> (lrn_pointed N B Q O L E K A J <-> lrn_pointed N B Q O L E K C I)" (proof (by congr)))
		(theorem F lrnPointedPut ((N B Q O L E K class) (x y set) (bound a j set)) #"lrn_pointed N B Q O L E K x y -> E. a E. j lrn_pointed N B Q O L E K a j"
			`(!! xPut a xSetS (!! xPut j xSetS (mpbird (Lsyl lrnPointedC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F lrnPartLAC ((M B Q V L S E A C D class)) #"L = C /\ A = D -> (lrn_part M B Q V L S E A <-> lrn_part M B Q V C S E D)" (proof (by congr)))
		(theorem F pub lrn_setsPoint ((bound a j set) (M N B Q class) (o l e k set))
			#"(lrn_top M B Q o l e k /\ lrn_slot M B o mz (Tb1 u1)) /\ (~ l = mz /\ lrn_points M N B o e) -> E. a E. j lrn_pointed N B Q o l e k a j"
			(open '(Lsyl anl anl) (list '(q v x f i)
				(let* ((slots (fst (fst (fst 'anr)))) (o (fst (snd (fst (fst 'anr))))) (part (snd (snd (fst (fst 'anr))))) (outer (snd (snd (fst 'anr)))) (k-is (snd 'anr))
						(points '(Lsyl anr (Lsyl anr anl))) (kept (fst (fst points))) (l-not '(Lsyl anl (Lsyl anr anl)))
						(kind '(Lsyl anr (Lsyl anl anl)))
						(f-is `(Lsyl lrnOpenedList (mpbid (Lsyl lrnOpensC (Lsyl lrnSlotOne (iand ,(fst slots) ,kind))) ,(fst (snd (fst 'anr)))))))
					(open part
						(list '() `(sylc absurd ,(down l-not) ,(fst (fst 'anr))))
						(list '(z d c)
							(let* ((x-is (snd (fst 'anr))) (last `(Lsyl lrnLastAbove (iand (iand ,(down (snd kept)) ,(down o)) ,(snd 'anr)))) (some `(mpbird (Lsyl lrnSomeC ,x-is) (La1i lrnSomeOf))))
								`(Lsyl (!! lrnPointedPut a j) (iand
									(iand ,(down (tr k-is (pair f-is refl))) ,some)
									(Lsyl (lrnTopPut ,(num-set 7) xSetS xSetS (xSetP ,(num-set 1) xSetS)) (iand
										(iand (iand ,(down (snd (snd points))) (Lsyl lrnStays (iand ,(down (snd (fst points))) ,(down (snd slots)))))
											(iand ,(down o) (mpbird (Lsyl lrnPartLAC ,(fst 'anr)) (Lsyl lrnPartPut ,last))))
										(iand (Lsyl lrnOpensTail ,some)
											(Lsyl lrn_outerStays (iand ,(down outer) (iand (iand ,(down (fst kept)) (iand ,(down (fst (snd points)))
												(exp (sylc absurd (La1i ,(ne 3 6)) (Lsyl lrnSlotOne (iand ,(downs 2 kind) anr)))))) (La1i lrnLessSelf))))))))))))))))

		(def F lrn_looksFrom ((M B Q O Z T A class)) wff
			#"(lrn_slot M B O u1 (lrn_at B A) /\ lrn_ahead M B Q A Z) /\ (lrn_slot M B Z u2 (lrn_at B T) /\ (pNat T /\ paLT Z T))")
		(theorem F lrnLooksC ((M B Q O Z T A C class)) #"A = C -> (lrn_looksFrom M B Q O Z T A <-> lrn_looksFrom M B Q O Z T C)" (proof (by congr)))
		(theorem F lrnSlotValueC ((M B I J X Y class)) #"X = Y -> (lrn_slot M B I J X <-> lrn_slot M B I J Y)" (proof (by congr)))
		(theorem F lrnLtOver ((Z C T class)) #"((pNat Z /\ pNat C) /\ paLT Z C) /\ (pNat T /\ ~ paLT T C) -> paLT Z T" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub lrn_dotLoop ((bound a set) (M B Q class) (o l e k z t set)) #"lrn_dotted M B Q o l e k z t -> E. a lrn_looksFrom M B Q o z t a"
			(open 'Lid (list '(v x d h c j)
				(let* ((before (fst 'anr)) (nodes (snd before)) (t-c (fst (snd (snd nodes)))) (t-slot (snd (snd (snd nodes)))))
					(open `(Lsyl (!! lrnEntryFrom b) ,(fst (fst nodes))) (list '(b)
						`(!! xPut a xSetS (mpbird (Lsyl lrnLooksC anr) ,(down `(iand
							(iand (mpbid (Lsyl lrnSlotValueC ,(fst 'anr)) ,(down (fst (fst (fst before))))) ,(snd (snd 'anr)))
							(iand ,(down t-slot) (iand ,(down (fst t-c)) (Lsyl lrnLtOver (iand (Lsyl lrn_isEnds ,(down (snd (fst nodes)))) ,(down t-c)))))))))))))))
))
