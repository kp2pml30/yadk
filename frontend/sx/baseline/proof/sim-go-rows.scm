# `sks_go` at the rows left of a match, and what the queue of a step places
(define-library (frontend sx baseline proof sim-go-rows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) open sym)
		(only (frontend sx baseline proof queue-loop) facts)
		(only (frontend sx baseline proof sim-go-pats) go never down)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-rows) F) frontend/sx/baseline/proof/sim-rows:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-go-rows"))
		(import-unit F frontend/sx/baseline/proof/sim-rows:F)
		(define V 'xSetS)

		# -- What is 1st in the queue of a step is placed at the next number

		(define (queued val) (string-append "(skq_placed Q A N D L /\\ sk_step D L A = " val " C I) /\\ (xSet E /\\ pr mz E e. sxd_elems I) -> E. k skq_placed Q A (natv L) E k"))
		(define (by-queue thm)
			`(!! opsUse i0 (La1i ,(num 0)) (!! opsUse e0 (Lsyl anl (Lsyl anr anl)) ,(map-ex '(k)
				`(Lsyl (!! ,thm k) (iand ,(down 'anl 2) (sylc xElL (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))) ,(down '(Lsyl anr anr) 2))))
				`(mpbid (Lsyl congr_skq_placed (iand ,refl (iand ,refl (iand
						(mEqTrd (sylc pAddEq ,refl ,(at 3 1)) (Lsyl pAdd0 (Lsyl natvNat (Lsyl (Lsyl anl anr) (Lsyl anl (Lsyl skq_type ,(down '(Lsyl anl anl) 3)))))))
						(iand ,(at 3 2) ,refl))))) anr)))))
		(theorem F sksItemFirst ((Q A N D L C I E class) (bound k set)) (queued "sx_mGo") (by-queue 'skq_item))
		(theorem F sksLaterFirst ((Q A N D L C I E class) (bound k set)) (queued "sx_mEnd") (by-queue 'skq_later))
		(theorem F sksFirstOf ((E I class)) #"sx_isSDo E /\ sx_isList sxt_SDo I -> xSet E /\ pr mz E e. sxd_elems (sx_Cons E I)"
			`(iand (Lsyl sx_indSet anl) (mpbird (Lsyl skqIn (Lsyl skqElemsCons (iand (Lsyl sx_isSDo_el anl) anr))) (Lsyl skqFirst (Lsyl sx_indSet anl)))))

		# -- The step

		(theorem F sksFifteen () #"natv (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z)))) = Tb1 (Tb1 (Tb1 u1))"
			(let* ((n0 'sx_isNat_Z) (next (λ (n) `(ax_mp ,n sx_isNat_B1))) (n1 (next n0)) (n2 (next n1)) (n3 (next n2))
					(up1 (λ (n p) `(mEqTr (ax_mp ,n natv_B1) (ax_mp ,p Tb1eq)))))
				(up1 n3 (up1 n2 (up1 n1 (up1 n0 'natv_Z))))))
		(theorem F sksGoRows ((X Q A N C J class) (r e w n l z s set))
			(string-append "(((sx_isList sxt_SRow r /\\ sx_isSExp e) /\\ (sx_isSEnv w /\\ sx_isNat n)) /\\ sks_sim Q A (sx_dRows r e w n) z s) /\\ "
				"(skq_placed Q A N (sx_dRows r e w n) l /\\ sk_step (sx_dRows r e w n) l A = sx_mGo C J) -> sksGoes X Q A C z s")
			(let*
				((b1 (λ (s) `(ax_mp ,s sx_B1_set)))
(step (λ (n) (down '(Lsyl anr anr) n))) (sim (λ (n) (down (pth 'anl 'anr) n))) (placed (λ (n) (down '(Lsyl anl anr) n)))
					(e-ty (λ (n) (down (pth 'anl 'anl 'anl 'anr) n))) (w-ty (λ (n) (down (pth 'anl 'anl 'anr 'anl) n))) (n-ty (λ (n) (down (pth 'anl 'anl 'anr 'anr) n)))
					(is '(Lsyl anr anr)) (types '(Lsyl anl anr))
					(r-is (λ (n) `(mEqTrd ,(down is (- n 1)) (sylc sx_Cons_eq ,(down is (- n 2)) ,refl))))
					(first (λ (fail) `(Lsyl sksGoesHere (Lsyl (!! sksRowsFirst d1 ,(car fail)) (iand
						(iand (iand (iand ,(down types 2) ,(down (pth 'anr 'anl 'anr) 3)) (iand ,(e-ty 4) ,(w-ty 4))) (iand ,(r-is 4) ,(down is 1)))
						(iand ,(sim 4) ,(cdr fail)))))))
					(goes (λ (thm fail) (let ((val `(Lsyl ,thm ,(facts (r-is 4) (down is 1) (if (eq? thm 'sksStepLastRow) 'anr `(mEqTrd (Lsyl sx_headEq ,is) (La1i sx_headNode))))))) (go val (step 4) (first (fail val)))))))
				(open `(Lsyl (!! skqLists a1 l1 m1 m2) ,(pth 'anl 'anl 'anl 'anl))
					(list '() (never 'mEnd '(Lsyl sksStepNoRow anr) (step 1)))
					(list '(a1 l1) (open `(Lsyl (!! sksSRow q1 j1 m1 m2) (Lsyl sx_isSRow_elE ,(pth 'anr 'anl 'anl)))
						(list '(q1 j1) (open `(Lsyl (!! skqOptions b1 m1) (sylc sk_bodyTy ,(e-ty 2) ,(pth 'anr 'anl 'anr)))
							(list '() (never 'mBad `(Lsyl sksStepNoBody (iand ,(r-is 3) anr)) (step 3)))
							(list '(b1) (open `(Lsyl (!! skqLists a2 l2 m1 m2) ,(down (pth 'anr 'anl 'anr) 2))
								(list '() (goes 'sksStepLastRow (λ (val) (cons (b1 (b1 (b1 (b1 'sx_Z_set)))) '(orld (La1i sksFifteen))))))
								(list '(a2 l2) (goes 'sksStepRow (λ (val) (cons V
									`(orrd (Lsyl (!! sksItemFirst d1) (iand (iand ,(placed 4) ,val)
										(Lsyl sksFirstOf (iand (Lmpd ,(n-ty 4) (sxn_syl3 sx_isSDo_dRows ,(down (pth 'anr 'anl 'anr) 3) ,(e-ty 4) ,(w-ty 4))) (La1i sx_isList_Nil)))))))))))))))))))))
