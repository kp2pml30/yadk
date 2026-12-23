# The blocks that a step of the compiler queues: the 1st one is placed at the next number, the 2nd one after it
(define-library (frontend sx baseline proof sim-queue)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) open sym)
		(only (frontend sx baseline proof queue-loop) clash-nodes)
		(frontend sx baseline proof tac)
		(prefix (only (frontend sx baseline proof sim-state) F) frontend/sx/baseline/proof/sim-state:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sim-queue"))
		(import-unit F frontend/sx/baseline/proof/sim-state:F)
		(define V 'xSetS)
		(define (down p n) `(Lsyl ,p ,(up n)))

		(theorem F sksConsTy ((T E I class)) #"sx_isList T (sx_Cons E I) -> E e. T /\ sx_isList T I"
			(open '(!! skqLists a l m1 m2)
				(list '() (clash-nodes 'Cons 'Nil 'anr))
				(list '(a l) `(iand (mpbird (Lsyl skqOfC (Lsyl sx_Cons_inj1 ,(snd 'anr))) ,(pth 'anr 'anl 'anl)) (mpbird (Lsyl skqListC (Lsyl sx_Cons_inj2 ,(snd 'anr))) ,(pth 'anr 'anl 'anr))))))
		(define (step val i) (string-append "skq_placed Q A N D L /\\ sk_step D L A = " val " C " i))
		(define types '(Lsyl anl (Lsyl skq_type anl)))
		(define step-ty `(mpbid (Lsyl skqMoveC anr) (sxn_syl3 sk_stepTy ,(fst types) ,(pth types 'anr 'anl) ,(pth types 'anr 'anr))))
		(theorem F sksItemTy ((Q A N D L C I class)) (string-append (step "sx_mGo" "I") " -> sx_isSDo C /\\ sx_isList sxt_SDo I") `(Lsyl skqGoTy ,step-ty))
		(theorem F sksLaterTy ((Q A N D L C I class)) (string-append (step "sx_mEnd" "I") " -> sx_isList sxt_SDo I") `(Lsyl anr (Lsyl skqEndTy ,step-ty)))

		# the item E of a queue I at the position J, by THM
		(define (queued val j n) (string-append "(" (step val "I") ") /\\ (xSet E /\\ pr " j " E e. sxd_elems I) -> E. k skq_placed Q A " n " E k"))
		(define (by-queue thm zero sum)
			`(!! opsUse i0 (La1i ,zero) (!! opsUse e0 (Lsyl anl (Lsyl anr anl)) ,(map-ex '(k)
				`(Lsyl (!! ,thm k) (iand ,(down 'anl 2) (sylc xElL (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))) ,(down '(Lsyl anr anr) 2))))
				`(mpbid (Lsyl congr_skq_placed (iand ,refl (iand ,refl (iand
						(mEqTrd (sylc pAddEq ,refl ,(at 3 1)) (Lsyl ,sum (Lsyl natvNat (Lsyl (Lsyl anl anr) (Lsyl anl (Lsyl skq_type ,(down '(Lsyl anl anl) 3)))))))
						(iand ,(at 3 2) ,refl))))) anr)))))
		(theorem F sksAddOne ((A class)) #"pNat A -> pAdd A (ms mz) = ms A" `(mEqTrd (sylc skqAddM Lid (La1i pZeroNat)) (Lsyl pAdd0 pSuccNat)))
		(define one-set `(ax_mp ,(num 0) sksMsSet))
		(theorem F sksItemAt ((Q A N D L C I E class) (bound k set)) (queued "sx_mGo" "mz" "(natv L)") (by-queue 'skq_item (num 0) 'pAdd0))
		(theorem F sksLaterAt ((Q A N D L C I E class) (bound k set)) (queued "sx_mEnd" "mz" "(natv L)") (by-queue 'skq_later (num 0) 'pAdd0))
		(theorem F sksLaterAt1 ((Q A N D L C I E class) (bound k set)) (queued "sx_mEnd" "(ms mz)" "(ms (natv L))") (by-queue 'skq_later one-set 'sksAddOne))
		(theorem F sksElemsFirst ((T E I class)) #"sx_isList T (sx_Cons E I) -> xSet E /\ pr mz E e. sxd_elems (sx_Cons E I)"
			(note 'sksConsTy (let ((set '(Lsyl sxx_elSet (Lsyl anl anr)))) `(iand ,set (mpbird (Lsyl skqIn (Lsyl skqElemsCons anr)) (Lsyl skqFirst ,set))))))
		(theorem F sksElemsNext ((T E G I class)) #"sx_isList T (sx_Cons E (sx_Cons G I)) -> xSet G /\ pr (ms mz) G e. sxd_elems (sx_Cons E (sx_Cons G I))"
			(note 'sksConsTy (note '(Lsyl sksElemsFirst (Lsyl anr anr))
				`(iand (Lsyl anl anr) (mpbird (Lsyl skqIn (Lsyl skqElemsCons ,(at 2 1))) (Lsyl skqNext (iand (iand (La1i pZeroNat) (Lsyl anl anr)) (Lsyl anr anr))))))))

		(define first "(sx_Cons E I)")
		(theorem F sksItem ((Q A N D L C I E class) (bound k set)) (string-append (step "sx_mGo" first) " -> E. k skq_placed Q A (natv L) E k")
			'(Lsyl (!! sksItemAt k) (iand Lid (Lsyl sksElemsFirst (Lsyl anr sksItemTy)))))
		(theorem F sksLater ((Q A N D L C I E class) (bound k set)) (string-append (step "sx_mEnd" first) " -> E. k skq_placed Q A (natv L) E k")
			'(Lsyl (!! sksLaterAt k) (iand Lid (Lsyl sksElemsFirst sksLaterTy))))
		(theorem F sksLater1 ((Q A N D L C I E G class) (bound k set)) (string-append (step "sx_mEnd" "(sx_Cons E (sx_Cons G I))") " -> E. k skq_placed Q A (ms (natv L)) G k")
			'(Lsyl (!! sksLaterAt1 k) (iand Lid (Lsyl sksElemsNext sksLaterTy))))))
