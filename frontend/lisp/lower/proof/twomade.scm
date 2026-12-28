# A store with 2 new objects, each of which the program still writes
(define-library (frontend lisp lower proof twomade)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof digitnew) F) frontend/lisp/lower/proof/digitnew:)
		(prefix (only (frontend lisp lower proof aside) F) frontend/lisp/lower/proof/aside:)
		(prefix (only (frontend lisp lower proof beside) F) frontend/lisp/lower/proof/beside:)
		(prefix (only (frontend lisp lower proof thens) F) frontend/lisp/lower/proof/thens:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/twomade"))
		(import-unit F frontend/lisp/lower/proof/digitnew:F)
		(import-unit F frontend/lisp/lower/proof/aside:F)
		(import-unit F frontend/lisp/lower/proof/beside:F)
		(import-unit F frontend/lisp/lower/proof/thens:F)

		(theorem F ltmHereI ((H class) (o set) (bound v set)) #"E. v pr o v e. H -> lzHere H o" 'Lid)
		(theorem F ltmHere ((H K class) (o set) (bound v set)) #"lz_grows H K /\ lzHere H o -> lzHere K o"
			(uses '(v) '(Lsyl (!! lzHereE v) anr) `(Lsyl lzHereI (Lmpd anr (Lsyl lzAsideMore ,(fst (up 1)))))))
		(theorem F ltmNew ((H K T class) (o p set) (bound a v a1 v1 set)) #"(lz_newIn H K o /\ lz_newIn K T p) /\ ~ p = o -> lz_newIn H (lz_less T o) p"
			(let ((first (λ (p) (pth p 'anl 'anl))) (last (λ (p) (pth p 'anl 'anr))))
				`(Lsyl (!! lzNewI a v) (iand
					(iand
						(Lsyl lz_growsThen (iand (Lsyl lz_lessGrows ,(first (up 0))) (Lsyl lz_lessMore (Lsyl lzGrowsNew ,(last (up 0))))))
						(mtd (Lsyl (!! lzNewNone v) ,(last (up 0))) (exp (Lsyl (!! lzHereE v) (Lsyl (!! ltmHere a1)
							(iand (Lsyl lzGrowsNew ,(first 'anl)) (Lsyl (!! ltmHereI v) anr)))))))
					(!! iald a (!! iald v (exp (casesd (exp (orld anr)) (exp (orrd
						,(let ((in `(Lsyl (bi1i lzLessAt) ,(snd (up 1)))) (base (fst (up 1))))
							`(Lsyl (!! lzIsOld a1 v1) (iand ,(first base) (iand ,(snd in) (Lsyl (!! lzIsOld a1 v1) (iand ,(last base) (iand anr ,(fst in))))))))))))))))))
		(theorem F ltmSwap ((H K N F M D class) (t o p set) (bound q r a v a1 v1 w set))
			"lz_counting H K N F o /\\ lz_counting K t M D p -> lz_counting H (lz_less t o) M D p /\\ lz_counting (lz_less t o) t N F o"
			(uses '(q) `(Lsyl (!! lzOnlyOctetsE q) ,(pth 'anl 'anr 'anl)) (uses '(r) `(Lsyl (!! lzOnlyOctetsE r) ,(pth (up 1) 'anr 'anr 'anl))
				(note `(Lsyl lz_objStays (iand ,(pth (up 2) 'anr 'anl 'anr 'anl) ,(fst (at 2 1))))
					(let ((first (λ path (apply pth (append (list (up 3) 'anl) path)))) (last (λ path (apply pth (append (list (up 3) 'anr) path)))) (apart (fst 'anr)))
						(note `(Lsyl lz_lessStore (Lsyl anl (Lsyl lz_countingStore ,(snd (up 3)))))
							(let ((first (λ path `(Lsyl ,(apply first path) anl))) (last (λ path `(Lsyl ,(apply last path) anl))) (kept (at 4 3)))
								`(iand
									(iand
										(iand ,(first 'anl 'anl) (iand (Lsyl (!! ltmNew a v a1 v1) (iand (iand ,(first 'anl 'anr 'anl) ,(last 'anl 'anr 'anl)) ,(fst kept))) ,(last 'anl 'anr 'anr)))
										(iand (Lsyl (!! lzOnlyI r) ,(ex '(r) `(iand (Lsyl lz_lessObject (iand ,(fst (at 4 2)) ,(fst kept))) ,(snd (at 4 2))))) ,(last 'anr 'anr)))
									(iand
										(iand anr (iand (La1i lz_lessNew) ,(first 'anl 'anr 'anr)))
										(iand (Lsyl (!! lzOnlyI q) ,(ex '(q) `(iand ,(snd kept) ,(snd (at 4 1))))) ,(first 'anr 'anr)))))))))))
		(theorem F ltmC ((H N F X M D Y J A B class) (t j set))
			#"j = J /\ (Y = A /\ X = B) -> (lz_madeAt H j M D Y /\ lz_madeAt j t N F X <-> lz_madeAt H J M D A /\ lz_madeAt J t N F B)" (proof (by congr)))
		(define goal #"lz_madeAt H K N F X /\ lz_madeAt K t M D Y -> E. j (lz_madeAt H j M D Y /\ lz_madeAt j t N F X)")
		(theorem F ltmTwice ((H K N F X M D Y class) (t set) (bound j o p q r a v a1 v1 w d k q1 set)) goal
			(uses '(o) '(Lsyl (!! ldlMadeE o) anl) (uses '(p) `(Lsyl (!! ldlMadeE p) ,(snd (up 1)))
				(put-as 'j '(!! lz_lessSet d k q r a v)
					`(mpbird (Lsyl ltmC (iand anr (iand ,(fst (at 3 2)) ,(fst (at 3 1)))))
						,(note `(Lsyl (!! ltmSwap q r a v a1 v1 w) (iand ,(snd (at 3 1)) ,(snd (at 3 2))))
							`(iand (Lsyl (!! lnwObj q) ,(fst 'anr)) (Lsyl (!! lnwObj q) ,(snd 'anr)))))))))
		(theorem F pub lz_madeTwice ((H K N F X M D Y class) (t set) (bound j set)) goal
			(named '(!! ltmTwice j q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12)))
))
