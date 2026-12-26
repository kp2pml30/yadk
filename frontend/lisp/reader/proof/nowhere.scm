# A cursor is a pair, so no record begins at `mz`, where an empty stack has the cursor
(define-library (frontend lisp reader proof nowhere)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset meet at-of clashed)
		(only (frontend lisp reader proof rounds) with-class in-class)
		(prefix (only (frontend lisp reader proof nested) F) frontend/lisp/reader/proof/nested:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/nowhere"))
		(import-unit F frontend/lisp/reader/proof/nested:F)

		(theorem F lrlNoneC ((X Y class)) "X = Y -> (X = mz <-> Y = mz)" 'Teqeq1)
		(theorem F lrlPlaceSome ((U class) (p t set)) "U = blv_at p t -> ~ U = mz" '(mpbird (noteqd lrlNoneC) (La1i (xPairNe xSetS))))
		(theorem F lrlRecordSome ((O U R E V class)) "blv_record O U R E V -> ~ U = mz"
			(with-dummies (d1 d2 d3 d4 d5 d6 d7) (open 'Lid (list '(p1 t1) `(Lsyl lrlPlaceSome ,(fst (fst 'anr)))))))
		# from the fact of a case, by its parts, the first one first
		(define (record . parts) (list 'Lsyl 'lrlRecordSome (fold (λ (p part) (part p)) 'anr parts)))
		(theorem F lrlOpSome ((O C L N U F V class)) "blv_lispOp O C L N U F V -> ~ U = mz"
			(open 'Lid
				(list '(c1 s1) (record snd snd))
				(list '(g1 i1 j1) (record snd fst))
				(list '(x1) (record snd))
				(list '(q1 b1 g1 a1 m1) (record snd snd fst))
				(list '(r1 g1 m1 w1) (record snd fst snd fst))
				(list '(g1 x1) (record snd fst))
				(list '(b1 x1 a1 e1) (record snd snd fst))))
		(theorem F lrlCodeSome ((O C L class) (u n k v set)) "blv_code O C L u n k v -> ~ u = mz"
			(let ((from (λ (tree p) `(mpbird (noteqd (Lsyl lrlNoneC ,((at-of (meet '((u . n) k . v) (cons '(u1 . n1) (cons tree 'v1)) (tr (sym '(Lsyl anr anl)) (snd 'anr)))) 'u))) ,p))))
				`(!! srdInv y1 i1 z1 lrlCodeMono ,(open '(Lsyl (bi1i lrlCodeAt) (Lsyl anr anl))
					(list '(u1 n1 f1 k1 v1 w1) (from '(5 n1 f1 . k1) `(Lsyl lrlOpSome ,(fst (fst 'anr)))))
					(list '(u1 n1 x1 k1 j1 v1 w1 e1) (from '(7 x1 k1 . j1) (record fst fst)))
					(list '(u1 n1 k1 x1 v1) (from '(13 k1 . x1) (record fst)))
					(list '(u1 n1 x1 l1 k1 e1 v1) (from '(14 x1 l1 . k1) (record fst fst)))))))

		# -- What the block at work has written ends where it began
		(define groups '((M C L class)))
		(define (tuple vs) (str "pr " (car vs) " (pr " (cadr vs) " (pr " (caddr vs) " " (car (cdddr vs)) "))"))
		(define (claim vs) (str (cadr vs) " = mz"))
		(define F (with-class F "lrlNoStart" groups '(o v h k) tuple '(o v h . k) claim))
		(theorem F lrlNoStartKept ((M C L class) (i o v h k set) (bound z set))
			#"A. z (z es. i -> z ec. lrlNoStartAll M C L) /\ pr o (pr v (pr h k)) e. i -> pr o (pr v (pr h k)) e. lrlNoStartAll M C L" '(:steps (by decide lrlNoStartAll)))
		(theorem F lrlNoStartStep ((M C L class) (i y o v h k set) (bound z set))
			#"(A. z (z es. i -> z ec. lrlNoStartAll M C L) /\ lrlWorkEdge M C L mz mz i y) /\ y = pr o (pr v (pr h k)) -> v = mz"
			(let ((no (λ (member some) `(sylc absurd ,some (Lsyl lrlNoStartUse (Lsyl (!! lrlNoStartKept z) (iand ,(fst (fst 'anl)) ,member)))))) (facts (fst 'anr)))
				(open (snd 'anl)
					(list '() ((at-of (meet '(o v h . k) '(0 0 0 . 0) (tr (sym (snd 'anl)) 'anr))) 'v))
					(list '(o1 f1 v1 w1 n1 k1) (no (fst facts) `(Lsyl lrlOpSome ,(snd facts))))
					(list '(o1 x1 v1 w1 n1 k1) (no (fst facts) `(Lsyl lrlRecordSome ,(snd facts))))
					(list '(o1 x1 v1 w1 n1 k1 j1 e1) (no (fst (fst facts)) `(Lsyl lrlRecordSome ,(snd (fst facts))))))))
		(define F (in-class F "lrlNoStart" groups '(o v h k) tuple claim "lrl_workRule M C L mz mz" 'lrlWorkAt))
		(define place '(La1i (xSetP xSetS xSetS)))
		(theorem F lrlWorkNowhere ((M C L class) (o l e h k set) (H wff)) "lrl_work M C L mz mz o (blv_at l e) h k -> H"
			`(!! opsUse v1 ,place (sylc absurd (Lsyl lrlPlaceSome anr) (Lsyl lrlNoStartEach (mpbird (Lsyl lrlWorkC (iand ,refl (iand anr (iand ,refl ,refl)))) anl)))))
		(theorem F lrlCodeNowhere ((M C L class) (k l e set) (H wff)) "blv_code M C L mz mz k (blv_at l e) -> H"
			`(!! opsUse u1 (La1i ,(num-set 0)) (!! opsUse n1 (La1i ,(num-set 0)) (!! opsUse v1 ,place
				(sylc absurd (Lsyl lrlCodeSome (mpbird (Lsyl lrlCodeC (iand ,(at 3 1) (iand ,(at 3 2) (iand ,refl ,(at 3 3))))) ,(up 3))) ,(at 3 1))))))
		(theorem F lrlWorkedNowhere ((M C L class) (o l e set) (H wff)) "lrl_worked M C L mz mz mz o (blv_at l e) -> H"
			(open 'Lid (list '(q1) `(Lsyl lrlCodeNowhere ,(snd (snd 'anr)))) (list '(x1 j1 o1 h1 k1) (clashed (meet 0 '(h1 . k1) (fst (snd 'anr)))))))

		# -- So there is no block with an item, but without a start
		(theorem F lrlPendingNowhere ((M L class) (w o l e g k set) (H wff) (hM "xSet M") (hL "xSet L")) "lrl_pending M lrl_numbers L w l mz mz mz o (blv_at l e) g k -> H"
			`(Lsyl lrlWorkNowhere (Lmpd (La1i (ax_mp tru lrl_fillsNone)) (!! opsUse m1 (La1i hM) (!! opsUse c1 (La1i (ax_mp tru lrlNumbersSet)) (!! opsUse l1 (La1i hL)
				(mpbid (Lsyl lrl_pendingC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl lrl_pendingUse ,(up 3)))))))))
		(theorem F lrlAroundNowhere ((M L class) (w p l o d set) (H wff) (hM "xSet M") (hL "xSet L")) "lrl_around M L p mz w mz mz mz l o d -> H"
			(open 'Lid (list '(e1) (cases* (fst (fst 'anr))
				(open 'anr (list '(g1 k1) `(Lsyl (lrlPendingNowhere hM hL) ,(snd 'anr))))
				`(Lsyl lrlWorkedNowhere (Lsyl (lrlDoneClasses hM (ax_mp tru lrlNumbersSet) hL) ,(snd 'anr)))))))
		(theorem F pub lrl_nowhere ((M L R S class) (w g p l o d set) (H wff) (hM "xSet M") (hL "xSet L") (hR "xSet R")) "lrl_outer M L (pr R S) p mz w g mz mz mz l o d -> H"
			(cases* 'anr `(sylc absurd (La1i (xPairNe hR)) ,(fst (fst 'anr))) `(Lsyl (lrlAroundNowhere hM hL) ,(snd 'anr))))
))
