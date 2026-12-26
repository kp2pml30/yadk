# The text of each form that the second loop reads, from its parts, for datums as the loop has them
(define-library (frontend lisp reader proof tasks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(prefix (only (frontend lisp reader proof says) F) frontend/lisp/reader/proof/says:)
		(prefix (only (frontend lisp push means) F) frontend/lisp/push/means:)
		(prefix (only (frontend lisp push tops) F) frontend/lisp/push/tops:))
	(export F tree form)
	(begin
		(define F (unit "frontend/lisp/reader/proof/tasks"))
		(import-unit F frontend/lisp/reader/proof/says:F)
		(import-unit F frontend/lisp/push/means:F)
		(import-unit F frontend/lisp/push/tops:F)
		# a list of datums, and one that begins with the word S, as trees
		(define (tree . ds) (foldr (λ (d l) (ilist 2 d l)) '(0 . 0) ds))
		(define (form s . ds) (apply tree (cons (cons 10 (apply tree (map (λ (c) (cons 8 c)) (string->list s)))) ds)))
		(define (sets n) (if (= n 0) '() (cons 'xSetS (sets (- n 1)))))
		# the text LEMMA for N sets and the datum W
		(define (text lemma n w p) `(Lsyl (,lemma ,@(sets n) ,(tset w)) (iand ,refl ,p)))
		(define (none lemma) `(ax_mp mEqId (,lemma xSetS ,(tset '(0 . 0)))))
		(def F local lraForms ((N D E class)) wff #"sx_ind lt_formsRule (pr N (pr D E))")
		(theorem F lraFormsC ((N D E M C F class)) #"N = M /\ (D = C /\ E = F) -> (lraForms N D E <-> lraForms M C F)" (proof (by congr)))
		(theorem F lraCall ((n a d e set)) #"lraSpine n (lm_pair a d) e -> lt_expr n (lm_pair a d) (lm_call e)" (text 'lpmCallAt 4 '(2 a . d) 'Lid))
		(theorem F lraNil ((n set)) #"lraSpine n lm_nil lm_end" (none 'lpmEndAt))
		(theorem F lraArg ((n a d e f set)) #"lt_expr n a e /\ lraSpine n d f -> lraSpine n (lm_pair a d) (lm_arg e f)" (text 'lpmArgAt 5 '(2 a . d) 'Lid))
		(theorem F lraIf ((n a b c e f g set)) #"lt_expr n a e /\ (lt_expr n b f /\ lt_expr n c g) -> lt_expr n (lt_l4 lt_if a b c) (lm_if e f g)"
			(text 'lpmIfAt 7 (form "#if" 'a 'b 'c) 'Lid))
		(theorem F lraSeq ((n a b e f set)) #"lt_expr n a e /\ lt_expr n b f -> lt_expr n (lt_l3 lt_seq a b) (lm_seq e f)" (text 'lpmSeqAt 5 (form "#seq" 'a 'b) 'Lid))
		(theorem F lraLambda ((n p b q t e set)) #"lt_params p q t /\ lt_expr (lt_both n t) b e -> lt_expr n (lt_l3 lt_lambda p b) (lm_lam q e)"
			`(Lsyl (lpmLamAt ,@(sets 6) ,(tset (form "#lambda" 'p 'b))) (anim1 (iand Lid ,refl))))
		# P in the scope with the names V, as it is with these of the group
		(define (scoped is c p) `(mpbid (Lsyl ,c (iand (Lsyl lnBothC (iand ,refl ,is)) (iand ,refl ,refl))) ,p))
		(theorem F lraRec ((n d b v r e set)) #"lraNamed v r /\ (lt_lambdas (lt_both n v) d r /\ lt_expr (lt_both n v) b e) -> lt_expr n (lt_l3 lt_letrec d b) (lm_rec r e)"
			(text 'lpmRecAt 5 (form "#letrec" 'd 'b) `(iand ,(scoped 'anl 'lraLambdasC (fst 'anr)) ,(scoped 'anl 'lraExprC (snd 'anr)))))
		(theorem F lraNoLambdas ((n set)) #"lt_lambdas n lm_nil mz" (none 'lpmNoneAt))
		(theorem F lraMoreLambdas ((n x a d q b r set))
			#"(lt_free x /\ ~ x ec. lt_names r) /\ (lt_expr n a (lm_lam q b) /\ lt_lambdas n d r) -> lt_lambdas n (lm_pair (lp_two x a) d) (yb_set r x (pr q b))"
			`(!! opsUse w1 (La1i ,(tset `(2 ,(tree 'x 'a) . d))) (!! opsUse g1 (La1i (smSetSet xSetS ,(tset '(x q . b))))
				(mpbid (Lsyl sx_indCong (sylc xPairEq ,refl (sylc xPairEq ,refl (sylc xPairEq ,(at 2 1) ,(at 2 2)))))
					(Lsyl lpmDef (iand (iand ,(fst (up 2)) (iand ,(at 2 1) ,(at 2 2))) ,(snd (up 2))))))))
		(theorem F lraNoForms ((n set)) #"lt_main e. n -> lraForms n lm_nil (lm_var lt_main)" `(Lsyl (lctMainAt xSetS ,(tset '(0 . 0))) (iand Lid ,refl)))
		(theorem F lraValue ((n c x a d e f set))
			#"(((lt_defines c x a /\ ~ lt_isLambda a) /\ (lt_free x /\ ~ x ec. lt_taken n)) /\ lt_expr n a e) /\ lraForms (lt_add n x) d f -> lraForms n (lm_pair c d) (lt_let x e f)"
			`(Lsyl (lctDefAt ,@(sets 6) ,(tset '(2 c . d)))
				(anim1 (iand (iand (iand ,(fst (snd 'anl)) (Lsyl (con3 sx_elAt) ,(snd (snd 'anl)))) (iand anr ,(snd (fst 'anl))))
					(sylc xPairEq ,refl (sylc xPairEq ,(fst (fst 'anl)) ,refl))))))
		(def F local lraNew ((N V class) (dummy x set)) wff #"~ E. x (x ec. lt_taken N /\ x ec. V)")
		(theorem F lraNewC ((N V W class)) #"V = W -> (lraNew N V <-> lraNew N W)" (proof (by congr)))
		(theorem F lraGroupForms ((n d p g r v f set))
			#"(lraNamed v r /\ ((lt_group d p g /\ ~ p = lm_nil) /\ lraNew n v)) /\ (lt_lambdas (lt_both n v) p r /\ lraForms (lt_both n v) g f) -> lraForms n d (lm_rec r f)"
			(let ((is (fst 'anl)))
					`(Lsyl lctGroup (iand
						(iand ,(fst (snd 'anl)) (iand ,(scoped is 'lraLambdasC (fst 'anr)) (mpbid (Lsyl lraNewC ,is) ,(snd (snd 'anl)))))
						,(scoped is 'lraFormsC (snd 'anr))))))))
