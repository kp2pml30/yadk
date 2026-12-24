# Programs run in the logic: from the state S, a tuple, `next` gives the next one and its theorem of steps.scm
(define-library (frontend lisp source example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset meet clashed at-of tcong)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (frontend sx source forms) F) frontend/sx/source/forms:)
		(only (frontend lisp source steps) wits word)
		(prefix (only (frontend lisp source steps) F) frontend/lisp/source/steps:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/example"))
		(import-unit F frontend/lisp/source/steps:F)
		(import-unit F frontend/sx/source/forms:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(define V 'xSetS)
		(define (the x h) (list 'the x h))

		# -- No state is stuck
		(theorem F lmSeqC ((A B C D class)) #"A = C /\ B = D -> (bytes_seq A B <-> bytes_seq C D)" (proof (by congr)))
		(def F local lmGoes ((P O class) (s set) (dummy f u set)) wff #"E. f E. u lm_go P O s f u")
		(theorem F lmCan ((P O class) (s set) (bound p set)) #"~ s = mz -> E. p pr s p e. lm_step P O"
			(let ((step (λ (go) `(sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) (mpbird (Lsyl (lmStepAt xSetS) ,refl) ,go)))))
				(with-dummies (d1 d2) (cases* '(La1i (! em (lmGoes P O s)))
					(el 'anr (el-ex '(f u) (leaf `(!! xPut p (xSetP xSetS xSetS) ,(step `(orld ,(at 2 1)))))))
					(wits `((e ,(tset '(1 . 0))) (t ,(num-set 0)) (m ,(num-set 0)) (n ,(num-set 0)))
						`(!! xPut p (xSetP xSetS xSetS)
							,(step `(orrd (iand (iand ,(up 6) ,(at 6 1))
									(iand
										,(ex '(m n) `(iand (mpbird (Lsyl lmSeqC (iand ,(at 6 4) ,(at 6 5))) (La1i bytes_emptySeq))
												,(to (at 6 2) `(sylc xPairEq ,refl ,(at 6 4)))))
										,(at 6 3)))))))))))
		(theorem F pub lm_noUb ((P O class) (s set)) #"~ run_ub (lm_step P O) s"
			'(ax_mp (sylc absurd anr (Lsyl (!! lmCan p) anl)) inot))
		(theorem F lmBadStuck ((P O class) (s set)) #"s = lm_ap lm_nil lm_nil mz -> ~ lmGoes P O s"
			`(Lsyl inot (Lcom12 ,(el-ex '(f u) '(Lcom12 (exp lmBadGo))))))
		(theorem F pub lme_error ((P O class) (e t set) (bound m n set))
			#"pr (lm_ap lm_nil lm_nil mz) (pr e t) e. lm_step P O <-> E. m E. n (bytes_seq m n /\ e = lm_err m) /\ t = mz"
			(lets ((st (tset '(2 (0 . 0) (0 . 0) . 0))) (bad (λ (d) `(Lsyl lmBadGo (iand (Lsyl anr ,(up d)) anr)))))
				(with-dummies (d1 d2 d3 d4) `(ax_mp tru (!! opsUse s (La1i ,st)
					(bitrd (Lsyl (lmStepAt ,st) anr)
						(ibid (exp ,(cases* 'anr (bad 2) (snd 'anr)))
							(exp (orrd (iand
								(iand (Lsyl inot (exp (sylc absurd (La1i (xPairNe ,(num-set 2))) ,(tr2 `(Lsyl anr ,(up 2)) 'anr))))
									(Lsyl lmBadStuck (Lsyl anr anl)))
								anr))))))))))

		# -- Environments
		(theorem F lmSetEq ((A B class) (h #"A = B") (hb #"xSet B")) #"xSet A"
			`(ax_mp tru (!! opsUse x (La1i hb) (!! xPut y xSetS ,(tr 'anr (tr (snd (up 1)) '(La1i (ax_mp h Teqcom))))))))
		(theorem F lmHit ((X W G class) (a set) (hx #"xSet X")) #"pr X a e. yb_set G X W <-> a = W"
			`(ibii (Lsyl (eori anr (sylc absurd anl ,refl)) (bi1i (smSetAt hx xSetS))) (Lsyl (bi2i (smSetAt hx xSetS)) (orld (iand ,refl Lid)))))
		(theorem F lmMiss ((X Y W G class) (a set) (hx #"xSet X") (hn #"~ X = Y")) #"pr X a e. yb_set G Y W <-> pr X a e. G"
			'(ibii (Lsyl (eori (sylc absurd (La1i hn) anl) anr) (bi1i (smSetAt hx xSetS))) (Lsyl (bi2i (smSetAt hx xSetS)) (orrd (iand (La1i hn) Lid)))))
		(define none `(Lsyl xNone (iand ,refl anr)))
		(theorem F lmRecNil () #"lm_recEnv mz mz = mz"
			(with-dummies (d1) `(ax_mp
				(!! ax_gen t (ax_mp tru (binthd
					(La1i (mt (bi1i (!! relationBit x v)) (!! nexi x (!! nexi v
						(mt (Lsyl (eori (!! eex q (!! eex b (Lsyl xNone (iand ,refl anl)))) ,none) anr) ,(ne 0 1))))))
					(La1i mNoBits))))
				(bi2i (!! df_cleq t)))))
		(theorem F lmRecOne ((Q B class) (hq #"xSet Q") (hb #"xSet B"))
			#"lm_recEnv (bytes_one (pr Q B)) mz = bytes_one (lm_clo Q B (bytes_one (pr Q B)) mz)"
			(with-dummies (d1) `(ax_mp tru @ !! mAbsCond p1 @ !! exeqd x @ !! exeqd v @ aneq2d @ La1i @ ibii
				(eori
					(!! eex q @ !! eex b
						,(lets ((one `(Lsyl (xOneE xSetS (xSetP xSetS xSetS)) anl)) (qb `(xInjD xSetS xSetS hq hb ,(snd one))))
							`(iand ,(fst one) ,(tr 'anr `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,(fst qb) ,(snd qb)) ,refl))))))
					,none)
				(orld (!! xPut q hq (!! xPut b hb
					(iand (Lsyl (xOneI xSetS (xSetP xSetS xSetS)) (iand ,(fst (up 2)) (sylc xPairEq ,(at 2 1) ,(at 2 2))))
						,(tr (snd (up 2)) `(sylc xPairEq ,refl (sylc xPairEq (sylc xPairEq ,(sym (at 2 1)) ,(sym (at 2 2))) ,refl))))))))))
		(theorem F lmRecHit ((Q B class) (a set) (hq #"xSet Q") (hb #"xSet B"))
			#"pr mz a e. lm_recEnv (bytes_one (pr Q B)) mz <-> a = lm_clo Q B (bytes_one (pr Q B)) mz"
			`(ibii (Lsyl anr (Lsyl (xOneE ,(num-set 0) xSetS) (sylc xElR (La1i (lmRecOne hq hb)) Lid)))
				(sylc xElR (La1i (ax_mp (lmRecOne hq hb) Teqcom)) (Lsyl (xOneI ,(num-set 0) xSetS) (iand ,refl Lid)))))

		# -- 1 parameter takes 1 argument
		(theorem F lmRuleAt ((bound x q v a g h set) (i y set))
			#"iterEdge i y lm_bindRule <-> (E. g (y = lm_bind lm_qEnd lm_nil g g) \/ E. x E. a E. g (y = lm_bind (lm_qRest x) a g (yb_set g x a)) \/ E. x E. q E. v E. a E. g E. h (lm_bind q a (yb_set g x v) h e. i /\ y = lm_bind (lm_qArg x q) (lm_pair v a) g h))"
			(let ((y `(Lsyl Teqeq1 ,(eqs 'anr))) (in `(Lsyl smElC ,(eqs 'anl))))
				`(!! relationAt i1 y1 @ exp @ oreqd (oreqd ,(all '(g) y) ,(all '(x a g) y)) ,(all '(x q v a g h) `(aneqd ,in ,y)))))
		(define rule-at '(!! lmRuleAt x1 q1 v1 a1 g1 h1))
		(define arg-names '(x1 q1 v1 a1 g1 h1))
		(theorem F lmMono () #"sx_mono lm_bindRule"
			`(!! ax_gen i @ !! ax_gen j @ !! iald y @ exp @ Lsyl (bi2i ,rule-at) @ Lmpd (Lsyl (bi1i ,rule-at) anr) @
				orimd (La1i Lid) ,(foldr (λ (x p) `(!! eximd ,x ,p)) '(anim1d (Lsyl (!! smIn z) anl)) arg-names)))
		# from a match of the tuple T: END and ARG of what `meet` gives for these 2 rules
		(define (inverted t end arg)
			`(!! srdInv y j z lmMono
				,(let ((case (λ (r p k) (let ((l (meet t r (tr2 (snd (up 1)) p)))) (or (clashed l) (k (at-of l)))))))
					(open `(Lsyl (bi1i ,rule-at) (Lsyl anr anl))
						(list '(g1) (case '(((0 . 0) . (0 . 0)) g1 . g1) 'anr end))
						(list '(x1 a1 g1) (case `(((1 . x1) . a1) g1 . ,(the 'e '(smSetSet xSetS (xSetP xSetS xSetS)))) 'anr #false))
						(list arg-names (case '(((2 x1 . q1) . (2 v1 . a1)) g1 . h1) (snd 'anr) arg))))))
		(theorem F lmEndE ((G class) (h set) (hg #"xSet G")) #"lm_binds lm_qEnd lm_nil G h -> h = G"
			(inverted `(((0 . 0) . (0 . 0)) ,(the 'G 'hg) . h) (λ (f) (tr (f 'h) (f 'g1))) #false))
		(theorem F lmEndI ((G class) (h set) (hg #"xSet G")) #"h = G -> lm_binds lm_qEnd lm_nil G h"
			`(Lmpd (La1i ,(tset `(((0 . 0) . (0 . 0)) ,(the 'G 'hg) . h)))
				(!! sx_indI0c y @ exp
					,(wits '((g1 hg))
						`(!! iald i @ Lsyl (bi2i ,rule-at)
							,(nth-or 0 3 (ex '(g1) (to (at 2 1) `(sylc xPairEq ,refl (sylc xPairEq ,(at 2 2) ,(to (at 2 2) (up 2))))))))))))
		(theorem F lmBind1 ((X W G class) (h set) (hx #"xSet X") (hw #"xSet W") (hg #"xSet G"))
			#"lm_binds (lm_qArg X lm_qEnd) (lm_one W) G h <-> h = yb_set G X W"
			(lets ((x (the 'X 'hx)) (w (the 'W 'hw)) (g (the 'G 'hg)) (set-of '(smSetSet hg (xSetP hx hw)))
					(t `(((2 ,x 0 . 0) . (2 ,w 0 . 0)) ,g . h)))
				`(ibii
					,(inverted t #false
							(λ (f)
								`(Lsyl (lmEndE ,set-of)
									(mpbid
										(Lsyl lmBindsC (iand (iand ,(f 'q1) ,(f 'a1)) (iand (Lsyl smSetC (iand (iand ,(f 'g1) ,(f 'x1)) ,(f 'v1))) ,(sym (f 'h)))))
										(Lsyl (!! smAllIn z) (iand ,(fst (fst (up 1))) ,(fst 'anr)))))))
					(Lmpd (La1i ,(tset t)) (Lmpd (lmEndI ,set-of)
						(!! sx_indI1c x y @ exp @ exp @ !! iald i @ exp
							,(wits `((x1 hx) (q1 ,(tset '(0 . 0))) (v1 hw) (a1 ,(tset '(0 . 0))) (g1 hg) (h1 ,V))
								`(Lsyl (bi2i ,rule-at)
									,(nth-or 2 3
											(ex arg-names
												(lets ((of (λ (x) (at 9 (cdr (assq x '((x1 . 4) (q1 . 5) (v1 . 6) (a1 . 7) (g1 . 8) (h1 . 9)))))))
														(is (λ (x) (sym (of x)))))
													`(iand
														(sylc xElL (sylc xPairEq (sylc xPairEq ,(is 'q1) ,(is 'a1))
																(sylc xPairEq (Lsyl smSetC (iand (iand ,(is 'g1) ,(is 'x1)) ,(is 'v1))) ,(is 'h1)))
															(Lsyl smMem (iand ,(at 9 1) ,(at 9 3))))
														,(tr (at 9 2) (tcong '(((2 x1 . q1) . (2 v1 . a1)) g1 . h1) is))))))))))))))

		# -- Runs. An environment is `(the NAME SET)`, and its name what it is made of: `(rec R G)` or `(set G X V)`
		(define (rec-env r g)
			(the (list 'rec r g)
				(if (eqv? r 0) `(lmSetEq lmRecNil ,(num-set 0))
					(let ((f (cadr r))) `(lmSetEq (lmRecOne ,(tset (car f)) ,(tset (cdr f))) (xOneSet ,(tset `(3 ,f ,r . 0))))))))
		(define (set-env g x v) (the (list 'set g x v) `(smSetSet ,(tset g) ,(tset (cons x v)))))
		# the value of X in G, and the proof that it is the only one
		(define (lookup g x)
			(let ((e (cadr g)))
				(if (eq? (car e) 'set)
					(if (equal? (caddr e) x) (cons (cadddr e) `(lmHit ,(tset x)))
						(let ((r (lookup (cadr e) x)))
							(cons (car r) `(ax_mp ,(cdr r) (ax_mp (lmMiss ,(tset x) ,(ne x (caddr e))) bitr)))))
					(let ((f (cadr (cadr e)))) (cons `(3 ,f ,(cadr e) . 0) `(lmRecHit ,(tset (car f)) ,(tset (cdr f))))))))
		(define (one v) `(2 ,v 0 . 0))
		(define (next s)
			(let ((a (cadr s)) (by (λ (name . ts) (cons name (map tset ts)))))
				(case (car s)
					((0)
						(lets ((g (caddr s)) (k (cdddr s)) (x (cdr a)))
							(case (car a)
								((0) (let ((r (lookup g x))) (cons (append '(!! lmVar a1) (append (map tset (list x g k (car r))) (list (cdr r)))) `(1 ,(one (car r)) . ,k))))
								((1) (cons (by 'lmConst x g k) `(1 ,(one x) . ,k)))
								((2) (cons (by 'lmLam (car x) (cdr x) g k) `(1 ,(one `(3 ,x 0 . ,g)) . ,k)))
								((3) (cons (by 'lmRec (car x) (cdr x) g k) `(0 ,(cdr x) ,(rec-env (car x) g) . ,k)))
								((4) (cons (by 'lmIf (car x) (cadr x) (cddr x) g k) `(0 ,(car x) ,g (1 ,(cadr x) ,(cddr x) . ,g) . ,k)))
								((5) (cons (by 'lmCall x g k) `(0 ,x ,g (0 . 0) . ,k)))
								((6) (cons (by 'lmEnd g k) `(1 ,(one '(0 . 0)) . ,k)))
								((7) (cons (by 'lmArg (car x) (cdr x) g k) `(0 ,(car x) ,g (2 ,(cdr x) . ,g) . ,k)))
								(else (cons (by 'lmSeq (car x) (cdr x) g k) `(0 ,(car x) ,g (5 ,(cdr x) . ,g) . ,k))))))
					((1)
						(lets ((v (cadr a)) (c (caddr s)) (k (cdddr s)) (x (cdr c)))
							(case (car c)
								((0) (cons (by 'lmRtCall (cadr v) (cddr v) k) `(2 ,(cadr v) ,(cddr v) . ,k)))
								((1)
									(if (equal? v '(1 . 0))
										(cons (by 'lmFalse (car x) (cadr x) (cddr x) k) `(0 ,(cadr x) ,(cddr x) . ,k))
										(cons (append (by 'lmTrue v (car x) (cadr x) (cddr x) k) (list `(mt ,(clashed (meet v '(1 . 0) 'Lid)) ,(ne 0 1))))
											`(0 ,(car x) ,(cddr x) . ,k))))
								((2) (cons (by 'lmRtArg v (car x) (cdr x) k) `(0 ,(car x) ,(cdr x) (3 . ,v) . ,k)))
								((3) (cons (by 'lmRtRest x v k) `(1 ,(one `(2 ,x . ,v)) . ,k)))
								((5) (cons (by 'lmRtSeq v (car x) (cdr x) k) `(0 ,(car x) ,(cdr x) . ,k)))
								((7) (cons (by 'lmRtThen v x k) `(2 ,x ,(one v) (6 . 0) . ,k)))
								# the runner, for `pure` and `bind`
								(else
									(let ((x (cddr v)))
										(if (equal? (cadr v) (word "pure"))
											(cons (by 'lmRunPure x k) `(1 ,(one x) . ,k))
											(cons (by 'lmRunBind (cadr x) (cddr x) k) `(1 ,(one (cadr x)) (6 . 0) (7 . ,(cddr x)) . ,k))))))))
					# a call of a closure with 1 parameter
					(else
						(lets
							((as (caddr s)) (k (cdddr s)) (x (cdr a)) (q (caar x)) (b (cdar x)) (r (cadr x)) (g (cddr x)) (e (rec-env r g))
								(h (set-env e (cadr q) (cadr as))))
							(cons (append '(!! lmClo h1) (append (map tset (list q b r g as k h)) (list `(lmBind1 ,(tset (cadr q)) ,(tset (cadr as)) ,(tset e)))))
								`(0 ,b ,h . ,k)))))))
		# From t = <1, (v), 0>: `sm_ends` of the state S says that v is W
		(define (run s)
			(if (and (= (car s) 1) (equal? (cddr s) 0))
				(let ((w (cadr (cadr s))))
					`(bitrd (La1i (!! smStuck s1 t1 ,(tset s) (lmStop ,(tset w))))
						(ibid (exp ,((at-of (meet '(1 (2 v 0 . 0) . 0) s (tr2 'anl 'anr))) 'v)) (exp ,(tr 'anl (tcong '(1 (2 v 0 . 0) . 0) (λ (_) 'anr)))))))
				(let ((r (next s)))
					`(bitrd (!! smNext s1 t1 ,(tset s) ,(tset (cdr r)) (!! lmNext e1 ,(car r)) ,(clashed (meet '(1 (2 v 0 . 0) . 0) s (tr2 'anl 'anr)))) ,(run (cdr r))))))
		(def F local lmEnds ((P S V class) (dummy s t n set)) wff #"E. s E. t E. n ((s = S /\ t = lm_rt (lm_one V) mz) /\ foldVal s (lm_quiet P) n t)")
		(theorem F lmGives ((bound s t n set) (P S class) (v set) (Q wff)
				(h #"t = lm_rt (lm_one v) mz -> (sm_ends (lm_quiet P) S t <-> Q)"))
			#"lmEnds P S v <-> Q"
			`(ibii
				(!! eex s @ !! eex t @ !! eex n (mpbid (Lsyl h (Lsyl anr anl)) (Lsyl (!! iex s) (iand (Lsyl anl anl) (Lsyl (!! iex n) anr)))))
				,(wits `((t ,(tset '(1 (2 v 0 . 0) . 0))))
						(el '(mpbird (Lsyl h anr) anl)
							(el-ex '(s) (leaf (el (snd 'anr) (el-ex '(n) (leaf
								(ex '(s t n) `(iand (iand ,(fst (at 2 1)) ,(snd (up 2))) anr)))))))))))
		(define (call f a) `(5 7 ,f 7 ,a 6 . 0))
		(define (lam x b) `(2 (2 ,x 0 . 0) . ,b))
		(define (gives e) `(!! lmGives s t n ,(run `(0 ,e 0 . 0))))

		(def F lme_call ((F A class)) class #"lm_call (lm_arg F (lm_arg A lm_end))")
		(def F lme_lam ((X B class)) class #"lm_lam (lm_qArg X lm_qEnd) B")
		(def F lme_loop ((W class)) class
			#"lm_rec (bytes_one (pr (lm_qArg u1 lm_qEnd) (lm_if (lm_var u1) (lme_call (lm_var mz) (lm_const lm_false)) (lm_const W)))) (lme_call (lm_var mz) (lm_const lm_nil))")
		(theorem F pub lme_loopGives ((P class) (w v set)) #"lm_gives P (lme_loop w) v <-> v = w"
			(lets ((f `((2 1 0 . 0) . (4 (0 . 1) ,(call '(0 . 0) '(1 1 . 0)) . (1 . w)))))
				(gives `(3 ,(the f `(xOneSet ,(tset f))) . ,(call '(0 . 0) '(1 0 . 0))))))
		(theorem F pub lme_seqGives ((P class) (u w v set)) #"lm_gives P (lme_call (lme_lam mz (lm_seq (lm_const u) (lm_var mz))) (lm_const w)) v <-> v = w"
			(gives (call (lam 0 '(8 (1 . u) . (0 . 0))) '(1 . w))))
		(def F lme_runs ((P E V class) (dummy s t n set)) wff
			#"E. s E. t E. n ((s = lm_ev E mz (pr lm_kRun mz) /\ t = lm_rt (lm_one V) mz) /\ foldVal s (lm_quiet P) n t)")
		(def F lme_join ((A class)) class #"lm_const (la_bind (la_pure A) (lm_clo (lm_qArg mz lm_qEnd) (lm_var mz) mz mz))")
		(theorem F pub lme_joinRuns ((P class) (w v set)) #"lme_runs P (lme_join (la_pure w)) v <-> v = w"
			(let ((pure (λ (x) `(11 ,(word "pure") . ,x))))
				`(!! lmGives s t n ,(run `(0 (1 11 ,(word "bind") 2 ,(pure (pure 'w)) 3 ((2 0 0 . 0) . (0 . 0)) 0 . 0) 0 (6 . 0) . 0)))))))
