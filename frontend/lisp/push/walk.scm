# A run of the dialect from its end back to its start, for a program that is given: 1 theorem for each kind of step
(define-library (frontend lisp push walk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push over) over-classes)
		(prefix (only (frontend sx source chain) F) frontend/sx/source/chain:)
		(prefix (only (frontend lisp push params) F) frontend/lisp/push/params:)
		(prefix (only (frontend lisp push simulates) F) frontend/lisp/push/simulates:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/walk"))
		(import-unit F frontend/lisp/push/simulates:F)
		(import-unit F frontend/lisp/push/params:F)
		(import-unit F frontend/sx/source/chain:F)
		(define (given d i) (if (= d i) (at d i) `(iand ,(at d i) ,(given d (+ i 1)))))
		(define (puts xs sets p) (foldr (λ (x r) `(!! xPut ,(car x) ,(cdr x) ,r)) p (zip cons xs sets)))

		# -- The steps of a machine with a history
		(def F local lphTake ((S V W class) (a set) (H E T K class)) wff
			#"(V = pr a H /\ W = pr T K) /\ (pr a (pr E T) e. S /\ (E = mz /\ K = H \/ ~ E = mz /\ K = pr E H) \/ run_ub S a /\ (T = a /\ K = pr E H))")
		(def F local lphTakes ((S V W class) (dummy a h e t k set)) wff "E. a E. h E. e E. t E. k lphTake S V W a h e t k")
		(theorem F lphTakeC ((S V W H E T K I F U L class) (a b set))
			#"a = b /\ (H = I /\ (E = F /\ (T = U /\ K = L))) -> (lphTake S V W a H E T K <-> lphTake S V W b I F U L)" (proof (by congr)))
		(theorem F lphTakesC ((S class) (v w x y set)) #"v = x /\ w = y -> (lphTakes S v w <-> lphTakes S x y)" (proof (by congr)))
		(theorem F lphTakesAt ((S class) (v w set)) #"iterEdge v w (run_step S) <-> lphTakes S v w"
			(with-dummies (d1 d2 d3 d4 d5) `(!! relationAt a1 b1 (exp (Lsyl lphTakesC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(define (taken sets p)
			`(Lsyl (bi2i lphTakesAt) ,(puts '(a1 h1 e1 t1 k1) sets `(mpbird (Lsyl lphTakeC ,(given 5 1)) ,p))))
		(theorem F lphSilent ((S H class) (v w a t set) (hh #"xSet H")) #"pr a (pr mz t) e. S /\ (v = pr a H /\ w = pr t H) -> iterEdge v w (run_step S)"
			(taken `(xSetS hh ,(tset 0) xSetS hh) `(iand ,(snd (up 5)) (orld (iand ,(fst (up 5)) (orld (iand ,refl ,refl)))))))
		(theorem F lphSpoken ((S H E T class) (v w a set) (hh #"xSet H") (he #"xSet E") (ht #"xSet T") (ne #"~ E = mz"))
			#"pr a (pr E T) e. S /\ (v = pr a H /\ w = pr T (pr E H)) -> iterEdge v w (run_step S)"
			(taken '(xSetS hh he ht (xSetP he hh)) `(iand ,(snd (up 5)) (orld (iand ,(fst (up 5)) (orrd (iand (La1i ne) ,refl)))))))

		# -- A state from where P may end well, having done nothing else
		(def F local lphWell ((P S class) (dummy x y set)) wff
			#"E. x E. y ((x = pr S mz /\ y = pr mz (pr lm_ok mz)) /\ io_chain x (run_step (ll_step lp_table lp_operations P)) y)")
		(theorem F lphStateC ((Q O P S E T V D U class)) #"S = V /\ (E = D /\ T = U) -> (ll_go Q O P S E T <-> ll_go Q O P V D U)" (proof (by congr)))
		(theorem F lphStep ((P E T class) (s set) (he #"xSet E") (ht #"xSet T")) #"ll_go lp_table lp_operations P s E T -> pr s (pr E T) e. ll_step lp_table lp_operations P"
			(with-dummies (m1 n1)
				`(!! opsUse e1 (La1i he) (!! opsUse t1 (La1i ht)
					(sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,(at 2 1) ,(at 2 2)))
						(Lsyl lrwIn (orld (orld (mpbird (Lsyl lphStateC (iand ,refl (iand ,(at 2 1) ,(at 2 2)))) ,(up 2))))))))))
		(theorem F lphWellC ((P S T class)) #"S = T -> (lphWell P S <-> lphWell P T)" (proof (by congr)))
		(define go #"ll_go lp_table lp_operations P s mz t /\ lphWell P t -> lphWell P s")
		(theorem F lphGo ((P class) (s t set)) go
			(open 'anr
				(list '(x0 y0)
					`(!! xPut x1 ,(tset '(s . 0)) (Lsyl (!! iex y0)
						(iand (iand anr ,(snd (fst (at 2 1))))
							(Lsyl io_chainCons (iand
								(Lsyl (lphSilent ,(tset 0)) (iand (Lsyl (lphStep ,(tset 0) xSetS) ,(fst (up 2))) (iand anr ,(fst (fst (at 2 1))))))
								,(snd (at 2 1))))))))))
		(theorem F lphEnd ((P class) (s set)) #"ll_go lp_table lp_operations P s lm_ok mz -> lphWell P s"
			(let ((ok (tset '(0 . 0))))
				`(!! xPut x1 ,(tset '(s . 0)) (!! xPut y1 ,(tset '(0 (0 . 0) . 0))
					(iand (iand ,(at 2 1) ,(at 2 2))
						(Lsyl io_chainCons (iand
							(Lsyl (lphSpoken ,(tset 0) ,ok ,(tset 0) (xPairNe ,(tset 0))) (iand (Lsyl (lphStep ,ok ,(tset 0)) ,(up 2)) (iand ,(at 2 1) ,(at 2 2))))
							(Lsyl ioR0 ,refl))))))))
		(define F (fold (over-classes '(P)) F (list (list 'lphGo '(s t) go))))

		# -- From the state that a step gives, the set T, to the one before it, S
		(define (from s t p)
			`(Lsyl (lphGoAt ,s ,t) (iand
				(!! opsUse s1 (La1i ,s) (!! opsUse e1 (La1i ,(tset 0)) (!! opsUse t1 (La1i ,t) (mpbid (Lsyl lphStateC ,(given 3 1)) ,p))))
				anr)))
		(define (run names) `(xSetP ,(tset 0) (xSetP ,names xSetS)))
		(define facts (fst (up 3)))
		(define stepped `(iand ,(at 3 1) ,(at 3 2)))
		(define let-goes #"ll_op P d f v /\ lphWell P (ll_run (yb_set d x v) j) -> lphWell P (ll_run d (yb_let x f j))")
		(theorem F lphLet ((P class) (d x f j v set)) let-goes
			(from (tset '(0 d 5 x f . j)) (run `(smSetSet xSetS ,(tset '(x . v)))) `(Lsyl lptLetIn (iand ,stepped (iand ,facts ,(at 3 3))))))
		(define return-goes
			#"(yb_at d c ll_cont k /\ yb_at d x ll_value v) /\ lphWell P (lm_rt (lm_one v) k) -> lphWell P (ll_run d (ll_return c x))")
		(theorem F lphReturn ((P class) (d c x k v set)) return-goes
			(from (tset '(0 d 13 c . x)) (tset '(1 (2 v 0 . 0) . k)) `(Lsyl lptReturnIn (iand ,stepped (iand ,facts ,(at 3 3))))))
		(define apply-goes
			#"(yb_at d c ll_cont k /\ (yb_at d f ll_value v /\ ll_list d l a)) /\ lphWell P (lm_ap v a k) -> lphWell P (ll_run d (ll_apply f l c))")
		(theorem F lphApply ((P class) (d f l c k v a set)) apply-goes
			(from (tset '(0 d 14 f l . c)) (tset '(2 v a . k)) `(Lsyl lptApplyIn (iand ,stepped (iand ,facts ,(at 3 3))))))
		(define on-goes #"ll_enters P b (ll_resume d v) j /\ lphWell P (ll_run (ll_resume d v) j) -> lphWell P (lm_rt (lm_one v) (pr b d))")
		(theorem F lphOn ((P class) (v b d j set)) on-goes
			(from (tset '(1 (2 v 0 . 0) b . d)) (run `(smSetSet xSetS ,(tset '(0 (3 . 0) . v)))) `(Lsyl lptGoOnIn (iand ,stepped (iand ,facts ,(at 3 3))))))
		(define enter-goes
			(str #"((ll_takes a n c /\ ll_within r g h) /\ ll_enters P b (ll_entry (lm_pair (ll_args c) h) k) j) /\ "
				#"lphWell P (ll_run (ll_entry (lm_pair (ll_args c) h) k) j) -> lphWell P (lm_ap (lm_clo n b r g) a k)"))
		(theorem F lphEnter ((P class) (n b r g a k c h j set)) enter-goes
			(from (tset '(2 (3 (n . b) r . g) a . k)) (run `(smSetSet (smSetSet ,(tset 0) ,(tset '(0 (4 . 0) 2 (0 . c) . h))) ,(tset '(1 (5 . 0) . k))))
				`(Lsyl lptEnterIn (iand ,stepped (iand ,(fst facts) (iand ,(snd facts) ,(at 3 3)))))))
		(theorem F lphPrimIn ((Q O P class) (s e t n a v k set))
			#"(s = lm_ap (lm_prim n) a k /\ e = mz) /\ ((pr n (pr a (pr mz v)) e. Q /\ ~ v = mz) /\ t = lm_rt v k) -> ll_go Q O P s e t" (proof (by decide)))
		(define prim-goes #"(pr n (pr a (pr mz v)) e. lp_table /\ ~ v = mz) /\ lphWell P (lm_rt v k) -> lphWell P (lm_ap (lm_prim n) a k)")
		(theorem F lphPrim ((P class) (n a v k set)) prim-goes
			(from (tset '(2 (6 . n) a . k)) (tset '(1 v . k)) `(Lsyl lphPrimIn (iand ,stepped (iand ,facts ,(at 3 3))))))
		# the runner gets `pure`, and the result of the whole program
		(theorem F lphPureIn ((Q O P class) (s e t w k set))
			#"(s = lm_rt (lm_one (la_pure w)) (pr lm_kRun k) /\ e = mz) /\ t = lm_rt (lm_one w) k -> ll_go Q O P s e t" (proof (by decide)))
		(define pure '(11 (10 2 (8 . 112) 2 (8 . 117) 2 (8 . 114) 2 (8 . 101) 0 . 0) . w))
		(define pure-goes #"lphWell P (lm_rt (lm_one w) k) -> lphWell P (lm_rt (lm_one (la_pure w)) (pr lm_kRun k))")
		(theorem F lphPure ((P class) (w k set)) pure-goes
			`(Lsyl (lphGoAt ,(tset `(1 (2 ,pure 0 . 0) (6 . 0) . k)) ,(tset '(1 (2 w 0 . 0) . k)))
				(iand
					(!! opsUse s1 (La1i ,(tset `(1 (2 ,pure 0 . 0) (6 . 0) . k))) (!! opsUse e1 (La1i ,(tset 0)) (!! opsUse t1 (La1i ,(tset '(1 (2 w 0 . 0) . k)))
						(mpbid (Lsyl lphStateC ,(given 3 1)) (Lsyl lphPureIn (iand ,stepped ,(at 3 3)))))))
					Lid)))
		(define stop-goes #"mz = mz -> lphWell P (lm_rt (lm_one v) mz)")
		(theorem F lphStop ((P class) (v set)) stop-goes
			`(!! opsUse s1 (La1i ,(tset '(1 (2 v 0 . 0) . 0))) (mpbid (Lsyl lphWellC anr) (Lsyl lphEnd
				(!! opsUse e1 (La1i ,(tset '(0 . 0))) (!! opsUse t1 (La1i ,(tset 0))
					(mpbid (Lsyl lphStateC (iand ,refl (iand ,(at 3 2) ,(at 3 3)))) (Lsyl lptStopIn ,(given 3 1)))))))))
		(define F (fold (over-classes '(P)) F
			(list (list 'lphLet '(d x f j v) let-goes) (list 'lphReturn '(d c x k v) return-goes) (list 'lphApply '(d f l c k v a) apply-goes)
				(list 'lphOn '(v b d j) on-goes) (list 'lphEnter '(n b r g a k c h j) enter-goes) (list 'lphPrim '(n a v k) prim-goes)
				(list 'lphPure '(w k) pure-goes) (list 'lphStop '(v) stop-goes))))

		# -- The ops, each with its value
		(define (op tuple value lemma p)
			`(!! opsUse f1 (La1i ,(tset tuple)) (!! opsUse z1 (La1i ,(tset value))
				(mpbid (Lsyl lptOpC (iand ,refl (iand ,refl (iand ,(at 2 1) ,(at 2 2))))) (Lsyl ,lemma ,p)))))
		(define named `(iand ,(at 2 1) ,(at 2 2)))
		(define const-goes #"mz = mz -> ll_op P d (ll_const v) (pr ll_value v)")
		(theorem F lphConst ((P class) (d v set)) const-goes (op '(15 0 . v) '((3 . 0) . v) 'lpoConstIn named))
		(define var-goes #"yb_at d g ll_env a /\ ll_look a i j v -> ll_op P d (ll_var g i j) (pr ll_value v)")
		(theorem F lphVar ((P class) (d g i j a v set)) var-goes (op '(15 1 g i . j) '((3 . 0) . v) 'lpoVarIn `(iand ,named ,(up 2))))
		(define closure-goes #"yb_at d g ll_env a /\ ll_enters P b (ll_entry mz mz) k -> ll_op P d (ll_closure n b g) (pr ll_value (lm_clo n b mz a))")
		(theorem F lphClosure ((P class) (d g n b a k set)) closure-goes
			(op '(15 2 n b . g) '((3 . 0) 3 (n . b) 0 . a) 'lpoClosureIn `(iand ,named ,(up 2))))
		(define rec-goes #"yb_at d g ll_env a /\ lpoAllEnter P r -> ll_op P d (ll_rec r g) (pr ll_env (lm_pair (ll_group r) a))")
		(theorem F lphRec ((P class) (d g a r set)) rec-goes (op '(15 3 r . g) '((4 . 0) 2 (1 . r) . a) 'lpoRecIn `(iand ,named ,(up 2))))
		(define frame-goes #"lpfKept d a e /\ ll_enters P n (ll_resume e mz) k -> ll_op P d (ll_frame n a) (pr ll_cont (pr n e))")
		(theorem F lphFrame ((P class) (d n a e k set)) frame-goes (op '(15 4 n . a) '((5 . 0) n . e) 'lqwFrameIn `(iand ,named ,(up 2))))
		(define F (fold (over-classes '(P)) F
			(list (list 'lphConst '(d v) const-goes) (list 'lphVar '(d g i j a v) var-goes) (list 'lphClosure '(d g n b a k) closure-goes)
				(list 'lphRec '(d g a r) rec-goes) (list 'lphFrame '(d n a e k) frame-goes))))

		# -- Names and variables
		(theorem F lphNew ((D X T V class) (hx #"xSet X") (ht #"xSet T") (hv #"xSet V")) #"yb_at (yb_set D X (pr T V)) X T V" '(lpnHere hx (xSetP ht hv)))
		(theorem F lphOld ((D A W X T V class) (hx #"xSet X") (ht #"xSet T") (hv #"xSet V") (n #"~ X = A") (h #"yb_at D X T V"))
			#"yb_at (yb_set D A W) X T V" '(ax_mp (orr (iani n h)) (lpnSetIn hx (xSetP ht hv))))
		(define here-goes "ll_drop a mz a")
		(theorem F lphHere ((a set)) here-goes 'lqaFirst)
		(define behind-goes #"pNat n /\ ll_drop b n t -> ll_drop (lm_pair v b) (ms n) t")
		(theorem F lphBehind ((v b n t set)) behind-goes
			`(!! opsUse a1 (La1i ,(tset '(2 v . b))) (mpbid (Lsyl lptDropC (iand anr (iand ,refl ,refl)))
				(Lsyl lwqDropLess (iand (iand anr ,(fst 'anl)) ,(snd 'anl))))))
		(define arg-goes #"ll_drop g i (lm_pair (ll_args a) t) /\ ll_drop a j (lm_pair v u) -> ll_look g i j v")
		(theorem F lphArg ((g a t i v u j set)) arg-goes (proof (by decide ll_drop (same lptDropC))))
		(define group-goes #"(ll_drop g i (lm_pair (ll_group r) t) /\ pr j (pr n b) e. r) /\ v = lm_clo n b r t -> ll_look g i j v")
		(theorem F lphGroup ((g r t i j n b v set)) group-goes (proof (by decide ll_drop (same lptDropC))))
		(define F (fold (over-classes '()) F
			(list (list 'lphHere '(a) here-goes) (list 'lphBehind '(v b n t) behind-goes) (list 'lphArg '(g a t i v u j) arg-goes)
				(list 'lphGroup '(g r t i j n b v) group-goes))))

		# -- Lists of names, frames and blocks
		(define more-goes #"yb_at D e ll_value v /\ ll_list D n a -> ll_list D (pr e n) (lm_pair v a)")
		(theorem F lphMore ((D class) (e n v a set)) more-goes 'lplMore)
		(define F (fold (over-classes '(D)) F (list (list 'lphMore '(e n v a) more-goes))))
		(define kept-goes #"(lpm_fresh D F /\ pr k w e. D) /\ (lpfKept D A E /\ ~ mz = N) -> lpfKept D (yb_set A N k) (yb_set E N w)")
		(theorem F lphKept ((D F A E N class) (k w set)) kept-goes '(lpfKeptMore xSetS))
		(define F (fold (over-classes '(D F A E N)) F (list (list 'lphKept '(k w) kept-goes))))
		(theorem F lphEntry ((P B J G K class) (hg #"xSet G") (hk #"xSet K")) #"lpg_block P B lpd_body J -> ll_enters P B (ll_entry G K) J"
			`(iand anl (sylc xElL (sylc xPairEq ,refl (sylc xPairEq ,(sym '(La1i (lpoEntryTypes hg hk))) ,refl)) anr)))
		(theorem F lphFreshNone () #"lpm_fresh mz mz"
			(with-dummies (z1) `(ax_mp tru (iand (La1i ,(nat 0)) (!! iald x1 (!! iald y1 (La1i (Lsyl xNone (iand (La1i mEqId) Lid)))))))))

		# -- From the start to a history that ends well
		(def F local lphDone ((P class) (dummy h k set)) wff #"E. h E. k (h = pr lm_ok k /\ h ec. ll_traces lp_table lp_operations P)")
		(theorem F lphBegun ((P class) (s set) (bound k set)) #"ll_enters P mz ll_first k /\ s = ll_run ll_first k -> s ec. ll_start P"
			`(Lsyl (bi2i lrwBegunAt) ,(ex '(k) 'Lid)))
		(theorem F lphEnds ((P class) (j set)) #"ll_enters P mz ll_first j /\ lphWell P (ll_run ll_first j) -> lphDone P"
			(let ((first `(smSetSet (smSetSet ,(tset 0) ,(tset '(0 (4 . 0) 0 . 0))) ,(tset '(1 (5 . 0) (6 . 0) . 0)))))
				(open 'anr
					(list '(x0 y0)
						`(!! opsUse s1 (La1i (xSetP ,(tset 0) (xSetP ,first xSetS))) (!! opsUse k1 (La1i xSetS) (!! opsUse t1 (La1i ,(tset 0))
							(!! xPut h1 ,(tset '((0 . 0) . 0)) (!! xPut k2 ,(tset 0)
								(iand ,(tr (at 5 4) `(sylc xPairEq ,refl ,(sym (at 5 5))))
									(Lsyl ioFromT (iand
										,(ex '(s1 x0) `(iand
											(iand
												(Lsyl (!! lphBegun k1) (iand
													(mpbird (Lsyl lptEntersC (iand ,refl (iand ,refl (iand ,refl ,(at 5 2))))) ,(fst (up 6)))
													,(tr (at 5 1) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym (at 5 2)))))))
												,(tr (fst (fst (at 6 1))) `(sylc xPairEq ,(sym (at 5 1)) ,refl)))
											,(snd (at 6 1))))
										,(tr (snd (fst (at 6 1))) `(sylc xPairEq ,(sym (at 5 3)) ,(sym (at 5 4))))))))))))))))))
