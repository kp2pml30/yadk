# The states of a decoded program: good expressions, maps, and continuations of these. Each step keeps that, and there is at
# most 1 step from such a state
(define-library (frontend sx source states)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(frontend sx source tac)
		(only (frontend sx source good) rule-at rule-mono rule-inv rule-intro)
		(prefix (only (frontend sx source numbers) F) frontend/sx/source/numbers:))
	(export F)
	(begin
		(define F (unit "frontend/sx/source/states"))
		(import-unit F frontend/sx/source/numbers:F)

		(define S 'xSetS)
		(define set-set '(smSetSet xSetS (xSetP xSetS xSetS)))

		# -- Continuations
		(def F local srdKontRule ((dummy i y x b g k r set)) class
			#"relationClass i y (y = mz \/ E. x E. b E. g E. k ((k e. i /\ (srdGood b /\ srd_map g)) /\ y = pr (sxm_kLet x b g) k) \/ E. x E. k (k e. i /\ y = pr (sxm_kCon x) k) \/ E. x E. k (k e. i /\ y = pr (sxm_kCall x) k) \/ E. r E. b E. g E. k ((k e. i /\ ((srdGood b /\ srd_map g) /\ srdTable r)) /\ y = pr (sxm_kMatch r b g) k) \/ E. b E. g E. k ((k e. i /\ (srdGood b /\ srd_map g)) /\ y = pr (sxm_kArg b g) k) \/ E. x E. k (k e. i /\ y = pr (sxm_kRest x) k))")
		(def F local srdKont ((K class)) wff #"sx_ind srdKontRule K")
		(define konts
			'((() #false 0) ((x1 b1 g1 k1) (k1 . 0) ((0 x1 b1 . g1) . k1)) ((x1 k1) k1 ((1 . x1) . k1)) ((x1 k1) k1 ((2 . x1) . k1))
				((r1 b1 g1 k1) (k1 . 0) ((3 r1 b1 . g1) . k1)) ((b1 g1 k1) (k1 . 0) ((4 b1 . g1) . k1)) ((x1 k1) k1 ((5 . x1) . k1))))
		(theorem F srdKontAt ((bound x1 b1 g1 k1 r1 set) (i y set))
			#"iterEdge i y srdKontRule <-> y = mz \/ E. x1 E. b1 E. g1 E. k1 ((k1 e. i /\ (srdGood b1 /\ srd_map g1)) /\ y = pr (sxm_kLet x1 b1 g1) k1) \/ E. x1 E. k1 (k1 e. i /\ y = pr (sxm_kCon x1) k1) \/ E. x1 E. k1 (k1 e. i /\ y = pr (sxm_kCall x1) k1) \/ E. r1 E. b1 E. g1 E. k1 ((k1 e. i /\ ((srdGood b1 /\ srd_map g1) /\ srdTable r1)) /\ y = pr (sxm_kMatch r1 b1 g1) k1) \/ E. b1 E. g1 E. k1 ((k1 e. i /\ (srdGood b1 /\ srd_map g1)) /\ y = pr (sxm_kArg b1 g1) k1) \/ E. x1 E. k1 (k1 e. i /\ y = pr (sxm_kRest x1) k1)"
			(rule-at konts))
		(define kont-at '(!! srdKontAt x1 b1 g1 k1 r1))
		(theorem F srdKontMono () #"sx_mono srdKontRule" (rule-mono kont-at konts))
		(define (kont-inv t real) (rule-inv kont-at 'srdKontMono konts t real))
		# what a frame has with it: B and G, and R with TABLE
		(define (frame table? f)
			(let ((bg `(aneqd (Lsyl sx_indCong ,(f 'b)) (Lsyl srdMapC ,(f 'g))))) (if table? `(aneqd ,bg (Lsyl srdTableC ,(f 'r))) bg)))
		(define (inv-frame table?) (λ (f derived p) `(iand ,(derived 'k (fst p)) (mpbird ,(frame table? f) ,(snd p)))))
		(define (inv-rest f derived p) (derived 'k p))
		(theorem F srdKLet ((x b g k set)) #"srdKont (pr (sxm_kLet x b g) k) -> srdKont k /\ (srdGood b /\ srd_map g)"
			(kont-inv '((0 x b . g) . k) (inv-frame #false)))
		(theorem F srdKCon ((x k set)) #"srdKont (pr (sxm_kCon x) k) -> srdKont k" (kont-inv '((1 . x) . k) inv-rest))
		(theorem F srdKCall ((x k set)) #"srdKont (pr (sxm_kCall x) k) -> srdKont k" (kont-inv '((2 . x) . k) inv-rest))
		(theorem F srdKMatch ((r b g k set)) #"srdKont (pr (sxm_kMatch r b g) k) -> srdKont k /\ ((srdGood b /\ srd_map g) /\ srdTable r)"
			(kont-inv '((3 r b . g) . k) (inv-frame #true)))
		(theorem F srdKArg ((b g k set)) #"srdKont (pr (sxm_kArg b g) k) -> srdKont k /\ (srdGood b /\ srd_map g)"
			(kont-inv '((4 b . g) . k) (inv-frame #false)))
		(theorem F srdKRest ((x k set)) #"srdKont (pr (sxm_kRest x) k) -> srdKont k" (kont-inv '((5 . x) . k) inv-rest))

		# the x of the rule is N in the theorems, as `intro` binds x
		(define (kont-intro n t names more)
			(rule-intro kont-at n t (map (λ (x) `(,x (La1i (! xSetS ,(if (eq? x 'x) 'n x))))) names) '(h) more))
		(define (push is mem g) (mem 1 (sym (is 'k))))
		(define (push-frame table?) (λ (is mem g) `(iand ,(push is mem g) (mpbird ,(frame table? is) ,(g 'c)))))
		(theorem F srdKNilI () #"srdKont mz" `(ax_mp tru ,(rule-intro kont-at 0 0 '() '() (λ (is mem g) #false))))
		(theorem F srdKLetI ((G wff) (n b g k set) (h #"G -> srdKont k") (c #"G -> srdGood b /\ srd_map g")) #"G -> srdKont (pr (sxm_kLet n b g) k)"
			(kont-intro 1 '((0 x b . g) . k) '(x b g k) (push-frame #false)))
		(theorem F srdKConI ((G wff) (n k set) (h #"G -> srdKont k")) #"G -> srdKont (pr (sxm_kCon n) k)" (kont-intro 2 '((1 . x) . k) '(x k) push))
		(theorem F srdKCallI ((G wff) (n k set) (h #"G -> srdKont k")) #"G -> srdKont (pr (sxm_kCall n) k)" (kont-intro 3 '((2 . x) . k) '(x k) push))
		(theorem F srdKMatchI ((G wff) (r b g k set) (h #"G -> srdKont k") (c #"G -> (srdGood b /\ srd_map g) /\ srdTable r"))
			#"G -> srdKont (pr (sxm_kMatch r b g) k)"
			(kont-intro 4 '((3 r b . g) . k) '(r b g k) (push-frame #true)))
		(theorem F srdKArgI ((G wff) (b g k set) (h #"G -> srdKont k") (c #"G -> srdGood b /\ srd_map g")) #"G -> srdKont (pr (sxm_kArg b g) k)"
			(kont-intro 5 '((4 b . g) . k) '(b g k) (push-frame #false)))
		(theorem F srdKRestI ((G wff) (n k set) (h #"G -> srdKont k")) #"G -> srdKont (pr (sxm_kRest n) k)" (kont-intro 6 '((5 . x) . k) '(x k) push))

		# -- States
		(def F local srdEvOk ((S class) (dummy e g k set)) wff #"A. e A. g A. k (S = sxm_ev e g k -> (srdGood e /\ srd_map g) /\ srdKont k)")
		(def F local srdRtOk ((S class) (dummy v k set)) wff #"A. v A. k (S = sxm_rt v k -> srdKont k)")
		(def F local srdOk ((S class)) wff #"srdEvOk S /\ srdRtOk S")
		(theorem F srdOkC ((S T class)) #"S = T -> (srdOk S <-> srdOk T)" `(aneqd ,(all* '(e g k) '(imeq1d Teqeq1)) ,(all* '(v k) '(imeq1d Teqeq1))))
		(define (ev-cong e g k) `(aneqd (aneqd (Lsyl sx_indCong ,e) (Lsyl srdMapC ,g)) (Lsyl sx_indCong ,k)))
		(theorem F srdOkEv ((E class) (s g k set) (he #"xSet E")) #"srdOk s /\ s = sxm_ev E g k -> (srdGood E /\ srd_map g) /\ srdKont k"
			(inst '(e1 g1 k1) `(,(the 'e 'he) g k) '(Lsyl anl anl)
				(λ (p)
					`(mpbid ,(ev-cong (at 3 1) (at 3 2) (at 3 3))
						(Lmpd ,(to (downs 3 'anr) (tcong `(0 ,(the 'e 'he) g . k) (λ (x) (at 3 (case x ((e) 1) ((g) 2) (else 3)))))) ,p)))))
		(theorem F srdOkRt ((K class) (s v set) (hk #"xSet K")) #"srdOk s /\ s = sxm_rt v K -> srdKont K"
			(inst '(v1 k1) `(v ,(the 'k 'hk)) '(Lsyl anr anl)
				(λ (p)
					`(mpbid (Lsyl sx_indCong ,(at 2 2))
						(Lmpd ,(to (downs 2 'anr) (tcong `(1 v . ,(the 'k 'hk)) (λ (x) (at 2 (if (eq? x 'v) 1 2))))) ,p)))))
		(theorem F srdOkEvI ((G wff) (E M K class) (t set) (he #"xSet E") (hm #"xSet M") (hk #"xSet K") (e #"G -> t = sxm_ev E M K")
				(h #"G -> (srdGood E /\ srd_map M) /\ srdKont K"))
			#"G -> srdOk t"
			(let ((l (meet `(0 ,(the 'e 'he) ,(the 'm 'hm) . ,(the 'k 'hk)) '(0 e1 g1 . k1) (tr2 '(Lsyl e anl) 'anr)))
					(c (meet `(0 ,(the 'e 'he) ,(the 'm 'hm) . ,(the 'k 'hk)) '(1 v1 . k1) (tr2 '(Lsyl e anl) 'anr))))
				`(iand ,(ialds '(e1 g1 k1) `(exp (mpbid ,(apply ev-cong (map (λ (x) (sym ((at-of l) x))) '(e1 g1 k1))) (Lsyl h anl))))
					,(ialds '(v1 k1) `(exp ,(clashed c))))))
		(theorem F srdOkRtI ((G wff) (V K class) (t set) (hv #"xSet V") (hk #"xSet K") (e #"G -> t = sxm_rt V K") (h #"G -> srdKont K")) #"G -> srdOk t"
			(let ((l (meet `(1 ,(the 'v 'hv) . ,(the 'k 'hk)) '(1 v1 . k1) (tr2 '(Lsyl e anl) 'anr)))
					(c (meet `(1 ,(the 'v 'hv) . ,(the 'k 'hk)) '(0 e1 g1 . k1) (tr2 '(Lsyl e anl) 'anr))))
				`(iand ,(ialds '(e1 g1 k1) `(exp ,(clashed c))) ,(ialds '(v1 k1) `(exp (mpbid (Lsyl sx_indCong ,(sym ((at-of l) 'k1))) (Lsyl h anl)))))))

		# -- Steps
		(theorem F srdBodyGood ((L class) (x a b set)) #"srdFuns L /\ pr x (pr a b) e. srd_prog L -> srdGood b"
			`(!! opsUse p (La1i (xSetP xSetS xSetS))
				,(open `(Lsyl srdFunsAt (iand (Lsyl anl anl) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) (Lsyl anr anl))))
					(list '(f)
						`(mpbird (Lsyl sx_indCong ,(snd `(xInjD xSetS xSetS srd_patSet srd_expSet ,(tr2 (down 'anr) (snd 'anr)))))
							(Lsyl srdDecGood ,(snd (snd `(Lsyl sx_isSFunInv ,(fst 'anr))))))))))
		(define (kont-set t) (tset (cons t 'k)))
		(theorem F srdKeep ((L class) (s t set)) #"(srdFuns L /\ srdOk s) /\ iterEdge s t (sxm_step (srd_prog L)) -> srdOk t"
			(lets ((ok '(Lsyl anr (Lsyl anl anl)))
					(st (λ (lemma) `(Lsyl ,lemma (iand anr (Lsyl anr anl)))))
					# of a state with the expression T
					(e (λ (t) `(Lsyl (srdOkEv ,(tset t)) (iand ,ok anr))))
					(rt (λ (lemma t) `(Lsyl ,lemma (Lsyl (srdOkRt ,(kont-set t)) (iand ,ok anr)))))
					# by a step LEMMA to the 1st part of T, which GOOD says is A of its parts, under the frame K that INTRO makes with C
					(ev (λ (t lemma good a k intro c)
						(let ((good `(Lsyl ,good ,(fst (fst (e t))))) (env (snd (fst (e t)))))
							`(srdOkEvI xSetS xSetS ,(kont-set k) ,(st lemma) (iand (iand ,(a good) ,env) (,intro ,(snd (e t)) ,@(c good env)))))))
					(whole (λ (p) p)) (alone (λ (p env) '())) (with-b (λ (p env) `((iand ,(snd p) ,env))))
					(klet (rt 'srdKLet '(0 x1 b1 . g1))) (karg (rt 'srdKArg '(4 b1 . g1))) (kmatch (rt 'srdKMatch '(3 r1 b1 . g1))))
				`(!! srdForm a1 b1 g1 k1 r1 v1 x1
					,(open (st '(!! srdEvVar a2)) (list '(a2) `(srdOkRtI xSetS xSetS ,(snd 'anr) ,(down (snd (e '(0 . x1)))))))
					,(ev '(1 x1 a1 . b1) 'srdEvLet 'srdGoodLet fst '(0 x1 b1 . g1) 'srdKLetI with-b)
					,(ev '(2 x1 . a1) 'srdEvCon 'srdGoodCon whole '(1 . x1) 'srdKConI alone)
					,(ev '(3 x1 . a1) 'srdEvCall 'srdGoodCall whole '(2 . x1) 'srdKCallI alone)
					,(ev '(4 a1 r1 . b1) 'srdEvMatch 'srdGoodMatch (λ (p) (fst (fst p))) '(3 r1 b1 . g1) 'srdKMatchI
						(λ (p env) `((iand (iand ,(snd (fst p)) ,env) ,(snd p)))))
					(srdOkRtI ,(num-set 0) xSetS ,(st 'srdEvNil) ,(snd (e '(5 . 0))))
					,(ev '(6 a1 . b1) 'srdEvArg 'srdGoodArg fst '(4 b1 . g1) 'srdKArgI with-b)
					(srdOkEvI xSetS ,set-set xSetS ,(st 'srdRtLet) (iand (iand ,(fst (snd klet)) (Lsyl srdMapSet ,(snd (snd klet)))) ,(fst klet)))
					(srdOkRtI (xSetP xSetS xSetS) xSetS ,(st 'srdRtCon) ,(rt 'srdKCon '(1 . x1)))
					,(open (st '(!! srdRtCall a2 b2 h2))
						(list '(a2 b2 h2)
							`(srdOkEvI xSetS xSetS xSetS ,(snd 'anr)
								(iand (iand (Lsyl srdBodyGood (iand ,(downs 2 '(Lsyl anl anl)) ,(fst (fst 'anr)))) (Lsyl srdBinds0Map ,(snd (fst 'anr))))
									,(down (rt 'srdKCall '(2 . x1)))))))
					,(open (st '(!! srdRtMatch j2 h2 a2))
						(list '(j2 h2 a2)
							`(srdOkEvI xSetS xSetS xSetS ,(snd 'anr)
								(iand (iand (Lmpd ,(down (fst (fst (snd kmatch)))) (Lsyl srdNthGood ,(snd (fst 'anr))))
										(Lmpd ,(down (snd (fst (snd kmatch)))) (Lsyl srdFirstMap ,(fst (fst 'anr)))))
									,(down (fst kmatch))))))
					(srdOkEvI xSetS xSetS ,(kont-set '(5 . v1)) ,(st 'srdRtArg) (iand ,(snd karg) (srdKRestI ,(fst karg))))
					(srdOkRtI (xSetP xSetS xSetS) xSetS ,(st 'srdRtRest) ,(rt 'srdKRest '(5 . x1)))
					anr)))
		(theorem F srdDet ((P class) (s t u set))
			#"(srd_map P /\ srdOk s) /\ (iterEdge s t (sxm_step P) /\ iterEdge s u (sxm_step P)) -> t = u"
			(lets ((ok '(Lsyl anr (Lsyl anl anl)))
					(st1 (λ (lemma) `(Lsyl ,lemma (iand anr ,(down (fst 'anr)))))) (st2 (λ (lemma) `(Lsyl ,lemma (iand anr ,(down (snd 'anr))))))
					(plain (λ (lemma) (to (st1 lemma) (st2 lemma))))
					# both steps by LEMMA with the names X for the 1st and Y for the 2nd, BODY of the equations of these
					(both (λ (lemma xs ys body)
						(open (st1 (append (list '!! lemma) xs))
							(list xs (open (down (st2 (append (list '!! lemma) ys))) (list ys body))))))
					(p1 (down 'anr)) (p2 'anr)
					# T of X to that of Y, by F of its names
					(ends (λ (t f) (to (tr (snd p1) (tcong t f)) (snd p2)))))
				`(!! srdForm a1 b1 g1 k1 r1 v1 x1
					,(both 'srdEvVar '(a2) '(a3)
						(ends '(1 a2 . k1)
							(λ (x) (if (eq? x 'a2)
									`(Lsyl (srdMapE xSetS xSetS) (iand ,(downs 2 (snd (fst `(Lsyl (srdOkEv ,(tset '(0 . x1))) (iand ,ok anr))))) (iand ,(fst p1) ,(fst p2))))
									refl))))
					,(plain 'srdEvLet) ,(plain 'srdEvCon) ,(plain 'srdEvCall) ,(plain 'srdEvMatch) ,(plain 'srdEvNil) ,(plain 'srdEvArg)
					,(plain 'srdRtLet) ,(plain 'srdRtCon)
					,(both 'srdRtCall '(a2 b2 h2) '(a3 b3 h3)
						(let ((body `(xInjD xSetS xSetS xSetS xSetS
											(Lsyl (srdMapE (xSetP xSetS xSetS) (xSetP xSetS xSetS))
												(iand ,(downs 3 '(Lsyl anl anl)) (iand ,(fst (fst p1)) ,(fst (fst p2))))))))
							(ends '(0 b2 h2 . k1)
								(λ (x)
									(case x
										((b2) (snd body))
										((h2) `(Lmpd (mpbird (Lsyl smBindC (iand (iand ,(fst body) ,refl) (iand ,refl ,refl))) ,(snd (fst p2)))
											(Lsyl anl (Lsyl srdBinds0 ,(snd (fst p1))))))
										(else refl))))))
					,(both 'srdRtMatch '(j2 h2 a2) '(j3 h3 a3)
						(let ((row `(Lsyl srdFirst (iand ,(downs 2 (snd (snd `(Lsyl srdKMatch (Lsyl (srdOkRt ,(kont-set '(3 r1 b1 . g1))) (iand ,ok anr))))))
											(iand ,(fst (fst p1)) ,(fst (fst p2)))))))
							(ends '(0 a2 h2 . k1)
								(λ (x)
									(case x
										((h2) (snd row))
										((a2) `(Lmpd (mpbird (Lsyl smNthC (iand (iand ,(fst row) ,refl) ,refl)) ,(snd (fst p2))) (Lsyl anl (Lsyl srdNths ,(snd (fst p1))))))
										(else refl))))))
					,(plain 'srdRtArg) ,(plain 'srdRtRest)
					,(fst 'anr))))

		# -- The start
		(define z0 (num-set 0))
		(theorem F srdStart ((s w set)) #"s = sxm_ev (sxm_call mz (sxm_arg (sxm_var mz) sxm_nil)) (yb_set mz mz w) mz -> srdOk s"
			`(srdOkEvI ,(tset '(3 0 6 (0 . 0) 5 . 0)) (smSetSet ,z0 (xSetP ,z0 xSetS)) ,z0 Lid
				(iand (iand (srdCallI (La1i ,z0) (srdArgI (srdVarI (La1i ,z0)) srdNilI))
						(!! opsUse n (La1i ,z0) (mpbid (Lsyl srdMapC (Lsyl smSetC (iand (iand ,refl anr) ,refl))) (La1i (ax_mp srdMapZ srdMapSet)))))
					(La1i srdKNilI))))))
