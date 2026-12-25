# The ops without an object, in the ghost
(define-library (backend collector proof pure)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym meet any-set)
		(prefix (only (backend collector proof turn) F) backend/collector/proof/turn:)
		(prefix (only (backend object proof stepinv) F) backend/object/proof/stepinv:))
	(export F ref-kind apart elim-in)
	(begin
		(define F (unit "backend/collector/proof/pure"))
		(import-unit F backend/collector/proof/turn:F)
		(import-unit F backend/object/proof/stepinv:F)
		(define str string-append)
		(define tag-obj (num 1))
		(define tag-code (num 0))
		(define ref-kind (num 7))
		# from G /\ X -> Y -> Q, G -> X /\ Y -> Q: so the names bound in Y are not in the context
		(define (apart p) `(impd (exp ,p)))
		(define (elim-in names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) (apart p) names))

		# --The contents of an any
		(theorem F cgf_anyCodeIs ((A class) (x y s b set)) #"cgf_any A x y -> x = yo_ofCode s b -> y = yo_ofCode s b"
			`(exp (Lmpd (Lsyl (!! cgf_anyE o v p q) anl) (eord
				,(elim '(o v) `(xTag ,tag-obj ,tag-code ,(ne 1 0) ,(pth 'anr 'anr 'anl) anlr))
				,(elim '(p q) `(mEqTrd ,(snd 'anr) ,(meet (fst 'anr) 'anlr)))))))
		(theorem F cgf_anySelf ((G wff) (A class) (s b set)) #"G -> cgf_any A (yo_ofCode s b) (yo_ofCode s b)"
			(with-names `((p ,V) (q ,V)) (λ (lf eq) `(Lsyl (!! cgf_anyCode p q) (iand ,(eq #f '(yo_ofCode p q)) ,(eq #f '(yo_ofCode p q)))))))
		(theorem F pub cgf_anyObjIs((A class) (x y o set) (bound v set)) #"cgf_any A x y -> x = yo_ofObj o -> E. v (pr o v e. A /\ y = yo_ofObj v)"
			`(exp (Lmpd (Lsyl (!! cgf_anyE p v s b) anl) (eord
				(!! opsElim p (!! eximd v (exp (iand
					(sylc xElL (Lsyl xEq1 ,(snd `(xInjD ,tag-obj ,V ,tag-obj ,V ,(meet (pth 'anr 'anr 'anl) 'anlr)))) ,(fst 'anr)) ,(pth 'anr 'anr 'anr)))))
				,(elim '(s b) `(xTag ,tag-code ,tag-obj ,(ne 0 1) ,(fst 'anr) anlr))))))
		(theorem F cgf_anyFun ((A class) (x y z w set)) #"cgf_names A -> cgf_any A x y -> cgf_any A z w -> x = z -> y = w"
			`(exp (exp (exp (Lmpd (Lsyl (!! cgf_anyE o v s b) ,(at 3 1)) (eord
				,(elim '(o v) `(Lmpd ,(mps '(!! cgf_anyObjIs u) (at 4 2) (meet (at 4 3) (pth 'anr 'anr 'anl))) ,(elim '(u)
					`(mEqTrd ,(pth (at 2 1) 'anr 'anr) (mEqTrd
						(Lsyl xEq2 ,(mps '(!! cgf_namesFun o v u) (up 5) (fst (at 2 1)) (fst 'anr))) ,(sym (snd 'anr)))))))
				,(elim '(s b) `(mEqTrd ,(snd 'anr) ,(sym (mps 'cgf_anyCodeIs (at 4 2) (meet (at 4 3) (fst 'anr))))))))))))
		(theorem F cgf_anySame ((A class) (x y z w set)) #"cgf_names A -> cgf_any A x y /\ cgf_any A z w -> (x = z <-> y = w)"
			`(exp (ibid ,(mps 'cgf_anyFun 'anl 'anrl 'anrr)
				,(mps 'cgf_anyFun '(Lsyl cgf_namesTurn anl) '(Lsyl (bi1i cgf_anyTurn) anrl) '(Lsyl (bi1i cgf_anyTurn) anrr)))))
		(theorem F cgf_anyNull ((A class)) #"cgf_names A -> cgf_any A (yo_ofObj mz) (yo_ofObj mz)"
			(named `(orld ,(put-names '() `((o ,(num 0)) (v ,(num 0))) (λ (lf eq)
				`(iand ,(lf '(wcel (pr o v) A) 'cgf_namesNull) (iand ,(eq #f '(yo_ofObj o)) ,(eq #f '(yo_ofObj v)))))))))

		# --Values
		(theorem F pub cgf_bvNe ((N class) (hN #"xSet N")) #"~ yb_bv N = yo_any" `(mt ,(fst `(xInjD ,(num 0) hN ,(num 2) ,(num 0) Lid)) ,(ne 0 2)))
		(theorem F cgf_codeNe ((S class) (hS #"xSet S")) #"~ yb_code S = yo_any" `(mt ,(fst `(xInjD ,(num 1) hS ,(num 2) ,(num 0) Lid)) ,(ne 1 2)))
		(theorem F pub cgf_valIs ((A V U X class) (hU #"xSet U") (hX #"xSet X")) #"~ U = yo_any -> V = pr U X -> cgf_val A V (pr U X)"
			`(exp (Lsyl (!! cgf_valSame x) (iand
				(mtd anl ,(elim '(x) (fst `(xInjD hU hX ,any-set ,V ,(meet (snd 'anl) 'anr))))) ,(sym 'anr)))))
		(theorem F pub cgf_valAs ((A V X Y class) (hX #"xSet X") (hY #"xSet Y")) #"V = pr yo_any X -> cgf_any A X Y -> cgf_val A V (pr yo_any Y)"
			(named `(exp ,(with-names '((x hX) (y hY)) (λ (lf eq) `(Lsyl (!! cgf_valAny x y) (iand ,(lf '(cgf_any A x y) 'anr)
				(iand ,(lf '(= V (pr (yo_any) x)) 'anl) ,(eq #f '(pr (yo_any) y))))))))))
		(theorem F pub cgf_envAny ((A G T class) (a x set) (bound y set)) #"cgf_env A G T -> yb_at G a yo_any x -> E. y (cgf_any A x y /\ yb_at T a yo_any y)"
			`(exp (Lmpd ,(mps `(!! cgf_envTo w ,V ,(pS any-set V)) 'anl 'anr) ,(elim '(w) `(Lmpd (Lsyl (!! cgf_valE k y) ,(fst 'anr)) (eord
				(!! opsElim k (!! eximd y (exp (iand
					(mpbird ,(congr 'congr_cgf_any same (snd `(xInjD ,any-set ,V ,any-set ,V ,(pth 'anr 'anr 'anl))) same) ,(fst 'anr))
					(sylc xElL (Lsyl xEq2 ,(pth 'anr 'anr 'anr)) ,(snd 'anlr))))))
				(exp (sylc absurd ,(fst 'anr) (La1i (ax_mp mEqId (!! cgf_isAny k)))))))))))
		(theorem F pub cgf_envOther ((A G T U X class) (a set) (hU #"xSet U") (hX #"xSet X"))
			#"cgf_env A G T /\ ~ U = yo_any -> yb_at G a U X -> yb_at T a U X"
			`(exp (Lmpd ,(mps `(!! cgf_envTo w ,V (xSetP hU hX)) 'anll 'anr) ,(elim '(w) `(Lmpd (Lsyl (!! cgf_valE k y) ,(fst 'anr)) (eord
				,(elim '(k y) `(sylc absurd ,(pth (up 3) 'anr) ,(fst `(xInjD hU hX ,any-set ,V ,(pth 'anr 'anr 'anl)))))
				(exp (sylc xElL (Lsyl xEq2 ,(snd 'anr)) ,(snd 'anlr)))))))))
		(theorem F pub cgf_envWord ((A G T N X class) (a set) (hN #"xSet N") (hX #"xSet X"))
			#"cgf_env A G T -> yb_at G a (yb_bv N) X -> yb_at T a (yb_bv N) X"
			`(Lsyl (cgf_envOther (xSetP ,(num 0) hN) hX) (iand Lid (La1i (cgf_bvNe hN)))))

		# --Kinds
		(theorem F cgf_kindE ((H X K class) (bound s b o r c d set))
			#"yo_kind H X K -> E. s E. b (X = yo_ofCode s b /\ K = yo_codeKind) \/ E. o E. r E. b E. c E. d (X = yo_ofObj o /\ yo_has H o K r b c d)" 'Lid)
		(theorem F cgf_kindCode ((H X K class) (bound s b set)) #"X = yo_ofCode s b /\ K = yo_codeKind -> yo_kind H X K" (named `(orld ,(ex '(s b) 'Lid))))
		(theorem F cgf_kindObj ((H X K class) (bound o r b c d set)) #"X = yo_ofObj o /\ yo_has H o K r b c d -> yo_kind H X K"
			(named `(orrd ,(ex '(o r b c d) 'Lid))))
		(theorem F cgf_kindSim ((A H I class) (x y set) (bound k set)) #"cgf_sim A H I /\ cgf_any A x y -> yo_kind H x k -> yo_kind I y k"
			`(exp (Lmpd (Lsyl (!! cgf_kindE s b o r c d) anr) (eord
				,(elim '(s b) `(Lsyl (!! cgf_kindCode s b) (iand ,(mps 'cgf_anyCodeIs '(Lsyl anr anll) (fst 'anr)) ,(snd 'anr))))
				,(elim '(o r b c d) `(Lmpd ,(mps '(!! cgf_anyObjIs v) '(Lsyl anr anll) (fst 'anr)) ,(elim '(v)
					`(Lmpd ,(mps '(!! cgf_toAt o v k r b c d t) (pth (up 3) 'anl 'anr 'anl) (fst 'anr) (snd 'anlr)) ,(elim '(t)
						`(Lsyl (!! cgf_kindObj v r b t d) (iand ,(snd 'anlr) ,(snd 'anr))))))))))))
		(theorem F pub cgf_kindRef ((A H I class) (x y set)) #"cgf_sim A H I /\ cgf_any A x y -> yo_kind H x yo_refKind -> yo_kind I y yo_refKind"
			(of-names `((k ,ref-kind)) '(imp (and (cgf_sim A H I) (cgf_any A x y)) (imp (yo_kind H x k) (yo_kind I y k))) '(!! cgf_kindSim k)))

		# --Words
		(theorem F cgf_intSim ((A F G T V class)) #"cgf_env A G T -> yb_int F G V -> yb_int F T V"
			(let* ((at-word `(cgf_envWord ,V ,V)) (exs (λ (names p) (foldr (λ (x p) `(!! eximd ,x ,p)) p names)))
					(two (λ (of) (exs '(a b w x y) `(anim1d ,(of `(animd ,at-word ,at-word))))))
					(one (λ (of) (exs '(a k w x) `(anim1d ,(of at-word)))))
					(all (λ (p) p)) (wide (λ (p) `(anim2d ,p))))
				(named (exs '(n z) `(anim2d (orimd (orimd (orimd ,(two all) ,(one all)) ,(two wide)) ,(one wide)))))))
		(theorem F cgf_intIs ((A F G V class)) #"yb_int F G V -> cgf_val A V V"
			`(!! eex n (!! eex z ,(let ((is (pth 'anl 'anl)))
				`(mpbird ,(congr 'congr_cgf_val same same is) (sylc (cgf_valIs ,(pS (num 0) V) ,V) (La1i (cgf_bvNe ,V)) ,is))))))

		# --The ops. An outcome W of the op B in the ghost
		(theorem F cgf_out ((G wff) (A P N B W class) (f i t v set) (bound w set) (hW #"xSet W") (is #"G -> f = B") (val #"G -> cgf_val A v W")
				(op #"G -> yo_op P B i N t W i N mz"))
			#"G -> E. w (cgf_val A v w /\ yo_op P f i N t w i N mz)"
			`(!! xPut w hW (iand (mpbird ,(congr 'congr_cgf_val same same 'anr) (Lsyl val anl))
				(mpbird ,(congr 'congr_yo_op same '(Lsyl is anl) same same same 'anr same same same) (Lsyl op anl)))))
		(define value-op
			(str #"E. b E. s E. k (f = yb_addr b /\ (pr b (pr s k) e. P /\ v = pr (yb_code s) b)) \/ (f = yo_refEmpty /\ v = pr yo_any (yo_ofObj mz)) \/ "
				#"E. a E. x (yb_at g a yo_any x /\ (f = yo_toAny a /\ v = pr yo_any x \/ E. k (f = yo_getKind a /\ (yo_kind h x k /\ v = pr (yb_bv u40) k)) \/ "
				#"E. s E. b (f = yo_cast s a /\ (x = yo_ofCode s b /\ v = pr (yb_code s) b)) \/ E. c E. y E. z (f = yo_eq a c /\ (yb_at g c yo_any y /\ "
				#"((yo_comparable h x /\ yo_comparable h y) /\ (v = pr (yb_bv u1) z /\ (x = y /\ z = u1 \/ ~ x = y /\ z = mz))))))) \/ "
				#"E. a E. s E. b (f = yo_toAny a /\ (yb_at g a (yb_code s) b /\ v = pr yo_any (yo_ofCode s b)))"))
		(theorem F cgf_valueE ((P class) (h f g v set) (bound a c s b x y z k set)) (str "yo_valueOp P h f g v -> " value-op) 'Lid)
		(define (cases . ps) (fold (λ (l r) `(eord ,l ,r)) (car ps) (cdr ps)))
		(define (sim d) (fst (up d)))
		(define (env d) (snd (up d)))
		(define code-set (pS (num 1) V))
		(define (out w-set is val op) `(!! cgf_out w ,w-set ,is ,val ,op))
		(define (val-is u-set u-ne is) `(sylc (cgf_valIs ,u-set ,V) (La1i (,u-ne ,V)) ,is))
		(define (word-out is v-is op) (out (pS (pS (num 0) (num 64)) V) is `(sylc (cgf_valIs ,(pS (num 0) (num 64)) ,V) (La1i (cgf_bvNe ,(num 64))) ,v-is) op))
		(define addr (elim '(b s k) (out (pS code-set V) (fst 'anr) (val-is code-set 'cgf_codeNe (pth 'anr 'anr 'anr)) `(Lsyl (obp_opAddr ,V ,V ,V) ,(pth 'anr 'anr 'anl)))))
		(define empty
			`(exp ,(out (pS any-set (num 1) (num 0)) (fst 'anr) (mps `(cgf_valAs ,(pS (num 1) (num 0)) ,(pS (num 1) (num 0))) (snd 'anr)
				'(Lsyl cgf_anyNull (Lsyl anll (Lsyl anl anl)))) '(La1i obp_opEmpty))))
		# of the `any` a: 2 facts, the content x and the ghost's y; then the case
		(define y-any (fst (at 2 1)))
		(define y-at (snd (at 2 1)))
		(define of-any
			(elim-in '(a x) `(Lmpd ,(mps '(!! cgf_envAny y) (env 1) 'anr) ,(elim '(y) (cases
				`(exp ,(out (pS any-set V) (fst 'anr) (mps `(cgf_valAs ,V ,V) (snd 'anr) y-any) `(Lsyl (obp_opToAny ,V ,V) ,y-at)))
				(elim '(k) (word-out (fst 'anr) (pth 'anr 'anr 'anr)
					`(Lsyl (obp_opGetKind ,V ,V ,V) (iand ,y-at ,(mps '(!! cgf_kindSim k) `(iand ,(sim 3) ,y-any) (pth 'anr 'anr 'anl))))))
				(elim '(s b) (out (pS code-set V) (fst 'anr) (val-is code-set 'cgf_codeNe (pth 'anr 'anr 'anr))
					`(Lsyl (obp_opCast ,V ,V ,V) (sylc xElL (Lsyl xEq2 (Lsyl xEq2 ,(mps 'cgf_anyCodeIs y-any (pth 'anr 'anr 'anl)))) ,y-at))))
				(elim '(c q z) `(Lmpd ,(mps '(!! cgf_envAny r) (env 3) (pth 'anr 'anr 'anl)) ,(elim '(r)
					(let ((it (at 2 1)) (y-any (fst (at 3 1))) (y-at (snd (at 3 1))) (one (pS (num 0) (num 1))))
						(let ((comp (λ (any p) (mps 'cgf_kindRef `(iand ,(sim 4) ,any) (pth it 'anr 'anr 'anl p))))
								(eq (mps 'cgf_anySame `(Lsyl anll (Lsyl anl ,(up 4))) `(iand ,y-any ,(fst 'anr)))))
							(out (pS one V) (fst it) `(sylc (cgf_valIs ,one ,V) (La1i (cgf_bvNe ,(num 1))) ,(pth it 'anr 'anr 'anr 'anl))
								`(Lsyl (obp_opEq ,V ,V ,V ,V ,V) (iand (iand ,y-at ,(snd 'anr)) (iand (iand ,(comp y-any 'anl) ,(comp (fst 'anr) 'anr))
									(mpbid (oreqd (aneq1d ,eq) (aneq1d (noteqd ,eq))) ,(pth it 'anr 'anr 'anr 'anr))))))))))))))))
		(define of-code
			(let ((content (pS (num 0) V V)))
				(elim '(a s b) (out (pS any-set content) (fst 'anr) (mps `(cgf_valAs ,content ,content) (pth 'anr 'anr 'anr) 'cgf_anySelf)
					`(Lsyl (obp_opOfCode ,V ,V ,V) ,(mps `(cgf_envOther ,code-set ,V) `(iand ,(env 1) (La1i (cgf_codeNe ,V))) (pth 'anr 'anr 'anl)))))))
		(theorem F cgf_valueSim ((A P N class) (h i f g t v set) (bound w set))
			#"cgf_sim A h i /\ cgf_env A g t -> yo_valueOp P h f g v -> E. w (cgf_val A v w /\ yo_op P f i N t w i N mz)"
			`(exp (Lmpd (Lsyl (!! cgf_valueE a c s b x q z k) anr) (Lsyl ,(cases addr empty of-any of-code) anl))))
		(theorem F pub cgf_pureSim ((A P N class) (h i f g t v set) (bound n x w set))
			#"cgf_sim A h i /\ cgf_env A g t -> yo_valueOp P h f g v \/ E. n E. x (f = yb_const n x /\ (yb_bits n x /\ v = pr (yb_bv n) x)) \/ yb_int f g v -> E. w (cgf_val A v w /\ yo_op P f i N t w i N mz)"
			(cases '(!! cgf_valueSim w)
				(elim '(n x) (out (pS (pS (num 0) V) V) (fst 'anr) (val-is (pS (num 0) V) 'cgf_bvNe (pth 'anr 'anr 'anr)) `(Lsyl (obp_opConst ,V ,V) ,(pth 'anr 'anr 'anl))))
				`(exp ,(out V same '(Lsyl cgf_intIs anr) `(Lsyl obp_opInt ,(mps 'cgf_intSim '(Lsyl anr anl) 'anr))))))))
