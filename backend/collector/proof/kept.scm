# A store and a ghost of it that has some of the objects, under other names
(define-library (backend collector proof kept)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(prefix (only (backend object proof mem) F) backend/object/proof/mem:)
		(prefix (only (backend object proof names) F) backend/object/proof/names:)
		(prefix (only (backend object proof maps) F) backend/object/proof/maps:)
		(prefix (only (backend amd64-baseline proof hops) F) backend/amd64-baseline/proof/hops:))
	(export F all inst sym meet any-set halves)
	(begin
		(define F (unit "backend/collector/proof/kept"))
		(import-unit F backend/object/proof/mem:F)
		(import-unit F backend/object/proof/names:F)
		(import-unit F backend/object/proof/maps:F)
		(import-unit F backend/amd64-baseline/proof/hops:F)
		(define str string-append)
		(define (all names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (inst names) (fold (λ (p x) (if p `(Lsyl (!! eal ,x) ,p) `(!! eal ,x))) #f names))
		(define (sym p) `(opsSym ,p))
		# from X = Y and X = Z, Y = Z
		(define (meet p q) `(mEqTrd ,(sym p) ,q))
		(define any-set (pS (num 2) (num 0)))

		(def F cgf_any ((A X Y class) (dummy o v s b set)) wff
			#"E. o E. v (pr o v e. A /\ (X = yo_ofObj o /\ Y = yo_ofObj v)) \/ E. s E. b (X = yo_ofCode s b /\ Y = yo_ofCode s b)")
		(def F cgf_val ((A V W class) (dummy x y set)) wff
			#"E. x E. y (cgf_any A x y /\ (V = pr yo_any x /\ W = pr yo_any y)) \/ ~ E. x V = pr yo_any x /\ W = V")
		(def F cgf_env ((A G T class) (dummy a v w set)) wff
			#"A. a A. v (pr a v e. G -> E. w (cgf_val A v w /\ pr a w e. T)) /\ A. a A. w (pr a w e. T -> E. v (cgf_val A v w /\ pr a v e. G))")
		(def F cgf_slots ((A S T class) (dummy i x y set)) wff
			#"A. i A. x (pr i x e. S -> E. y (cgf_any A x y /\ pr i y e. T)) /\ A. i A. y (pr i y e. T -> E. x (cgf_any A x y /\ pr i x e. S))")
		(def F cgf_names ((A class) (dummy o p v w set)) wff
			#"pr mz mz e. A /\ (A. o A. v A. w (pr o v e. A -> pr o w e. A -> v = w) /\ A. o A. p A. v (pr o v e. A -> pr p v e. A -> o = p))")
		(define has-to #"A. s (yo_has H o k r b s d -> E. t (cgf_slots A s t /\ yo_has I v k r b t d))")
		(define has-from #"A. t (yo_has I v k r b t d -> E. s (cgf_slots A s t /\ yo_has H o k r b s d))")
		(def F cgf_heap ((A H I class) (dummy o v e k r b s d t set)) wff
			(str #"cgf_names A /\ (A. o A. v (pr o v e. A -> E. e pr o e e. H /\ E. e pr v e e. I) /\ (A. v A. e (pr v e e. I -> E. o pr o v e. A) /\ A. o A. v A. k A. r A. b A. d (pr o v e. A -> " has-to #" /\ " has-from ")))"))
		(define F (congr-lemmas F '((cgf_any 3 #t) (cgf_val 3 #t))))

		# --What the relations give
		(theorem F cgf_anyE ((A X Y class) (bound o v s b set))
			#"cgf_any A X Y -> E. o E. v (pr o v e. A /\ (X = yo_ofObj o /\ Y = yo_ofObj v)) \/ E. s E. b (X = yo_ofCode s b /\ Y = yo_ofCode s b)" 'Lid)
		(theorem F cgf_anyObj ((A X Y class) (bound o v set)) #"pr o v e. A /\ (X = yo_ofObj o /\ Y = yo_ofObj v) -> cgf_any A X Y"
			(named `(orld ,(ex '(o v) 'Lid))))
		(theorem F cgf_anyCode ((A X Y class) (bound s b set)) #"X = yo_ofCode s b /\ Y = yo_ofCode s b -> cgf_any A X Y"
			(named `(orrd ,(ex '(s b) 'Lid))))
		(theorem F cgf_valE ((A V W class) (bound x y set))
			#"cgf_val A V W -> E. x E. y (cgf_any A x y /\ (V = pr yo_any x /\ W = pr yo_any y)) \/ ~ E. x V = pr yo_any x /\ W = V" 'Lid)
		(theorem F cgf_valAny ((A V W class) (bound x y set)) #"cgf_any A x y /\ (V = pr yo_any x /\ W = pr yo_any y) -> cgf_val A V W"
			`(orld ,(ex '(x y) 'Lid)))
		(theorem F cgf_valSame ((A V W class) (bound x set)) #"~ E. x V = pr yo_any x /\ W = V -> cgf_val A V W" (named '(orrd Lid)))
		(theorem F cgf_envT ((A G T class) (bound a v w set)) #"cgf_env A G T -> pr a v e. G -> E. w (cgf_val A v w /\ pr a w e. T)"
			`(Lsyl ,(inst '(a v)) anl))
		(theorem F cgf_envF ((A G T class) (bound a v w set)) #"cgf_env A G T -> pr a w e. T -> E. v (cgf_val A v w /\ pr a v e. G)"
			`(Lsyl ,(inst '(a w)) anr))
		(theorem F pub cgf_envTo ((A G T I X class) (bound w set) (hI #"xSet I") (hX #"xSet X"))
			#"cgf_env A G T -> pr I X e. G -> E. w (cgf_val A X w /\ pr I w e. T)"
			(of-names '((a hI) (v hX)) '(imp (cgf_env A G T) (imp (wcel (pr a v) G) (ex w (and (cgf_val A v w) (wcel (pr a w) T))))) '(!! cgf_envT a v w)))
		(theorem F pub cgf_envFrom ((A G T I X class) (bound v set) (hI #"xSet I") (hX #"xSet X"))
			#"cgf_env A G T -> pr I X e. T -> E. v (cgf_val A v X /\ pr I v e. G)"
			(of-names '((a hI) (w hX)) '(imp (cgf_env A G T) (imp (wcel (pr a w) T) (ex v (and (cgf_val A v w) (wcel (pr a v) G))))) '(!! cgf_envF a v w)))
		(theorem F pub cgf_slotsTo ((A S T class) (bound i x y set)) #"cgf_slots A S T -> pr i x e. S -> E. y (cgf_any A x y /\ pr i y e. T)"
			`(Lsyl ,(inst '(i x)) anl))
		(theorem F pub cgf_slotsFrom ((A S T class) (bound i x y set)) #"cgf_slots A S T -> pr i y e. T -> E. x (cgf_any A x y /\ pr i x e. S)"
			`(Lsyl ,(inst '(i y)) anr))
		(theorem F cgf_namesNull ((A class)) #"cgf_names A -> pr mz mz e. A" (named 'anl))
		(theorem F pub cgf_namesFun ((A class) (bound o v w set)) #"cgf_names A -> pr o v e. A -> pr o w e. A -> v = w"
			(named `(Lsyl ,(inst '(o v w)) anrl)))
		(theorem F pub cgf_namesInj ((A class) (bound o p v set)) #"cgf_names A -> pr o v e. A -> pr p v e. A -> o = p"
			(named `(Lsyl ,(inst '(o p v)) anrr)))
		(theorem F pub cgf_heapNames ((A H I class)) #"cgf_heap A H I -> cgf_names A" (named 'anl))
		(theorem F pub cgf_heapIn ((A H I class) (bound o v e set)) #"cgf_heap A H I -> pr o v e. A -> E. e pr o e e. H /\ E. e pr v e e. I"
			(named `(Lsyl ,(inst '(o v)) anrl)))
		(theorem F pub cgf_heapOf ((A H I class) (bound o v e set)) #"cgf_heap A H I -> pr v e e. I -> E. o pr o v e. A"
			(named `(Lsyl ,(inst '(v e)) ,(pth 'anr 'anr 'anl))))
		(theorem F cgf_heapHas ((A H I class) (bound o v k r b s d t set)) (str #"cgf_heap A H I -> pr o v e. A -> " has-to #" /\ " has-from)
			(named `(Lsyl ,(inst '(o v k r b d)) ,(pth 'anr 'anr 'anr))))
		(theorem F pub cgf_heapTo ((A H I class) (bound o v k r b s d t set))
			#"cgf_heap A H I -> pr o v e. A -> yo_has H o k r b s d -> E. t (cgf_slots A s t /\ yo_has I v k r b t d)"
			'(exp (Lsyl (!! eal s) (Lsyl anl (imp (!! cgf_heapHas o v k r b s d t))))))
		(theorem F pub cgf_heapFrom ((A H I class) (bound o v k r b s d t set))
			#"cgf_heap A H I -> pr o v e. A -> yo_has I v k r b t d -> E. s (cgf_slots A s t /\ yo_has H o k r b s d)"
			'(exp (Lsyl (!! eal t) (Lsyl anr (imp (!! cgf_heapHas o v k r b s d t))))))

		# --A map after another
		(def F cgf_after ((A B class)) class #"yb_args B A")
		(theorem F pub cgf_afterSet ((a b set)) #"xSet (cgf_after a b)" 'abj_argsSet)
		(theorem F cgf_argsC ((A B class) (a b o w set) (bound v set))
			#"a = o /\ b = w -> (E. v (pr a v e. A /\ pr v b e. B) <-> E. v (pr o v e. A /\ pr v w e. B))" (proof (by congr)))
		(theorem F cgf_afterE ((A B class) (o w set) (bound v set)) #"pr o w e. cgf_after A B -> E. v (pr o v e. A /\ pr v w e. B)"
			`(Lsyl (!! eex a (!! eex b (mpbid (Lsyl cgf_argsC anl) anr))) (!! xRelE a b ,V ,V)))
		(theorem F cgf_afterI ((A B class) (o w set) (bound v set)) #"pr o v e. A /\ pr v w e. B -> pr o w e. cgf_after A B"
			`(Lsyl (!! xRelI a b ,V ,V) (!! xPut a ,V (!! xPut b ,V
				(iand (iand anlr anr) (mpbird (Lsyl cgf_argsC (iand anlr anr)) (Lsyl (!! iex v) anll)))))))
		(theorem F cgf_afterNull ((A B class)) #"pr mz mz e. A /\ pr mz mz e. B -> pr mz mz e. cgf_after A B"
			(of-names `((o ,(num 0)) (v ,(num 0)) (w ,(num 0)))
				'(imp (and (wcel (pr o v) A) (wcel (pr v w) B)) (wcel (pr o w) (cgf_after A B))) '(!! cgf_afterI v)))
		(define tag-obj (num 1))
		(define tag-code (num 0))
		# the context G has 1 fact for the 1st relation, then 1 for the 2nd
		(theorem F cgf_anyAfter ((A B class) (x y z set)) #"cgf_any A x y /\ cgf_any B y z -> cgf_any (cgf_after A B) x z"
			(let* ((one (at 2 1)) (two (at 2 2))
					(v=p (snd `(xInjD ,tag-obj ,V ,tag-obj ,V ,(meet (pth one 'anr 'anr) (pth two 'anr 'anl)))))
					(obj-obj
						`(Lsyl (!! cgf_anyObj o w) (iand
							(Lsyl (!! cgf_afterI v) (iand ,(fst one) (sylc xElL (Lsyl xEq1 ,(sym v=p)) ,(fst two))))
							(iand ,(pth one 'anr 'anl) ,(pth two 'anr 'anr)))))
					(code-code `(Lsyl (!! cgf_anyCode t c) (iand (mEqTrd ,(fst one) ,(meet (snd one) (fst two))) ,(snd two))))
					(cases (λ (obj code) `(Lmpd (Lsyl (!! cgf_anyE p w t c) anlr) (eord ,(elim '(p w) obj) ,(elim '(t c) code))))))
				`(Lmpd (Lsyl (!! cgf_anyE o v s b) anl) (eord
					,(elim '(o v) (cases obj-obj `(xTag ,tag-obj ,tag-code ,(ne 1 0) ,(pth one 'anr 'anr) ,(fst two))))
					,(elim '(s b) (cases `(xTag ,tag-code ,tag-obj ,(ne 0 1) ,(snd one) ,(pth two 'anr 'anl)) code-code))))))
		(theorem F cgf_isAny ((V class) (x set) (bound k set)) #"V = pr yo_any x -> E. k V = pr yo_any k"
			`(!! xPut k ,V (mEqTrd anl (sylc xPairEq ,same ,(sym 'anr)))))
		(theorem F cgf_valAfter ((A B class) (u v w set)) #"cgf_val A u v /\ cgf_val B v w -> cgf_val (cgf_after A B) u w"
			(let* ((one (at 2 1)) (two (at 2 2))
					(y=k (snd `(xInjD ,any-set ,V ,any-set ,V ,(meet (pth one 'anr 'anr) (pth two 'anr 'anl)))))
					(any-any
						`(Lsyl (!! cgf_valAny x z) (iand
							(Lsyl (! cgf_anyAfter _ _ _ y _) (iand ,(fst one) (mpbird ,(congr 'congr_cgf_any same y=k same) ,(fst two))))
							(iand ,(pth one 'anr 'anl) ,(pth two 'anr 'anr)))))
					# no any on 1 side, where the other says that V is one of X
					(clash (λ (no x is) `(sylc absurd ,(fst no) (Lsyl (!! cgf_isAny ,x) ,is))))
					(cases (λ (any other) `(Lmpd (Lsyl (!! cgf_valE k z) anlr) (eord ,(elim '(k z) any) (exp ,other))))))
				`(Lmpd (Lsyl (!! cgf_valE x y) anl) (eord
					,(elim '(x y) (cases any-any (clash two 'k (pth one 'anr 'anr))))
					(exp ,(cases (clash one 'x (meet (snd one) (pth two 'anr 'anl)))
						`(Lsyl (!! cgf_valSame x) (iand ,(fst one) (mEqTrd ,(snd two) ,(snd one))))))))))

		# --Relations of maps: the 2 halves, for the names of a position and of the values on both sides
		(define (halves a x y p1 p2) `(iand ,(all (list a x) `(exp ,p1)) ,(all (list a y) `(exp ,p2))))
		(define (rel-after to from trans)
			(let ((end (λ (z one two) `(!! eximd ,z (exp (iand (Lsyl (! ,trans _ _ _ y _) (iand ,(fst one) ,(fst two))) ,(snd (at 2 2))))))))
				(halves 'a 'x 'z
					`(Lmpd ,(mps `(!! ,to a x y) 'anll 'anr) ,(elim '(y)
						`(Lmpd ,(mps `(!! ,to a y z) '(Lsyl anlr anl) (snd 'anr)) ,(end 'z (at 2 1) (at 2 2)))))
					`(Lmpd ,(mps `(!! ,from a y z) 'anlr 'anr) ,(elim '(y)
						`(Lmpd ,(mps `(!! ,from a x y) '(Lsyl anll anl) (snd 'anr)) ,(end 'x (at 2 2) (at 2 1))))))))
		(theorem F cgf_slotsAfter ((A B S T U class)) #"cgf_slots A S T /\ cgf_slots B T U -> cgf_slots (cgf_after A B) S U"
			(rel-after 'cgf_slotsTo 'cgf_slotsFrom 'cgf_anyAfter))
		(theorem F pub cgf_envAfter ((A B G T U class)) #"cgf_env A G T -> cgf_env B T U -> cgf_env (cgf_after A B) G U"
			`(exp ,(rel-after 'cgf_envT 'cgf_envF 'cgf_valAfter)))
		(theorem F cgf_namesAfter ((A B class)) #"cgf_names A /\ cgf_names B -> cgf_names (cgf_after A B)"
			# from the 2 pairs of the map, the names in the middle C and D
			(let ((middle (λ (body) `(exp (exp (Lmpd (Lsyl (!! cgf_afterE c) anlr) ,(elim '(c) `(Lmpd (Lsyl (!! cgf_afterE d) ,(at 2 1)) ,(elim '(d) body))))))))
					(a (fst (up 4))) (b (snd (up 4))) (one (at 2 1)) (two (at 2 2)))
				`(iand (Lsyl cgf_afterNull (iand (Lsyl cgf_namesNull anl) (Lsyl cgf_namesNull anr))) (iand
					,(all '(o v w) (middle
						(mps '(!! cgf_namesFun d v w) b `(sylc xElL (Lsyl xEq1 ,(mps '(!! cgf_namesFun o c d) a (fst one) (fst two))) ,(snd one)) (snd two))))
					,(all '(o p v) (middle
						(mps '(!! cgf_namesInj o p d) a `(sylc xElL (Lsyl xEq2 ,(mps '(!! cgf_namesInj c d v) b (snd one) (snd two))) ,(fst one)) (fst two))))))))
		(theorem F pub cgf_heapAfter ((A B H I J class)) #"cgf_heap A H I -> cgf_heap B I J -> cgf_heap (cgf_after A B) H J"
			(let* ((a (λ (d) `(Lsyl anl ,(up d)))) (b (λ (d) `(Lsyl anr ,(up d))))
					# with the pair of the map: the name in the middle M
					(middle (λ (body) `(exp (Lmpd (Lsyl (!! cgf_afterE m) anr) ,(elim '(m) body)))))
					(end (λ (x one two) `(!! eximd ,x (exp (iand (Lsyl (! cgf_slotsAfter _ _ _ u _) (iand ,(fst one) ,(fst two))) ,(snd (at 2 2)))))))
					(known
						`(iand ,(fst (mps '(!! cgf_heapIn o m e) (a 2) (fst 'anr))) ,(snd (mps '(!! cgf_heapIn m v e) (b 2) (snd 'anr)))))
					(only
						`(exp (Lmpd ,(mps '(!! cgf_heapOf m v e) 'anlr 'anr) ,(elim '(m)
							`(Lmpd ,(fst (mps '(!! cgf_heapIn m v u) (b 2) 'anr)) ,(elim '(u)
								`(Lmpd ,(mps '(!! cgf_heapOf o m u) (a 3) 'anr) (!! eximd o (exp (Lsyl (!! cgf_afterI m) (iand anr ,(at 3 1))))))))))))
					(to
						`(exp (Lmpd ,(mps '(!! cgf_heapTo o m k r b s d u) (a 3) (fst (at 2 1)) 'anr) ,(elim '(u)
							`(Lmpd ,(mps '(!! cgf_heapTo m v k r b u d t) (b 4) (snd (at 3 1)) (snd 'anr)) ,(end 't (at 2 1) (at 2 2)))))))
					(from
						`(exp (Lmpd ,(mps '(!! cgf_heapFrom m v k r b u d t) (b 3) (snd (at 2 1)) 'anr) ,(elim '(u)
							`(Lmpd ,(mps '(!! cgf_heapFrom o m k r b s d u) (a 4) (fst (at 3 1)) (snd 'anr)) ,(end 's (at 2 2) (at 2 1))))))))
				`(exp (iand (Lsyl cgf_namesAfter (iand (Lsyl cgf_heapNames anl) (Lsyl cgf_heapNames anr))) (iand ,(all '(o v) (middle known)) (iand
					,(all '(v e) only) ,(all '(o v k r b d) (middle `(iand ,(all '(s) to) ,(all '(t) from))))))))))

		# --More names in the map
		(def F cgf_less ((A B class) (dummy o v set)) wff #"A. o A. v (pr o v e. A -> pr o v e. B)")
		(theorem F cgf_lessAt ((A B class) (bound o v set)) #"cgf_less A B -> pr o v e. A -> pr o v e. B" (inst '(o v)))
		(theorem F cgf_anyLess ((A B class) (x y set)) #"cgf_less A B /\ cgf_any A x y -> cgf_any B x y"
			`(Lmpd (Lsyl (!! cgf_anyE o v s b) anr) (eord
				,(elim '(o v) `(Lsyl (!! cgf_anyObj o v) (iand ,(mps '(!! cgf_lessAt o v) 'anll (fst 'anr)) ,(snd 'anr))))
				,(elim '(s b) '(Lsyl (!! cgf_anyCode s b) anr)))))
		(theorem F cgf_valLess ((A B class) (v w set)) #"cgf_less A B /\ cgf_val A v w -> cgf_val B v w"
			`(Lmpd (Lsyl (!! cgf_valE x y) anr) (eord
				,(elim '(x y) `(Lsyl (!! cgf_valAny x y) (iand (Lsyl cgf_anyLess (iand anll ,(fst 'anr))) ,(snd 'anr))))
				(exp (Lsyl (!! cgf_valSame x) anr)))))
		(define (rel-less to from less)
			(let ((end (λ (z) `(!! eximd ,z (anim1d (exp (Lsyl ,less (iand (Lsyl anll anl) anr))))))))
				(halves 'a 'x 'y `(Lmpd ,(mps `(!! ,to a x y) 'anlr 'anr) ,(end 'y)) `(Lmpd ,(mps `(!! ,from a x y) 'anlr 'anr) ,(end 'x)))))
		(theorem F pub cgf_slotsLess ((A B S T class)) #"cgf_less A B -> cgf_slots A S T -> cgf_slots B S T"
			`(exp ,(rel-less 'cgf_slotsTo 'cgf_slotsFrom 'cgf_anyLess)))
		(theorem F pub cgf_envLess ((A B G T class)) #"cgf_less A B -> cgf_env A G T -> cgf_env B G T"
			`(exp ,(rel-less 'cgf_envT 'cgf_envF 'cgf_valLess)))
		(theorem F cgf_inAs ((H O class) (o set) (bound e set)) #"o = O -> E. e pr o e e. H -> E. e pr O e e. H"
			'(!! eximd e (Lsyl xElL xEq1)))
		(theorem F pub cgf_heapLess ((A O V H I class) (bound e set)) #"cgf_heap A H I /\ ~ E. e pr O e e. H -> cgf_less A (yb_set A O V)"
			(all '(o v) `(exp (mpbird (La1i (obl_setAt ,V ,V)) (orrd (iand
				(mtd anlr (exp (Lmpd ,(fst (mps '(!! cgf_heapIn o v e) (fst (up 2)) (at 2 1))) (Lsyl (!! cgf_inAs e) anr)))) anr))))))
		(theorem F pub cgf_envMore ((A G T O V H I class) (bound e set))
			#"cgf_heap A H I /\ ~ E. e pr O e e. H -> cgf_env A G T -> cgf_env (yb_set A O V) G T"
			'(Lsyl cgf_envLess (!! cgf_heapLess e)))))
