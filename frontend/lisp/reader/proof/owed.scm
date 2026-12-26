# What a state of the second loop still owes: which blocks are open, and that each item makes a fine body, for the blocks W at the end
(define-library (frontend lisp reader proof owed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source once) grows)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push over) over-classes)
		(only (frontend sx source tac) tset the meet at-of)
		(only (frontend lisp reader proof scopes) step-at grown last-of)
		(prefix (only (frontend lisp reader proof fits) F) frontend/lisp/reader/proof/fits:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/owed"))
		(import-unit F frontend/lisp/reader/proof/fits:F)
		(define (inverse rule step y out) (str "((A. z (z es. i -> z ec. sxuOf " rule ") /\\ " step " i y) /\\ y = " y ") -> " out))
		(define (with side x y step) (str "((((" side " /\\ x1 = " x ") /\\ z1 = " x ") /\\ y = " y ") /\\ x1 es. i) /\\ z1 es. i -> " step " i y"))

		# -- The item X makes the body J
		(def F local lrgGoodAt ((W X J C F class)) wff "lrgReady X C F -> blv_fine W F C J")
		(def F local lrgGood ((W X J class) (dummy c f set)) wff "A. c A. f lrgGoodAt W X J c f")
		(theorem F lrgGoodAtC ((W X J C F D E class)) #"C = D /\ F = E -> (lrgGoodAt W X J C F <-> lrgGoodAt W X J D E)" (proof (by congr)))
		(theorem F lrgGoodC ((W X J Y K class)) #"X = Y /\ J = K -> (lrgGood W X J <-> lrgGood W Y K)" (proof (by congr)))
		(theorem F lrgGoodSet ((W X J class) (c f set)) "lrgGood W X J -> lrgGoodAt W X J c f" (use-all '(c1 f1) '(c f) 'lrgGoodAtC))
		(define F (fold (over-classes '(W X J)) F (list (list 'lrgGoodSet '(c f) "lrgGood W X J -> lrgGoodAt W X J c f"))))
		(def F local lrgBlockGood ((W B T X class) (dummy j set)) wff #"E. j (lpg_block W B T j /\ lrgGood W X j)")
		(theorem F lrgBlockGoodC ((W B T X A S Y class)) #"B = A /\ (T = S /\ X = Y) -> (lrgBlockGood W B T X <-> lrgBlockGood W A S Y)" (proof (by congr)))
		(theorem F lrgIsLambdaC ((W B A class)) "B = A -> (blv_isLambda W B <-> blv_isLambda W A)" (proof (by congr)))
		(theorem F lrgTakesC ((C D class)) "C = D -> (lra_takes C <-> lra_takes D)" (proof (by congr)))

		# -- What the items owe, with the body O
		(define owes-rule
			(flat #"E. o y = pr mz o \/
				E. w E. u E. o E. j E. p ((((lrgWork w /\ lra_plug o j p) /\ lrgGood W w j) /\ pr u p e. i) /\ y = pr (pr w u) o) \/
				E. b E. t E. w E. u E. o ((lrgBlockGood W b t w /\ pr u o e. i) /\ y = pr (pr (lra_rest b t w) u) o) \/
				E. b E. c E. q E. r E. t E. d E. u E. o (((blv_isLambda W b /\ lra_takes c) /\ pr u o e. i) /\ y = pr (pr (lra_body b c q r t d) u) o) \/
				E. m E. t E. u E. o (pr u o e. i /\ y = pr (pr (lra_leave m t) u) o) \/
				E. b E. t E. p E. u E. j ((lpg_block W b t j /\ pr u p e. i) /\ y = pr (pr (lra_end b t p) u) (lra_got j))"))
		(def F local lrgOwesRule ((W class) (dummy i y w u o j p b t c q r d m set)) class (str "relationClass i y (" owes-rule ")"))
		(def F local lrgOwesStep ((W class) (i y set) (dummy w u o j p b t c q r d m set)) wff owes-rule)
		(def F local lrgOwes ((W X class)) wff "sx_ind (lrgOwesRule W) X")
		(theorem F lrgOwesC ((W X Y class)) "X = Y -> (lrgOwes W X <-> lrgOwes W Y)" (proof (by congr)))
		(theorem F lrgOwesStepC ((W class) (i y j x set)) #"i = j /\ y = x -> (lrgOwesStep W i y <-> lrgOwesStep W j x)" (proof (by congr)))
		(theorem F lrgOwesAt ((W class) (i y set)) #"iterEdge i y (lrgOwesRule W) <-> lrgOwesStep W i y"
			(with-dummies (n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12) (step-at 'lrgOwesStepC)))
		(define opaque '(lrgWork lra_plug lrgGood lrgBlockGood blv_isLambda lra_takes lpg_block))
		(define congruences '(same lrgWorkC lraPlugC lrgGoodC lrgBlockGoodC lrgIsLambdaC lrgTakesC lpqBlockC))
		(define decided `(:steps (by decide ,@opaque ,congruences)))
		# for an item that isn't a work item
		(define other `(:steps (by decide ,@(cdr opaque) ,congruences)))
		(theorem F lrgOwesMore ((W class) (r s y set) (bound z set)) (grown "lrgOwesStep W") `(:steps (by decide ,@opaque)))
		(theorem F lrgOwesMono ((W class)) #"sx_mono (lrgOwesRule W)" (grows 'lrgOwesAt 'lrgOwesMore))
		(def F local lrgOwesWork ((W X U O class) (dummy j p set)) wff #"E. j E. p ((lra_plug O j p /\ lrgGood W X j) /\ lrgOwes W (pr U p))")
		(def F local lrgOwesEnd ((W B T P U O class) (dummy j set)) wff #"E. j ((O = lra_got j /\ lpg_block W B T j) /\ lrgOwes W (pr U P))")
		(theorem F lrgOwesWorkC ((W X U O Y class)) "X = Y -> (lrgOwesWork W X U O <-> lrgOwesWork W Y U O)" (proof (by congr)))
		# (NAME SETS ITEM RIGHT): the item of these sets, and what it owes
		(define (add-item F item)
			(lets ((name (car item)) (sets (append (cadr item) '(u o))) (state (str "pr (pr (" (caddr item) ") u) o")) (out (cadddr item))
					(step (string->symbol (str name "Step"))) (goes (str "lrgOwes W (" state ") -> " out)))
				((over-classes '(W))
					(add-theorem
						(add-theorem F step (list '(W class) (append '(i y) sets '(set)) '(bound z set)) (inverse "(lrgOwesRule W)" "lrgOwesStep W" state out)
							(if (memq name '(lrgOwesDo lrgOwesArgs lrgOwesArms lrgOwesName)) decided other))
						name (list '(W class) (append sets '(set))) goes (last-of 'lrgOwesMono 'lrgOwesAt step))
					(list name sets goes))))
		(define F
			(fold add-item F
				(list
					(list 'lrgOwesDo '(t g k f) "lra_do t g k f" "lrgOwesWork W (lra_do t g k f) u o")
					(list 'lrgOwesArgs '(l g k f v) "lra_args l g k f v" "lrgOwesWork W (lra_args l g k f v) u o")
					(list 'lrgOwesArms '(c e g k f x) "lra_arms c e g k f x" "lrgOwesWork W (lra_arms c e g k f x) u o")
					(list 'lrgOwesName '(x t g k f v) "lra_name x t g k f v" "lrgOwesWork W (lra_name x t g k f v) u o")
					(list 'lrgOwesRest '(b t w) "lra_rest b t w" #"lrgBlockGood W b t w /\ lrgOwes W (pr u o)")
					(list 'lrgOwesBody '(b c q r t d) "lra_body b c q r t d" #"(blv_isLambda W b /\ lra_takes c) /\ lrgOwes W (pr u o)")
					(list 'lrgOwesLeave '(m t) "lra_leave m t" "lrgOwes W (pr u o)")
					(list 'lrgOwesLast '(b t p) "lra_end b t p" "lrgOwesEnd W b t p u o"))))
		(theorem F lrgOwesAny ((W class) (w u o set)) #"lrgWork w /\ lrgOwes W (pr (pr w u) o) -> lrgOwesWork W w u o"
			(let ((is (λ (d) `(Lsyl lrgOwesC (sylc xPairEq (sylc xPairEq ,(downs d 'anr) ,refl) ,refl)))))
				(let ((case (λ (names lemma) (list names `(mpbird (Lsyl lrgOwesWorkC anr) (Lsyl ,lemma (mpbid ,(is 0) ,(down 'anr))))))))
					(open 'anl (case '(t1 g1 k1 f1) 'lrgOwesDo) (case '(l1 g1 k1 f1 v1) 'lrgOwesArgs) (case '(h1 j1 g1 k1 f1 v1) 'lrgOwesArms)
						(case '(a1 t1 g1 k1 f1 v1) 'lrgOwesName)))))
		# (NAME SETS SIDE STATE ITEM TREE BODY BODY-TREE): with SIDE, and what is owed in the state STATE, what the item owes in front of BODY
		(define (add-makes F row)
			(lets ((name (list-ref row 0)) (sets (list-ref row 1)) (side (list-ref row 2)) (from (list-ref row 3))
					(state (str "pr (pr (" (list-ref row 4) ") u) " (list-ref row 6))) (step (string->symbol (str name "Step")))
					(goes (str "(" side ") /\\ lrgOwes W (" from ") -> lrgOwes W (" state ")")))
				((over-classes '(W))
					(add-theorem
						(add-theorem F step (list '(W class) (append sets '(x1 z1 y i set))) (with (str "(" side ")") from state "lrgOwesStep W") decided)
						name (list '(W class) (append sets '(set))) goes
						(close-1 'lrgOwesAt step `((,(list-ref row 5) . u) . ,(list-ref row 7)) 'anl 'anr))
					(list name sets goes))))
		(define F
			(fold add-makes F
				(list
					(list 'lrgWorkOwes '(w u o j p) #"(lrgWork w /\ lra_plug o j p) /\ lrgGood W w j" "pr u p" "w" 'w "o" 'o)
					(list 'lrgRestOwes '(b t w u o) "lrgBlockGood W b t w" "pr u o" "lra_rest b t w" '(4 b t . w) "o" 'o)
					(list 'lrgBodyOwes '(b c q r t d u o) #"blv_isLambda W b /\ lra_takes c" "pr u o" "lra_body b c q r t d" '(5 b (c . q) (r . t) . d) "o" 'o)
					(list 'lrgLeaveOwes '(m t u o) "mz = mz" "pr u o" "lra_leave m t" '(6 m . t) "o" 'o)
					(list 'lrgLastOwes '(b t p u j) "lpg_block W b t j" "pr u p" "lra_end b t p" '(7 b t . p) "(lra_got j)" '(4 . j)))))
		(theorem F lrgNoneStep ((W class) (o y i set)) #"mz = mz /\ y = pr mz o -> lrgOwesStep W i y" decided)
		(theorem F lrgNone ((W class) (o set)) "lrgOwes W (pr mz o)" `(ax_mp mEqId ,(close-0 'lrgOwesAt 'lrgNoneStep '(0 . o))))

		# -- The block B is open: it has an item among those to come
		(define open-rule #"E. t E. w E. u y = pr (lra_rest B t w) u \/ E. s E. p E. v y = pr (lra_end B s p) v \/ E. c E. d (d e. i /\ y = pr c d)")
		(def F local lrgOpenRule ((B class) (dummy i y t w u s p v c d set)) class (str "relationClass i y (" open-rule ")"))
		(def F local lrgOpenStep ((B class) (i y set) (dummy t w u s p v c d set)) wff open-rule)
		(def F local lrgOpen ((B I class)) wff "sx_ind (lrgOpenRule B) I")
		(theorem F lrgOpenC ((B I J class)) "I = J -> (lrgOpen B I <-> lrgOpen B J)" (proof (by congr)))
		(theorem F lrgOpenStepC ((B class) (i y j x set)) #"i = j /\ y = x -> (lrgOpenStep B i y <-> lrgOpenStep B j x)" (proof (by congr)))
		(theorem F lrgOpenAt ((B class) (i y set)) #"iterEdge i y (lrgOpenRule B) <-> lrgOpenStep B i y" (with-dummies (n1 n2 n3 n4 n5 n6 n7 n8) (step-at 'lrgOpenStepC)))
		(theorem F lrgOpenMore ((b r s y set) (bound z set)) (grown "lrgOpenStep b") (proof (by decide)))
		(theorem F lrgOpenMono ((b set)) #"sx_mono (lrgOpenRule b)" (grows 'lrgOpenAt 'lrgOpenMore))
		(def F local lrgOpens ((B X class) (dummy s v q r set)) wff #"E. s E. v X = lra_rest B s v \/ E. r E. q X = lra_end B r q")
		(theorem F lrgOpenOutStep ((b i y x u set) (bound z set)) (inverse "(lrgOpenRule b)" "lrgOpenStep b" "pr x u" #"lrgOpens b x \/ lrgOpen b u") (proof (by decide)))
		(theorem F lrgOpenOut ((b x u set)) #"lrgOpen b (pr x u) -> lrgOpens b x \/ lrgOpen b u" (last-of 'lrgOpenMono 'lrgOpenAt 'lrgOpenOutStep))
		(theorem F lrgOpenNoneStep ((b i y set) (bound z set)) (inverse "(lrgOpenRule b)" "lrgOpenStep b" "mz" "mz = u1") (proof (by decide)))
		(theorem F lrgOpenNone ((b set)) "lrgOpen b mz -> mz = u1" (last-of 'lrgOpenMono 'lrgOpenAt 'lrgOpenNoneStep))
		(theorem F lrgOpenMoreStep ((b x u x1 z1 y i set)) (with "mz = mz" "u" "pr x u" "lrgOpenStep b") (proof (by decide)))
		(theorem F lrgOpenBelow ((b x u set)) "lrgOpen b u -> lrgOpen b (pr x u)" (close-1 'lrgOpenAt 'lrgOpenMoreStep '(x . u) refl 'Lid))
		(theorem F lrgOpenHereStep ((b x u y i set)) #"lrgOpens b x /\ y = pr x u -> lrgOpenStep b i y" (proof (by decide)))
		(theorem F lrgOpenHere ((b x u set)) "lrgOpens b x -> lrgOpen b (pr x u)" (close-0 'lrgOpenAt 'lrgOpenHereStep '(x . u)))
		(theorem F lrgWorkNot ((b x set)) #"lrgWork x /\ lrgOpens b x -> mz = u1" (proof (by decide)))
		(theorem F lrgBodyNot ((b x n c q r t d set)) #"x = lra_body n c q r t d /\ lrgOpens b x -> mz = u1" (proof (by decide)))
		(theorem F lrgLeaveNot ((b x m t set)) #"x = lra_leave m t /\ lrgOpens b x -> mz = u1" (proof (by decide)))
		(theorem F lrgRestIs ((b x n t w set)) #"x = lra_rest n t w /\ lrgOpens b x -> b = n" (proof (by decide)))
		(theorem F lrgLastIs ((b x n t p set)) #"x = lra_end n t p /\ lrgOpens b x -> b = n" (proof (by decide)))
		(theorem F lrgRestOpens ((x n t w set)) "x = lra_rest n t w -> lrgOpens n x" (proof (by decide)))
		(theorem F lrgLastOpens ((x n t p set)) "x = lra_end n t p -> lrgOpens n x" (proof (by decide)))

		# -- The block B is fine
		(def F local lrgFineBlock ((W S K class) (dummy n set)) wff
			#"S = blv_lambdaTypes /\ blv_fine W u2 S K \/ E. n ((~ paLT n (Tb1 u1) /\ blv_isFew n) /\ (S = blv_frameTypes n /\ blv_fine W n S K))")
		(theorem F lrgFineBlockC ((W S K T J class)) #"S = T /\ K = J -> (lrgFineBlock W S K <-> lrgFineBlock W T J)" (proof (by congr)))
		(def F local lrgDoneAt ((W B S K class)) wff "pr B (pr S K) e. W -> lrgFineBlock W S K")
		(def F local lrgDone ((W B class) (dummy s k set)) wff "lpg_only W -> A. s A. k lrgDoneAt W B s k")
		(theorem F lrgDoneC ((W B A class)) "B = A -> (lrgDone W B <-> lrgDone W A)" (proof (by congr)))
		(def F local lrgOnlyAt ((P B X Y class)) wff #"pr B X e. P /\ pr B Y e. P -> X = Y")
		(def F local lrgOnlies ((P class) (dummy b x y set)) wff "A. b A. x A. y lrgOnlyAt P b x y")
		(theorem F lrgOnlyIs ((P class)) "lpg_only P -> lrgOnlies P" 'Lid)
		(theorem F lrgOnlyAtC ((P B X Y A Z S class)) #"B = A /\ (X = Z /\ Y = S) -> (lrgOnlyAt P B X Y <-> lrgOnlyAt P A Z S)" (proof (by congr)))
		(theorem F lrgOnlySet ((P class) (b x y set)) "lrgOnlies P -> lrgOnlyAt P b x y" (use-all '(b1 x1 y1) '(b x y) 'lrgOnlyAtC))
		(define F (fold (over-classes '(P)) F (list (list 'lrgOnlySet '(b x y) "lrgOnlies P -> lrgOnlyAt P b x y"))))
		(theorem F lrgDoneBy ((W class) (b t j set)) #"lpg_block W b t j /\ lrgFineBlock W t j -> lrgDone W b"
			`(exp (!! iald s1 (!! iald k1 (exp
				(mpbid (Lsyl lrgFineBlockC (xInjD xSetS xSetS xSetS xSetS
						(Lmpd (iand ,(snd (fst (fst 'anl))) anr) (Lsyl (lrgOnlySetAt xSetS ,(tset '(t . j)) ,(tset '(s1 . k1))) ,(down '(Lsyl lrgOnlyIs anr))))))
					,(snd (fst 'anl))))))))
		(define F (fold (over-classes '(W)) F (list (list 'lrgDoneBy '(b t j) #"lpg_block W b t j /\ lrgFineBlock W t j -> lrgDone W b"))))
		(def F local lrgSeen ((W Z I B class)) wff #"(lraKeyed Z B \/ lrgOpen B I) \/ lrgDone W B")
	))
