# What a state of the second loop still means: which text each item is, and which body it has to end in, for the blocks P and the lambdas B at the end
(define-library (frontend lisp reader proof says)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source once) grows)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend sx source tac) tset)
		(only (frontend lisp reader proof acts) plug-rule)
		(only (frontend lisp reader proof scopes) step-at grown last-of)
		(prefix (only (frontend lisp reader proof scopes) F) frontend/lisp/reader/proof/scopes:)
		(prefix (only (frontend lisp source let) F) frontend/lisp/source/let:))
	(export F same-says opaque-says)
	(begin
		(define F (unit "frontend/lisp/reader/proof/says"))
		(import-unit F frontend/lisp/reader/proof/scopes:F)
		(import-unit F frontend/lisp/source/let:F)
		(define (inverse rule step y out) (str "((A. z (z es. i -> z ec. sxuOf " rule ") /\\ " step " i y) /\\ y = " y ") -> " out))
		(define (with side x y step) (str "((((" side " /\\ x1 = " x ") /\\ z1 = " x ") /\\ y = " y ") /\\ x1 es. i) /\\ z1 es. i -> " step " i y"))

		# -- The hole of a body
		(def F local lraPlugStep ((i y set) (dummy o f x k j p set)) wff plug-rule)
		(theorem F lraPlugStepC ((i y j x set)) #"i = j /\ y = x -> (lraPlugStep i y <-> lraPlugStep j x)" (proof (by congr)))
		(theorem F lraPlugAt ((i y set)) #"iterEdge i y lra_plugRule <-> lraPlugStep i y" (with-dummies (n1 n2 n3 n4 n5 n6) (step-at 'lraPlugStepC)))
		(theorem F lraPlugMore ((r s y set) (bound z set)) (grown "lraPlugStep") (proof (by decide)))
		(theorem F lraPlugMono () #"sx_mono lra_plugRule" (grows 'lraPlugAt 'lraPlugMore))
		(define (plug-last step) (last-of 'lraPlugMono 'lraPlugAt step))
		(define (plug-step y out) (inverse "lra_plugRule" "lraPlugStep" y out))
		(theorem F lraPlugC ((O J P Q K R class)) #"O = Q /\ (J = K /\ P = R) -> (lra_plug O J P <-> lra_plug Q K R)" (proof (by congr)))
		(theorem F lraPlugHoleStep ((i y j p set) (bound z set)) (plug-step "pr mz (pr j p)" "p = lra_got j") (proof (by decide)))
		(theorem F lraPlugHole ((j p set)) #"lra_plug mz j p -> p = lra_got j" (plug-last 'lraPlugHoleStep))
		(theorem F lraPlugLetStep ((i y f x o j p set) (bound z set)) (plug-step "pr (lra_let f x o) (pr j p)" "lra_plug o (yb_let f x j) p") (proof (by decide)))
		(theorem F lraPlugLet ((f x o j p set)) #"lra_plug (lra_let f x o) j p -> lra_plug o (yb_let f x j) p" (plug-last 'lraPlugLetStep))
		(theorem F lraPlugOneStep ((i y x o j p set) (bound z set)) (plug-step "pr (lra_one x o) (pr j p)" "p = lra_two x j o") (proof (by decide)))
		(theorem F lraPlugOne ((x o j p set)) #"lra_plug (lra_one x o) j p -> p = lra_two x j o" (plug-last 'lraPlugOneStep))
		(theorem F lraPlugTwoStep ((i y x k o j p set) (bound z set)) (plug-step "pr (lra_two x k o) (pr j p)" "lra_plug o (yb_branch x k j) p") (proof (by decide)))
		(theorem F lraPlugTwo ((x k o j p set)) #"lra_plug (lra_two x k o) j p -> lra_plug o (yb_branch x k j) p" (plug-last 'lraPlugTwoStep))

		# -- The text of a task, and what a body does in each scope that S is in the dialect
		(def F local lraTask ((N T E class) (dummy d set)) wff
			#"E. d (T = lra_ex d /\ lt_expr N d E) \/ E. d (T = lra_fm d /\ sx_ind lt_formsRule (pr N (pr d E)))")
		(def F local lraSpine ((N L E class)) wff #"sx_ind lt_exprRule (lt_isA N L E)")
		(def F local lraDoes ((P B S E G K F J class) (dummy t set)) wff #"A. t (lraFun B /\ lraScope B S t -> lpg_expr P (lraMap B) E t G K F J)")
		(def F local lraDoesRest ((P B S E G K F W J class) (dummy t set)) wff #"A. t (lraFun B /\ lraScope B S t -> lpg_spine P (lraMap B) E t G K F W J)")
		(def F local lraGives ((B S E G X class) (dummy t set)) wff #"A. t (lraFun B /\ lraScope B S t -> lpg_op (lraMap B) t E G X)")
		(theorem F lraTaskC ((N T E M U D class)) #"N = M /\ (T = U /\ E = D) -> (lraTask N T E <-> lraTask M U D)" (proof (by congr)))
		(theorem F lraSpineC ((N T E M U D class)) #"N = M /\ (T = U /\ E = D) -> (lraSpine N T E <-> lraSpine M U D)" (proof (by congr)))
		(theorem F lraDoesC ((P B S E G K F J T D H L I M class))
			#"S = T /\ (E = D /\ (G = H /\ (K = L /\ (F = I /\ J = M)))) -> (lraDoes P B S E G K F J <-> lraDoes P B T D H L I M)" (proof (by congr)))
		(theorem F lraDoesRestC ((P B S E G K F W J T D H L I V M class))
			#"S = T /\ (E = D /\ (G = H /\ (K = L /\ (F = I /\ (W = V /\ J = M))))) -> (lraDoesRest P B S E G K F W J <-> lraDoesRest P B T D H L I V M)" (proof (by congr)))
		(theorem F lraGivesOpC ((B S E G X T D H Y class)) #"S = T /\ (E = D /\ (G = H /\ X = Y)) -> (lraGives B S E G X <-> lraGives B T D H Y)" (proof (by congr)))
		(theorem F lraTakesC ((Q N T R M U class)) #"Q = R /\ (N = M /\ T = U) -> (lpg_takes Q N T <-> lpg_takes R M U)" (proof (by congr)))
		(define opaque-says '(lt_expr lpg_takes lpg_block lraTask lraSpine lraDoes lraDoesRest lraGives))
		(define same-says '(same lraExprC lraTakesC lpqBlockC lraTaskC lraSpineC lraDoesC lraDoesRestC lraGivesOpC lraPlugC))

		# -- What each item says, with the body O, the names N and the scope S behind it
		(def F local lraAt ((U O N S class)) class #"pr (pr U O) (pr N S)")
		(define says-rule
			(flat #"E. o E. n E. s y = lraAt mz o n s \/
				E. t E. g E. k E. f E. u E. o E. n E. s E. e E. j E. p (((lraTask n t e /\ (lra_plug o j p /\ lraDoes P B s e g k f j)) /\ lraAt u p n s e. i) /\
					y = lraAt (pr (lra_do t g k f) u) o n s) \/
				E. l E. g E. k E. f E. w E. u E. o E. n E. s E. e E. j E. p (((lraSpine n l e /\ (lra_plug o j p /\ lraDoesRest P B s e g k f w j)) /\ lraAt u p n s e. i) /\
					y = lraAt (pr (lra_args l g k f w) u) o n s) \/
				E. c E. d E. g E. k E. f E. x E. u E. o E. n E. s E. a E. e E. j E. h E. p ((((lt_expr n c a /\ lt_expr n d e) /\
						(lra_plug o (lpg_choose x f j h) p /\ (lraDoes P B s a g k (ms f) j /\ lraDoes P B s e g k (ms f) h))) /\ lraAt u p n s e. i) /\
					y = lraAt (pr (lra_arms c d g k f x) u) o n s) \/
				E. x E. t E. g E. k E. f E. v E. u E. o E. n E. s E. e E. j E. p (((lraTask (lt_add n x) t e /\
						(lra_plug o (yb_let f (ll_bind g v) j) p /\ lraDoes P B (lpr_args (lm_qArg x lm_qEnd) s) e f k (ms f) j)) /\ lraAt u p n s e. i) /\
					y = lraAt (pr (lra_name x t g k f v) u) o n s) \/
				E. b E. t E. w E. u E. o E. n E. s (lraAt (pr w (pr (lra_end b t o) u)) mz n s e. i /\ y = lraAt (pr (lra_rest b t w) u) o n s) \/
				E. b E. c E. q E. r E. t E. d E. u E. o E. n E. s (((pr b (lra_read c q d (lt_both n t) s) e. B /\ lraBody P B b c q r d (lt_both n t) s) /\ lraAt u o n s e. i) /\
					y = lraAt (pr (lra_body b c q r t d) u) o n s) \/
				E. m E. t E. u E. o E. n E. s (lraAt u o m t e. i /\ y = lraAt (pr (lra_leave m t) u) o n s) \/
				E. b E. t E. p E. u E. j E. n E. s ((lpg_block P b t j /\ lraAt u p n s e. i) /\ y = lraAt (pr (lra_end b t p) u) (lra_got j) n s)"))
		(def F local lraBody ((P B K C Q R D N S class) (dummy e j set)) wff
			(flat #"E. e E. j ((lpg_takes Q C R /\ lt_expr N D e) /\ (lpg_block P K lpd_body j /\ lraDoes P B (lpr_args R S) e mz u1 u2 j))"))
		(theorem F lraBodyC ((P B K C Q R D N S L E T U H M V class))
			#"K = L /\ (C = E /\ (Q = T /\ (R = U /\ (D = H /\ (N = M /\ S = V))))) -> (lraBody P B K C Q R D N S <-> lraBody P B L E T U H M V)" (proof (by congr)))
		(def F local lraSaysRule ((P B class) (dummy i y t g k f u o n s e j p l w c d x a h v b q r m set)) class (str "relationClass i y (" says-rule ")"))
		(def F local lraSaysStep ((P B class) (i y set) (dummy t g k f u o n s e j p l w c d x a h v b q r m set)) wff says-rule)
		(def F local lraSays ((P B Y class)) wff #"sx_ind (lraSaysRule P B) Y")
		(theorem F lraSaysStepC ((P B class) (i y j x set)) #"i = j /\ y = x -> (lraSaysStep P B i y <-> lraSaysStep P B j x)" (proof (by congr)))
		(theorem F lraSaysAt ((P B class) (i y set)) #"iterEdge i y (lraSaysRule P B) <-> lraSaysStep P B i y"
			(with-dummies (n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23) (step-at 'lraSaysStepC)))
		(define all-opaque (append '(lra_plug lraBody) opaque-says))
		(define all-same (append same-says '(lraBodyC)))
		(theorem F lraSaysMore ((P B class) (r s y set) (bound z set)) (grown "lraSaysStep P B") `(:steps (by decide ,@all-opaque)))
		(theorem F lraSaysMono ((P B class)) #"sx_mono (lraSaysRule P B)" (grows 'lraSaysAt 'lraSaysMore))

		# -- What is left of a state, item by item: from the state on, and back to it
		(define (says-last step) (last-of 'lraSaysMono 'lraSaysAt step))
		(define (says-step y out) (inverse "(lraSaysRule P B)" "lraSaysStep P B" y out))
		(define decided `(:steps (by decide ,@all-opaque ,all-same)))
		(def F local lraIsDo ((P B T G K F U O N S class) (dummy e j p set)) wff
			(flat #"E. e E. j E. p ((lraTask N T e /\ (lra_plug O j p /\ lraDoes P B S e G K F j)) /\ lraSays P B (lraAt U p N S))"))
		(def F local lraIsArgs ((P B L G K F W U O N S class) (dummy e j p set)) wff
			(flat #"E. e E. j E. p ((lraSpine N L e /\ (lra_plug O j p /\ lraDoesRest P B S e G K F W j)) /\ lraSays P B (lraAt U p N S))"))
		(def F local lraIsArms ((P B C D G K F X U O N S class) (dummy a e j h p set)) wff
			(flat #"E. a E. e E. j E. h E. p (((lt_expr N C a /\ lt_expr N D e) /\
				(lra_plug O (lpg_choose X F j h) p /\ (lraDoes P B S a G K (ms F) j /\ lraDoes P B S e G K (ms F) h))) /\ lraSays P B (lraAt U p N S))"))
		(def F local lraIsName ((P B X T G K F V U O N S class) (dummy e j p set)) wff
			(flat #"E. e E. j E. p ((lraTask (lt_add N X) T e /\
				(lra_plug O (yb_let F (ll_bind G V) j) p /\ lraDoes P B (lpr_args (lm_qArg X lm_qEnd) S) e F K (ms F) j)) /\ lraSays P B (lraAt U p N S))"))
		(def F local lraIsBody ((P B K C Q R T D U O N S class)) wff
			#"(pr K (lra_read C Q D (lt_both N T) S) e. B /\ lraBody P B K C Q R D (lt_both N T) S) /\ lraSays P B (lraAt U O N S)")
		(def F local lraIsEnd ((P B K T V U O N S class) (dummy j set)) wff #"E. j ((O = lra_got j /\ lpg_block P K T j) /\ lraSays P B (lraAt U V N S))")
		# (NAME SETS ITEM RIGHT): the item of these sets, and what it says; the steps are decided, `NAME` is for sets and `NAMEAt` for classes
		(define items
			(list
				(list 'lraDo '(t g k f) "lra_do t g k f" "lraIsDo P B t g k f u o n s")
				(list 'lraArgs '(l g k f w) "lra_args l g k f w" "lraIsArgs P B l g k f w u o n s")
				(list 'lraArms '(c d g k f x) "lra_arms c d g k f x" "lraIsArms P B c d g k f x u o n s")
				(list 'lraName '(x t g k f v) "lra_name x t g k f v" "lraIsName P B x t g k f v u o n s")
				(list 'lraRest '(b t w) "lra_rest b t w" "lraSays P B (lraAt (pr w (pr (lra_end b t o) u)) mz n s)")
				(list 'lraBodyItem '(b c q r t d) "lra_body b c q r t d" "lraIsBody P B b c q r t d u o n s")
				(list 'lraLeave '(m t) "lra_leave m t" "lraSays P B (lraAt u o m t)")
				(list 'lraEnd '(b t v) "lra_end b t v" "lraIsEnd P B b t v u o n s")))
		(define (add-item F item)
			(lets ((name (car item)) (sets (append (cadr item) '(u o n s))) (state (str "lraAt (pr (" (caddr item) ") u) o n s")) (out (cadddr item))
					(step (string->symbol (str name "Step"))) (goes (str "lraSays P B (" state ") -> " out)) (classes '(P B class)))
				((over-classes '(P B))
					(add-theorem
						(add-theorem F step (list classes (append '(i y) sets '(set)) '(bound z set)) (says-step state out) decided)
						name (list classes (append sets '(set))) goes (says-last step))
					(list name sets goes))))
		(define F (fold add-item F items))
		# (NAME SETS SIDE STATE ITEM TREE BODY BODY-TREE): with SIDE, and what the state STATE says, the item says what it does in front of BODY
		(define (add-makes F row)
			(lets ((name (list-ref row 0)) (sets (list-ref row 1)) (side (list-ref row 2)) (from (list-ref row 3))
					(state (str "lraAt (pr (" (list-ref row 4) ") u) " (list-ref row 6) " n s")) (step (string->symbol (str name "Step")))
					(goes (str "(" side ") /\\ lraSays P B (" from ") -> lraSays P B (" state ")")) (classes '(P B class)))
				((over-classes '(P B))
					(add-theorem
						(add-theorem F step (list classes (append sets '(x1 z1 y i set))) (with (str "(" side ")") from state "lraSaysStep P B") decided)
						name (list classes (append sets '(set))) goes
						(close-1 'lraSaysAt step `(((,(list-ref row 5) . u) . ,(list-ref row 7)) n . s) 'anl 'anr))
					(list name sets goes))))
		(define F
			(fold add-makes F
				(list
					(list 'lraDoIn '(t g k f u o n s e j p) "lraTask n t e /\\ (lra_plug o j p /\\ lraDoes P B s e g k f j)" "lraAt u p n s" "lra_do t g k f" '(0 t g k . f) "o" 'o)
					(list 'lraArgsIn '(l g k f w u o n s e j p) "lraSpine n l e /\\ (lra_plug o j p /\\ lraDoesRest P B s e g k f w j)" "lraAt u p n s"
						"lra_args l g k f w" '(1 l g k f . w) "o" 'o)
					(list 'lraArmsIn '(c d g k f x u o n s a e j h p)
						"(lt_expr n c a /\\ lt_expr n d e) /\\ (lra_plug o (lpg_choose x f j h) p /\\ (lraDoes P B s a g k (ms f) j /\\ lraDoes P B s e g k (ms f) h))"
						"lraAt u p n s" "lra_arms c d g k f x" '(2 (c . d) g k f . x) "o" 'o)
					(list 'lraNameIn '(x t g k f v u o n s e j p)
						"lraTask (lt_add n x) t e /\\ (lra_plug o (yb_let f (ll_bind g v) j) p /\\ lraDoes P B (lpr_args (lm_qArg x lm_qEnd) s) e f k (ms f) j)"
						"lraAt u p n s" "lra_name x t g k f v" '(3 (x . t) g k f . v) "o" 'o)
					(list 'lraRestIn '(b t w u o n s) "mz = mz" "lraAt (pr w (pr (lra_end b t o) u)) mz n s" "lra_rest b t w" '(4 b t . w) "o" 'o)
					(list 'lraBodyIn '(b c q r t d u o n s) "pr b (lra_read c q d (lt_both n t) s) e. B /\\ lraBody P B b c q r d (lt_both n t) s"
						"lraAt u o n s" "lra_body b c q r t d" '(5 b (c . q) (r . t) . d) "o" 'o)
					(list 'lraLeaveIn '(m t u o n s) "mz = mz" "lraAt u o m t" "lra_leave m t" '(6 m . t) "o" 'o)
					(list 'lraEndIn '(b t v u n s j) "lpg_block P b t j" "lraAt u v n s" "lra_end b t v" '(7 b t . v) "(lra_got j)" '(4 . j)))))
		(theorem F lraNoneStep ((P B class) (o n s y i set)) #"mz = mz /\ y = lraAt mz o n s -> lraSaysStep P B i y" decided)
		(theorem F lraNone ((P B class) (o n s set)) #"lraSays P B (lraAt mz o n s)" `(ax_mp mEqId ,(close-0 'lraSaysAt 'lraNoneStep '((0 . o) n . s))))
	))
