# The least class closed under a rule `R`, a class of edges `iterEdge i y R`: `y` is derived in 1 step
# from set `i`. `X` is derived when it is in a set `c` and in every `i` closed under `R` within `c`
# (finite.scm's pattern); quantified parts sit in defs, whose dummies are no variables of a context
(define-library (bootstrap sx enc ind)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx enc syms) F) bootstrap/sx/enc/syms:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/enc/ind"))
		(import-unit F bootstrap/sx/enc/syms:F)
		(def F sx_lc ((R class) (c i set) (dummy y set)) wff #"A. y (y es. c -> iterEdge i y R -> y es. i)")
		(def F sx_in ((R class) (c x set) (dummy i set)) wff #"x es. c /\ A. i (sx_lc R c i -> x es. i)")
		(def F sx_ind ((R X class) (dummy c x set)) wff #"E. c E. x (x = X /\ sx_in R c x)")
		(def F sx_step0 ((R class) (y set) (dummy i set)) wff #"A. i iterEdge i y R")
		(def F sx_step1 ((R class) (a y set) (dummy i set)) wff #"A. i (a es. i -> iterEdge i y R)")
		(def F sx_step2 ((R class) (a b y set) (dummy i set)) wff #"A. i (a es. i -> b es. i -> iterEdge i y R)")
		(def F sx_indHyp ((R P class) (dummy i y set)) wff
			#"A. i (A. y (y es. i -> y ec. P) -> A. y (iterEdge i y R -> y ec. P))")
		(theorem F sx_inMem ((R class) (c x set)) #"sx_in R c x -> x es. c"
			(with-dummies (i) 'anl))
		(theorem F sx_lcAt ((R class) (c i set) (bound y set)) #"sx_lc R c i -> y es. c -> iterEdge i y R -> y es. i"
			'(!! eal y))
		(theorem F sx_lcDown ((R class) (c d i set)) #"incl c d -> sx_lc R d i -> sx_lc R c i"
			'(exp @ !! iald y @ exp @ Lmpd (sylc inclAt anll anr) (Lsyl sx_lcAt anlr)))
		(theorem F sx_inLeast ((R class) (c x set) (bound i set)) #"sx_in R c x -> sx_lc R c i -> x es. i"
			'(Lsyl eal anr))
		(theorem F sx_inCong ((R class) (c x a set)) #"x =s a -> sx_in R c x -> sx_in R c a"
			'(exp @ iand (sylc ax_8 anl (Lsyl sx_inMem anr)) @ !! iald i @ exp @ sylc ax_8 anll
				(Lmpd anr (Lsyl sx_inLeast (Lsyl anr anl)))))
		(theorem F sx_inStep ((R class) (c d a set) (bound y set))
			#"incl c d -> y es. d -> sx_in R c a -> sx_step1 R a y -> sx_in R d y"
			'(exp @ exp @ exp @ iand anllr @ !! iald i @ exp @ Lmpd
				(Lmpd (sylc sx_inLeast anllr (sylc sx_lcDown an4l anr)) (Lsyl eal anlr))
				(sylc sx_lcAt anr an3lr)))
		(theorem F sx_inStep2 ((R class) (c e d a b set) (bound y set))
			#"incl c d -> incl e d -> y es. d -> sx_in R c a -> sx_in R e b -> sx_step2 R a b y -> sx_in R d y"
			'(exp @ exp @ exp @ exp @ exp @ iand an3lr @ !! iald i @ exp @ Lmpd
				(Lmpd (sylc sx_inLeast anllr (sylc sx_lcDown an5lr anr))
					(Lmpd (sylc sx_inLeast an3lr (sylc sx_lcDown an6l anr)) (Lsyl eal anlr)))
				(sylc sx_lcAt anr an4lr)))
		(theorem F sx_indS ((R class) (a set) (bound c set)) #"sx_ind R a <-> E. c sx_in R c a"
			'(ibii (!! eximi c @ !! eex x @ sylc sx_inCong (Lsyl (bi1i mSetEq) anl) anr)
				(!! eximi c @ !! put x @ exp @ iand (Lsyl (bi2i mSetEq) anl) (sylc sx_inCong (Lsyl eqcom anl) anr))))
		(theorem F sx_indOf ((R class) (y set) (bound c set)) #"sx_in R c y -> sx_ind R y"
			'(Lsyl (bi2i sx_indS) (!! iex c)))
		(theorem F sx_sepEx ((c set) (P class) (bound i set)) #"E. i meet c i P"
			'(! separate c i y (welc y P)))
		(theorem F sx_indI0 ((R class) (bound y set)) #"sx_step0 R y -> sx_ind R y"
			'(!! opsUse c (La1i (! pairExists y y c)) @ Lsyl sx_indOf @ iand (Lsyl upLeft anr) @
				!! iald i @ exp @ Lmpd (Lsyl (!! eal i) anll) (sylc sx_lcAt anr (Lsyl upLeft anlr))))
		(theorem F sx_indI1 ((R class) (a set) (bound y set)) #"sx_ind R a -> sx_step1 R a y -> sx_ind R y"
			'(exp @ !! opsUse c (Lsyl (bi1i sx_indS) anl) @ !! opsUse d (La1i (! hullExists c y d)) @
				Lsyl sx_indOf @ Lmpd (Lsyl anr anll) @ Lmpd anlr @ sylc sx_inStep (Lsyl anl anr) (Lsyl anr anr)))
		(theorem F sx_indI2 ((R class) (a b set) (bound y set))
			#"sx_ind R a -> sx_ind R b -> sx_step2 R a b y -> sx_ind R y"
			'(exp @ exp @ !! opsUse c (Lsyl (bi1i sx_indS) anll) @
				!! opsUse e (Lsyl (bi1i sx_indS) (Lsyl anlr anl)) @ !! opsUse u (La1i (! ws_hull2 c e u)) @
				!! opsUse d (La1i (! hullExists u y d)) @ Lsyl sx_indOf @ Lmpd (Lsyl anr an4l) @ Lmpd anllr @ Lmpd an3lr @
				sxn_syl3 sx_inStep2 (sylc ws_inclTr (Lsyl anl anlr) (Lsyl anl anr))
					(sylc ws_inclTr (Lsyl anr anlr) (Lsyl anl anr)) (Lsyl anr anr)))
		(theorem F pub sx_indCong ((R X Y class)) #"X = Y -> (sx_ind R X <-> sx_ind R Y)"
			'(!! exeqd c @ !! exeqd x @ aneq1d Teqeq2))
		(theorem F pub sx_indSet ((R X class)) #"sx_ind R X -> ws_isSet X"
			'(!! eex c @ !! eex x @ Lsyl (!! iex x) anl))
		(theorem F pub sx_indI0c ((G wff) (R Y class) (bound y set) (h #"G -> y = Y -> sx_step0 R y"))
			#"G -> ws_isSet Y -> sx_ind R Y"
			'(exp @ !! opsUse y anr @ mpbid (Lsyl sx_indCong anr) (Lsyl sx_indI0 (sylc h anll anr))))
		(theorem F pub sx_indI1c ((G wff) (R X Y class) (bound x y set) (h #"G -> x = X -> y = Y -> sx_step1 R x y"))
			#"G -> sx_ind R X -> ws_isSet Y -> sx_ind R Y"
			'(exp @ exp @ !! opsUse x (Lsyl sx_indSet anlr) @ !! opsUse y (Lsyl anr anl) @ mpbid (Lsyl sx_indCong anr)
				(sylc sx_indI1 (mpbird (Lsyl sx_indCong anlr) an3lr) (sxn_syl3 h an4l anlr anr))))
		(theorem F pub sx_indI2c
			((G wff) (R X Z Y class) (bound x z y set) (h #"G -> x = X -> z = Z -> y = Y -> sx_step2 R x z y"))
			#"G -> sx_ind R X -> sx_ind R Z -> ws_isSet Y -> sx_ind R Y"
			'(exp @ exp @ exp @ !! opsUse x (Lsyl sx_indSet anllr) @ !! opsUse z (Lsyl sx_indSet anllr) @ !! opsUse y anllr @
				mpbid (Lsyl sx_indCong anr)
					(sxn_syl3 sx_indI2 (mpbird (Lsyl sx_indCong anllr) an5lr) (mpbird (Lsyl sx_indCong anlr) an4lr)
						(Lmpd anr (sxn_syl3 h an6l anllr anlr)))))
		(theorem F sx_indHypAt ((R P class) (bound i y set))
			#"sx_indHyp R P -> A. y (y es. i -> y ec. P) -> A. y (iterEdge i y R -> y ec. P)"
			'(!! eal i))
		(theorem F pub sx_indInd ((R P X class)) #"sx_indHyp R P -> sx_ind R X -> X e. P"
			'(Lcom12 @ !! eex c @ !! eex x @ exp @ !! opsUse i (La1i sx_sepEx) @ Lsyl (!! iex x) @ iand (Lsyl anl anll) @
				Lsyl anr @ mpbid (Lsyl meetAt anr) @ sylc sx_inLeast (Lsyl anr anll) @
				!! iald y @ exp @ exp @ mpbird (Lsyl meetAt (Lsyl anr anll)) @ iand anlr @ Lmpd anr @ Lsyl (!! eal y) @ Lsyl
					(Lmpd (!! iald y @ exp @ Lsyl anr @ mpbid (Lsyl meetAt anlr) anr) (Lsyl sx_indHypAt anlr)) anll))
		(theorem F pub sx_hypAt ((i p set) (P class) (bound z set)) #"A. z (z es. i -> z ec. P) -> p es. i -> p ec. P"
			'(!! get z @ exp @ exp @ sylc ax_8b anll @ Lmpd (sylc ax_8 (Lsyl eqcom anll) anr) anlr))
		# induction with the hypothesis in the context of 1 rule edge
		(theorem F pub sx_indInd2
			((R P X class) (bound i y z set) (h #"A. z (z es. i -> z ec. P) -> iterEdge i y R -> y ec. P"))
			#"sx_ind R X -> X e. P"
			'(ax_mp (!! ax_gen i @ Lsyl (!! iald y h) (!! iald z (!! sx_hypAt y))) sx_indInd))
		(theorem F pub sx_elAt ((q set) (P class)) #"q e. P -> q ec. P"
			'(!! eex x @ sylc ax_8b (Lsyl (bi1i mSetEq) anl) anr))
		(theorem F pub sx_elEq ((y set) (A P class)) #"y = A -> A e. P -> y ec. P"
			'(Lcom12 @ !! eex v @ exp @ sylc ax_8b (Lsyl (bi1i mSetEq) (sylc Teqtr4 anll anr)) anlr))
		(theorem F pub sx_abE ((A class) (bound x v set) (P (wff x)) (q wff) (h #"x = A -> (P <-> q)")) #"A e. {x | P} -> q"
			'(!! eex v @ mpbid (Lsyl (indBeta h) anl) anr))
		(theorem F pub sx_abI ((A class) (bound x v set) (P (wff x)) (q wff) (h #"x = A -> (P <-> q)"))
			#"ws_isSet A -> q -> A e. {x | P}"
			'(exp @ !! opsUse v anl @ Lsyl (!! iex v) @ iand anr (mpbird (Lsyl (indBeta h) anr) (Lsyl anr anl))))
		(theorem F pub sx_elOf ((x set) (T class)) #"x ec. T -> x e. T"
			'(!! put v @ exp @ iand (Lsyl (bi2i mSetEq) anl) (sylc ax_8b (Lsyl eqcom anl) anr)))
		(theorem F pub sx_allAt ((R class) (j a set) (bound z set)) #"A. z (z es. j -> sx_ind R z) -> a es. j -> sx_ind R a"
			'(!! get z @ exp @ exp @ mpbid (Lsyl sx_indCong (Lsyl (bi2i mSetEq) anll)) @ Lmpd (sylc ax_8 (Lsyl eqcom anll) anr) anlr))
		# inversion: a rule that keeps its edges on larger sets derives `X` from a set of derived elements
		(def F sx_mono ((R class) (dummy i j y z set)) wff
			#"A. i A. j (A. z (z es. i -> z es. j) -> A. y (iterEdge i y R -> iterEdge j y R))")
		(theorem F sx_monoAt ((R class) (bound a b v set)) #"sx_mono R -> incl a b -> iterEdge a v R -> iterEdge b v R"
			'(exp @ Lsyl (!! eal v) @ Lmpd anr @ Lsyl (!! eal b) @ Lsyl (!! eal a) anl))
		(theorem F sx_sepAt ((P class) (j c a set) (bound w set))
			#"A. w (w es. j <-> w es. c /\ w ec. P) -> a es. j -> a es. c /\ a ec. P"
			(let ((x '(Lmpd (sylc ax_8 (Lsyl eqcom anll) anr) (Lsyl Lbi1 anlr))))
				`(!! get w @ exp @ exp @ iand (sylc ax_8 anll (Lsyl anl ,x)) (sylc ax_8b anll (Lsyl anr ,x)))))
		(theorem F sx_sepIn ((P class) (j c a set) (bound w set))
			#"A. w (w es. j <-> w es. c /\ w ec. P) -> a es. c /\ a ec. P -> a es. j"
			'(!! get w @ exp @ exp @ sylc ax_8 anll @ Lmpd
				(iand (sylc ax_8 (Lsyl eqcom anll) (Lsyl anl anr)) (sylc ax_8b (Lsyl eqcom anll) (Lsyl anr anr))) (Lsyl Lbi2 anlr)))
		(theorem F sx_P1At ((R class) (c a set) (bound t set)) #"a ec. {t | sx_in R c t} <-> sx_in R c a"
			'(!! mBeta t @ ibid sx_inCong (Lsyl sx_inCong eqcom)))
		(theorem F sx_P2At ((R class) (j a set) (bound t set)) #"a ec. {t | iterEdge j t R} <-> iterEdge j a R"
			'(!! mBeta t edgeR))
		(theorem F sx_invJsub ((R class) (c j set) (bound i w t set))
			#"A. w (w es. j <-> w es. c /\ w ec. {t | sx_in R c t}) -> sx_lc R c i -> incl j i"
			'(exp @ !! iald v @ exp @ sylc sx_inLeast (Lsyl (bi1i sx_P1At) (Lsyl anr (sylc sx_sepAt anll anr))) anlr))
		(theorem F sx_invKsub ((R class) (c set) (bound j k w u t set))
			#"sx_mono R -> A. w (w es. j <-> w es. c /\ w ec. {t | sx_in R c t}) -> A. u (u es. k <-> u es. c /\ u ec. {t | iterEdge j t R}) -> incl k j"
			(lets ((zk '(sylc sx_sepAt anlr anr)) (zc `(Lsyl anl ,zk)) (ejz `(Lsyl (bi1i sx_P2At) (Lsyl anr ,zk))))
				`(exp @ exp @ !! iald z @ exp @ sylc sx_sepIn anllr @ iand ,zc @ Lsyl (bi2i sx_P1At) @ iand ,zc @
					!! iald i @ exp @ sxn_syl3 sx_lcAt anr (Lsyl ,zc anl)
						(sxn_syl3 sx_monoAt (Lsyl an3l anl) (sylc sx_invJsub (Lsyl anllr anl) anr) (Lsyl ,ejz anl)))))
		(theorem F pub sx_indInvS ((R class) (x set) (bound j z set))
			#"sx_mono R -> sx_ind R x -> E. j (A. z (z es. j -> sx_ind R z) /\ iterEdge j x R)"
			'(exp @ !! opsUse c (Lsyl (bi1i sx_indS) anr) @ !! opsUse s (La1i (!! separate s w)) @ !! opsUse k (La1i (!! separate k u)) @
				Lsyl (!! put j @ bi2d @ aneqd (!! aleqd z @ imeq1d @ ibid ax_9 (Lsyl ax_9 eqcom)) edgeL) @ iand
					(!! iald z @ exp @ Lsyl (!! sx_indOf c) @ Lsyl (bi1i (!! sx_P1At t)) @ Lsyl anr @ sylc sx_sepAt (Lsyl anlr anl) anr)
					(Lsyl (bi1i (!! sx_P2At t)) @ Lsyl anr @ sylc sx_sepAt anr @ sylc sx_inLeast anllr @
						!! iald y @ exp @ exp @ sylc sx_sepIn (Lsyl anr anll) @ iand anlr @ Lsyl (bi2i (!! sx_P2At t)) @
							sxn_syl3 sx_monoAt (Lsyl an4l anll) (sxn_syl3 sx_invKsub (Lsyl an4l anll) (Lsyl anlr anll) (Lsyl anr anll)) anr)))
		(theorem F pub sx_indInv ((R X class) (bound x j z set))
			#"sx_mono R -> sx_ind R X -> E. x (x = X /\ E. j (A. z (z es. j -> sx_ind R z) /\ iterEdge j x R))"
			'(exp @ Lmpd (Lsyl sx_indSet anr) @ !! eximd x @ exp @ iand anr
				(sylc sx_indInvS (Lsyl anl anl) (mpbird (Lsyl sx_indCong anr) (Lsyl anr anl)))))))
