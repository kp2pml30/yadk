# Transpiled from R0.2b/infinity/peel.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b infinity peel)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b infinity bound) F) R0.2b/infinity/bound:))
	(export F)
	(begin
		(define F (unit "R0.2b/infinity/peel.mm1"))
		(import-unit F R0.2b/infinity/bound:F)
		(def F iSerial ((X set) (dummy a b set)) wff #"A. a (a es. X -> E. b (a es. b /\ b es. X))")
		(def F iBelow ((X u a set) (dummy i set)) wff #"A. i (i es. a -> i es. X -> i es. u)")
		(def F iPeel ((X u v set) (dummy a set)) wff #"A. a (a es. v <-> a es. X /\ iBelow X u a)")
		(def F iGap ((X u set) (dummy a set)) wff #"E. a (a es. X /\ ~a es. u)")
		(theorem F pub serialExists ((a set) (bound X set)) #"E. X (a es. X /\ iSerial X)"
			(fresh 'ax_inf))
		(theorem F pub peelExists ((X u set) (bound v set)) #"E. v iPeel X u v"
			(fresh 'separate))
		(theorem F peelAt ((X u v set) (bound a set)) #"iPeel X u v -> (a es. v <-> a es. X /\ iBelow X u a)"
			'eal)
		(theorem F belowAt ((X u a set) (bound i set)) #"iBelow X u a -> i es. a -> i es. X -> i es. u"
			'eal)
		(theorem F pub peelUnique ((X u v w set)) #"iPeel X u v -> iPeel X u w -> v =s w"
			(fresh '(exp @ Lsyl ax_ext @ !! iald a @ bitr4d (Lsyl peelAt anl) (Lsyl peelAt anr))))
		(def F iSubset ((u w set) (dummy i set)) wff #"A. i (i es. u -> i es. w)")
		(theorem F pub peelMonotone ((X u v w t set))
			#"iPeel X u v -> iPeel X w t -> iSubset u w -> iSubset v t"
			(fresh
				'(exp @ exp @ !! iald a @ exp @ mpbird (Lsyl peelAt anllr) @ iand
					(anld @ sylc (bi1d peelAt) an3l anr)
					(!! iald i @ exp @ exp @ Lmpd
						(Lmpd anr @ Lmpd anlr @ Lsyl belowAt @ anrd @ sylc (bi1d peelAt) an5l anllr)
						(Lsyl inclAt (anwll anlr))))))
		(theorem F gapNextAt ((X u v set) (bound a b set))
			#"iPeel X u v -> (a es. X /\ ~a es. u) -> (a es. b /\ b es. X) -> iGap X v"
			(fresh
				'(exp @ exp @ Lsyl (!! iex b) @ iand anrr @ mtd (Lsyl anr anlr) @ exp @ Lmpd (Lsyl anl anllr)
					(Lmpd (Lsyl anl anlr) @ Lsyl belowAt @ anrd @ sylc (bi1d peelAt) an3l anr))))
		(theorem F gapNext ((X u v set) (bound a set))
			#"iSerial X -> iPeel X u v -> (a es. X /\ ~a es. u) -> iGap X v"
			(fresh
				'(exp @ exp @ Lmpd (Lmpd anrl (Lsyl (!! eal a) anll)) @ Lcom12 @ !! eex b @ Lcom12 @ Lmpd anr
					(Lsyl gapNextAt anlr))))
		(theorem F pub peelGap ((X u v set)) #"iSerial X -> iPeel X u v -> iGap X u -> iGap X v"
			(fresh '(exp @ Lcom12 @ !! eex a @ Lcom12 @ imp gapNext)))
		(def F local iDiff ((X u D set) (dummy a set)) wff #"A. a (a es. D <-> a es. X /\ ~a es. u)")
		(theorem F diffAt ((X u D set) (bound a set)) #"iDiff X u D -> (a es. D <-> a es. X /\ ~a es. u)"
			'eal)
		(theorem F diffInhabited ((X u D set) (bound a set)) #"iDiff X u D -> iGap X u -> E. a a es. D"
			'(eximd @ bi2d diffAt))
		(theorem F minBelow ((X u D a set) (bound i set))
			#"iDiff X u D -> A. i (i es. a -> ~i es. D) -> iBelow X u a"
			'(alimd @ exp @ exp @ exp @ Lmpd (Lmpd anlr anllr) @ con1d @ exp @ mpbird (Lsyl diffAt an4l)
				(iand anlr anr)))
		(theorem F minNew ((X u v D set) (bound a i set))
			#"iDiff X u D -> iPeel X u v -> (a es. D /\ A. i (i es. a -> ~i es. D)) -> iGap v u"
			(fresh
				'(exp @ exp @ Lsyl (!! iex a) @ iand
					(mpbird (Lsyl peelAt anlr)
						(iand (anld @ sylc (bi1d diffAt) anll anrl) (sylc minBelow anll anrr)))
					(anrd @ sylc (bi1d diffAt) anll anrl))))
		(theorem F diffNew ((X u v D set)) #"iDiff X u D -> iPeel X u v -> iGap X u -> iGap v u"
			(fresh
				'(exp @ exp @ Lmpd (Lsyl (! ax_reg a i D) @ sylc diffInhabited anll anr) @ Lcom12 @ !! eex a @
					Lcom12 @ Lmpd anlr (Lsyl minNew anll))))
		(theorem F pub peelNew ((X u v set)) #"iPeel X u v -> iGap X u -> iGap v u"
			(fresh '(!! eex D diffNew (! separate X D a (wn (wel a u))))))))
