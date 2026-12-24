# The names of the arguments of a call and their values
(define-library (frontend lisp lower proof arglist)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source once) grows)
		(prefix (only (frontend lisp dialect drop) F) frontend/lisp/dialect/drop:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/arglist"))
		(import-unit F frontend/lisp/dialect/drop:F)

		# -- The last step of a list
		(theorem F lzArglistC ((D E A B S T V W class)) #"D = E /\ (A = B /\ (S = T /\ V = W)) -> (yb_at D A S V <-> yb_at E B T W)" (proof (by congr)))
		(def F local lzListedRow ((D class) (i y set) (dummy x l v a set)) wff
			#"y = pr mz lm_nil \/ E. x E. l E. v E. a ((pr l a e. i /\ yb_at D x ll_value v) /\ y = pr (pr x l) (lm_pair v a))")
		(theorem F lzListedRowC ((D class) (i y j x set)) #"i = j /\ y = x -> (lzListedRow D i y <-> lzListedRow D j x)" (proof (by congr)))
		(theorem F lzListedAt ((D class) (i y set)) #"iterEdge i y (ll_listRule D) <-> lzListedRow D i y"
			(with-dummies (d1 d2 d3 d4) `(!! relationAt i1 y1 @ exp @ Lsyl lzListedRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(define by-step '(:steps (by decide yb_at (same lzArglistC))))
		(theorem F lzListMoreOf ((D class) (r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lzListedRow D r y -> lzListedRow D s y" by-step)
		(theorem F lzListMono ((D class)) #"sx_mono (ll_listRule D)" (grows 'lzListedAt 'lzListMoreOf))
		(theorem F lzListNoneStep ((D class) (i y a set) (bound z set))
			#"(A. z (z es. i -> z ec. sxuOf (ll_listRule D)) /\ lzListedRow D i y) /\ y = pr mz a -> a = lm_nil" by-step)
		(theorem F pub ll_listNone ((D class) (a set)) #"ll_list D mz a -> a = lm_nil"
			`(!! sxuInv y i z1 lzListMono (Lsyl (!! lzListNoneStep z1) (anim1 (anim2 (bi1i lzListedAt))))))
		(def F local lzListLast ((D X L A class) (dummy v b set)) wff #"E. v E. b ((yb_at D X ll_value v /\ pr L b e. sxuOf (ll_listRule D)) /\ A = lm_pair v b)")
		(theorem F lzListMoreStep ((D class) (i y x l a set) (bound z set))
			#"(A. z (z es. i -> z ec. sxuOf (ll_listRule D)) /\ lzListedRow D i y) /\ y = pr (pr x l) a -> lzListLast D x l a" by-step)
		(theorem F lzListLastE ((D X L A class) (bound v b set))
			#"lzListLast D X L A -> E. v E. b ((yb_at D X ll_value v /\ pr L b e. sxuOf (ll_listRule D)) /\ A = lm_pair v b)" 'Lid)
		(theorem F pub ll_listMore ((D class) (x l a set) (bound v b set)) #"ll_list D (pr x l) a -> E. v E. b ((yb_at D x ll_value v /\ ll_list D l b) /\ a = lm_pair v b)"
			`(Lsyl (!! eximi v (!! eximi b (anim1 (anim2 sxuOfAt)))) (Lsyl (!! lzListLastE v b)
				(!! sxuInv y i z1 lzListMono (Lsyl (!! lzListMoreStep z1) (anim1 (anim2 (bi1i lzListedAt))))))))

		# -- 1 value less
		(theorem F lzDropFirstStep ((a y i set)) #"y = pr a (pr mz a) -> ldrStep i y" '(:steps (by decide)))
		(theorem F pub ll_dropAll ((a set)) #"ll_drop a mz a"
			`(ax_mp tru (Lmpd (La1i ,(tset '(a 0 . a))) (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i ldrStepAt) (Lsyl lzDropFirstStep anr))))))))
		(theorem F lzDropNextStep ((v b j t n x y i set))
			#"((n = pAdd j u1 /\ x = pr b (pr j t)) /\ y = pr (lm_pair v b) (pr n t)) /\ x es. i -> ldrStep i y" '(:steps (by decide (sets ldrAddSetOf))))
		(theorem F lzOneMore ((J class)) #"pNat J -> ms J = pAdd J u1" (proof (by lia)))
		(theorem F pub ll_dropCons ((v b j t set)) #"ll_drop b j t -> ll_drop (lm_pair v b) (ms j) t"
			`(!! opsUse n (La1i smMsSet)
				(mpbid (Lsyl ldrDropC (iand ,refl (iand anr ,refl)))
					(Lmpd (La1i ,(tset '((2 v . b) n . t))) (Lmpd anl (!! sx_indI1c x y (exp (exp (!! iald i (exp
						(Lsyl (bi2i ldrStepAt) (Lsyl lzDropNextStep (iand (iand (iand
							,(tr (snd (fst (fst 'anl))) `(Lsyl lzOneMore (Lsyl ll_dropNat ,(fst (fst (fst 'anl)))))) ,(snd (fst 'anl))) ,(snd 'anl)) anr)))))))))))))
		))
