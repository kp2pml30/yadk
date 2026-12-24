# The octets of a text are at most 1 list of datums: the reader has 1 next state, and none where it ends
(define-library (frontend lisp source one-datum)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source primitives) flat)
		(only (frontend lisp source once) grows same-out same-of same-in)
		(prefix (only (frontend lisp source once) F) frontend/lisp/source/once:)
		(prefix (only (frontend sx source chain) F) frontend/sx/source/chain:)
		(prefix (only (frontend lisp source unique) F) frontend/lisp/source/unique:))
	(export F steps seqs-step with-seq)
	(begin
		(define F (unit "frontend/lisp/source/one-datum"))
		(import-unit F frontend/lisp/source/unique:F)
		(import-unit F frontend/lisp/source/once:F)
		(import-unit F frontend/sx/source/chain:F)
		# `EQS /\ (A /\ B) -> OUT` from ONE: IN /\ (A /\ B') -> OUT, where C: EQS' -> (B' <-> B), and IN with EQS' are of EQS
		(define (over one in eqs c) `(Lsyl ,one (iand ,in (iand ,(fst 'anr) (mpbird (Lsyl ,c ,eqs) ,(snd 'anr))))))
		(define eqs3 #"(C = D /\ (M = L /\ K = H)) -> ")
		(define two3 #"(pNat C /\ (C = D /\ (M = L /\ K = H))) /\ ")
		(theorem F loTakeC ((C D M L K H N J class)) (string-append eqs3 "(lr_take C M K N J <-> lr_take D L H N J)") (proof (by congr)))
		(theorem F loStayC ((C D M L K H N J class)) (string-append eqs3 "(lr_stay C M K N J <-> lr_stay D L H N J)") (proof (by congr)))
		(theorem F loAloneC ((M L K H N J class)) #"M = L /\ K = H -> (lr_alone M K N J <-> lr_alone L H N J)" (proof (by congr)))
		(theorem F loTake ((C D M L K H N J O P class)) (string-append two3 #"(lr_take C M K N J /\ lr_take D L H O P) -> N = O /\ J = P")
			(over 'luTake (fst 'anl) (snd 'anl) 'loTakeC))
		(theorem F loStay ((C D M L K H N J O P class)) (string-append two3 #"(lr_stay C M K N J /\ lr_stay D L H O P) -> N = O /\ J = P")
			(over 'luStay (fst 'anl) (snd 'anl) 'loStayC))
		(theorem F loTakeStay ((C D M L K H N J O P class)) (string-append two3 #"(lr_take C M K N J /\ lr_stay D L H O P) -> mz = u1")
			(over 'luTakeStay (fst 'anl) (snd 'anl) 'loStayC))
		(theorem F loAlone ((M L K H N J O P class)) #"(M = L /\ K = H) /\ (lr_alone M K N J /\ lr_alone L H O P) -> N = O /\ J = P"
			`(Lsyl luAlone (iand ,(fst 'anr) (mpbird (Lsyl loAloneC anl) ,(snd 'anr)))))
		(theorem F loTakeAlone ((C M L K H N J O P class)) #"(M = L /\ K = H) /\ (lr_take C M K N J /\ lr_alone L H O P) -> mz = u1"
			`(Lsyl luTakeAlone (iand ,(fst 'anr) (mpbird (Lsyl loAloneC anl) ,(snd 'anr)))))
		(theorem F loStayAlone ((C M L K H N J O P class)) #"(M = L /\ K = H) /\ (lr_stay C M K N J /\ lr_alone L H O P) -> mz = u1"
			`(Lsyl luStayAlone (iand ,(fst 'anr) (mpbird (Lsyl loAloneC anl) ,(snd 'anr)))))

		# -- 1 step
		(def F local loStep ((X Y class) (dummy c l r m k n j a set)) wff
			(flat #"E. l E. m E. k E. n E. j (X = lr_at3 l m k /\ (
					E. c E. r (lp_rune c l r /\ (lr_take c m k n j /\ Y = lr_at3 r n j \/ lr_stay c m k n j /\ Y = lr_at3 l n j)) \/
					lr_alone m k n j /\ Y = lr_at3 l n j)) \/
				E. a (X = lr_at3 lm_nil lr_none (pr (lr_open u1 a) mz) /\ Y = lr_at3 lm_nil (lr_turn a lm_nil mz) mz)"))
		(theorem F loStepC ((X Y Z W class)) #"X = Z /\ Y = W -> (loStep X Y <-> loStep Z W)" (proof (by congr)))
		(theorem F loStepAt ((x y set)) #"iterEdge x y lr_step <-> loStep x y"
			(with-dummies (d1 d2 d3 d4 d5 d6 d7 d8) `(!! relationAt x1 y1 @ exp @ Lsyl loStepC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F loStepFun ((x y z set)) #"loStep x y /\ loStep x z -> y = z"
			(proof (by decide luRuneTwo luRuneNat luRuneNil loTake loStay loTakeStay loAlone loTakeAlone loStayAlone luNoneAlone)))
		(theorem F loStepEnd ((x y d set)) #"x = lr_at3 lm_nil (lr_give d) mz /\ loStep x y -> mz = u1"
			(proof (by decide luRuneNil luGiven)))

		# -- A run: at each step the end U is still reached
		(def F local loReach ((u set) (dummy c a set)) class #"relationClass c a (io_chain a lr_step u)")
		(theorem F loReachAt ((u n s set)) #"iterEdge n s (loReach u) <-> io_chain s lr_step u"
			'(!! relationAt c1 a1 @ exp @ !! exeqd n1 (Lsyl foldInit anr)))
		(theorem F loChainAt ((R class) (s t u set)) #"s = t -> (io_chain s R u <-> io_chain t R u)" '(!! exeqd n1 (Lsyl foldInit (bi1i mSetEq))))
		(theorem F loReachStable ((s u d set))
			#"u = lr_at3 lm_nil (lr_give d) mz /\ io_chain s lr_step u -> foldStable s lr_step (loReach u)"
			(let ((step '(Lsyl (bi1i loStepAt) anr)))
				`(iand (!! iald e1 @ a1d @ Lsyl (bi2i loReachAt) anr)
					(!! iald n1 @ !! iald m1 @ !! iald a1 @ !! iald b1 @ exp @ a1d @ exp @ Lsyl (bi2i loReachAt)
						,(open '(Lsyl (!! io_chainHead t1) (Lsyl (bi1i loReachAt) (Lsyl anr anl)))
							(list '() `(sylc absurd (La1i ,(ne 0 1)) (Lsyl loStepEnd (iand ,(tr '(opsSym anr) (down (fst (up 2)))) ,(down step)))))
							(list '(t1)
								`(mpbid (Lsyl loChainAt(Lsyl loStepFun (iand (Lsyl (bi1i loStepAt) ,(fst 'anr)) ,(down step))))
									,(snd 'anr))))))))
		(theorem F loRun ((s t u d e set))
			#"(t = lr_at3 lm_nil (lr_give d) mz /\ io_chain s lr_step t) /\ (u = lr_at3 lm_nil (lr_give e) mz /\ io_chain s lr_step u) -> t = u"
			(open (snd 'anr)
				(list '(n1)
					(note `(Lsyl (bi1i loReachAt) (sylc foldInduction (Lsyl loReachStable (Lsyl anl anl)) anr))
						(open '(Lsyl (!! io_chainHead t1) anr)
							(list '() 'anr)
							(list '(t1) `(sylc absurd (La1i ,(ne 0 1)) (Lsyl loStepEnd (iand ,(downs 3 (fst 'anr)) (Lsyl (bi1i loStepAt) ,(fst 'anr)))))))))))

		# -- The octets of a list are those of no other
		(def F local loOct ((i y set) (dummy b l s set)) wff
			#"y = pr lm_nil bytes_empty \/ E. b E. l E. s ((pr l s e. i /\ word_below word_mod8 b) /\ y = pr (lm_pair (lp_nat b) l) (seq_cons b s))")
		(theorem F loOctC ((i y j x set)) #"i = j /\ y = x -> (loOct i y <-> loOct j x)" (proof (by congr)))
		(theorem F loOctAt ((i y set)) #"iterEdge i y lp_octetsRule <-> loOct i y"
			(with-dummies (d1 d2 d3) `(!! relationAt i1 y1 @ exp @ Lsyl loOctC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F loOctMore ((r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ loOct r y -> loOct s y" (proof (by decide word_below)))
		(theorem F loOctMono () #"sx_mono lp_octetsRule" (grows 'loOctAt 'loOctMore))
		# its octets are a sequence
		(def F local loSeqs ((dummy p l s set)) class #"{p | A. l A. s (p = pr l s -> sxrSeq s)}")
		(theorem F loSeqsAt ((y set) (bound l s set)) #"y ec. loSeqs <-> A. l A. s (y = pr l s -> sxrSeq s)"
			`(!! mBeta p (!! aleqd l (!! aleqd s (imeq1d (Lsyl Teqeq1 ,(eqs 'Lid)))))))
		(theorem F loSeqsUse ((bound l s set)) #"pr l s e. loSeqs -> sxrSeq s"
			'(!! opsUse y1 (La1i (xSetP xSetS xSetS)) (Lmpd anr (Lsyl (!! eal s) (Lsyl (!! eal l) (Lsyl (bi1i (!! loSeqsAt l s))
				(sylc sx_elEq anr anl)))))))
		# a step with a name for the octets of what it proves, for G that says that those in I are sequences
		(def F local loNamed ((i y set) (dummy b l s t set)) wff
			(flat #"y = pr lm_nil bytes_empty \/ E. b E. l E. s E. t (((pr l s e. i /\ word_below word_mod8 b) /\ (t = seq_cons b s /\ (sxrSeq s /\ sxrSeq t))) /\
				y = pr (lm_pair (lp_nat b) l) t)"))
		(theorem F loName ((G wff) (i y set) (bound l s set) (h #"G /\ pr l s e. i -> sxrSeq s")) #"G /\ loOct i y -> loNamed i y"
			(with-dummies (n1 n2 n3 n4) (open 'anr
				(list '() '(orld anr))
				(list '(b l s)
					(lets ((seq `(Lsyl h (iand ,(fst (up 1)) ,(fst (fst 'anr))))) (seqs `(sylc sxrSeqCons (La1i xSetS) ,seq)))
						`(!! opsUse t (Lsyl sxrSeqSet ,seqs)
							(orrd ,(ex '(b l s t)
								`(iand (iand ,(fst (at 2 1)) (iand anr (iand ,(down seq)(mpbird (Lsyl sxrSeqC anr) ,(down seqs)))))
									,(tr (snd (at 2 1)) `(sylc xPairEq ,refl ,(sym 'anr))))))))))))
		(theorem F loSeqsStep ((i y set) (bound l s set)) #"loNamed i y /\ y = pr l s -> s = bytes_empty \/ sxrSeq s"
			(proof (by decide sxrSeq)))
		(theorem F loOrSeq ((S class)) #"S = bytes_empty \/ sxrSeq S -> sxrSeq S" '(eori (mpbiri sxrSeq0 sxrSeqC) Lid))
		(define (steps z use) `(Lsyl (!! loName l2 s2 (Lsyl ,use (sylc (!! sxuSub ,z) anl anr))) (iand anl (Lsyl (bi1i loOctAt) anr))))
		(define seqs-step
			(λ (use) `(Lsyl (bi2i (!! loSeqsAt l1 s1)) (!! iald l1 (!! iald s1 (exp (Lsyl loOrSeq (Lsyl loSeqsStep (iand (Lsyl ,(steps 'z use) anl) anr)))))))))
		(theorem F loOctSeq ((bound l s set)) #"lp_octets l s -> sxrSeq s"
			`(Lsyl (!! loSeqsUse l s) (!! sx_indInd2 i y z (exp ,(seqs-step '(!! loSeqsUse l2 s2))))))
		(def F local loText ((Y X class) (dummy l m s set)) wff #"A. l A. m A. s (Y = pr l s /\ X = pr m s -> l = m)")
		(theorem F loTextC ((Y X Z W class)) #"Y = Z /\ X = W -> (loText Y X <-> loText Z W)" (proof (by congr)))
		(def F local loTexts ((dummy y x set)) class #"relationClass y x (loText y x)")
		(theorem F loTextsAt ((y x set) (bound l m s set)) #"pr y x e. loTexts <-> A. l A. m A. s (y = pr l s /\ x = pr m s -> l = m)" (same-in 'loTextC))
		# l = m from <<l, s>, <m, s>> in it
		(define (one-text mem) (same-of '(bi1i (!! loTextsAt l3 m3 s3)) mem '(l3 m3 s3) '((La1i xSetS) (La1i xSetS) (La1i xSetS)) '(l3 . s3) '(m3 . s3) 'l3 'm3))
		(define (cons? x l s) (str "(word_below word_mod8 " x " /\\ (sxrSeq " s " /\\ " l ")) "))
		(theorem F loOctCons ((l m s t b c set))
			(string-append "(" (cons? "b" "pr l s e. loWith loSeqs lp_octetsRule loTexts" "s") #"/\ " (cons? "c" "sx_ind lp_octetsRule (pr m t)" "t") #") /\ seq_cons b s = seq_cons c t -> b = c /\ l = m")
			(lets ((side (λ (i) `(Lsyl ,i anl)))
					(is `(sxuCons ,(fst (snd (side 'anl))) ,(fst (snd (side 'anr))) anr)))
				`(iand ,(fst is) ,(one-text
							`(Lsyl loUse (iand ,(snd (snd (side 'anl))) (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl ,(snd is))) ,(snd (snd (side 'anr))))))))))
		(theorem F loOctNone ((b s set)) #"(word_below word_mod8 b /\ sxrSeq s) /\ seq_cons b s = mz -> mz = u1"
			'(sylc absurd (La1i (sxrConsNe xSetS)) anr))
		(theorem F loOctOut ((i j y x set) (bound l m s z u set))
			#"((A. z (z es. i -> z ec. loWith loSeqs lp_octetsRule loTexts) /\ loNamed i y) /\ (A. u (u es. j -> u ec. sxuOf lp_octetsRule) /\ loNamed j x)) /\ (y = pr l s /\ x = pr m s) -> l = m"
			(proof (by decide loOctCons loOctNone)))
		(define with-seq '(Lsyl (!! loSeqsUse l2 s2) (Lsyl anl (!! loWithAt v))))
		(theorem F loOctOnce ((bound l m s set)) #"lp_octets l s /\ lp_octets m s -> l = m"
			(one-text
				`(Lsyl loUse (anim1
						(!! loOnce i j x y z u loOctMono ,(seqs-step with-seq)
							(Lsyl (bi2i (!! loTextsAt l2 m2 s2)) (!! iald l2 (!! iald m2 (!! iald s2 (exp
								(Lsyl (!! loOctOut l2 m2 s2 z u) (iand
									(iand (iand ,(fst (fst 'anl)) (Lsyl ,(steps 'z with-seq) ,(fst 'anl)))
										(iand ,(fst (snd 'anl)) (Lsyl ,(steps 'u '(Lsyl loOctSeq sxuOfAt)) ,(snd 'anl))))
									anr))))))))))))
		(theorem F loOctetsC ((L S T class)) #"S = T -> (lp_octets L S <-> lp_octets L T)" (proof (by congr)))
		(theorem F loTextSet ((I class)) #"x_seq I -> xSet (io_cat I (bytes_one sxt_lf))"
			`(Lsyl (!! seq_materialize s) (Lsyl (bi1i seq_bytes)
					(Lmpd (La1i (ax_mp ,(lt 10 256) (ax_mp ,(nat 10) bytes_oneSeqC))) bytes_catSeq))))
		# the parts of a text that was read, by names for all of it
		(def F local loRuns ((L D class) (dummy s t n set)) wff
			#"E. s E. t E. n ((s = lr_at3 L lr_none (pr (lr_open u1 lm_nil) mz) /\ t = lr_at3 lm_nil (lr_give D) mz) /\ foldVal s lr_step n t)")
		(def F local loRead ((O D class) (dummy l set)) wff #"E. l (lp_octets l O /\ loRuns l D)")
		(theorem F loReadC ((O P D class)) #"O = P -> (loRead O D <-> loRead P D)" (proof (by congr)))
		(theorem F loGiveEq ((d e set) (T U class)) #"(T = lr_at3 lm_nil (lr_give d) mz /\ U = lr_at3 lm_nil (lr_give e) mz) /\ T = U -> d = e" (proof (by decide)))
		(theorem F loReadOnce ((bound o set) (d e set)) #"loRead o d /\ loRead o e -> d = e"
			(open 'anl
				(list '(l1)
					(open (snd 'anr)
						(list '(s1 t1 n1)
							(open (snd (up 2))
								(list '(l2)
									(open (snd 'anr)
										(list '(s2 t2 n2)
											(lets ((a (at 4 2)) (b (at 4 4)) (l= `(Lsyl (!! loOctOnce l1 l2 o) (iand ,(fst (at 4 1)) ,(fst (at 4 3)))))
													(s= (tr (fst (fst b)) (to `(sylc xPairEq ,(sym l=) ,refl) (fst (fst a)))))
													(run `(iand (iand ,(snd (fst a)) (Lsyl (!! iex n1) ,(snd a)))
														(iand ,(snd (fst b)) (mpbid (Lsyl loChainAt ,s=) (Lsyl (!! iex n2) ,(snd b)))))))
												`(Lsyl loGiveEq (iand (iand ,(snd (fst a)) ,(snd (fst b))) (Lsyl loRun ,run)))))))))))))
		(theorem F loReadsAt ((I D class)) #"lr_reads I D -> x_seq I /\ loRead (io_cat I (bytes_one sxt_lf)) D" 'Lid)
		(theorem F loReadsOnce ((I class) (d e set)) #"lr_reads I d /\ lr_reads I e -> d = e"
			(let ((read (λ (i) `(mpbird (Lsyl loReadC anr) (Lsyl anr (Lsyl loReadsAt (Lsyl ,i anl)))))))
				`(!! opsUse o (Lsyl loTextSet (Lsyl anl (Lsyl loReadsAt anl))) (Lsyl (!! loReadOnce o) (iand ,(read 'anl) ,(read 'anr))))))))
