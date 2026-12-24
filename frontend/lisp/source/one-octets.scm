# A list of octets is of 1 sequence, and a sequence of 1 list
(define-library (frontend lisp source one-octets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source once) grows same-of same-in)
		(prefix (only (frontend lisp source once) F) frontend/lisp/source/once:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/one-octets"))
		(import-unit F frontend/lisp/source/once:F)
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
		(define (seqs-step use)
			`(Lsyl (bi2i (!! loSeqsAt l1 s1)) (!! iald l1 (!! iald s1 (exp (Lsyl loOrSeq (Lsyl loSeqsStep (iand (Lsyl ,(steps 'z use) anl) anr))))))))
		(theorem F loOctSeq ((bound l s set)) #"lp_octets l s -> sxrSeq s"
			`(Lsyl (!! loSeqsUse l s) (!! sx_indInd2 i y z (exp ,(seqs-step '(!! loSeqsUse l2 s2))))))
		(define with-seq '(Lsyl (!! loSeqsUse l2 s2) (Lsyl anl (!! loWithAt v))))
		# 2 derivations in M, of which AT with NAMES says what it is, by OUT for their last steps
		(define (twice at names out)
			`(Lsyl loUse (anim1
					(!! loOnce i j x y z u loOctMono ,(seqs-step with-seq)
						(Lsyl (bi2i (!! ,at ,@names)) ,(foldr (λ (x p) `(!! iald ,x ,p))
							`(exp (Lsyl (!! ,out ,@names z u) (iand
										(iand (iand ,(fst (fst 'anl)) (Lsyl ,(steps 'z with-seq) ,(fst 'anl)))
											(iand ,(fst (snd 'anl)) (Lsyl ,(steps 'u '(Lsyl loOctSeq sxuOfAt)) ,(snd 'anl))))
										anr)))
							names))))))
		(define sets '((La1i xSetS) (La1i xSetS) (La1i xSetS)))

		# -- 1 list
		(def F local loText ((Y X class) (dummy l m s set)) wff #"A. l A. m A. s (Y = pr l s /\ X = pr m s -> l = m)")
		(theorem F loTextC ((Y X Z W class)) #"Y = Z /\ X = W -> (loText Y X <-> loText Z W)" (proof (by congr)))
		(def F local loTexts ((dummy y x set)) class #"relationClass y x (loText y x)")
		(theorem F loTextsAt ((y x set) (bound l m s set)) #"pr y x e. loTexts <-> A. l A. m A. s (y = pr l s /\ x = pr m s -> l = m)" (same-in 'loTextC))
		# l = m from <<l, s>, <m, s>> in it
		(define (one-list mem) (same-of '(bi1i (!! loTextsAt l3 m3 s3)) mem '(l3 m3 s3) sets '(l3 . s3) '(m3 . s3) 'l3 'm3))
		(define (cons? x l s) (str "(word_below word_mod8 " x " /\\ (sxrSeq " s " /\\ " l ")) "))
		(theorem F loOctCons ((l m s t b c set))
			(string-append "(" (cons? "b" "pr l s e. loWith loSeqs lp_octetsRule loTexts" "s") #"/\ " (cons? "c" "sx_ind lp_octetsRule (pr m t)" "t") #") /\ seq_cons b s = seq_cons c t -> b = c /\ l = m")
			(lets ((side (λ (i) `(Lsyl ,i anl)))
					(is `(sxuCons ,(fst (snd (side 'anl))) ,(fst (snd (side 'anr))) anr)))
				`(iand ,(fst is) ,(one-list
							`(Lsyl loUse (iand ,(snd (snd (side 'anl))) (mpbird (Lsyl sx_indCong (sylc xPairEq ,refl ,(snd is))) ,(snd (snd (side 'anr))))))))))
		(theorem F loOctNone ((b s set)) #"(word_below word_mod8 b /\ sxrSeq s) /\ seq_cons b s = mz -> mz = u1"
			'(sylc absurd (La1i (sxrConsNe xSetS)) anr))
		(theorem F loOctOut ((i j y x set) (bound l m s z u set))
			#"((A. z (z es. i -> z ec. loWith loSeqs lp_octetsRule loTexts) /\ loNamed i y) /\ (A. u (u es. j -> u ec. sxuOf lp_octetsRule) /\ loNamed j x)) /\ (y = pr l s /\ x = pr m s) -> l = m"
			(proof (by decide loOctCons loOctNone)))
		(theorem F loOctOnce ((bound l m s set)) #"lp_octets l s /\ lp_octets m s -> l = m"
			(one-list (twice 'loTextsAt '(l2 m2 s2) 'loOctOut)))

		# -- 1 sequence
		(def F local loByte ((Y X class) (dummy l s t set)) wff #"A. l A. s A. t (Y = pr l s /\ X = pr l t -> s = t)")
		(theorem F loByteC ((Y X Z W class)) #"Y = Z /\ X = W -> (loByte Y X <-> loByte Z W)" (proof (by congr)))
		(def F local loBytes ((dummy y x set)) class #"relationClass y x (loByte y x)")
		(theorem F loBytesAt ((y x set) (bound l s t set)) #"pr y x e. loBytes <-> A. l A. s A. t (y = pr l s /\ x = pr l t -> s = t)" (same-in 'loByteC))
		(define (one-sequence mem) (same-of '(bi1i (!! loBytesAt l3 s3 t3)) mem '(l3 s3 t3) sets '(l3 . s3) '(l3 . t3) 's3 't3))
		(theorem F loBytesUse ((l k s t set))
			#"(pr l s e. loWith loSeqs lp_octetsRule loBytes /\ sx_ind lp_octetsRule (pr k t)) /\ l = k -> s = t"
			(one-sequence `(Lsyl loUse (iand ,(fst 'anl) (mpbird (Lsyl sx_indCong (sylc xPairEq anr ,refl)) ,(snd 'anl))))))
		(theorem F loBytesOut ((i j y x set) (bound l s t z u set))
			#"((A. z (z es. i -> z ec. loWith loSeqs lp_octetsRule loBytes) /\ loNamed i y) /\ (A. u (u es. j -> u ec. sxuOf lp_octetsRule) /\ loNamed j x)) /\ (y = pr l s /\ x = pr l t) -> s = t"
			(proof (by decide loBytesUse word_below sxrSeq)))
		(theorem F loBytesOnce ((bound l s t set)) #"lp_octets l s /\ lp_octets l t -> s = t"
			(one-sequence (twice 'loBytesAt '(l2 s2 t2) 'loBytesOut)))))
