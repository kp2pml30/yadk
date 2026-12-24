# The octets of a text are at most 1 list of datums: the reader has 1 next state, and none where it ends
(define-library (frontend lisp source one-datum)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(prefix (only (frontend sx source chain) F) frontend/sx/source/chain:)
		(prefix (only (frontend lisp source unique) F) frontend/lisp/source/unique:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/one-datum"))
		(import-unit F frontend/lisp/source/unique:F)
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

		# -- A text
		(theorem F loOctetsC((L S T class)) #"S = T -> (lp_octets L S <-> lp_octets L T)" (proof (by congr)))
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
