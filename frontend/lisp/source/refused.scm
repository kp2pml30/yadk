# A text that the reader refuses: it stops in a comment, at an octet that starts no character
(define-library (frontend lisp source refused)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (frontend lisp source text-example) F) frontend/lisp/source/text-example:)
		(prefix (only (frontend lisp source one-datum) F) frontend/lisp/source/one-datum:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/refused"))
		(import-unit F frontend/lisp/source/text-example:F)
		(import-unit F frontend/lisp/source/one-datum:F)

		# -- The octets that are left
		(def F local lrnEnd () class #"lp_c sxt_lf lm_nil")
		(def F local lrnBad () class #"lp_c u80 lrnEnd")
		(def F local lrnSpace () class #"lp_c sxt_space lrnBad")
		(def F local lrnAll () class #"lp_c sxt_hash lrnSpace")
		(define (octet c rest) `(xSetP ,(num-set 2) (xSetP (xSetP ,(num-set 8) ,(num-set c)) ,rest)))
		(define end-set (octet 10 `(xSetP ,(num-set 0) ,(num-set 0))))
		(define bad-set (octet 128 end-set))
		(define space-set (octet 32 bad-set))
		(define (more c set p) `(lteOctet ,(nat c) ,(lt c 256) ,set ,p))
		(theorem F lrnIs () #"lteIs lrnAll (seq_cons sxt_hash (seq_cons sxt_space (seq_cons u80 bytes_empty)))"
			(more 35 space-set (more 32 bad-set (more 128 end-set 'lteEnd))))
		(theorem F lrnHashOf ((c r set) (L class)) #"L = lrnAll /\ luRune c L r -> c = sxt_hash /\ r = lrnSpace" (proof (by decide)))
		(theorem F lrnSpaceOf ((c r set) (L class)) #"L = lrnSpace /\ luRune c L r -> c = sxt_space /\ r = lrnBad" (proof (by decide)))
		(theorem F lrnBadOf ((c r set) (L class)) #"L = lrnBad /\ luRune c L r -> mz = u1" (proof (by decide)))
		(define (rune of) `(Lsyl ,of (iand anl (Lsyl luRuneOf anr))))
		(theorem F lrnHash ((l c r set)) #"l = lrnAll /\ lp_rune c l r -> c = sxt_hash /\ r = lrnSpace" (rune 'lrnHashOf))
		(theorem F lrnBlank ((l c r set)) #"l = lrnSpace /\ lp_rune c l r -> c = sxt_space /\ r = lrnBad" (rune 'lrnSpaceOf))
		(theorem F lrnNone ((l c r set)) #"l = lrnBad /\ lp_rune c l r -> mz = u1" (rune 'lrnBadOf))

		# -- The states that are reached
		(def F local lrnTop () class #"pr (lr_open u1 lm_nil) mz")
		(def F local lrnAt ((X class)) wff
			#"X = lr_at3 lrnAll lr_none lrnTop \/ (X = lr_at3 lrnSpace lr_hash lrnTop \/ X = lr_at3 lrnBad lr_line lrnTop)")
		(theorem F lrnAtC ((X Y class)) #"X = Y -> (lrnAt X <-> lrnAt Y)" (proof (by congr)))
		(theorem F lrnStep ((x y set)) #"lrnAt x /\ loStep x y -> lrnAt y" (proof (by decide lrnHash lrnBlank lrnNone)))
		(theorem F lrnNoEnd ((x d set)) #"x = lr_at3 lm_nil (lr_give d) mz /\ lrnAt x -> mz = u1" (proof (by decide)))
		(def F local lrnReach ((dummy c a set)) class #"relationClass c a (lrnAt a)")
		(theorem F lrnReachAt ((n s set)) #"iterEdge n s lrnReach <-> lrnAt s" '(!! relationAt c1 a1 @ exp @ Lsyl lrnAtC @ Lsyl (bi2i mSetEq) anr))
		(theorem F lrnStable ((s set)) #"lrnAt s -> foldStable s lr_step lrnReach"
			`(iand (!! iald e1 @ a1d @ bi2i lrnReachAt)
				(!! iald n1 @ !! iald m1 @ !! iald a1 @ !! iald b1 @ exp @ a1d @ exp @ Lsyl (bi2i lrnReachAt)
					(Lsyl lrnStep (iand (Lsyl (bi1i lrnReachAt) (Lsyl anr anl)) (Lsyl (bi1i loStepAt) anr))))))
		(theorem F lrnRuns ((l d set)) #"l = lrnAll -> ~ loRuns l d"
			`(mtd (La1i ,(ne 0 1)) (exp ,(open 'anr
				(list '(s1 t1 n1)
					`(Lsyl lrnNoEnd
						(iand ,(snd (fst 'anr))
							(Lsyl (bi1i lrnReachAt)
								(sylc foldInduction
									(Lsyl lrnStable (orld ,(tr (fst (fst 'anr)) `(sylc xPairEq ,(down 'anl) ,refl))))
									,(snd 'anr))))))))))
		(theorem F pub lrn_note ((d set)) #"~ lr_reads (seq_cons sxt_hash (seq_cons sxt_space (seq_cons u80 bytes_empty))) d"
			`(ax_mp ,(ne 0 1) (ax_mp
				,(open '(Lsyl anr loReadsAt)
					(list '(l1)
						`(!! opsUse o1 (Lsyl loTextSet (Lsyl anl (Lsyl loReadsAt anl)))
							(!! opsUse m1 (La1i ,(octet 35 space-set))
								(sylc absurd
									(Lsyl lrnRuns
										,(tr
											`(Lsyl (!! loOctOnce l1 m1 o1)
												(iand (mpbird (Lsyl loOctetsC ,(down 'anr)) ,(downs 2 (fst 'anr)))
													(mpbird (Lsyl lteOctetsC (iand anr ,(down 'anr))) (La1i (ax_mp lrnIs anr)))))
											'anr))
									,(downs 2 (snd 'anr)))))))
				con3)))))
