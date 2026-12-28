# Steps with an event: what one of 2 states that stand for the same does with the platform, the other one can do
(define-library (frontend lisp source free-events)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset inst)
		(only (frontend lisp source fine) add-theorem fine)
		(only (frontend lisp source free-relation) same add-related)
		(only (frontend lisp source free-tidy) tidy)
		(only (frontend lisp source free-progress) add-from-eager)
		(prefix (only (frontend lisp source free-history) F) frontend/lisp/source/free-history:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-events"))
		(import-unit F frontend/lisp/source/free-history:F)
		(define (never p) `(sylc absurd (La1i ,(ne 0 1)) ,p))

		# -- An operation with its row
		(def F local lfvIs ((S N A K class)) wff #"S = lm_rt (lm_one (la_op N A)) (pr lm_kRun K)")
		(theorem F lfvIsC ((S N A K B class)) #"A = B -> (lfvIs S N A K <-> lfvIs S N B K)" (proof (by congr)))
		(theorem F lfvIsAt ((S N A K L class)) #"L = K -> (lfvIs S N A L <-> lfvIs S N A K)" (proof (by congr)))
		(def F local lfvTo((W K T class)) wff #"W = mz /\ T = mz \/ ~ W = mz /\ T = lm_rt W K")
		(theorem F lfvToC ((W K T V J S class)) #"W = V /\ (K = J /\ T = S) -> (lfvTo W K T <-> lfvTo V J S)" (proof (by congr)))
		(theorem F lfvToEnd ((W K T class)) #"W = mz /\ T = mz -> lfvTo W K T" 'orl)
		(theorem F lfvToRt ((W K T class)) #"~ W = mz /\ T = lm_rt W K -> lfvTo W K T" 'orr)
		(def F local lfvRow((S E T class) (dummy n a k w set)) wff #"E. n E. a E. w E. k (lfvIs S n a k /\ (lp_operation n a E w /\ lfvTo w k T))")
		(def F local lfvDoes ((S E T class)) wff #"lfmActs S /\ lm_runStep lp_operations S E T")
		(define F
			(add-theorem F 'lfvRowFrom '((n y a e v set)) #"rwOperation n y /\ y = pr a (pr e v) -> lp_operation n a e v" '(:steps (by decide lp_operation (same klOperationC)))))
		(define F
			(add-theorem F 'lfvRowInto '((n y a e v set)) #"lp_operation n a e v /\ y = pr a (pr e v) -> rwOperation n y" '(:steps (by decide lp_operation (same klOperationC)))))
		(theorem F lfvRowOf ((n a e v set)) #"pr n (pr a (pr e v)) e. lp_operations -> lp_operation n a e v"
			`(!! opsUse y1 (La1i (xSetP xSetS (xSetP xSetS xSetS)))
				(Lsyl lfvRowFrom (iand (Lsyl (bi1i rwOperationAt) (Lsyl (bi2i xEdge) (sylc xElL (sylc xPairEq ,refl ,(sym 'anr)) anl))) anr))))
		(theorem F lfvRowIn ((n a e v set)) #"lp_operation n a e v -> pr n (pr a (pr e v)) e. lp_operations"
			`(!! opsUse y1 (La1i (xSetP xSetS (xSetP xSetS xSetS)))
				(sylc xElL (sylc xPairEq ,refl anr) (Lsyl (bi1i xEdge) (Lsyl (bi2i rwOperationAt) (Lsyl lfvRowInto Lid))))))
		(define F (add-theorem F 'lfvNoPure '((s v k w set)) #"lfmActs s /\ (s = lm_rt (lm_one v) (pr lm_kRun k) /\ v = la_pure w) -> mz = u1" '(:steps (by decide))))
		(define F (add-theorem F 'lfvNoBind '((s v k m f set)) #"lfmActs s /\ (s = lm_rt (lm_one v) (pr lm_kRun k) /\ v = la_bind m f) -> mz = u1" '(:steps (by decide))))
		(define F (add-theorem F 'lfvIsOne '((s v k n a set)) #"s = lm_rt (lm_one v) (pr lm_kRun k) /\ v = la_op n a -> lfvIs s n a k" '(:steps (by decide))))
		(def F local lfvAsPure ((V E T K class) (dummy w set)) wff #"E. w (V = la_pure w /\ (E = mz /\ T = lm_rt (lm_one w) K))")
		(def F local lfvAsBind ((V E T K class) (dummy m f set)) wff #"E. m E. f (V = la_bind m f /\ (E = mz /\ T = lm_rt (lm_one m) (pr lm_kRun (pr (lm_kThen f) K))))")
		(def F local lfvAsOp ((V E T K class) (dummy n a w set)) wff
			#"E. n E. a E. w (V = la_op n a /\ (pr n (pr a (pr E w)) e. lp_operations /\ (w = mz /\ T = mz \/ ~ w = mz /\ T = lm_rt w K)))")
		(def F local lfvRuns ((S E T class) (dummy v k set)) wff
			#"E. v E. k (S = lm_rt (lm_one v) (pr lm_kRun k) /\ (lfvAsPure v E T k \/ lfvAsBind v E T k \/ lfvAsOp v E T k))")
		(theorem F lfvRunsOf ((s e t set)) #"lm_runStep lp_operations s e t -> lfvRuns s e t" 'Lid)
		(theorem F lfvDoesOf ((s e t set)) #"lfvDoes s e t -> lfvRow s e t"
			(open '(Lsyl lfvRunsOf anr)
				(list '(v k)
					(cases* (snd 'anr)
						(cases* 'anr
							(open 'anr (list '(w) (never `(Lsyl lfvNoPure (iand ,(fst (up 4)) (iand ,(fst (at 4 1)) ,(fst 'anr)))))))
							(open 'anr (list '(m f) (never `(Lsyl lfvNoBind (iand ,(fst (up 4)) (iand ,(fst (at 4 1)) ,(fst 'anr))))))))
						(open 'anr
							(list '(n a w)
								(ex '(n a w k)
									`(iand (Lsyl lfvIsOne (iand ,(fst (at 3 1)) ,(fst 'anr))) (iand (Lsyl lfvRowOf ,(fst (snd 'anr))) ,(snd (snd 'anr)))))))))))
		(define F
			(add-theorem F 'lfvDoesIn '((s e t n a w k set)) #"lfvIs s n a k /\ (lp_operation n a e w /\ lfvTo w k t) -> lfvDoes s e t"
				'(:steps (by decide lp_operation lp_operations (back lfvRowIn) (same klOperationC)))))
		(define F (add-theorem F 'lfvEventReal '((n a e w set)) #"lp_operation n a e w /\ e = mz -> mz = u1" '(:steps (by decide bytes_seq io_starts finiteNat))))

		# -- The results are alike
		(theorem F lfvResult ((n a e w set)) (str "lp_operation n a e w -> w = mz \\/ " (same 0 'w 'w)) '(Lsyl (orim2 lfrFine0) klOperation))
		(define F
			(add-related F 'lfvRtOver '((w k l t u set)) (str "((" (same 0 'w 'w) " /\\ " (same 4 'k 'l) ") /\\ t = lm_rt w k) /\\ u = lm_rt w l -> " (same 6 't 'u))))
		(define F (add-related F 'lfvDone '((t u set)) (str "t = mz /\\ u = mz -> " (same 6 't 'u))))
		(def F local lfvToo ((W K T class) (dummy u set)) wff (str "E. u (lfvTo W K u /\\ " (same 6 'T 'u) ")"))
		(theorem F lfvSameTo ((n a e w k l t set)) (str "(lp_operation n a e w /\\ lfvTo w k t) /\\ " (same 4 'k 'l) " -> lfvToo w l t")
			(cases* '(Lsyl anr anl)
				`(!! xPut u ,(num-set 0) (iand (orld (iand ,(fst (at 2 1)) anr)) (Lsyl lfvDone (iand ,(snd (at 2 1)) anr))))
				(cases* '(Lsyl lfvResult (Lsyl anl (Lsyl anl anl)))
					`(sylc absurd ,(fst (at 2 1)) anr)
					`(!! xPut u (xSetP ,(num-set 1) (xSetP xSetS xSetS))
						(iand (orrd (iand ,(fst (at 3 1)) anr)) (Lsyl lfvRtOver (iand (iand (iand ,(at 2 1) ,(snd (up 3))) ,(snd (at 3 1))) anr)))))))

		# -- The eager state can do what the free one does
		(def F local lfvIsOver ((Z N A K class) (dummy l set)) wff (str "E. l (lfvIs Z N A l /\\ " (same 4 'K 'l) ")"))
		(define F
			(add-related F 'lfvOpOver '((s z n b k e w set)) (str "(" (same 6 's 'z) " /\\ lfvIs s n b k) /\\ lp_operation n b e w -> lfvIsOver z n b k")
				'bytes_seq 'io_starts 'finiteNat '(through lfwBySym lfwByBytes lfwByNat lfwByNeg lfwByFile)))
		(def F local lfvCan ((Z E T class) (dummy u set)) wff (str "E. u (lfvDoes Z E u /\\ " (same 6 'T 'u) ")"))
		(theorem F lfvOver ((s z e t set)) (str (same 6 's 'z) " /\\ lfvDoes s e t -> lfvCan z e t")
			(open '(Lsyl lfvDoesOf anr)
				(list '(n a w k)
					(open `(Lsyl lfvOpOver (iand (iand ,(fst (up 1)) ,(fst 'anr)) ,(fst (snd 'anr))))
						(list '(l)
							(open `(Lsyl lfvSameTo (iand ,(snd (at 2 1)) ,(snd 'anr)))
								(list '(u) (ex '(u) `(iand (Lsyl lfvDoesIn (iand ,(fst (at 2 1)) (iand ,(fst (snd (at 3 1))) ,(fst 'anr)))) ,(snd 'anr))))))))))
		(def F local lfvOk ((S class) (dummy v set)) wff #"E. v S = lm_rt (lm_one v) mz")
		(theorem F lfvOkOf ((s e t set)) #"lm_endStep s e t -> lfvOk s /\ (e = lm_ok /\ t = mz)" (open 'Lid (list '(v) `(iand ,(ex '(v) (fst 'anr)) ,(snd 'anr)))))
		(theorem F lfvOkIn ((s e t set)) #"lfvOk s /\ (e = lm_ok /\ t = mz) -> lm_endStep s e t" (open 'anl (list '(v) (ex '(v) `(iand anr ,(snd (up 1)))))))
		(def F local lfvOneRt ((S class) (dummy v k set)) wff #"E. v E. k S = lm_rt (lm_one v) k")
		(theorem F lfvOkAt ((s set)) #"lfvOneRt s /\ lfcEnd s -> lfvOk s"
			(open 'anl
				(list '(v k)
					(open (snd (up 1))
						(list '(a) (ex '(v) (tr (at 2 1) `(sylc xPairEq ,refl (sylc xPairEq ,refl
								,(let ((one (tset '(2 v 0 . 0))) (none (num-set 0)))
									(snd `(xInjD ,one xSetS xSetS ,none ,(snd `(xInjD ,(num-set 1) (xSetP ,one xSetS) ,(num-set 1) (xSetP xSetS ,none) ,(tr2 (at 2 1) 'anr)))))))))))))))
		(theorem F lfvOneOk ((s set)) #"lfvOk s -> lfvOneRt s" (open 'Lid (list '(v) (ex '(v) `(!! xPut k ,(num-set 0) ,(tr (at 2 1) `(sylc xPairEq ,refl (sylc xPairEq ,refl ,(sym 'anr)))))))))
		(define F (add-theorem F 'lfvEndOk '((s set)) #"lfvOk s -> lfcEnd s" '(:steps (by decide))))
		(define F (add-related F 'lfvOneOver '((s z set)) (str (same 6 's 'z) " /\\ lfvOneRt s -> lfvOneRt z")))
		(define F (add-from-eager F 'lfvOneBack '((s z set)) (str "(" (same 6 's 'z) " /\\ " (tidy 8 's) ") /\\ lfvOneRt z -> lfvOneRt s") '(through lfzOneOf)))
		(theorem F lfvEndOver ((s z set)) (str (same 6 's 'z) " /\\ lfcEnd s -> lfcEnd z")
			(open 'anr (list '(a) (open `(Lsyl lfpEndOf (iand ,(fst (up 1)) anr)) (list '(b) (ex '(b) (fst 'anr)))))))
		(theorem F lfvOkOver ((s z set)) (str (same 6 's 'z) " /\\ lfvOk s -> lfvOk z")
			'(Lsyl lfvOkAt (iand (Lsyl lfvOneOver (anim2 lfvOneOk)) (Lsyl lfvEndOver (anim2 lfvEndOk)))))
		(theorem F lfvOkBack ((s z set)) (str "(" (same 6 's 'z) " /\\ " (tidy 8 's) ") /\\ lfvOk z -> lfvOk s")
			`(Lsyl lfvOkAt (iand (Lsyl lfvOneBack (anim2 lfvOneOk))
				,(open '(Lsyl lfvEndOk anr) (list '(a) `(Lsyl lfpEndL (iand ,(fst (fst (up 1))) anr)))))))

		# -- The free state can do what the eager one does, or it evaluates a suspension first: an operation may have one for its name, as
		# -- an argument or for the octets of a text
		(def F local lfvIsOp ((S class) (dummy n a k set)) wff #"E. n E. a E. k (S = lm_rt (lm_one (la_op n a)) (pr lm_kRun k) /\ lfwSus n)")
		(def F local lfvText ((B class) (dummy v set)) wff #"E. v (B = lm_one (lp_typed ln_utf8 v) /\ lfwSus v)")
		(def F local lfvFits ((B A class)) wff #"lf_holds B \/ (B = A \/ lfvText B)")
		(define F (add-theorem F 'lfvSeeOp '((s set)) #"lfvIsOp s -> lfzIsOp s" '(:steps (by decide))))
		(define F (add-theorem F 'lfvSeeText '((s n b k set)) #"lfvIs s n b k /\ lfvText b -> lfzIsText s" '(:steps (by decide))))
		(define F
			(add-from-eager F 'lfvFit '((n a b e w set)) (str "(" (same 0 'b 'a) " /\\ " (tidy 0 'b) ") /\\ lp_operation n a e w -> lfvFits b a")
				'bytes_seq 'io_starts 'finiteNat 'lf_holds 'lfwSus '(through lfzNoSym lfwFromSym lfwFromBytes lfwFromNat lfwFromNeg lfwFromFile) '(back lfzHoldsSelf lfwAtHead lfwAtTail) '(same lfcHoldsC lfySusC)))
		(define F (add-theorem F 'lfvNamed '((n a e w set)) #"lp_operation n a e w -> rwIsSymbol n" '(:steps (by decide bytes_seq io_starts finiteNat))))
		(def F local lfvLike ((S N A L class) (dummy b k set)) wff
			(str "E. b E. k (S = lm_rt (lm_one (la_op N b)) (pr lm_kRun k) /\\ ((" (same 0 'b 'A) " /\\ " (tidy 0 'b) ") /\\ " (same 4 'k 'L) "))"))
		(define F
			(add-from-eager F 'lfvForm '((s z n a l set)) (str "((" (same 6 's 'z) " /\\ " (tidy 8 's) ") /\\ lfvIs z n a l) /\\ rwIsSymbol n -> (lfzIsGiven s \\/ lfzIsInner s) \\/ (lfvIsOp s \\/ lfvLike s n a l)")
				'lfwSus '(through lfzNoSym lfwFromSym) '(same lfySusC)))
		(def F local lfvCanDo ((S E class) (dummy t set)) wff #"E. t lfvDoes S E t")
		(theorem F lfvToSome ((bound t set) (w k set)) #"mz = mz -> E. t lfvTo w k t"
			(cases* '(La1i (! em #"w = mz"))
				`(!! xPut t ,(num-set 0) (orld (iand ,(at 2 1) anr)))
				`(!! xPut t (xSetP ,(num-set 1) (xSetP xSetS xSetS)) (orrd (iand ,(at 2 1) anr)))))
		(theorem F lfvBack ((s z e u set)) (str "(" (same 6 's 'z) " /\\ " (tidy 8 's) ") /\\ lfvDoes z e u -> lfzSteps s \\/ lfvCanDo s e")
			(open '(Lsyl lfvDoesOf anr)
				(list '(n a w l)
					(cases* `(Lsyl lfvForm (iand (iand ,(fst (up 1)) ,(fst 'anr)) (Lsyl lfvNamed ,(fst (snd 'anr)))))
						(cases* 'anr '(orld (Lsyl lfzOnGiven anr)) '(orld (Lsyl lfzOnInner anr)))
						(cases* 'anr
							'(orld (Lsyl lfzOnOp (Lsyl lfvSeeOp anr)))
							(open 'anr
								(list '(b k)
									(cases* `(Lsyl lfvFit (iand ,(fst (snd 'anr)) ,(fst (snd (at 4 1)))))
										`(orld (Lsyl lfzOnTakes ,(ex '(n k b) `(iand ,(fst (at 2 1)) anr))))
										(cases* 'anr
											(open '(La1i (ax_mp mEqId (!! lfvToSome t)))
												(list '(t) `(orrd ,(ex '(t) `(Lsyl lfvDoesIn (iand (mpbid (Lsyl lfvIsC ,(at 2 1)) ,(fst (at 4 1))) (iand ,(fst (snd (at 7 1))) anr)))))))
											`(orld (Lsyl lfzOnText (Lsyl lfvSeeText (iand ,(fst (at 3 1)) anr)))))))))))))	))
