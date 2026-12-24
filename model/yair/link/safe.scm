(define-library (model yair link safe)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(model yair link tac)
		(prefix (only (model linux io-history) F) model/linux/io-history:))
	(export F)
	(begin
		(define F (unit "model/yair/link/safe"))
		(import-unit F model/linux/io-history:F)

		# Chains from their start
		(def F local ylH ((x set) (R class) (dummy y t set)) class #"{y | y = x \/ E. t (iterEdge x t R /\ io_chain t R y)}")
		(theorem F ylHAt ((x y set) (R class) (bound t set)) #"y ec. ylH x R <-> y = x \/ E. t (iterEdge x t R /\ io_chain t R y)"
			'(!! mBeta u @ oreqd (Lsyl Teqeq1 (bi2i mSetEq)) (!! exeqd t @ aneq2d ioRC)))
		(theorem F ylHS ((G wff) (x v w set) (R class)) #"(G /\ v ec. ylH x R) /\ iterEdge v w R -> w ec. ylH x R"
			`(Lsyl (bi2i (!! ylHAt t))
				(Lmpd (Lsyl (bi1i (!! ylHAt t)) (Lsyl anr anl)) @ eord
					(exp @ orrd
						,(put-as 't 'xSetS
							`(iand (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) ,(at 2 1))) (mpbird (Lsyl edgeR (Lsyl (bi1i mSetEq) anr)) ,(snd (up 2))))
								(Lsyl ioR0 (opsSym anr)))))
					(exp @ orrd @ Lmpd anr @ Lsyl (!! eximd t @ exp @ iand ,(fst 'anr) (Lsyl ioRS (iand ,(snd 'anr) anl))) (Lsyl anr anl)))))
		(theorem F ylHead ((x y set) (R class) (bound t set)) #"io_chain x R y -> y = x \/ E. t (iterEdge x t R /\ io_chain t R y)"
			'(Lsyl (bi1i (!! ylHAt t)) @ Lsyl (!! ioInd v w ylHS) @ iand (iand (La1i tru) (Lsyl (bi2i (!! ylHAt t)) (La1i (orl mEqId)))) Lid))
		(def F local ylT ((x set) (R class) (dummy y set)) class #"{y | io_chain x R y}")
		(theorem F ylTAt ((x y set) (R class)) #"y ec. ylT x R <-> io_chain x R y" '(!! mBeta u ioRC))
		(theorem F ylTS ((G wff) (x v w set) (R class)) #"(G /\ v ec. ylT x R) /\ iterEdge v w R -> w ec. ylT x R"
			'(Lsyl (bi2i ylTAt) @ Lsyl ioRS @ iand (Lsyl (bi1i ylTAt) (Lsyl anr anl)) anr))
		(theorem F ylCons ((x t y set) (R class)) #"iterEdge x t R /\ io_chain t R y -> io_chain x R y"
			'(Lsyl (bi1i ylTAt) @ Lsyl (!! ioInd v w ylTS) @
				iand (iand (La1i tru) (Lsyl (bi2i ylTAt) (Lsyl ioRS (iand (Lsyl ioR0 (La1i mEqId)) anl)))) anr))
		(theorem F ylChainL ((x a y set) (R class)) #"x =s a -> (io_chain x R y <-> io_chain a R y)" '(!! exeqd n foldInit))

		(def F yl_next ((S class) (dummy s t e set)) class #"relationClass s t (E. e pr s (pr e t) e. S)")
		(def F yl_safe ((I S class) (dummy a s set)) wff #"A. a A. s (a ec. I -> io_chain a (yl_next S) s -> ~ run_ub S s)")
		(def F yl_off ((R C class) (dummy x y set)) class #"relationClass x y (iterEdge x y R /\ ~ x ec. C)")
		(def F yl_ok ((S C class) (s set) (dummy t set)) wff #"A. t (io_chain s (yl_off (yl_next S) C) t -> t ec. C \/ ~ run_ub S t)")
		(def F yl_go ((S C class) (s set) (dummy e t set)) wff #"~ run_ub S s /\ A. e A. t (pr s (pr e t) e. S -> yl_ok S C t)")

		(theorem F ylElL ((A B C class)) #"A = B -> (A e. C <-> B e. C)" '(ibid xElL (Lsyl xElL (opsSym Lid))))
		(theorem F ylMem ((A C class) (a set)) #"a = A /\ A e. C -> a ec. C"
			(uses '(x) '(Lsyl (bi1i (!! df_clel x)) anr)
				`(mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) ,(to (fst (up 1)) (fst 'anr)))) ,(snd 'anr))))
		(theorem F ylNextAt ((S class) (v w set) (bound e set)) #"iterEdge v w (yl_next S) <-> E. e pr v (pr e w) e. S"
			`(!! relationAt s t @ exp @ !! exeqd e @ Lsyl ylElL ,(cong2 (eqs 'anl) `(Lsyl xEq2 ,(eqs 'anr)))))
		(theorem F ylOffAt ((R C class) (v w set)) #"iterEdge v w (yl_off R C) <-> iterEdge v w R /\ ~ v ec. C"
			'(!! relationAt x y @ exp @ aneqd (bitrd (Lsyl edgeL anl) (Lsyl edgeR anr)) (noteqd (Lsyl xClel anl))))
		(theorem F ylOkAt ((S C class) (s set) (bound t set))
			#"yl_ok S C s <-> A. t (io_chain s (yl_off (yl_next S) C) t -> t ec. C \/ ~ run_ub S t)"
			'(ibii Lid Lid))
		(theorem F ylGoAt ((S C class) (s set) (bound e t set))
			#"yl_go S C s <-> ~ run_ub S s /\ A. e A. t (pr s (pr e t) e. S -> yl_ok S C t)"
			'(ibii Lid Lid))
		(theorem F ylSafeAt ((I S class) (bound a s set))
			#"yl_safe I S <-> A. a A. s (a ec. I -> io_chain a (yl_next S) s -> ~ run_ub S s)"
			'(ibii Lid Lid))
		(theorem F ylUbC ((S class) (a b set)) #"a = b -> (run_ub S a <-> run_ub S b)"
			'(aneqd (noteqd Teqeq1) (noteqd (!! exeqd p (Lsyl ylElL xEq1)))))

		(theorem F ylOkC ((S C class) (a b set)) #"a =s b -> (yl_ok S C a <-> yl_ok S C b)"
			'(!! aleqd t @ imeq1d ylChainL))
		(theorem F ylGoE ((S C class) (s e w set)) #"yl_go S C s -> pr s (pr e w) e. S -> yl_ok S C w"
			`(Lsyl (!! get b (bi1d (imeqd (Lsyl ylElL (Lsyl xEq2 (Lsyl xEq2 (bi2i mSetEq)))) ylOkC)))
				(Lsyl (!! get a (bi1d (!! aleqd b (imeq1d (Lsyl ylElL (Lsyl xEq2 (Lsyl xEq1 (bi2i mSetEq))))))))
					,(snd '(bi1i (!! ylGoAt a b))))))

		# The rule for the states that a run reaches, 1 at a time
		(theorem F pub yl_okIn ((S C class) (s set)) #"s ec. C -> yl_ok S C s"
			`(Lsyl (bi2i (!! ylOkAt t)) @ !! iald t @ exp @ orld
				,(split-ex '(Lsyl (!! ylHead w) anr)
					`(mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) ,(up 2))
					'(w) `(sylc absurd ,(snd `(Lsyl (bi1i ylOffAt) ,(fst 'anr))) ,(up 2)))))
		(theorem F pub yl_okStep ((S C class) (s set)) #"yl_go S C s -> yl_ok S C s"
			`(Lsyl (bi2i (!! ylOkAt t)) @ !! iald t @ exp
				,(split-ex '(Lsyl (!! ylHead w) anr)
					`(orrd (mpbird (noteqd (Lsyl ylUbC anr)) ,(fst `(Lsyl (bi1i (!! ylGoAt e u)) ,(up 2)))))
					'(w) (uses '(e) `(Lsyl (bi1i (!! ylNextAt e)) ,(fst `(Lsyl (bi1i ylOffAt) ,(fst 'anr))))
						`(Lmpd ,(snd (at 2 1))
							(Lsyl (!! eal t) (Lsyl (bi1i (!! ylOkAt t)) (sylc ylGoE ,(up 3) anr))))))))
		(def F local ylK ((S C class) (dummy v set)) class #"{v | yl_ok S C v}")
		(theorem F ylKAt ((S C class) (v set)) #"v ec. ylK S C <-> yl_ok S C v" '(!! mBeta u ylOkC))
		(theorem F ylGoC ((S C class) (a b set)) #"a =s b -> (yl_go S C a <-> yl_go S C b)"
			'(aneqd (noteqd (Lsyl ylUbC (bi2i mSetEq))) (!! aleqd e @ !! aleqd t @ imeq1d @ Lsyl ylElL @ Lsyl xEq1 (bi2i mSetEq))))
		(theorem F ylRule ((S C class) (v set) (bound s set)) #"A. s (s ec. C -> yl_go S C s) -> v ec. C -> yl_go S C v"
			'(!! get s (bi1d (imeqd xClel ylGoC))))
		(theorem F ylKS ((S C class) (v w set) (bound s set))
			#"(A. s (s ec. C -> yl_go S C s) /\ v ec. ylK S C) /\ iterEdge v w (yl_next S) -> w ec. ylK S C"
			`(Lsyl (bi2i ylKAt)
				,(split '(La1i em)
					(uses '(e) '(Lsyl (bi1i (!! ylNextAt e)) (Lsyl anr anl))
						`(Lmpd anr (Lsyl ylGoE (sylc ylRule ,(fst (fst (up 2))) ,(at 2 1)))))
					`(Lsyl (bi2i (!! ylOkAt t)) @ !! iald t @ exp @
						Lmpd (Lsyl ylCons (iand (Lsyl (bi2i ylOffAt) (iand ,(snd (up 2)) ,(at 2 1))) anr))
							(Lsyl (!! eal t) (Lsyl (bi1i (!! ylOkAt t)) (Lsyl (bi1i ylKAt) ,(snd (fst (up 2))))))))))
		(theorem F ylOkNow ((S C class) (s set)) #"yl_ok S C s -> s ec. C \/ ~ run_ub S s"
			`(Lmpd (Lsyl ioR0 (La1i mEqId))
				(Lsyl (!! get t (bi1d (imeqd ioRC (oreqd xClel (noteqd (Lsyl ylUbC (bi2i mSetEq))))))) (bi1i (!! ylOkAt t)))))
		(theorem F ylInitOk ((I S C class) (a set) (bound s set)) #"A. s (s ec. I -> yl_ok S C s) -> a ec. I -> yl_ok S C a"
			'(!! get s (bi1d (imeqd xClel ylOkC))))
		(theorem F pub yl_blocks ((I S C class) (bound s set))
			#"A. s (s ec. I -> yl_ok S C s) -> A. s (s ec. C -> yl_go S C s) -> yl_safe I S"
			`(exp @ Lsyl (bi2i (!! ylSafeAt a t)) @ !! iald a @ !! iald t @ exp @ exp
				,(note
					'(Lsyl (bi1i ylKAt) @ Lsyl (!! ioInd v w (!! ylKS s)) @ iand
						(iand (Lsyl anlr anl) (Lsyl (bi2i ylKAt) (sylc ylInitOk (Lsyl anll anl) (Lsyl anr anl)))) anr)
					(split '(Lsyl ylOkNow anr)
						`(anld (Lsyl (bi1i (!! ylGoAt e u)) (sylc ylRule ,(snd (fst (fst (up 2)))) anr)))
						'anr))))))
