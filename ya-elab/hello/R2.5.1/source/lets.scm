# Transpiled from R2.5.1/source/lets.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 source lets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.5.1 source rawFixtures) F) R2.5.1/source/rawFixtures:)
		(only (hello R2.3.2 yair slots) pj pjL))
	(export F lets_arg)
	(begin
		(define F (unit "R2.5.1/source/lets.mm1"))
		(import-unit F R2.5.1/source/rawFixtures:F)
		(def F lets_bind ((N L class) (bound v set) (K (wff v))) wff #"E. v (wNum word_V N L v /\ K)")
		(theorem F pub lets_const ((N L class) (o set) (bound v set) (K (wff v)))
			#"E. v wNum word_V N L v -> (yConst word_V N L o v K <-> lets_bind N L v K)"
			'(ibid (eord (La1i anr) (exp @ sylc absurd anrl (iand (La1i tru) anl)))
				(La1i @ orld @ iand (La1i tru) Lid)))
		(def F lets_hello ((s h o tr set) (B R D class) (dummy b n t x z set)) wff
			#"lets_bind c64 cz z (lets_bind c64 img_12 n (lets_bind c1 cz b (src_write s h z n tr B R D x t (src_exit o b t))))")
		(def F lets_two ((s h o tr set) (B R D C S F class) (dummy f k n q t u x y z set)) wff
			#"lets_bind c64 img_5 f (lets_bind c64 img_5 n (src_write s h f n tr B R D x t (lets_bind c64 cz z (lets_bind c64 img_5 k (src_write s h z k t C S F y q (lets_bind c1 c1 u (src_exit o u q)))))))")
		(theorem F lets_reduce
			((bound v set) (G Q wff) (N L class) (K (wff v)) (h #"E. v wNum word_V N L v")
				(c #"(G /\ wNum word_V N L v) -> (K <-> Q)"))
			#"G -> (lets_bind N L v K <-> Q)"
			'(ibid (!! opsElim v @ exp @ mpbid (Lsyl c (iand anl anrl)) anrr)
				(exp @ mpi h @ !! eximd v @ exp @ iand anr (mpbird (Lsyl c (iand anll anr)) anlr))))
		(theorem F lets_wordEx ((bound v set) (L class) (n #"pNat L") (h #"paLT L word_mod64"))
			#"E. v wNum word_V c64 L v"
			'(!! eximi v (sylibr word_Num64 @ iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i h))) anr) n))
		(theorem F lets_bitEx ((bound v set) (L class) (n #"pNat L") (h #"paLT L word_mod1"))
			#"E. v wNum word_V c1 L v"
			'(!! eximi v (sylibr word_Num1 @ iand (iand anl (mpbird (Lsyl word_ltCongL anr) (La1i h))) anr) n))
		(theorem F lets_wide ((L class) (n #"pNat L") (h #"paLT L word_mod8")) #"paLT L word_mod64"
			'(ordTrans n h word_bound256w64))
		(theorem F lets_value
			((G wff) (v t set) (N L class) (val #"wNum word_V N L v -> v = L") (w #"G -> wNum word_V N L v")
				(e #"G -> t = L"))
			#"G -> v =s t"
			'(Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl val w) (opsSym e)))
		(theorem F lets_x ((o u v set)) #"u =s v -> (yX o u <-> yX o v)"
			(fresh '(!! exeqd w @ aneq2d @ !! exeqd t @ aneq1d @ bitrd upInL upInR)))
		(theorem F lets_exit ((o u v t set)) #"u =s v -> (src_exit o u t <-> src_exit o v t)"
			'(aneq2d @ oreqd (oreqd (aneqd wNumCong lets_x) (aneqd wNumCong lets_x))
				(aneq1d @ aneqd (noteqd wNumCong) (noteqd wNumCong))))
		(theorem F lets_read ((m a b i v set)) #"a =s b -> (sys_read m a i v <-> sys_read m b i v)"
			(fresh '(!! exeqd q @ aneq1d @ aneq1d @ Lsyl Teqeq1 @ Lsyl Taddeq1 (bi2i mSetEq))))
		(theorem F lets_req ((G wff) (s h a b n k set) (B class) (p #"G -> a =s b") (q #"G -> n =s k"))
			#"G -> (sys_request s h a n B <-> sys_request s h b k B)"
			(fresh
				'(aneqd
					(aneqd (aneqd (Lsyl word_belowCong p) (Lsyl word_belowCong q))
						(Lsyl sys_seqLen (word_asClass q))) @ !! exeqd m @ aneq2d @ !! aleqd i @ !! aleqd v @
					imeq2d @ Lsyl lets_read p)))
		(theorem F lets_resp ((B N M R D class)) #"N = M -> (sys_response B N R D <-> sys_response B M R D)"
			'(aneqd (aneqd sys_seqLen (aneqd bNatCong word_ltCongL))
				(oreq1d @ aneq1d @ aneq2d @ oreqd bEq2 ordLtCongR)))
		(theorem F lets_write
			((bound x t set) (G wff) (s h a b n k tr set) (B R D class) (K J (wff x t)) (p #"G -> a =s b")
				(q #"G -> n =s k") (c #"G -> (K <-> J)"))
			#"G -> (src_write s h a n tr B R D x t K <-> src_write s h b k tr B R D x t J)"
			(fresh
				'(!! exeqd e @ !! exeqd x @ !! exeqd t @ aneqd
					(aneq1d @ aneq1d @ aneq1d @ aneq1d @ aneqd (lets_req p q)
						(Lsyl lets_resp (word_asClass q))) c)))
		(define (lets_arg bits slot depth ext)
			(list 'lets_value (list 'sylbi (if (= bits 1) 'word_Num1 'word_Num64) 'anr) (pj slot)
				(list 'Lsyl ext (pjL depth))))
		(theorem F pub lets_helloEval ((s h z n o tr set) (B R D class))
			#"(z = mz /\ n = img_12) -> (lets_hello s h o tr B R D <-> raw_hello s h z n o tr B R D)"
			(fresh
				`(!! lets_reduce a (!! lets_wordEx a word_tag0Nat word_m64Positive) @ !! lets_reduce k
					(!! lets_wordEx k imgNat12 (lets_wide imgNat12 imgLt12)) @ !! lets_reduce v
					(!! lets_bitEx v word_tag0Nat word_bound0w1) @ !! lets_write x t ,(lets_arg 64 2 3 'anl)
					,(lets_arg 64 1 3 'anr) @ Lsyl lets_exit ,(lets_arg 1 0 3 'anl))))
		(theorem F pub lets_twoEval ((s h z f u o tr set) (B R D C S F class))
			#"(z = mz /\ f = img_5 /\ u = c1) -> (lets_two s h o tr B R D C S F <-> raw_two s h z f u o tr B R D C S F)"
			(fresh
				`(!! lets_reduce a (!! lets_wordEx a imgNat5 (lets_wide imgNat5 imgLt5)) @ !! lets_reduce n
					(!! lets_wordEx n imgNat5 (lets_wide imgNat5 imgLt5)) @ !! lets_write x t
					,(lets_arg 64 1 2 'anlr) ,(lets_arg 64 0 2 'anlr) @ !! lets_reduce j
					(!! lets_wordEx j word_tag0Nat word_m64Positive) @ !! lets_reduce k
					(!! lets_wordEx k imgNat5 (lets_wide imgNat5 imgLt5)) @ !! lets_write y q
					,(lets_arg 64 1 4 'anll) ,(lets_arg 64 0 4 'anlr) @ !! lets_reduce v
					(!! lets_bitEx v word_tag1Nat word_bound1w1) @ Lsyl lets_exit ,(lets_arg 1 0 5 'anr))))))
