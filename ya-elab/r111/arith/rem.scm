# Transpiled from arith/rem.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (r111 arith rem)
	(import (owl toplevel)
		(core file)
		(core mm1))
	(export F)
	(begin
		(define F (unit "arith/rem.mm1"))
		(frozen F "out/frozen/r111-graph.mmu" "../work/R0.2c/word/graph.mm0")
		(set-option F extra-args refine-extra-args)
		(frozen F "out/frozen/r111-ring.mmu" "../work/R0.2c/transport/ring.mm0")
		(set-option F extra-args refine-extra-args)
		(def F word_below ((M class) (x set)) wff #"finiteNat x /\ paLT x M")
		(def F word_addAt ((M class) (a b c set)) wff
			#"word_below M a /\ word_below M b /\ word_below M c /\ paRem (pAdd a b) M c")
		(def F word_subAt ((M class) (a b c set)) wff #"word_addAt M b c a")
		(def F local word_split ((A class) (dummy k set)) wff #"A = mz \/ E. k (finiteNat k /\ A = ms k)")
		(theorem F word_splitCong ((A B class)) #"A = B -> (word_split A <-> word_split B)"
			(fresh '(oreqd Teqeq1 @ !! exeqd k @ aneq2d Teqeq1)))
		(theorem F word_splitSucc ((A class)) #"pNat A -> word_split (ms A)"
			(fresh '(!! eex k @ orrd @ Lsyl (!! iex k) @ iand anl (opsSym (Tsuceqd anr)))))
		(theorem F word_splitNat ((A class)) #"pNat A -> word_split A"
			(fresh
				'(!! interpInd x y word_splitCong word_splitCong word_splitCong word_splitCong (orl mEqId)
					(a1d word_splitSucc))))
		(def F local word_hasRem ((T M class) (dummy r set)) wff #"E. r (finiteNat r /\ paRem T M r)")
		(theorem F word_ltCongL ((A B M class)) #"A = B -> (paLT A M <-> paLT B M)"
			(fresh '(!! exeqd d @ aneq2d @ Teqeq1d @ Lsyl Taddeq1 Tsuceq)))
		(theorem F word_remCongR ((T M A B class)) #"A = B -> (paRem T M A <-> paRem T M B)"
			(fresh '(aneqd word_ltCongL @ !! exeqd q @ aneq2d @ Teqeq1d Taddeq2)))
		(theorem F word_remCongT ((T U M R class)) #"T = U -> (paRem T M R <-> paRem U M R)"
			(fresh '(aneq2d @ !! exeqd q @ aneq2d Teqeq2)))
		(theorem F word_hasCong ((T U M class)) #"T = U -> (word_hasRem T M <-> word_hasRem U M)"
			(fresh '(!! exeqd r @ aneq2d word_remCongT)))
		(theorem F word_quoI ((G wff) (T M R Q class) (n #"G -> pNat Q") (e #"G -> pAdd (pMul Q M) R = T"))
			#"G -> paQuo T M R"
			(fresh
				'(!! opsUseNat q n @ Lsyl (!! iex q) @ iand anrl @ mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 anrr))
					(anwl e))))
		(theorem F word_ltI ((G wff) (A B D class) (n #"G -> pNat D") (e #"G -> pAdd (ms A) D = B"))
			#"G -> paLT A B"
			(fresh '(!! opsUseNat d n @ Lsyl (!! iex d) @ iand anrl @ mEqTrd (Lsyl Taddeq2 anrr) (anwl e))))
		(theorem F word_hasI
			((G wff) (T M R Q class) (nr #"G -> pNat R") (nq #"G -> pNat Q") (lt #"G -> paLT R M")
				(eq #"G -> pAdd (pMul Q M) R = T"))
			#"G -> word_hasRem T M"
			(fresh
				'(!! opsUseNat r nr @ Lsyl (!! iex r) @ iand anrl @ mpbird (Lsyl word_remCongR anrr)
					(anwl (iand lt (word_quoI nq eq))))))
		(theorem F word_remBase ((G wff) (M class) (nm #"G -> pNat M") (lt #"G -> paLT mz M"))
			#"G -> word_hasRem mz M"
			'(word_hasI (La1i pZeroNat) (La1i pZeroNat) lt @ mEqTrd (Lsyl Taddeq1 (Dmul01 nm))
				(La1i (pAdd0 pZeroNat))))
		(theorem F word_wrapStep
			((G wff) (T M R Q class) (nm #"G -> pNat M") (nr #"G -> pNat R") (nq #"G -> pNat Q")
				(lt #"G -> paLT mz M") (gap #"G -> M = ms R") (eq #"G -> pAdd (pMul Q M) R = T"))
			#"G -> word_hasRem (ms T) M"
			'(word_hasI (La1i pZeroNat) (Lsyl pSuccNat nq) lt @ mEqTrd
				(Dadd02 (sylc pMulNat (Lsyl pSuccNat nq) nm)) @ mEqTrd (DmulS1 nq nm) @ mEqTrd
				(Lsyl Taddeq2 gap) @ mEqTrd (DaddS2 (sylc pMulNat nq nm) nr) (Tsuceqd eq)))
		(theorem F word_normalStep
			((G wff) (T M R Q K class) (nm #"G -> pNat M") (nr #"G -> pNat R") (nq #"G -> pNat Q")
				(nk #"G -> pNat K") (gap #"G -> pAdd (ms R) (ms K) = M") (eq #"G -> pAdd (pMul Q M) R = T"))
			#"G -> word_hasRem (ms T) M"
			'(word_hasI (Lsyl pSuccNat nr) nq (word_ltI nk (mEqTrd (DaddSass (Lsyl pSuccNat nr) nk) gap)) @
				mEqTrd (DaddS2 (sylc pMulNat nq nm) nr) (Tsuceqd eq)))
		(theorem F word_remCases
			((G wff) (T M R Q D class) (nm #"G -> pNat M") (nr #"G -> pNat R") (nq #"G -> pNat Q")
				(nd #"G -> pNat D") (lt #"G -> paLT mz M") (gap #"G -> pAdd (ms R) D = M")
				(eq #"G -> pAdd (pMul Q M) R = T"))
			#"G -> word_hasRem (ms T) M"
			(fresh
				'(Lmpd (Lsyl word_splitNat nd) @ eord
					(exp @ word_wrapStep (anwl nm) (anwl nr) (anwl nq) (anwl lt)
						(mEqTrd (opsSym (anwl gap))
							(mEqTrd (Lsyl Taddeq2 anr) (Dadd02 (Lsyl pSuccNat (anwl nr))))) (anwl eq)) @ !!
					opsElim k @ exp @ word_normalStep (anwl nm) (anwl nr) (anwl nq) (Lsyl indNatCv anrl)
					(mEqTrd (Lsyl Taddeq2 (opsSym anrr)) (anwl gap)) (anwl eq))))
		(theorem F word_remStep
			((G wff) (T M class) (nm #"G -> pNat M") (lt #"G -> paLT mz M") (old #"G -> word_hasRem T M"))
			#"G -> word_hasRem (ms T) M"
			(fresh
				'(!! opsUse r old @ !! opsUse d (Lsyl anl anrr) @ !! opsUse q (anwl (Lsyl anr anrr)) @
					word_remCases (anw3l nm) (anwll (Lsyl indNatCv anrl)) (Lsyl indNatCv anrl)
					(anwl (Lsyl indNatCv anrl)) (anw3l lt) (anwl anrr) anrr)))
		(theorem F pub word_remTotal ((T M class) (bound r set))
			#"pNat M -> paLT mz M -> pNat T -> E. r (finiteNat r /\ paRem T M r)"
			(fresh
				'(exp @ !! interpIndD x y word_hasCong word_hasCong word_hasCong word_hasCong
					(word_remBase anl anr) (exp @ word_remStep an3l anllr anr))))
		(theorem F word_addTotalD
			((G wff) (M class) (a b set) (bound c set) (nm #"G -> pNat M") (lt #"G -> paLT mz M")
				(aW #"G -> word_below M a") (bW #"G -> word_below M b"))
			#"G -> E. c word_addAt M a b c"
			'(Lmpd
				(Lmpd (sylc pAddNat (Lsyl indNatCv (Lsyl anl aW)) (Lsyl indNatCv (Lsyl anl bW)))
					(sylc word_remTotal nm lt)) @ !! eximd c @ exp @ iand
				(iand (iand (anwl aW) (anwl bW)) (iand anrl (Lsyl anl anrr))) anrr))
		(theorem F pub word_addTotal ((M class) (a b set) (bound c set))
			#"pNat M -> paLT mz M -> word_below M a -> word_below M b -> E. c word_addAt M a b c"
			'(exp @ exp @ exp @ word_addTotalD an3l anllr anlr anr))
		(def F local word_le ((A B class) (dummy k set)) wff #"E. k (finiteNat k /\ pAdd A k = B)")
		(theorem F word_leI ((G wff) (A B K class) (n #"G -> pNat K") (e #"G -> pAdd A K = B"))
			#"G -> word_le A B"
			(fresh '(!! opsUseNat k n @ Lsyl (!! iex k) @ iand anrl (mEqTrd (Lsyl Taddeq2 anrr) (anwl e)))))
		(theorem F word_cmpCong ((A B C class))
			#"B = C -> ((word_le B A \/ paLT A B) <-> (word_le C A \/ paLT A C))"
			(fresh '(oreqd (!! exeqd k @ aneq2d @ Teqeq1d Taddeq1) (!! exeqd k @ aneq2d Teqeq2))))
		(theorem F word_cmpZero ((G wff) (A class) (na #"G -> pNat A")) #"G -> (word_le mz A \/ paLT A mz)"
			'(orld @ word_leI na (Dadd01 na)))
		(theorem F word_cmpLtStep ((G wff) (A B class) (na #"G -> pNat A") (lt #"G -> paLT A B"))
			#"G -> paLT A (ms B)"
			(fresh
				'(!! opsUse k lt @ word_ltI (Lsyl pSuccNat (Lsyl indNatCv anrl)) @ mEqTrd
					(DaddS2 (Lsyl pSuccNat (anwl na)) (Lsyl indNatCv anrl)) (Tsuceqd anrr))))
		(theorem F word_cmpLeStep
			((G wff) (A B K class) (na #"G -> pNat A") (nb #"G -> pNat B") (nk #"G -> pNat K")
				(e #"G -> pAdd B K = A"))
			#"G -> (word_le (ms B) A \/ paLT A (ms B))"
			(fresh
				'(Lmpd (Lsyl word_splitNat nk) @ eord
					(exp @ orrd @ word_ltI (La1i pZeroNat) @ mEqTrd (Dadd02 (Lsyl pSuccNat (anwl na))) @
						Tsuceqd @ mEqTrd (opsSym (anwl e)) (mEqTrd (Lsyl Taddeq2 anr) (Dadd02 (anwl nb)))) @
					!! opsElim k @ exp @ orld @ word_leI (Lsyl indNatCv anrl) @ mEqTrd
					(DaddSass (anwl nb) (Lsyl indNatCv anrl)) @ mEqTrd (Lsyl Taddeq2 (opsSym anrr)) (anwl e))))
		(theorem F word_cmpStep
			((G wff) (A B class) (na #"G -> pNat A") (nb #"G -> pNat B")
				(old #"G -> (word_le B A \/ paLT A B)"))
			#"G -> (word_le (ms B) A \/ paLT A (ms B))"
			(fresh
				'(Lmpd old @ eord
					(!! opsElim k @ exp @ word_cmpLeStep (anwl na) (anwl nb) (Lsyl indNatCv anrl) anrr)
					(exp @ orrd @ word_cmpLtStep (anwl na) anr))))
		(theorem F word_compare ((A B class)) #"pNat A -> pNat B -> (word_le B A \/ paLT A B)"
			(fresh
				'(!! interpIndD x y word_cmpCong word_cmpCong word_cmpCong word_cmpCong (word_cmpZero Lid)
					(exp @ word_cmpStep anll anlr anr))))
		(theorem F word_belowNat ((G wff) (M class) (a set) (w #"G -> word_below M a")) #"G -> pNat a"
			'(Lsyl indNatCv (Lsyl anl w)))
		(theorem F word_subPick
			((G wff) (M C Q class) (a b set) (bound c set) (aw #"G -> word_below M a")
				(bw #"G -> word_below M b") (nc #"G -> pNat C") (lc #"G -> paLT C M") (nq #"G -> pNat Q")
				(e #"G -> pAdd (pMul Q M) a = pAdd b C"))
			#"G -> E. c word_subAt M a b c"
			'(Lmpd nc @ !! eximd c @ exp @ iand
				(iand (iand (anwl bw) (iand anrl (mpbird (Lsyl word_ltCongL anrr) (anwl lc)))) (anwl aw))
				(iand (anwl (Lsyl anr aw))
					(word_quoI (anwl nq) (mEqTrd (anwl e) (Lsyl Taddeq2 (opsSym anrr)))))))
		(theorem F word_leBound
			((G wff) (M A B K D class) (nb #"G -> pNat B") (nk #"G -> pNat K") (nd #"G -> pNat D")
				(sum #"G -> pAdd B K = A") (gap #"G -> pAdd (ms A) D = M"))
			#"G -> paLT K M"
			'(word_ltI (sylc pAddNat nb nd) @ mEqTrd (opsSym (Daddass (Lsyl pSuccNat nk) nb nd)) @ mEqTrd
				(Lsyl Taddeq1 (mEqTrd (DaddS1 nk nb) (Tsuceqd (mEqTrd (Daddcom nk nb) sum)))) gap))
		(theorem F word_subLe
			((G wff) (M K D class) (a b set) (bound c set) (nm #"G -> pNat M") (aw #"G -> word_below M a")
				(bw #"G -> word_below M b") (nk #"G -> pNat K") (nd #"G -> pNat D") (sum #"G -> pAdd b K = a")
				(gap #"G -> pAdd (ms a) D = M"))
			#"G -> E. c word_subAt M a b c"
			'(word_subPick aw bw nk (word_leBound (word_belowNat bw) nk nd sum gap) (La1i pZeroNat) @ mEqTrd
				(Lsyl Taddeq1 (Dmul01 nm)) @ mEqTrd (Dadd01 (word_belowNat aw)) (opsSym sum)))
		(theorem F word_ltBound
			((G wff) (A B K D M class) (na #"G -> pNat A") (nb #"G -> pNat B") (nk #"G -> pNat K")
				(nd #"G -> pNat D") (sum #"G -> pAdd A K = B") (gap #"G -> pAdd (ms B) D = M"))
			#"G -> paLT (pAdd A D) M"
			'(word_ltI nk @ mEqTrd (DaddS1 (sylc pAddNat na nd) nk) @ mEqTrd
				(Tsuceqd (mEqTrd (Daddrass na nd nk) (Lsyl Taddeq1 sum))) @ mEqTrd (opsSym (DaddS1 nb nd)) gap))
		(theorem F word_subLtEq
			((G wff) (M A B D class) (na #"G -> pNat A") (nb #"G -> pNat B") (nd #"G -> pNat D")
				(gap #"G -> pAdd (ms B) D = M"))
			#"G -> pAdd M A = pAdd B (pAdd (ms A) D)"
			'(mEqTrd (Lsyl Taddeq1 (opsSym gap)) @ mEqTrd (Daddrass (Lsyl pSuccNat nb) nd na) @ mEqTrd
				(Lsyl Taddeq1 (DaddSass nb na)) (Daddass nb (Lsyl pSuccNat na) nd)))
		(theorem F word_subLt
			((G wff) (M K D class) (a b set) (bound c set) (nm #"G -> pNat M") (aw #"G -> word_below M a")
				(bw #"G -> word_below M b") (nk #"G -> pNat K") (nd #"G -> pNat D")
				(sum #"G -> pAdd (ms a) K = b") (gap #"G -> pAdd (ms b) D = M"))
			#"G -> E. c word_subAt M a b c"
			'(word_subPick aw bw (sylc pAddNat (Lsyl pSuccNat (word_belowNat aw)) nd)
				(word_ltBound (Lsyl pSuccNat (word_belowNat aw)) (word_belowNat bw) nk nd sum gap)
				(La1i (pSuccNat pZeroNat)) @ mEqTrd (Lsyl Taddeq1 (Dmul11 nm))
				(word_subLtEq (word_belowNat aw) (word_belowNat bw) nd gap)))
		(theorem F word_subTotalD
			((G wff) (M class) (a b set) (bound c set) (nm #"G -> pNat M") (aw #"G -> word_below M a")
				(bw #"G -> word_below M b"))
			#"G -> E. c word_subAt M a b c"
			(fresh
				'(Lmpd (sylc word_compare (word_belowNat aw) (word_belowNat bw)) @ eord
					(!! opsElim k @ exp @ !! opsUse d (anwl (Lsyl anr aw)) @ word_subLe (anwll nm) (anwll aw)
						(anwll bw) (anwl (Lsyl indNatCv anrl)) (Lsyl indNatCv anrl) (anwl anrr) anrr)
					(!! opsElim k @ exp @ !! opsUse d (anwl (Lsyl anr bw)) @ word_subLt (anwll nm) (anwll aw)
						(anwll bw) (anwl (Lsyl indNatCv anrl)) (Lsyl indNatCv anrl) (anwl anrr) anrr))))
		(theorem F pub word_subTotal ((M class) (a b set) (bound c set))
			#"pNat M -> word_below M a -> word_below M b -> E. c word_subAt M a b c"
			'(exp @ exp @ word_subTotalD anll anlr anr))))
