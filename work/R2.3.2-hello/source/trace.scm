# Transpiled once from R2.3.2-hello/source/trace.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello source trace)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2 yair progress) F) R2.3.2/yair/progress:)
		(prefix (only (R2.3.2-hello stage R2.4.1 sys write) F) R2.3.2-hello/stage/R2.4.1/sys/write:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/source/trace"))
		(import-unit F R2.3.2/yair/progress:F)
		(import-unit F R2.3.2-hello/stage/R2.4.1/sys/write:F)
		(def F src_silent ((tr set) (P wff)) wff #"zEmpty tr /\ P")
		(theorem F pub src_erase ((bound tr set) (P wff)) #"E. tr src_silent tr P <-> P"
			'(ibii (!! eex tr anr) (mpi emptySet @ !! eximd tr @ exp @ iand anr anl)))
		(def F src_exit ((o bit tr set)) wff #"src_silent tr (yExit word_V o bit)")
		(theorem F pub src_exitIntro ((o bit tr set)) #"zEmpty tr -> yExit word_V o bit -> src_exit o bit tr"
			'ian)
		(theorem F pub src_exitProgress ((bound o tr set) (bit set)) #"E. o E. tr src_exit o bit tr"
			'(eximi (!! bi2i (!! src_erase tr)) progress_exit))
		(theorem F pub src_exitSafe ((o bit tr set) (Pc D Ct class))
			#"wNum word_V c1 c1 bit \/ wNum word_V c1 cz bit -> src_exit o bit tr -> yGood Pc D Ct o"
			'(exp @ sylc wpExit anl anrr))
		(def F src_write ((s h a n tr set) (B R D class) (bound x t set) (K (wff x t)) (dummy e set)) wff
			#"E. e E. x E. t (sys_write1 s h a n s B R D e /\ x = R /\ zOp e t tr /\ K)")
		(theorem F pub src_writeIntro ((s h a n tr set) (B R D class) (bound e x t set) (K (wff x t)))
			#"sys_write1 s h a n s B R D e -> x = R -> zOp e t tr -> K -> src_write s h a n tr B R D x t K"
			'(exp @ exp @ exp @ Lsyl (!! iex e) @ Lsyl (!! iex x) (!! iex t)))
		(theorem F pub src_writeElim
			((s h a n tr set) (B R D class) (bound e x t set) (K (wff x t)) (P wff)
				(hs #"sys_write1 s h a n s B R D e /\ x = R /\ zOp e t tr /\ K -> P"))
			#"src_write s h a n tr B R D x t K -> P"
			'(!! eex e @ !! eex x @ !! eex t hs))
		(theorem F pub src_writeExists ((s h a n set) (B R D class) (bound tr x t set) (K (wff x t)))
			#"sys_request s h a n B -> sys_response B n R D -> x = R -> K -> E. tr src_write s h a n tr B R D x t K"
			(fresh
				'(exp @ exp @ exp @ !! opsUse e (sylc sys_returning an3l anllr) @ mpi
					(!! orderedPairExists tr) @ !! eximd tr @ exp @ Lsyl
					(imp @ imp @ imp @ !! src_writeIntro e x t) @ iand
					(iand (iand anlr (anwl @ anwl anlr)) anr) (anwl anlr))))
		(theorem F src_ignoreCons ((s h a n tr set) (B R D class) (bound e x t set) (K (wff t)))
			#"sys_write1 s h a n s B R D e -> zOp e t tr -> K -> E. x x = R -> src_write s h a n tr B R D x t K"
			'(exp @ exp @ syl6 (!! iex e) @ !! eximd x @ exp @ Lsyl (!! iex t) @ iand
				(iand (iand an3l anr) anllr) anlr))
		(theorem F pub src_ignoreProgress ((s h a n set) (B R D class) (bound tr x t set) (K (wff t)))
			#"sys_request s h a n B -> sys_response B n R D -> K -> E. tr src_write s h a n tr B R D x t K"
			(fresh
				'(exp @ exp @ !! opsUse e (sylc sys_returning anll anlr) @ mpi (!! orderedPairExists tr) @ !!
					eximd tr @ exp @ Lsyl (imp @ imp @ imp @ !! src_ignoreCons e x t) @ iand
					(iand (iand anlr anr) anllr)
					(Lsyl (!! eximi x anr) @ Lsyl sys_resultNat (anwl @ anwl anlr)))))
		(theorem F pub src_writeSafe
			((s h a n tr o set) (B R D Pc Ct C class) (bound x t set) (K (wff x t))
				(hk #"x = R -> K -> yGood Pc C Ct o"))
			#"src_write s h a n tr B R D x t K -> yGood Pc C Ct o"
			(fresh '(!! src_writeElim e x t @ sylc hk anllr anr)))))
