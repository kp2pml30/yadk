# Transpiled once from R2.5.1/quote/progress.mm1 at 484fc8db0e75; this is the source
(define-library (example hello quote progress)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (example hello quote numbers) F) example/hello/quote/numbers:)
		(prefix (only (example hello linux sysmem examples) F) example/hello/linux/sysmem/examples:))
	(export F)
	(begin
		(define F (unit "example/hello/quote/progress"))
		(import-unit F example/hello/quote/numbers:F)
		(import-unit F example/hello/linux/sysmem/examples:F)
		(def F local quote_progP ((Hc M D G class) (s h d set) (dummy a l n tr u v z set)) class
			#"{n | finiteNat n /\ A. l A. a (foldVal l (quote_accStep M D G) n a -> zEmpty a -> E. v E. z E. tr E. u (zOp l tr u /\ quote_reach u (quote_runStep Hc M G s h d) v /\ zOp z z v /\ zEmpty z))}")
		(theorem F quote_progAt ((Hc M D G class) (s h d n set) (bound l a v z tr u set))
			#"n ec. quote_progP Hc M D G s h d <-> finiteNat n /\ A. l A. a (foldVal l (quote_accStep M D G) n a -> zEmpty a -> E. v E. z E. tr E. u (zOp l tr u /\ quote_reach u (quote_runStep Hc M G s h d) v /\ zOp z z v /\ zEmpty z))"
			'(!! foldBeta x @ aneqd bFin @ !! aleqd l @ !! aleqd a @ imeq1d foldL))
		(theorem F quote_progGet ((Hc M D G class) (s h d n set) (bound l a v z tr u set))
			#"n ec. quote_progP Hc M D G s h d -> foldVal l (quote_accStep M D G) n a -> zEmpty a -> E. v E. z E. tr E. u (zOp l tr u /\ quote_reach u (quote_runStep Hc M G s h d) v /\ zOp z z v /\ zEmpty z)"
			'(Lsyl (!! eal a) @ Lsyl (!! eal l) @ Lsyl anr @ bi1i quote_progAt))
		(theorem F quote_progBase ((Hc M D G class) (s h d set) (bound e set))
			#"zEmpty e -> e ec. quote_progP Hc M D G s h d"
			'(Lsyl (bi2i quote_progAt) @ iand finiteZero @ !! iald l @ !! iald a @ exp @ exp @ Lsyl
				(!! quote_runEnd _ aux1 aux2 aux3 aux4) @ mpbid (Lsyl emptyCong @ mpbid (Lsyl foldZeroEq anll) anlr) anr))
		(theorem F quote_progStep ((Hc M D G class) (s h set) (bound d c b set))
			#"quote_host Hc /\ d = D /\ sys_mem s h d -> c ec. quote_progP Hc M D G s h d -> zSucc c b -> b ec. quote_progP Hc M D G s h d"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
				(let*
					((c0 '(Lsyl anl anl)) (g0 `(Lsyl anll ,c0)) (pc `(Lsyl anlr ,c0)) (scb `(Lsyl anr ,c0))
						(g4 `(Lsyl ,g0 (Lsyl anl (Lsyl anl anl)))) (zx '(Lsyl anl (Lsyl anr anl)))
						(ok '(Lsyl anr (Lsyl anr anl))) (f2 '(Lsyl anr (Lsyl anl anl))))
					`(exp
						(exp
							(Lsyl (bi2i quote_progAt)
								(iand (sylc finiteStep (Lsyl anl (Lsyl (bi1i quote_progAt) anlr)) anr) (!! iald l (!! iald a (exp (exp (!! opsUse l2 (Lmpd (Lsyl anr anl) (sylc quote_foldUncons (Lsyl anl (Lsyl (bi1i quote_progAt) ,pc)) ,scb)) (!! opsUse x (Lsyl (bi1i quote_accAt) (Lsyl anl anr)) (Lmpd (Lmpd (Lsyl anr (Lsyl anl anl)) (Lmpd (Lsyl anr (Lsyl anr anl)) (Lsyl quote_progGet (Lsyl ,pc (Lsyl anl anl))))) (!! eximd v (!! eximd z (Lcom12 (!! eex t2 (!! eex u2 (Lcom12 (exp (Lmpd (Lmpd ,ok (Lmpd (Lsyl anr ,g4) (Lmpd (Lsyl anlr ,g4) (Lsyl quote_execExists (Lsyl anll ,g4))))) (!! eximd tr (exp (Lmpd (La1i orderedPairExists) (!! eximd u (exp (iand (iand (iand anr (sylc quote_reachCons (Lmpd (Lsyl anr anl) (Lmpd (Lsyl ,zx (Lsyl anl anl)) (Lmpd (Lsyl an3l ,f2) (Lsyl quote_stepI anr)))) (Lsyl anllr ,f2))) (Lsyl anlr ,f2)) (Lsyl anr ,f2)))))))))))))))))))))))))))))
		(theorem F quote_progInd ((Hc M D G class) (s h set) (bound d set))
			#"quote_host Hc /\ d = D /\ sys_mem s h d -> zIndC (quote_progP Hc M D G s h d)"
			'(iand (La1i @ !! ax_gen e quote_progBase) (!! iald c @ !! iald b quote_progStep)))
		# Every accepted statement list has a run from the initial world under a host that answers every request
		(theorem F pub quote_listRuns ((Hc M D G class) (s h set) (bound d l a v z tr u set))
			#"quote_host Hc /\ d = D /\ sys_mem s h d -> quote_reach l (quote_accStep M D G) a -> zEmpty a -> E. v E. z E. tr E. u (zOp l tr u /\ quote_reach u (quote_runStep Hc M G s h d) v /\ zOp z z v /\ zEmpty z)"
			'(exp @ !! opsUse n anr @ Lmpd (Lsyl anr anr) @ Lsyl quote_progGet @ Lmpd (Lsyl anl anr) @
				Lsyl finiteInduction @ Lsyl quote_progInd @ Lsyl anl anl))
		# Progress: an accepted block from its initial world has a run through all its writes to its exit, with events from
		# `Hc` (some admissible response per call; not every response sequence)
		(theorem F pub quote_progress ((Hc M D G L X class) (s h set) (bound tr o set))
			#"quote_accepted M D G L X -> quote_host Hc -> quote_world D s h -> E. tr E. o quote_run Hc M D G L X s h tr o"
			(with-dummies (aux1 aux2 aux3)
				(let*
					((dDm '(Lsyl anr (Lsyl anl anl))) (host '(Lsyl anlr (Lsyl anl (Lsyl anl anl))))
						(g0 `(iand (iand ,host (Lsyl anl ,dDm)) (Lsyl anr ,dDm))) (c3 '(Lsyl anl anl))
						(f5 '(Lsyl anr anl)))
					`(exp
						(exp
							(!! opsUse d0 anr
								(!! opsUse b (Lsyl anr (Lsyl anll anl)) (!! quote_use2 l a (Lsyl anlr (Lsyl anll (Lsyl anl anl))) (Lmpd (Lmpd (Lsyl anr anr) (Lmpd (Lsyl anlr anr) (Lsyl quote_listRuns ,g0))) (Lcom12 (!! eex v (!! eex z (Lcom12 (!! eximd tr (Lcom12 (!! eex u (Lcom12 (exp (Lmpd (La1i progress_exit) (!! eximd o (exp (Lsyl (!! iex d0) (Lsyl (!! iex b) (Lsyl (!! iex l) (iand (iand (iand (Lsyl ,dDm ,c3) (Lsyl (Lsyl anr anl) ,c3)) (Lsyl (Lsyl anll anr) ,c3)) (Lsyl (!! iex u) (Lsyl (!! iex v) (Lsyl (!! iex z) (iand (iand (iand (Lsyl an3l ,f5) (Lsyl anllr ,f5)) (Lsyl anlr ,f5)) (iand (Lsyl anr ,f5) anr))))))))))))))))))))))))))))))
		# The unrestricted host answers every fitting request (here: with a full write)
		(theorem F pub quote_anyHostOk () #"quote_host quote_anyHost"
			(with-dummies (aux1 aux2)
				(let*
					((count
							'(iand
								(iand (mpbird (Lsyl bNatCong anr) (Lsyl anl (Lsyl anr anl))) (mpbird (Lsyl word_ltCongL anr) (Lsyl sys_fitsWord (Lsyl anr anl))))
								(Lsyl orl anr))))
					`(!! ax_gen d
						(!! ax_gen a
							(!! ax_gen n
								(exp (Lmpd (Lsyl quote_natIsSet (Lsyl anl anr)) (!! eximd r (exp (Lmpd (Lsyl bytes_materialize (sylc sys_prefixSeq (Lsyl anl anl) ,count)) (!! eximd l (exp (Lmpd (sys_eventBuild (La1i (sys_natIsSet (pSuccNat pZeroNat))) (Lsyl bytes_materialize (Lsyl anl (Lsyl anl anl))) (La1i (! quote_setIsSet r)) (La1i (! quote_setIsSet l))) (!! eximd e (exp (iand (iand (Lsyl (iand (Lsyl anl anl) (Lsyl orl (iand (Lsyl ,count anl) anr))) anl) anr) (La1i (bi2i (clabE (La1i Lbiid)) tru)))))))))))))))))))
		(theorem F quote_bitNe () #"~ quote_tyBit = quote_tyWord"
			'(lit_lessNe (gd1 pZeroNat) quote_lt1w64))
		(theorem F quote_bitOne () #"paLT (Tb1 mz) word_mod1"
			'(mpbir (word_ltCongL Tb10) word_bound1w1))
		# The exit operand of a run is a bit literal
		(theorem F quote_bitLit ((G X class) (b set))
			#"quote_val G X quote_tyBit b -> wNum word_V c1 c1 b \/ wNum word_V c1 cz b"
			(with-dummies (aux1)
				'(Lsyl
					(eor
						(Lsyl
							(eor
								(Lsyl orr @ Lsyl (bi2i word_Num1) @ iand (lit_belowRep (La1i pZeroNat) (La1i word_bound0w1) Lid) Lid)
								(Lsyl orl @ Lsyl (bi2i word_Num1) @ iand (lit_belowRep (La1i @ gd1 pZeroNat) (La1i quote_bitOne) Lid) (mEqTrd Lid (La1i Tb10))))
							anr) (Lsyl (absurd quote_bitNe) anl)) (Lsyl anr anl))))
		# Safety: every run ends in a defined, non-UB exit
		(theorem F pub quote_safe ((Hc M D G L X class) (s h tr o set) (Pc C Ct class))
			#"quote_run Hc M D G L X s h tr o -> yGood Pc C Ct o"
			'(!! quote_use3 d b l Lid @ !! quote_use3 u v z (Lsyl anr anr) @ sylc src_exitSafe
				(Lsyl quote_bitLit @ Lsyl anr @ Lsyl anl @ Lsyl anl @ Lsyl anr anl) (Lsyl anr anr)))
		# An accepted block has an initial world for any handle
		(theorem F pub quote_worldExists ((M D G L X class) (h set) (bound s set))
			#"quote_accepted M D G L X -> E. s quote_world D s h"
			(with-dummies (aux1)
				'(!! opsUse k an3lr @ !! opsUse d (Lsyl bytes_materialize @ Lsyl anl anr) @ Lmpd
					(La1i sys_memExists) @ !! eximd s @ exp @ Lsyl (!! iex d) @ iand (Lsyl anr anl) anr)))))
