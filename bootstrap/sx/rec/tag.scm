# Termination from a tag-major lexicographic measure (ws_fst x, M): a call lowers the tag, or keeps it and lowers M
(define-library (bootstrap sx rec tag)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx rec fn) F) bootstrap/sx/rec/fn:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx/rec/tag"))
		(import-unit F bootstrap/sx/rec/fn:F)
		# every value with a natural tag below `A` is in `P`
		(def F local rec_TI ((P A class) (dummy w set)) wff #"A. w (pNat (ws_fst w) -> paLT (ws_fst w) A -> w ec. P)")
		(theorem F rec_TIEq ((P A B class)) #"A = B -> (rec_TI P A <-> rec_TI P B)"
			'(!! aleqd w @ imeq2d @ imeq1d ordLtCongR))
		(theorem F rec_TIAt ((P A class) (a set)) #"rec_TI P A -> pNat (ws_fst a) -> paLT (ws_fst a) A -> a ec. P"
			'(! get w a _ _ @ bi1d @ imeqd (Lsyl bNatCong @ Lsyl ws_fstEq @ bi2i mSetEq)
				(imeqd (Lsyl word_ltCongL @ Lsyl ws_fstEq @ bi2i mSetEq) rec_ecEq)))
		(def F local rec_TQ ((Q wff) (P class) (m set) (dummy y set)) class #"{y | Q -> ws_fst y = m -> y ec. P}")
		(theorem F rec_TQAt ((Q wff) (P class) (a m set) (bound y set)) #"a ec. rec_TQ Q P m <-> (Q -> ws_fst a = m -> a ec. P)"
			'(!! mBeta y @ imeq2d @ imeqd (Lsyl Teqeq1 (Lsyl ws_fstEq (bi2i mSetEq))) rec_ecEq))
		# at a kept tag `m`, every lower tag's value in `P`: induction on `M`
		(theorem F rec_tagIn ((bound x z set) (P class) (m set) (M (class x)) (Mz (class z)) (L (wff z x))
				(hW #"L -> (pNat (ws_fst z) /\ paLT (ws_fst z) (ws_fst x)) \/ ((ws_fst z = ws_fst x /\ pNat (ws_fst x)) /\ (pNat Mz /\ paLT Mz M))")
				(hM #"x =s z -> M = Mz") (h #"A. z (L -> z ec. P) -> x ec. P"))
			#"rec_TI P m -> ws_fst x = m -> x ec. P"
			(proof
				# a lower tag is no kept one
				(hW2 #"L /\ ws_fst z = ws_fst x -> pNat Mz /\ paLT Mz M"
					(Lmpd (Lsyl hW anl) (eord
						(exp (sylc absurd (Lsyl ordIrrefl (Lsyl anl anr))
							(mpbid (Lsyl ordLtCongR (Lsyl Teqcom (Lsyl anr anl))) (Lsyl anr anr))))
						(exp (Lsyl anr anr)))))
				# a call, given the tags' hypothesis and the kept tag's: in `P`
				(c1 #"((((rec_TI P m /\ ws_fst x = m) /\ (L /\ ws_fst z = ws_fst x -> z ec. rec_TQ (rec_TI P m) P m)) /\ L) /\ (pNat (ws_fst z) /\ paLT (ws_fst z) (ws_fst x))) -> z ec. P"
					(Lmpd (mpbid (Lsyl ordLtCongR (Lsyl anr (Lsyl anl (Lsyl anl anl)))) (Lsyl anr anr))
						(Lmpd (Lsyl anl anr) (Lsyl rec_TIAt (Lsyl anl (Lsyl anl (Lsyl anl anl)))))))
				(c2 #"((((rec_TI P m /\ ws_fst x = m) /\ (L /\ ws_fst z = ws_fst x -> z ec. rec_TQ (rec_TI P m) P m)) /\ L) /\ ((ws_fst z = ws_fst x /\ pNat (ws_fst x)) /\ (pNat Mz /\ paLT Mz M))) -> z ec. P"
					(Lmpd (mEqTrd (Lsyl anl (Lsyl anl anr)) (Lsyl anr (Lsyl anl (Lsyl anl anl))))
						(Lmpd (Lsyl anl (Lsyl anl (Lsyl anl anl)))
							(Lsyl (bi1i (!! rec_TQAt y)) (Lmpd (iand (Lsyl anr anl) (Lsyl anl (Lsyl anl anr))) (Lsyl anr (Lsyl anl anl)))))))
				(g #"rec_TI P m /\ ws_fst x = m -> (L /\ ws_fst z = ws_fst x -> z ec. rec_TQ (rec_TI P m) P m) -> L -> z ec. P"
					(exp (exp (Lmpd (Lsyl hW anr) (eord (exp c1) (exp c2))))))
				(t #"rec_TI P m /\ ws_fst x = m /\ A. z (L /\ ws_fst z = ws_fst x -> z ec. rec_TQ (rec_TI P m) P m) -> x ec. P"
					(Lsyl h (imp (!! alimd z g))))
				(h2 #"A. z (L /\ ws_fst z = ws_fst x -> z ec. rec_TQ (rec_TI P m) P m) -> x ec. rec_TQ (rec_TI P m) P m"
					(Lsyl (bi2i (!! rec_TQAt y)) (exp (exp (Lsyl t (iand (iand (Lsyl anr anl) anr) (Lsyl anl anl)))))))
				(ax_mp (!! rec_ind x z hW2 hM h2) (bi1i (!! rec_TQAt y)))))
		(theorem F rec_indTagQ ((bound x z set) (A P class) (M (class x)) (Mz (class z)) (L (wff z x))
				(hW #"L -> (pNat (ws_fst z) /\ paLT (ws_fst z) (ws_fst x)) \/ ((ws_fst z = ws_fst x /\ pNat (ws_fst x)) /\ (pNat Mz /\ paLT Mz M))")
				(hM #"x =s z -> M = Mz") (h #"A. z (L -> z ec. P) -> x ec. P"))
			#"pNat A -> rec_TI P A"
			(proof
				(eqc #"rec_TI P m /\ ws_fst x = m -> x ec. P" (imp (!! rec_tagIn x z hW hM h)))
				(k #"((pNat m /\ rec_TI P m) /\ pNat (ws_fst x)) /\ paLT (ws_fst x) (ms m) -> x ec. P"
					(Lmpd (Lmpd anr (sylc rec_ltS anlr (Lsyl anll anl))) (eord
						(exp (Lmpd anr (Lmpd (Lsyl anlr anl) (Lsyl rec_TIAt (Lsyl anlr (Lsyl anl anl))))))
						(exp (Lsyl eqc (iand (Lsyl anlr (Lsyl anl anl)) anr))))))
				(s #"pNat m -> rec_TI P m -> rec_TI P (ms m)" (exp (!! iald x (exp (exp k)))))
				(b #"rec_TI P mz" (!! ax_gen x (Lsyl absurd ordZeroLeast)))
				(!! interpInd n m rec_TIEq rec_TIEq rec_TIEq rec_TIEq b s)))
		(theorem F pub rec_indTag ((bound x z set) (P class) (M (class x)) (Mz (class z)) (L (wff z x))
				(hW #"L -> (pNat (ws_fst z) /\ paLT (ws_fst z) (ws_fst x)) \/ ((ws_fst z = ws_fst x /\ pNat (ws_fst x)) /\ (pNat Mz /\ paLT Mz M))")
				(hM #"x =s z -> M = Mz") (h #"A. z (L -> z ec. P) -> x ec. P"))
			#"x ec. P"
			(proof
				(chi #"pNat w -> pNat (ws_fst x) -> paLT (ws_fst x) w -> x ec. P" (Lsyl rec_TIAt (!! rec_indTagQ x z hW hM h)))
				(yes #"pNat (ws_fst x) -> x ec. P"
					(!! opsUseNat w pSuccNat (Lmpd (mpbird (Lsyl ordLtCongR (Lsyl anrr Lid)) (Lsyl ordLtSuccSelf anl))
						(Lmpd anl (Lsyl chi (Lsyl bNatCv anrl))))))
				(none #"~ pNat (ws_fst x) /\ L -> z ec. P"
					(Lmpd (Lsyl hW anr) (eord
						(exp (sylc absurd (Lsyl anl anl) (sylc rec_ltNat (Lsyl anl anr) (Lsyl anr anr))))
						(exp (sylc absurd (Lsyl anl anl) (Lsyl anr (Lsyl anl anr)))))))
				(cases yes (Lsyl h (!! iald z (exp none))))))
		(theorem F rec_wfTag ((L P class) (bound x z set) (M (class x)) (Mz (class z))
				(hM #"x =s z -> M = Mz")
				(hd #"iterEdge z x L -> (pNat (ws_fst z) /\ paLT (ws_fst z) (ws_fst x)) \/ ((ws_fst z = ws_fst x /\ pNat (ws_fst x)) /\ (pNat Mz /\ paLT Mz M))"))
			#"rec_wf L P"
			(proof
				(h #"rec_cl L P -> (rec_cl L P /\ iterEdge z x L -> z ec. rec_PC L P) -> iterEdge z x L -> z ec. P"
					(exp (exp (Lmpd anll (Lsyl (bi1i rec_PCAt) (Lmpd (iand anll anr) anlr))))))
				(st #"A. z (rec_cl L P /\ iterEdge z x L -> z ec. rec_PC L P) -> rec_cl L P -> x ec. P"
					(Lcom12 (exp (Lmpd (imp (!! alimd z h)) (Lsyl (!! eal x) anl)))))
				(at #"x ec. rec_PC L P" (!! rec_indTag x z (Lsyl hd anr) hM (Lsyl (bi2i rec_PCAt) st)))
				(!! iald x (bi1i rec_PCAt at))))
		(theorem F pub rec_hypTag ((T L class) (bound x z set) (M (class x)) (Mz (class z))
				(hM #"x =s z -> M = Mz")
				(hd #"iterEdge z x L -> (pNat (ws_fst z) /\ paLT (ws_fst z) (ws_fst x)) \/ ((ws_fst z = ws_fst x /\ pNat (ws_fst x)) /\ (pNat Mz /\ paLT Mz M))"))
			#"rec_core T L -> rec_hyp T L"
			'(iand (iand (La1i (!! rec_wfTag x z hM hd)) Lid) (La1i (!! rec_wfTag x z hM hd))))))
