# Transpiled once from B7-T1/callTrace.mm1 at d92a773; this is the source
(define-library (B7-T1 callTrace)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (B7-T1 expand) F) B7-T1/expand:)
		(prefix (only (B7-T1 provider) F) B7-T1/provider:))
	(export F)
	(begin
		(define F (unit "B7-T1/callTrace"))
		(import-unit F B7-T1/expand:F)
		(import-unit F B7-T1/provider:F)
		(def F b7_header ((k e set) (dummy a c o p set)) wff
			#"E. c E. o E. a E. p (sys_record c o a p k /\ p = e)")
		(def F b7_typedBody ((e set) (dummy b d f m n r set)) wff
			#"E. f E. b E. r E. d E. n E. m ((sys_record f b r d e /\ f = c1) /\ (bytes_seq b n /\ word_below word_mod64 r /\ bytes_seq d m))")
		(def F b7_typedCall ((k set) (dummy e set)) wff #"E. e (b7_header k e /\ b7_typedBody e)")
		(theorem F b7_headerI ((C O A class) (k e set)) #"sys_writeEvent C O A e k -> b7_header k e"
			(fresh
				'(!! sys_useEvent c o a p Lid @ Lsyl (!! iex c) @ Lsyl (!! iex o) @ Lsyl (!! iex a) @ Lsyl
					(!! iex p) @ iand anrr (Lsyl anr anrl))))
		(theorem F b7_bodyI
			((G wff) (B R D N M class) (e set) (event #"G -> sys_writeEvent c1 B R D e")
				(b #"G -> bytes_seq B N") (r #"G -> pNat R") (l #"G -> paLT R word_mod64")
				(d #"G -> bytes_seq D M"))
			#"G -> b7_typedBody e"
			(fresh
				'(!! sys_useEvent f x y z event @ !! opsUseNat n (anwl (Lsyl bytes_nat b)) @ !! opsUseNat m
					(anwll (Lsyl bytes_nat d)) @ Lsyl (!! iex f) @ Lsyl (!! iex x) @ Lsyl (!! iex y) @ Lsyl
					(!! iex z) @ Lsyl (!! iex n) @ Lsyl (!! iex m) @ iand
					(iand (anwll anrr) (anwll (Lsyl an3l anrl)))
					(iand
						(iand
							(mpbird (Lsyl sys_seqCong (anwll (Lsyl anllr anrl)))
								(mpbird (Lsyl sys_seqLen (Lsyl anr anlr)) (anw3l b)))
							(lit_belowRep (anw3l r) (anw3l l) (anwll (Lsyl anlr anrl))))
						(mpbird (Lsyl sys_seqCong (anwll (Lsyl anr anrl)))
							(mpbird (Lsyl sys_seqLen anrr) (anw3l d)))))))
		(theorem F pub b7_typedCallI ((C O A B R D N M class) (k set))
			#"b7_call C O A B R D k -> (bytes_seq B N /\ pNat R /\ paLT R word_mod64 /\ bytes_seq D M) -> b7_typedCall k"
			(fresh
				'(Lcom12 @ !! eximd e @ exp @ iand (Lsyl b7_headerI anrl)
					(b7_bodyI anrr (Lsyl an3l anl) (Lsyl anllr anl) (Lsyl anlr anl) anlr))))
		(def F b7_traceEdge ((x y set) (dummy k set)) wff #"E. k (b7_typedCall k /\ zOp k x y)")
		(def F b7_prepend ((dummy x y set)) class #"relationClass x y (b7_traceEdge x y)")
		(theorem F b7_prependAt ((x y set)) #"iterEdge x y b7_prepend <-> b7_traceEdge x y"
			(fresh '(relationAt @ exp @ !! exeqd k @ aneq2d @ bitrd (Lsyl fOpR anl) (Lsyl opCongP anr))))
		(def F b7_callPart ((s t set)) wff #"b7_walk b7_prepend s t")
		(def F b7_callTrace ((t set) (dummy e set)) wff #"E. e (zEmpty e /\ b7_callPart e t)")
		(theorem F pub b7_traceNil ((t set)) #"zEmpty t -> b7_callTrace t"
			(fresh
				'(!! put e @ exp @ iand (mpbird (Lsyl emptyEq anl) anr)
					(mpbird (Lsyl b7_walkL anl) (La1i b7_walkId)))))
		(theorem F pub b7_partCons ((s t u set) (bound k set))
			#"b7_callPart s t -> b7_typedCall k -> zOp k t u -> b7_callPart s u"
			'(exp @ exp @ sylc b7_walkSnoc anll (Lsyl (bi2i b7_prependAt) (Lsyl (!! iex k) (iand anlr anr)))))
		(theorem F pub b7_traceCons ((t u set) (bound k set))
			#"b7_callTrace t -> b7_typedCall k -> zOp k t u -> b7_callTrace u"
			(fresh
				'(!! eex e @ exp @ exp @ Lsyl (!! iex e) @ iand an3l
					(Lmpd anr (sylc (!! b7_partCons k) anllr anlr)))))
		(theorem F pub b7_partCat ((s t u set)) #"b7_callPart s t -> b7_callPart t u -> b7_callPart s u"
			'b7_walkCat)
		(def F local b7_listClass ((dummy v set)) class #"{v | b7_list v}")
		(theorem F b7_listAt ((v set)) #"v ec. b7_listClass <-> b7_list v"
			(fresh '(foldBeta @ !! exeqd e @ aneq2d @ bitrd b7_appP b7_appT)))
		(theorem F pub b7_partList ((s t set)) #"b7_list s -> b7_callPart s t -> b7_list t"
			(fresh
				'(exp @ Lsyl (bi1i b7_listAt) @ sylc
					(b7_walkInd
						(Lcom12 @ Lsyl
							(!! eex k @ Lcom12 @ exp @ Lsyl (bi2i b7_listAt) @ sylc b7_listCons
								(Lsyl (bi1i b7_listAt) anl) anrr) (bi1i b7_prependAt)))
					(Lsyl (bi2i b7_listAt) anl) anr)))
		(theorem F pub b7_traceList ((t set)) #"b7_callTrace t -> b7_list t"
			(fresh '(!! eex e @ sylc b7_partList (Lsyl b7_listNil anl) anr)))
		(theorem F b7_tracePredecessor ((bound e p k set) (t set))
			#"zEmpty e -> (b7_callPart e p /\ iterEdge p t b7_prepend) -> E. k (b7_callTrace p /\ b7_typedCall k /\ zOp k p t)"
			'(exp @ Lmpd (Lsyl (bi1i b7_prependAt) anrr) @ !! eximd k @ exp @ iand
				(iand (Lsyl (!! iex e) (iand anll (Lsyl anrl anl))) anrl) anrr))
		(theorem F pub b7_traceCases ((t set) (bound p k set))
			#"b7_callTrace t -> (zEmpty t \/ E. p E. k (b7_callTrace p /\ b7_typedCall k /\ zOp k p t))"
			(fresh
				'(!! eex e @ Lmpd (Lsyl b7_walkCases anr) @ eord (exp @ orld @ mpbird (Lsyl emptyEq anr) anll)
					(exp @ orrd @ imp @ !! eximd p @ Lsyl (!! b7_tracePredecessor e p k) anl))))
		(def F local b7_paste ((p s set) (dummy t set)) wff #"E. t (b7_append p s t /\ b7_callPart s t)")
		(def F local b7_pasteC ((s set) (dummy p set)) class #"{p | b7_paste p s}")
		(theorem F b7_pasteAt ((p s set)) #"p ec. b7_pasteC s <-> b7_paste p s"
			(fresh '(foldBeta @ !! exeqd t @ aneq1d b7_appP)))
		(theorem F b7_pasteZero ((p s set)) #"zEmpty p -> b7_paste p s"
			(fresh
				'(!! put t @ exp @ iand (mpbird (Lsyl b7_appT anl) (Lsyl b7_appendNil anr))
					(mpbird (Lsyl b7_walkR anl) (La1i b7_walkId)))))
		(theorem F b7_pasteStep ((p q s set)) #"b7_paste p s -> b7_traceEdge p q -> b7_paste q s"
			(fresh
				'(!! eex t @ Lcom12 @ !! eex k @ exp @ mpi (!! orderedPairExists u) @ !! eximd u @ exp @ iand
					(Lmpd anr (sylc b7_appendCons (Lsyl anrl anl) (Lsyl anlr anl)))
					(Lmpd anr (sylc (!! b7_partCons k) (Lsyl anrr anl) (Lsyl anll anl))))))
		(theorem F pub b7_traceAppend ((p s set) (bound t set))
			#"b7_callTrace p -> E. t (b7_append p s t /\ b7_callPart s t)"
			(fresh
				'(!! eex e @ Lsyl (bi1i b7_pasteAt) @ sylc
					(b7_walkInd
						(exp @ Lsyl (bi2i b7_pasteAt) @ sylc b7_pasteStep (Lsyl (bi1i b7_pasteAt) anl)
							(Lsyl (bi1i b7_prependAt) anr))) (Lsyl (bi2i b7_pasteAt) (Lsyl b7_pasteZero anl))
					anr)))
		(theorem F pub b7_traceExtend ((s t set)) #"b7_callTrace s -> b7_callPart s t -> b7_callTrace t"
			(fresh '(!! eex e @ exp @ Lsyl (!! iex e) @ iand anll (sylc b7_partCat anlr anr))))))
