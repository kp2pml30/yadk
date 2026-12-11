# Transpiled once from R2.3.2-hello/stage/R2.4.1/sysmem/examples.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello stage R2.4.1 sysmem examples)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello stage R2.4.1 sysmem request) F) R2.3.2-hello/stage/R2.4.1/sysmem/request:)
		(prefix (only (R1.2.1 sets sets) F) R1.2.1/sets/sets:)
		(prefix (only (R1.2.1 literals one) F) R1.2.1/literals/one:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/stage/R2.4.1/sysmem/examples"))
		(import-unit F R2.3.2-hello/stage/R2.4.1/sysmem/request:F)
		(import-unit F R1.2.1/sets/sets:F)
		(import-unit F R1.2.1/literals/one:F)
		(theorem F sys_singleAt ((h m p g set)) #"zOp h m p -> upair p p g -> sys_at g h m"
			(fresh
				'(exp @ iand
					(!! put t @ exp @ iand (mpbird (Lsyl opCongP anl) anrl)
						(sylc memberFlip anl (Lsyl upLeft anrr)))
					(!! iald u @ Lcom12 @ !! eex t @ exp @ Lsyl anr @ sylc opInject
						(mpbid (Lsyl opCongP (Lsyl (bi1i oridm) @ mpbid (Lsyl upAt anrr) anlr)) anll) anrl))))
		(theorem F sys_memFrom ((g t s h m set)) #"zOp g t s -> sys_at g h m -> sys_mem s h m"
			(fresh
				'(exp @ !! put a @ exp @ !! put b @ exp @ iand
					(mpbird (Lsyl opCongB anl) (mpbird (Lsyl opCongA anrl) (Lsyl anl anrr)))
					(mpbird (Lsyl sys_atCongM anrl) (Lsyl anr anrr)))))
		(theorem F pub sys_memExists ((h m set) (bound s set)) #"E. s sys_mem s h m"
			(fresh
				'(!! eex p
					(!! eex g
						(Lcom12 @ syl6 (mpi (! orderedPairExists g g s) @ !! eximd s @ Lcom12 sys_memFrom)
							sys_singleAt) (!! pairExists g)) (!! orderedPairExists p))))
		(theorem F pub sys_originWorld ((h m z n set) (bound s set))
			#"z = mz -> word_below word_mod64 n -> bytes_seq m n -> E. s sys_request s h z n m"
			'(exp @ exp @ mpi (!! sys_memExists s) @ !! eximd s @ exp @ Lmpd anlr @ Lmpd anllr @ Lmpd an3l @
				Lsyl sys_requestOrigin anr))
		(theorem F sys_edgeCong ((A B class) (i b set)) #"A = B -> (bytes_at A i b <-> bytes_at B i b)"
			(fresh '(!! exeqd p @ aneq2d @ !! eal p)))
		(theorem F sys_seqCong ((A B N class)) #"A = B -> (bytes_seq A N <-> bytes_seq B N)"
			(fresh
				'(aneqd
					(aneqd
						(aneqd (aneq2d @ !! aleqd t @ imeq1d @ !! eal t)
							(!! aleqd i @ imeq2d @ !! exeqd b sys_edgeCong))
						(!! aleqd i @ !! aleqd b @ imeq1d sys_edgeCong))
					(!! aleqd i @ !! aleqd b @ !! aleqd c @ imeqd sys_edgeCong @ imeq1d sys_edgeCong))))
		(theorem F sys_reqCong ((s h z n set) (A B class))
			#"A = B -> (sys_request s h z n A <-> sys_request s h z n B)"
			(fresh
				'(aneqd (aneq2d sys_seqCong) @ !! exeqd m @ aneq2d @ !! aleqd i @ !! aleqd b @ imeq1d
					sys_edgeCong)))
		(theorem F pub sys_graphWorld ((h z n set) (B class) (bound s set))
			#"z = mz -> word_below word_mod64 n -> bytes_seq B n -> E. s sys_request s h z n B"
			(fresh
				'(exp @ exp @ Lmpd (Lsyl (!! bytes_materialize m) anr) @ Lcom12 @ !! eex m @ Lcom12 @ exp @
					Lmpd (Lmpd (mpbird (Lsyl sys_seqCong anr) anlr) @ sylc (!! sys_originWorld s) an3l anllr)
					@ !! eximd s @ exp @ mpbid (Lsyl sys_reqCong anlr) anr)))
		(theorem F sys_seqLen ((S A B class)) #"A = B -> (bytes_seq S A <-> bytes_seq S B)"
			(fresh
				'(aneq1d @ aneqd (aneqd (aneq1d bNatCong) (!! aleqd i @ imeq1d @ aneq2d ordLtCongR))
					(!! aleqd i @ !! aleqd b @ imeq2d @ aneq1d @ aneq2d ordLtCongR))))
		(theorem F sys_oneBound ((n set)) #"n = ms mz -> word_below word_mod64 n"
			'(lit_belowRep (La1i (pSuccNat pZeroNat)) (La1i word_bound1w64) Lid))
		(theorem F sys_oneSeq ((n b set)) #"n = ms mz -> word_below word_mod8 b -> bytes_seq (bytes_one b) n"
			'(exp @ mpbird (Lsyl sys_seqLen anl) (sylc bytes_oneSeqC (word_belowNat anr) anrr)))
		(theorem F sys_oneAt ((z b set)) #"z = mz -> bytes_at (bytes_one b) z b"
			'(Lsyl (bi2i bytes_oneAt) @ iand Lid (La1i mEqId)))
		(theorem F pub sys_oneWorld ((h z n b set) (bound m s set))
			#"z = mz -> n = ms mz -> word_below word_mod8 b -> E. m E. s (sys_request s h z n m /\ bytes_at m z b)"
			(fresh
				'(exp @ exp @ Lmpd (Lsyl (!! bytes_materialize m) @ sylc sys_oneSeq anlr anr) @ !! eximd m @
					exp @ Lmpd
					(Lmpd (mpbird (Lsyl sys_seqCong anr) (sylc sys_oneSeq anllr anlr)) @ sylc
						(!! sys_originWorld s) an3l (Lsyl sys_oneBound anllr)) @ !! eximd s @ exp @ iand anr
					(mpbird (Lsyl sys_edgeCong anlr) (Lsyl sys_oneAt (Lsyl an3l anl))))))))
