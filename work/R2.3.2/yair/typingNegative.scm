# Transpiled once from R2.3.2/yair/typingNegative.mm1 at 579be78a9941; this is the source
(define-library (R2.3.2 yair typingNegative)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2 yair progress) F) R2.3.2/yair/progress:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/typingNegative"))
		(import-unit F R2.3.2/yair/progress:F)
		# The only transition at c produces a jump to d
		(def F tcGraph ((c d set) (dummy o t set)) class #"{t | E. o (yJc o d /\ zOp c o t)}")
		# At label a, the entry tuple must belong to S
		(def F tcEntry ((a set) (S class) (dummy c e set)) class #"{c | E. e (zOp a e c /\ e ec. S)}")
		(def F tcNull ((dummy e set)) class #"{e | zEmpty e}")
		# One argument of type T, terminated by the empty tuple
		(def F tcUnary ((T class) (dummy e n v set)) class
			#"{e | E. v E. n (zOp v n e /\ v ec. T /\ zEmpty n)}")
		(theorem F tcGraphMem ((bound o set) (c d t set)) #"t ec. tcGraph c d <-> E. o (yJc o d /\ zOp c o t)"
			(fresh '(clabE @ !! exeqd o @ aneq2d opCongP)))
		(theorem F tcEntryMem ((bound e set) (a c set) (S class))
			#"c ec. tcEntry a S <-> E. e (zOp a e c /\ e ec. S)"
			(fresh '(clabE @ !! exeqd e @ aneq1d opCongP)))
		(theorem F tcRunAt ((c d o t set)) #"yJc o d -> zOp c o t -> t ec. tcGraph c d"
			(fresh '(syl6ibr tcGraphMem @ exp @ !! put u @ bi2d @ aneqd yJcCongO opCongB)))
		(theorem F tcRun ((c d o set)) #"yJc o d -> yRun (tcGraph c d) c o"
			(fresh '(mpi (!! orderedPairExists t) @ !! eximd t @ exp @ iand anr (imp tcRunAt))))
		(theorem F tcEntryI ((a e c set) (S class)) #"zOp a e c -> e ec. S -> c ec. tcEntry a S"
			(fresh '(syl6ibr tcEntryMem @ exp @ !! put f @ bi2d @ aneqd opCongB clCong)))
		(theorem F tcEntryE ((a e c set) (S class)) #"zOp a e c -> c ec. tcEntry a S -> e ec. S"
			(fresh
				'(Lcom12 @ sylbi tcEntryMem @ !! eex f @ exp @ mpbid
					(Lsyl clCong @ Lsyl anr @ sylc opInject anll anr) anlr)))
		(theorem F tcBadEdge
			((a e f c d set) (S class) (hc #"zOp a e c") (hd #"zOp a f d") (he #"e ec. S") (hf #"~ f ec. S"))
			#"~ yTypedJump (tcGraph c d) (tcEntry a S)"
			(fresh
				'(!! eex o
					(mpi (mt (tcEntryE hd) hf) @ sylc (typing_counterexample (tcEntryI hc he)) tcRun Lid)
					(!! progress_jc o))))
		(theorem F tcNullMem ((e set)) #"e ec. tcNull <-> zEmpty e"
			(fresh '(clabE emptyCong)))
		# The source expects zero arguments; this edge jumps back with one
		(theorem F pub typing_wrongArity
			((a v n pair c d set) (hn #"zEmpty n") (hp #"zOp v n pair") (hc #"zOp a n c") (hd #"zOp a pair d"))
			#"~ yTypedJump (tcGraph c d) (tcEntry a tcNull)"
			'(tcBadEdge hc hd (mpbir tcNullMem hn) (mtbir tcNullMem (opNonEmpty hp))))
		(theorem F tcUnaryMem ((bound n v set) (T class) (e set))
			#"e ec. tcUnary T <-> E. v E. n (zOp v n e /\ v ec. T /\ zEmpty n)"
			(fresh '(clabE @ !! exeqd v @ !! exeqd n @ aneq1d @ aneq1d opCongP)))
		(theorem F tcUnaryI ((T class) (e v n set) (hp #"zOp v n e") (hv #"v ec. T") (hn #"zEmpty n"))
			#"e ec. tcUnary T"
			(fresh
				'(mpbir tcUnaryMem @ !! put1 x @ !! put y @ exp @ iand
					(iand (mpbird (Lsyl opCongB anl) (mpbird (Lsyl opCongA anr) (La1i hp)))
						(mpbird (Lsyl clCong anr) (La1i hv))) (mpbird (Lsyl emptyCong anl) (La1i hn)))))
		(theorem F tcUnaryE ((T class) (e v n set) (hp #"zOp v n e")) #"e ec. tcUnary T -> v ec. T"
			(fresh
				'(sylbi tcUnaryMem @ !! eex x @ !! eex y @ mpbid
					(Lsyl clCong @ Lsyl anl @ mpi hp @ Lsyl opInject anll) anlr)))
		# Both entries have one argument; the target expects the singleton opaque value, not a pair
		(theorem F pub typing_wrongType
			((a n e f c d set) (hn #"zEmpty n") (he #"zOp n n e") (hf #"zOp e n f") (hc #"zOp a e c")
				(hd #"zOp a f d"))
			#"~ yTypedJump (tcGraph c d) (tcEntry a (tcUnary tcNull))"
			'(tcBadEdge hc hd (tcUnaryI he (mpbir tcNullMem hn) hn)
				(mt (tcUnaryE hf) (mtbir tcNullMem (opNonEmpty he)))))))
