# Transpiled once from B7-T1/t1.mm1 at d92a773; this is the source
(define-library (model linux trace all)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model linux trace callTrace) F) model/linux/trace/callTrace:)
		(prefix (only (model linux trace stdout) F) model/linux/trace/stdout:))
	(export F)
	(begin
		(define F (unit "model/linux/trace/all"))
		(import-unit F model/linux/trace/callTrace:F)
		(import-unit F model/linux/trace/stdout:F)
		# The graph supplied to Expand for the statically resolved test import
		(def F b7_writeGraph ((dummy a h k s set)) class #"b7_graph h a k s (b7_segment h a s k)")
		(theorem F b7_requestWorldEq ((s j h a n set) (B class))
			#"s =s j -> (sys_request s h a n B <-> sys_request j h a n B)"
			(with-dummies (aux1 aux2) '(aneq2d @ !! exeqd m @ aneq1d @ !! exeqd g @ !! exeqd t @ aneq1d opCongP)))
		(theorem F b7_segmentEq
			((G wff) (s j c l t u k m set) (a #"G -> s =s j") (b #"G -> c =s l") (p #"G -> t =s u")
				(q #"G -> k =s m"))
			#"G -> (b7_segment s c t k <-> b7_segment j l u m)"
			'(!! exeqd h @ !! exeqd i @ !! exeqd n @ !! exeqd x @ !! exeqd r @ !! exeqd d @ !! exeqd v @
				!! exeqd e @ aneqd
				(aneqd (aneq1d (aneq2d (Lsyl b7_requestWorldEq a)))
					(aneq1d
						(aneqd (aneq1d (Lsyl b7_requestWorldEq a)) (bitrd (Lsyl eqeq1 q) (Lsyl eqeq2 a)))))
				(aneqd (Lsyl b7_eventCong b) (!! exeqd z @ aneq2d (Lsyl opCongP p)))))
		(theorem F pub b7_writeGraphExact ((h a k s set))
			#"b7_seg b7_writeGraph h a k s <-> b7_segment h a s k"
			'(!! b7_segBeta j b m u @ b7_segmentEq an3l anllr anr anlr))
		(theorem F b7_oneElt ((e t z set)) #"b7_single e t -> zEmpty z -> zOp e z t"
			'(!! eex f @ exp @ mpbid (Lsyl opCongB (sylc zEmptyUnique anll anr)) anlr))
		(theorem F b7_segSingle ((s k t j set) (bound e set)) #"b7_segment s k t j -> E. e b7_single e t"
			'(!! eex h @ !! eex a @ !! eex n @ !! eex b @ !! eex r @ !! eex d @ !! eex v @ !! eximi e anrr))
		(theorem F pub b7_writeOne ((h a t k c set))
			#"b7_segment h a t k -> b7_single a c -> b7_expand b7_writeGraph h c t k"
			'(exp @ !! opsUse e (Lsyl b7_segSingle anl) @ Lmpd anlr @ !! opsElim z @ exp @ Lsyl (!! iex z)
				@ iand anrl
				(Lmpd
					(Lmpd (sylc b7_oneElt anlr anrl)
						(sylc b7_appendCons (Lsyl b7_appendNil anrl) (sylc b7_oneElt anlr anrl)))
					(sylc b7_expandHead (Lsyl (bi2i b7_writeGraphExact) an3l) anrr))))
		(theorem F pub b7_twoHeads ((H class) (h k j a b p q c d f t u v set))
			#"(b7_seg H h a k p /\ zOp a d c /\ b7_append p u t) -> (b7_seg H k b j q /\ zOp b f d /\ b7_append q v u) -> b7_expandPart H h c t j f v"
			'(exp @ sylc b7_expandCat (Lmpd anlr (sylc b7_expandHead (Lsyl anll anl) (Lsyl anlr anl)))
				(Lmpd anrr (sylc b7_expandHead (Lsyl anll anr) (Lsyl anlr anr)))))
		(theorem F pub b7_twoNotOne ((e f u t set)) #"b7_single e u -> zOp f u t -> ~ b7_single f t"
			'(!! eex z @ exp @ !! nexd v @ mtand (Lsyl opNonEmpty anlr)
				(mpbird (Lsyl emptyEq (Lsyl anr (sylc opInject anlr anrr))) anrl)))
		(theorem F pub b7_zeroSnapshot ((s k t j set) (A class) (bound e set))
			#"b7_segment s k t j -> b7_call c1 c1 A b7_bytesA mz bytes_empty k -> E. e (sys_writeEvent c1 b7_bytesA mz bytes_empty e /\ b7_single e t)"
			'(!! b7_exact e))
		(theorem F pub b7_singleStdout ((bound e t set) (B R D N class))
			#"sys_writeEvent c1 B R D e -> b7_single e t -> bytes_seq D N -> b7_stdout t D"
			'(exp @ exp @ !! opsUse u anlr @ Lsyl (!! b7_stdoutOne e u t) @ iand (iand an3l anrl)
				(iand anrr anlr)))
		(theorem F pub b7_fullStdout ((bound s k t set))
			#"E. s E. k E. t (b7_segment s k t s /\ b7_stdout t b7_bytesA)"
			'(ax_mp (!! b7_fullA s k e t) @ !! eximi s @ !! eximi k @ !! eex e @ !! eximi t @ iand anll
				(Lmpd (La1i b7_bytesASeq) (sylc (!! b7_singleStdout e t) anlr anr))))
		(theorem F pub b7_fullExpansion ((bound h a c t set))
			#"E. h E. a E. t E. c ((b7_single a c /\ b7_segment h a t h) /\ (b7_expand b7_writeGraph h c t h /\ b7_stdout t b7_bytesA))"
			'(ax_mp (!! b7_fullStdout h a t) @ !! eximi h @ !! eximi a @ !! eximi t @ mpi
				(!! b7_singleBuild c) @ !! eximd c @ exp @ iand (iand anr anll)
				(iand (sylc b7_writeOne anll anr) anlr)))))
