# Transpiled once from R0.2b/library/invariant.mm1 at 4f711e0a82fc; this is the source
(define-library (logic nat invariant)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (logic nat fold) F) logic/nat/fold:)
		(prefix (only (logic nat injective) F) logic/nat/injective:))
	(export F)
	(begin
		(define F (unit "logic/nat/invariant"))
		(import-unit F logic/nat/fold:F)
		(import-unit F logic/nat/injective:F)
		(def F relationClass ((bound a b set) (P (wff a b)) (dummy p set)) class
			#"{p | E. a E. b (zOp a b p /\ P)}")
		(theorem F pairEqOut ((a b p t set)) #"p =s t -> (zOp a b p <-> zOp a b t)"
			'(!! exeqd s @ !! exeqd u @ aneq2d @ !! aleqd i @ bieq1d @ ibid ax_9 (Lsyl ax_9 eqcom)))
		(theorem F relationBit ((bound a b set) (P (wff a b)) (p set))
			#"p ec. relationClass a b P <-> E. a E. b (zOp a b p /\ P)"
			'(!! foldBeta t @ !! exeqd a @ !! exeqd b @ aneq1d pairEqOut))
		(theorem F packTwo
			((n v set) (bound a b set) (phi (wff a b)) (q wff) (h #"a =s n -> b =s v -> q -> phi"))
			#"q -> E. a E. b phi"
			'(!! put a @ exp @ !! put b @ Lcom12 @ exp @ Lmpd anlr @ Lmpd anr (Lsyl h anll)))
		(theorem F relBody
			((n v p set) (bound a b set) (P (wff a b)) (q wff) (h #"a =s n -> b =s v -> (P <-> q)"))
			#"zOp n v p -> ((E. a E. b (zOp a b p /\ P)) <-> q)"
			'(ibid
				(Lcom12 @ !! eex a @ !! eex b @ Lcom12 @ exp @ Lmpd anrr @ Lsyl Lbi1 @ Lmpd
					(anrd @ sylc opInject anrl anl) (Lsyl h (anld @ sylc opInject anrl anl)))
				(exp @ !! packTwo a b @ exp @ exp @ iand
					(mpbird (bitrd (Lsyl fOpL anll) (Lsyl fOpR anlr)) anrl)
					(mpbird (Lmpd anlr (Lsyl h anll)) anrr))))
		(theorem F relationAt
			((n v set) (bound a b set) (P (wff a b)) (q wff) (h #"a =s n -> b =s v -> (P <-> q)"))
			#"iterEdge n v (relationClass a b P) <-> q"
			'(ibii (!! eex p @ mpbid (Lsyl (syl5bb relationBit (relBody h)) anl) anr)
				(mpi (! orderedPairExists n v p) @ !! eximd p @ exp @ iand anr
					(mpbird (Lsyl (syl5bb relationBit (relBody h)) anr) anl))))
		(theorem F edgeL ((a b v set) (R class)) #"a =s b -> (iterEdge a v R <-> iterEdge b v R)"
			'(!! exeqd p @ aneq1d fOpL))
		(theorem F edgeR ((a b n set) (R class)) #"a =s b -> (iterEdge n a R <-> iterEdge n b R)"
			'(!! exeqd p @ aneq1d fOpR))
		(def F local within ((C I set) (P class) (dummy a b p set)) wff
			#"A. p (p es. I <-> p es. C /\ E. a E. b (zOp a b p /\ iterEdge a b P))")
		(theorem F withinExists ((C set) (P class) (bound I set)) #"E. I within C I P"
			'(! separate C I p #"E. a E. b (zOp a b p /\ iterEdge a b P)"))
		(theorem F withinAt ((C I set) (P class) (bound p a b set))
			#"within C I P -> (p es. I <-> p es. C /\ E. a E. b (zOp a b p /\ iterEdge a b P))"
			'eal)
		(theorem F coordEq ((a b n v set) (P class))
			#"a =s n -> b =s v -> (iterEdge a b P <-> iterEdge n v P)"
			'(exp @ bitrd (Lsyl edgeL anl) (Lsyl edgeR anr)))
		(theorem F withinCell ((n v C I set) (P class))
			#"within C I P -> (cell n v I <-> cell n v C /\ iterEdge n v P)"
			'(ibid
				(Lcom12 @ !! eex p @ Lcom12 @ exp @ iand
					(Lsyl (!! iex p) @ iand anrl @ anld @ mpbid (Lsyl (!! withinAt p a b) anl) anrr)
					(mpbid (Lsyl (!! relBody a b coordEq) anrl)
						(anrd @ mpbid (Lsyl (!! withinAt p a b) anl) anrr)))
				(exp @ Lmpd anrl @ Lcom12 @ !! eex p @ Lcom12 @ exp @ Lsyl (!! iex p) @ iand anrl
					(mpbird (Lsyl (!! withinAt p a b) anll) @ iand anrr @ mpbird
						(Lsyl (!! relBody a b coordEq) anrl) (anwl anrr)))))
		(def F foldStable ((z set) (R P class) (dummy e m n v w set)) wff
			#"(A. e (zEmpty e -> iterEdge e z P)) /\ A. n A. m A. v A. w (iterEdge n v P -> zSucc n m -> iterEdge v w R -> iterEdge m w P)")
		(theorem F stableBase ((z set) (R P class) (bound e set))
			#"foldStable z R P -> zEmpty e -> iterEdge e z P"
			(with-dummies (aux1 aux2 aux3 aux4) '(Lsyl (!! eal e) anl)))
		(theorem F stableStep ((z set) (R P class) (bound n m v w set))
			#"foldStable z R P -> iterEdge n v P -> zSucc n m -> iterEdge v w R -> iterEdge m w P"
			(with-dummies (aux1) '(Lsyl (!! eal w) @ Lsyl (!! eal v) @ Lsyl (!! eal m) @ Lsyl (!! eal n) anr)))
		(theorem F withinClosed ((C I z set) (R P class))
			#"(within C I P /\ foldStable z R P) -> foldClosed C I z R"
			'(iand
				(!! iald e @ exp @ exp @ mpbird (Lsyl withinCell an3l) @ iand anr
					(Lmpd anlr (Lsyl stableBase anllr)))
				(!! iald n @ !! iald m @ !! iald v @ !! iald w @ exp @ exp @ exp @ exp @ mpbird
					(Lsyl withinCell an5l) @ iand anr @ Lmpd anlr @ Lmpd anllr @ Lmpd
					(anrd @ mpbid (Lsyl withinCell an5l) an3lr) (Lsyl stableStep an4lr))))
		(theorem F withCarrier ((bound I set) (C z set) (R P class) (n v set))
			#"within C I P -> foldStable z R P -> foldIn C z R n v -> iterEdge n v P"
			'(exp @ exp @ anrd @ mpbid (Lsyl withinCell anll)
				(Lmpd (Lsyl withinClosed anl) (Lsyl foldLeast anr))))
		(theorem F pub foldInduction ((z set) (R P class) (n v set))
			#"foldStable z R P -> foldVal z R n v -> iterEdge n v P"
			'(Lcom12 @ !! eex C @ Lcom12 @ !! eex I withCarrier (!! withinExists I)))
		(theorem F pub foldInvariant ((z set) (R I class) (n v set) (bound c w set) (h #"c ec. I -> iterEdge c w R -> w ec. I"))
			#"z ec. I -> foldVal z R n v -> v ec. I"
			(let* ((bi '(!! relationAt a b (exp @ Lsyl (ibid ax_8b (Lsyl ax_8b eqcom)) anr))) (at `(La1i ,bi)))
				`(syld
					(Lsyl foldInduction @ iand
						(!! iald e @ exp @ mpbird ,at anl)
						(!! iald n1 @ !! iald m1 @ !! iald c @ !! iald w @ exp @ exp @ exp @ mpbird ,at @
							Lmpd anr @ Lsyl h @ mpbid ,at anllr))
					(La1i (bi1i ,bi)))))))
