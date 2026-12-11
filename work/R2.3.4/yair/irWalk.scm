# Transpiled once from R2.3.4/yair/irWalk.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.4 yair irWalk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.4 yair irData) F) R2.3.4/yair/irData:))
	(export F)
	(begin
		(define F (unit "R2.3.4/yair/irWalk"))
		(import-unit F R2.3.4/yair/irData:F)
		(theorem F ir_relMem ((bound c d o set) (R (wff c d)) (t set))
			#"t ec. ir_rel c d R <-> A. c A. o (zOp c o t -> E. d (yJc o d /\ R))"
			(fresh '(clabE @ !! aleqd c @ !! aleqd o @ imeq1d opCongP)))
		(theorem F ir_relOut
			((bound c d set) (R (wff c d)) (a b o o2 set) (S wff) (h #"c =s a -> d =s b -> (R <-> S)"))
			#"E. d (yJc o2 d /\ R) -> o2 =s o -> c =s a -> yJc o b -> S"
			'(!! eex d @ exp @ exp @ exp @ mpbid
				(sylc h anlr (sylc yJcInj (mpbid (Lsyl yJcCongO anllr) (Lsyl anl an3l)) anr)) (Lsyl anr an3l)))
		(theorem F ir_relFwd
			((bound c d o2 set) (R (wff c d)) (a b o t set) (S wff) (h #"c =s a -> d =s b -> (R <-> S)"))
			#"zOp a o t -> yJc o b -> A. c A. o2 (zOp c o2 t -> E. d (yJc o2 d /\ R)) -> S"
			'(exp @ Lcom12 @ !! get c @ Lcom12 @ !! get o2 @ exp @ exp @ exp @ Lmpd (Lsyl anr anr) @ Lmpd anlr
				@ Lmpd an3l @ Lsyl (ir_relOut h) @ Lmpd
				(mpbird (Lsyl opCongA anlr) (mpbird (Lsyl opCongB an3l) (Lsyl anl anr))) anllr))
		(theorem F ir_relBwd
			((bound c d o2 set) (R (wff c d)) (a b o t set) (S wff) (h #"c =s a -> d =s b -> (R <-> S)"))
			#"zOp a o t -> yJc o b -> S -> A. c A. o2 (zOp c o2 t -> E. d (yJc o2 d /\ R))"
			'(exp @ exp @ !! iald c @ !! iald o2 @ exp @ !! put d @ exp @ iand
				(mpbird (Lsyl yJcCong anl) @ mpbird
					(Lsyl yJcCongO @ Lsyl anr @ sylc opInject (Lsyl anr anr) (Lsyl an3l anr)) (Lsyl anllr anr))
				(mpbird (sylc h (Lsyl anl @ sylc opInject (Lsyl anr anr) (Lsyl an3l anr)) anl) (Lsyl anlr anr))))
		# A step of `ir_rel c d R` from `a` to `b` is `R` at `a`, `b`
		(theorem F ir_relStep
			((bound c d set) (R (wff c d)) (a b set) (S wff) (h #"c =s a -> d =s b -> (R <-> S)"))
			#"yStep (ir_rel c d R) a b <-> S"
			(fresh
				'(ibii
					(!! eex o @ imp @ !! eex t @ exp @ Lmpd (Lsyl (bi1i ir_relMem) anlr)
						(sylc (ir_relFwd h) anll anr))
					(!! ir_use z (La1i emptySet) @ !! ir_use o (La1i orderedPairExists) @ !! ir_use t
						(La1i orderedPairExists) @ Lsyl (!! iex o) @ iand
						(Lsyl (!! iex t) @ iand anr @ sylibr ir_relMem @ Lmpd an3l @ sylc (ir_relBwd h) anr
							(Lsyl (!! iex z) (iand anllr anlr))) (Lsyl (!! iex z) (iand anllr anlr))))))
		(theorem F ir_reachSnoc ((Pc class) (a b d set)) #"yReach Pc a b -> yStep Pc b d -> yReach Pc a d"
			(fresh
				'(!! eex T @ exp @ mpi (!! insertExists U) @ !! eximd U @ exp @ iand
					(mpbird (Lsyl insertAt anr) (orld (Lsyl anll anl)))
					(!! iald Y @ exp @ exp @ Lmpd (Lsyl anr (Lsyl anl anll)) @ Lmpd
						(mpbird (Lsyl insertAt (Lsyl anr anll)) (orrd eqidd)) @ Lmpd
						(Lmpd
							(sylc closedMono (Lsyl (!! iald i @ syl5 orl @ bi2d insertAt) (Lsyl anr anll)) anr)
							@ Lmpd anlr @ Lsyl reachAt (Lsyl anlr (Lsyl anl anll))) @ Lsyl closedAt anr))))
		(theorem F ir_reachMem ((bound w set) (Pc class) (a x set))
			#"x ec. {w | yReach Pc a w} <-> yReach Pc a x"
			'(clabE reachCongR))
		(theorem F ir_reachTrans ((Pc class) (a b d set)) #"yReach Pc a b -> yReach Pc b d -> yReach Pc a d"
			(fresh
				'(syl6 (bi1i ir_reachMem) @ Lsyl
					(reachInd @ sylbi ir_reachMem @ syl6 (bi2i ir_reachMem) ir_reachSnoc) (bi2i ir_reachMem))))
		(theorem F ir_casesMem ((bound x w set) (Pc class) (a c set))
			#"c ec. {x | a =s x \/ E. w (yStep Pc a w /\ yReach Pc w x)} <-> a =s c \/ E. w (yStep Pc a w /\ yReach Pc w c)"
			'(clabE @ oreqd eqeq2 (!! exeqd w @ aneq2d reachCongR)))
		(theorem F ir_reachCases ((bound w set) (Pc class) (a d set))
			#"yReach Pc a d -> a =s d \/ E. w (yStep Pc a w /\ yReach Pc w d)"
			(fresh
				'(Lsyl (bi1i ir_casesMem) @ reachInd
					(sylbi ir_casesMem @ syl6 (bi2i ir_casesMem) @ eori
						(exp @ orrd @ !! put w @ exp @ iand
							(mpbird (Lsyl stepCongR anl) (Lsyl (mpbird (Lsyl stepCongL anl) anr) anr))
							(Lsyl (mpbiri reachRefl reachCongL) anl))
						(syl6 orr @ Lsyl
							(!! eex v @ exp @ !! put w @ exp @ iand
								(mpbird (Lsyl stepCongR anl) (Lsyl anll anr))
								(mpbird (Lsyl reachCongL anl) (Lsyl (sylc ir_reachSnoc anlr anr) anr)))
							(!! eex w @ !! put v @ exp @ iand (mpbird (Lsyl stepCongR anl) anrl)
								(mpbird (Lsyl reachCongL anl) anrr)))) (mpbir ir_casesMem (orl eqid)))))
		(theorem F ir_lkCong ((c d a b set)) #"c =s a -> d =s b -> (ir_lkStep c d <-> ir_lkStep a b)"
			(fresh
				'(exp @ !! exeqd i @ !! exeqd g @ !! exeqd j @ !! exeqd h @ !! exeqd x @ aneq1d @ aneq1d @
					aneqd (Lsyl opCongP anl) (Lsyl opCongP anr))))
		(theorem F ir_lkStepE ((a b set)) #"yStep ir_lkW a b <-> ir_lkStep a b"
			(fresh '(ir_relStep ir_lkCong)))
		(theorem F ir_lkFwd ((i j x h g c w set))
			#"i = ir_s j -> zOp x h g -> zOp i g c -> ir_lkStep c w -> zOp j h w"
			(fresh
				'(exp @ exp @ Lcom12 @ !! eex i2 @ !! eex g2 @ !! eex j2 @ !! eex h2 @ !! eex x2 @ Lcom12 @
					exp @ mpbid
					(Lsyl opCongB @ Lsyl anr @ sylc opInject
						(mpbid (Lsyl opCongP @ Lsyl anr @ sylc opInject (Lsyl an3l anr) (Lsyl anr anl))
							(Lsyl anr anr)) (Lsyl anlr anl))
					(mpbid
						(Lsyl opCongA @ Lsyl ir_sInjS @ mEqTrd (Lsyl ir_eqcom (Lsyl anlr anr)) @ mEqTrd
							(Lsyl (bi2i mSetEq) @ Lsyl anl @ sylc opInject (Lsyl an3l anr) (Lsyl anr anl))
							(Lsyl anll anl)) (Lsyl anllr anr)))))
		(theorem F ir_lkBwd ((i j x h g c w set))
			#"i = ir_s j -> zOp x h g -> zOp i g c -> zOp j h w -> ir_lkStep c w"
			(fresh
				'(exp @ exp @ exp @ !! put i2 @ Lcom12 @ exp @ !! put g2 @ Lcom12 @ exp @ !! put j2 @ Lcom12 @
					exp @ !! put h2 @ Lcom12 @ exp @ !! put x2 @ Lcom12 @ exp @ iand
					(iand
						(iand (mpbird (Lsyl opCongA an4lr) (mpbird (Lsyl opCongB an3lr) (Lsyl anlr an5l)))
							(mpbird (Lsyl opCongA anllr) (mpbird (Lsyl opCongB anlr) (Lsyl anr an5l))))
						(mEqTrd (Lsyl (bi2i mSetEq) an4lr) @ mEqTrd (Lsyl an3l an5l) @ sylc ir_pairEq
							(La1i mEqId) (Lsyl (bi2i mSetEq) (Lsyl eqcom anllr))))
					(mpbird (Lsyl opCongA anr) @ mpbird (Lsyl opCongB anlr) @ mpbird (Lsyl opCongP an3lr)
						(Lsyl anllr an5l)))))
		(theorem F ir_lkNoZ ((z y d w set)) #"zEmpty z -> zOp z y d -> ~ ir_lkStep d w"
			(fresh
				'(exp @ Lsyl inot @ Lcom12 @ !! eex i @ !! eex g @ !! eex j @ !! eex h @ !! eex x @ exp @ sylc
					absurd (La1i ir_sNeCz) @ mEqTrd (Lsyl ir_eqcom (Lsyl anlr anl)) @ mEqTrd
					(Lsyl (bi2i mSetEq) @ Lsyl anl @ sylc opInject (Lsyl an3l anl) (Lsyl anr anr))
					(Lsyl (bi1i ir_emptyCz) (Lsyl anl anr)))))
		(theorem F ir_lkDet ((c w w2 set)) #"ir_lkStep c w -> ir_lkStep c w2 -> w =s w2"
			(fresh
				'(!! eex i @ !! eex g @ !! eex j @ !! eex h @ !! eex x @ exp @ sylc opUnique (Lsyl anllr anl)
					(Lmpd anr @ Lmpd (Lsyl an3l anl) @ Lmpd (Lsyl anr anl) @ Lsyl ir_lkFwd (Lsyl anlr anl)))))
		(theorem F ir_lookZero ((g z x h y set)) #"zEmpty z -> zOp x h g -> (ir_look g z y <-> y =s x)"
			(fresh
				'(exp @ ibid
					(Lcom12 @ !! eex c @ !! eex d @ !! eex z2 @ !! eex h2 @ !! eex y2 @ Lcom12 @ exp @ Lmpd
						(Lsyl ir_reachCases (Lsyl anr anr)) @ eord
						(exp @ Lsyl anl @ sylc opInject
							(mpbid
								(Lsyl opCongP @ Lsyl anr @ sylc opInject (mpbird (Lsyl opCongP anr) (Lsyl anlr (Lsyl anr anl))) (Lsyl an4l (Lsyl anr anl)))
								(Lsyl anllr (Lsyl anr anl))) (Lsyl anr (Lsyl anl anl)))
						(Lsyl absurd @ nexd @ Lsyl (con3 anl) @ Lsyl (con3 (bi1i ir_lkStepE)) @ sylc ir_lkNoZ
							(Lsyl anl anl) (Lsyl an4l anr)))
					(exp @ !! ir_use c (La1i orderedPairExists) @ Lsyl (!! iex c) @ !! put d @ Lcom12 @ exp @
						!! put z2 @ Lcom12 @ exp @ !! put h2 @ Lcom12 @ exp @ !! put y2 @ Lcom12 @ exp @ iand
						(iand
							(iand
								(iand (Lsyl anr an4l) (mpbird (Lsyl emptyCong anllr) (Lsyl anll (Lsyl anl an4l))))
								(mpbird (Lsyl opCongA (Lsyl anr (Lsyl anl an4l))) @ mpbird (Lsyl opCongB anlr) @ mpbird (Lsyl opCongP anr) (Lsyl anlr (Lsyl anl an4l))))
							(mpbird (Lsyl opCongA anllr) @ mpbird (Lsyl opCongB anr) @ mpbird
								(Lsyl opCongP an3lr) (Lsyl anr an4l)))
						(mpbiri reachRefl (Lsyl reachCongR an3lr))))))
		(theorem F ir_lookSucc ((g i j x h y set))
			#"i = ir_s j -> zOp x h g -> (ir_look g i y <-> ir_look h j y)"
			(fresh
				'(exp @ ibid
					(Lcom12 @ !! eex c @ !! eex d @ !! eex z2 @ !! eex h2 @ !! eex y2 @ Lcom12 @ exp @ Lmpd
						(Lsyl ir_reachCases (Lsyl anr anr)) @ eord
						(exp @ sylc absurd (La1i ir_sNeCz) @ mEqTrd (Lsyl ir_eqcom (Lsyl anl (Lsyl anl anl)))
							@ mEqTrd
							(Lsyl (bi2i mSetEq) @ Lsyl anl @ sylc opInject (Lsyl an4l (Lsyl anr anl))
								(mpbird (Lsyl opCongP anr) (Lsyl anlr (Lsyl anr anl))))
							(Lsyl (bi1i ir_emptyCz) (Lsyl an3lr (Lsyl anr anl))))
						(Lcom12 @ !! eex w @ Lcom12 @ exp @ Lsyl (!! iex w) @ Lsyl (!! iex d) @ Lsyl
							(!! iex z2) @ Lsyl (!! iex h2) @ Lsyl (!! iex y2) @ iand
							(iand
								(iand (iand (Lmpd (Lsyl (bi1i ir_lkStepE) anrl) @ Lmpd (Lsyl an4l (Lsyl anr anl)) @ Lmpd (Lsyl anr (Lsyl anl anl)) @ Lsyl ir_lkFwd (Lsyl anl (Lsyl anl anl))) (Lsyl an3lr (Lsyl anr anl))) (Lsyl anllr (Lsyl anr anl)))
								(Lsyl anlr (Lsyl anr anl))) anrr))
					(Lcom12 @ !! eex c2 @ !! eex d @ !! eex z2 @ !! eex h2 @ !! eex y2 @ Lcom12 @ exp @ !!
						ir_use c (La1i orderedPairExists) @ Lsyl (!! iex c) @ Lsyl (!! iex d) @ Lsyl
						(!! iex z2) @ Lsyl (!! iex h2) @ Lsyl (!! iex y2) @ iand
						(iand (iand (iand anr (Lsyl an3lr (Lsyl anr anl))) (Lsyl anllr (Lsyl anr anl)))
							(Lsyl anlr (Lsyl anr anl)))
						(sylc reachCons
							(sylibr ir_lkStepE @ Lmpd (Lsyl an4l (Lsyl anr anl)) @ Lmpd anr @ Lmpd
								(Lsyl anr (Lsyl anl anl)) @ Lsyl ir_lkBwd (Lsyl anl (Lsyl anl anl)))
							(Lsyl anr (Lsyl anr anl)))))))
		(theorem F ir_lkStop ((z y d w set)) #"zEmpty z -> zOp z y d -> ~ yStep ir_lkW d w"
			'(syl6 (con3 (bi1i ir_lkStepE)) ir_lkNoZ))
		(theorem F ir_lkEnd ((z y d e set)) #"zEmpty z -> zOp z y d -> yReach ir_lkW d e -> d =s e"
			(fresh
				'(exp @ syl5 ir_reachCases @ eord idd
					(Lsyl absurd @ nexd @ Lsyl (con3 anl) @ sylc ir_lkStop anl anr))))
		(theorem F ir_detMem ((bound x u set) (e c set))
			#"c ec. {x | A. u ~ yStep ir_lkW e u -> yReach ir_lkW x e} <-> (A. u ~ yStep ir_lkW e u -> yReach ir_lkW c e)"
			'(clabE @ imeq2d reachCongL))
		(theorem F ir_lkClosed ((bound x u set) (e a b set))
			#"a ec. {x | A. u ~ yStep ir_lkW e u -> yReach ir_lkW x e} -> yStep ir_lkW a b -> b ec. {x | A. u ~ yStep ir_lkW e u -> yReach ir_lkW x e}"
			(fresh
				'(sylbi ir_detMem @ syl6 (bi2i ir_detMem) @ exp @ exp @ Lmpd
					(Lsyl ir_reachCases (Lmpd anr anll)) @ eord
					(exp @ sylc absurd (Lsyl (!! get u @ bi1d @ noteqd stepCongR) (Lsyl anr anl))
						(mpbid (Lsyl stepCongL anr) (Lsyl anlr anl)))
					(Lcom12 @ !! eex w @ Lcom12 @ exp @ mpbid
						(Lsyl reachCongL @ sylc ir_lkDet (Lsyl (bi1i ir_lkStepE) anrl)
							(Lsyl (bi1i ir_lkStepE) (Lsyl anlr anl))) anrr))))
		(theorem F ir_lookFun ((g i x y set)) #"ir_look g i x -> ir_look g i y -> x =s y"
			(fresh
				'(!! eex c1 @ !! eex d1 @ !! eex z1 @ !! eex h1 @ !! eex y1 @ Lcom12 @ !! eex c2 @ !! eex d2 @
					!! eex z2 @ !! eex h2 @ !! eex y2 @ Lcom12 @ exp @ Lsyl anl @ sylc opInject
					(mpbid
						(Lsyl opCongP @ Lsyl anr @ sylc opInject
							(mpbid
								(Lsyl opCongP @ Lmpd (Lmpd (!! iald u @ sylc ir_lkStop (Lsyl an3lr anr) (Lsyl anlr anr)) @ Lsyl (bi1i ir_detMem) @ sylc (reachInd ir_lkClosed) (sylibr ir_detMem @ a1d @ mpbird (Lsyl reachCongL @ sylc opUnique (Lsyl an4l anl) (Lsyl an4l anr)) (Lsyl anr anr)) (Lsyl anr anl)) (sylc ir_lkEnd (Lsyl an3lr anl) (Lsyl anlr anl)))
								(Lsyl anlr anl)) (Lsyl anlr anr)) (Lsyl anllr anl)) (Lsyl anllr anr))))
		(theorem F ir_elCong ((A B P class)) #"A = B -> (A e. P <-> B e. P)"
			(fresh '(!! exeqd y @ aneq1d ir_eqeq2)))
		(theorem F ir_valCong ((V P class) (t x t2 x2 set))
			#"t =s t2 -> x =s x2 -> (ir_val V P t x <-> ir_val V P t2 x2)"
			(fresh
				'(exp @ oreqd
					(oreqd
						(oreqd
							(oreqd
								(oreqd (oreqd (aneqd (Lsyl ir_eqeq1 (Lsyl (bi2i mSetEq) anl)) (Lsyl wWCong anr)) (aneqd (Lsyl ir_eqeq1 (Lsyl (bi2i mSetEq) anl)) (Lsyl wWCong anr))) (aneqd (Lsyl ir_eqeq1 (Lsyl (bi2i mSetEq) anl)) (Lsyl wWCong anr)))
								(!! exeqd s @ aneqd (Lsyl ir_eqeq1 (Lsyl (bi2i mSetEq) anl)) @ !! exeqd b @ Lsyl ir_elCong @ sylc ir_pairEq (Lsyl (bi2i mSetEq) anr) (La1i mEqId)))
							(!! exeqd w @ Lsyl ir_eqeq1 (Lsyl (bi2i mSetEq) anl)))
						(!! exeqd w @ !! exeqd e @ Lsyl ir_eqeq1 (Lsyl (bi2i mSetEq) anl)))
					(aneqd (Lsyl ir_eqeq1 (Lsyl (bi2i mSetEq) anl))
						(!! exeqd e @ !! exeqd w @ aneq1d @ aneq1d @ Lsyl ir_eqeq1 (Lsyl (bi2i mSetEq) anr))))))
		(theorem F ir_tyCong ((V P class) (c d a b set))
			#"c =s a -> d =s b -> (ir_tyStep V P c d <-> ir_tyStep V P a b)"
			(fresh
				'(exp @ !! exeqd a2 @ !! exeqd b2 @ !! exeqd x @ !! exeqd l @ !! exeqd t @ !! exeqd m @ aneqd
					(aneq1d @ aneq1d @ aneq1d (Lsyl opCongP anl)) (Lsyl opCongP anr))))
		(theorem F ir_tyStepE ((V P class) (a b set)) #"yStep (ir_tyW V P) a b <-> ir_tyStep V P a b"
			(fresh '(ir_relStep ir_tyCong)))
		(theorem F ir_tyFwd ((V P class) (a b x l t L c w set))
			#"zOp x l a -> zOp t L b -> zOp a b c -> ir_tyStep V P c w -> ir_val V P t x /\ zOp l L w"
			(fresh
				'(exp @ exp @ Lcom12 @ !! eex a2 @ !! eex b2 @ !! eex x2 @ !! eex l2 @ !! eex t2 @ !! eex m2 @
					Lcom12 @ exp @ iand
					(mpbid
						(sylc ir_valCong
							(Lsyl anl @ sylc opInject
								(mpbid (Lsyl opCongP @ Lsyl anr @ sylc opInject (Lsyl an4l anr) (Lsyl anr anl)) (Lsyl anllr anr))
								(Lsyl anlr anl))
							(Lsyl anl @ sylc opInject
								(mpbid (Lsyl opCongP @ Lsyl anl @ sylc opInject (Lsyl an4l anr) (Lsyl anr anl)) (Lsyl an3lr anr))
								(Lsyl anll anl))) (Lsyl anlr anr))
					(mpbid
						(Lsyl opCongB @ Lsyl anr @ sylc opInject
							(mpbid (Lsyl opCongP @ Lsyl anr @ sylc opInject (Lsyl an4l anr) (Lsyl anr anl))
								(Lsyl anllr anr)) (Lsyl anlr anl))
						(mpbid
							(Lsyl opCongA @ Lsyl anr @ sylc opInject
								(mpbid (Lsyl opCongP @ Lsyl anl @ sylc opInject (Lsyl an4l anr) (Lsyl anr anl)) (Lsyl an3lr anr))
								(Lsyl anll anl)) (Lsyl anr anr))))))
		(theorem F ir_tyBwd ((V P class) (a b x l t L c w set))
			#"zOp x l a -> zOp t L b -> zOp a b c -> ir_val V P t x -> zOp l L w -> ir_tyStep V P c w"
			(fresh
				'(exp @ exp @ exp @ exp @ !! put a2 @ Lcom12 @ exp @ !! put b2 @ Lcom12 @ exp @ !! put x2 @
					Lcom12 @ exp @ !! put l2 @ Lcom12 @ exp @ !! put t2 @ Lcom12 @ exp @ !! put m2 @ Lcom12 @
					exp @ iand
					(iand
						(iand
							(iand
								(mpbird (Lsyl opCongA an5lr) @ mpbird (Lsyl opCongB an4lr) (Lsyl anllr an6l))
								(mpbird (Lsyl opCongA an3lr) @ mpbird (Lsyl opCongB anllr) @ mpbird (Lsyl opCongP an5lr) (Lsyl an4l an6l)))
							(mpbird (Lsyl opCongA anlr) @ mpbird (Lsyl opCongB anr) @ mpbird
								(Lsyl opCongP an4lr) (Lsyl an3lr an6l)))
						(mpbird (sylc ir_valCong anlr an3lr) (Lsyl anlr an6l)))
					(mpbird (Lsyl opCongA anllr) @ mpbird (Lsyl opCongB anr) (Lsyl anr an6l)))))
		(theorem F ir_tyNoEnd ((V P class) (l z c w set)) #"zEmpty z -> zOp l z c -> ~ ir_tyStep V P c w"
			(fresh
				'(exp @ Lsyl inot @ Lcom12 @ !! eex a @ !! eex b @ !! eex x @ !! eex l2 @ !! eex t @ !! eex m
					@ exp @ sylc absurd (Lsyl opNonEmpty (Lsyl anllr anl))
					(mpbird (Lsyl emptyCong @ Lsyl anr @ sylc opInject (Lsyl an4l anl) (Lsyl anr anr))
						(Lsyl anl anr)))))
		(theorem F ir_tyStop ((V P class) (l z c w set)) #"zEmpty z -> zOp l z c -> ~ yStep (ir_tyW V P) c w"
			'(syl6 (con3 (bi1i ir_tyStepE)) ir_tyNoEnd))
		(theorem F ir_typedCons ((V P class) (a b x l t L set))
			#"zOp x l a -> zOp t L b -> (ir_typed V P a b <-> ir_val V P t x /\ ir_typed V P l L)"
			(fresh
				'(exp @ ibid
					(Lcom12 @ !! eex c @ !! eex d @ !! eex s @ !! eex n @ !! eex y @ !! eex z @ Lcom12 @ exp @
						Lmpd (Lsyl ir_reachCases (Lsyl anr anr)) @ eord
						(exp @ sylc absurd (Lsyl opNonEmpty (Lsyl anr (Lsyl anl anl)))
							(mpbird
								(Lsyl emptyCong @ Lsyl anr @ sylc opInject (Lsyl an5l (Lsyl anr anl)) (mpbird (Lsyl opCongP anr) (Lsyl anlr (Lsyl anr anl))))
								(Lsyl anllr (Lsyl anr anl))))
						(Lcom12 @ !! eex w @ Lcom12 @ exp @ iand
							(Lsyl anl @ Lmpd (Lsyl (bi1i ir_tyStepE) anrl) @ Lmpd (Lsyl an5l (Lsyl anr anl)) @
								Lmpd (Lsyl anr (Lsyl anl anl)) @ Lsyl ir_tyFwd (Lsyl anl (Lsyl anl anl)))
							(Lsyl (!! iex w) @ Lsyl (!! iex d) @ Lsyl (!! iex s) @ Lsyl (!! iex n) @ Lsyl
								(!! iex y) @ Lsyl (!! iex z) @ iand
								(iand (iand (iand (iand (Lsyl anr @ Lmpd (Lsyl (bi1i ir_tyStepE) anrl) @ Lmpd (Lsyl an5l (Lsyl anr anl)) @ Lmpd (Lsyl anr (Lsyl anl anl)) @ Lsyl ir_tyFwd (Lsyl anl (Lsyl anl anl))) (Lsyl an4lr (Lsyl anr anl))) (Lsyl an3lr (Lsyl anr anl))) (Lsyl anllr (Lsyl anr anl))) (Lsyl anlr (Lsyl anr anl)))
								anrr)))
					(impd @ exp @ Lcom12 @ !! eex c2 @ !! eex d @ !! eex s @ !! eex n @ !! eex y @ !! eex z @
						Lcom12 @ exp @ !! ir_use c (La1i orderedPairExists) @ Lsyl (!! iex c) @ Lsyl
						(!! iex d) @ Lsyl (!! iex s) @ Lsyl (!! iex n) @ Lsyl (!! iex y) @ Lsyl (!! iex z) @
						iand
						(iand
							(iand (iand (iand anr (Lsyl an4lr (Lsyl anr anl))) (Lsyl an3lr (Lsyl anr anl)))
								(Lsyl anllr (Lsyl anr anl))) (Lsyl anlr (Lsyl anr anl)))
						(sylc reachCons
							(sylibr ir_tyStepE @ Lmpd (Lsyl an5l (Lsyl anr anl)) @ Lmpd
								(Lsyl anr (Lsyl anl anl)) @ Lmpd anr @ Lmpd
								(Lsyl anr (Lsyl anl (Lsyl anl anl))) @ Lsyl ir_tyBwd
								(Lsyl anl (Lsyl anl (Lsyl anl anl)))) (Lsyl anr (Lsyl anr anl)))))))
		(theorem F ir_snRen ((bound s n set) (s2 n2 l set))
			#"zEmpty n2 -> zOp s2 n2 l -> E. s E. n (zEmpty n /\ zOp s n l)"
			'(exp @ !! put s @ Lcom12 @ exp @ !! put n @ Lcom12 @ exp @ iand
				(mpbird (Lsyl emptyCong anr) an3l)
				(mpbird (Lsyl opCongA anlr) @ mpbird (Lsyl opCongB anr) anllr)))
		(theorem F ir_typedEnd ((bound s n set) (V P class) (l z set))
			#"zEmpty z -> (ir_typed V P l z <-> E. s E. n (zEmpty n /\ zOp s n l))"
			(fresh
				'(ibid
					(Lcom12 @ !! eex c @ !! eex d @ !! eex s2 @ !! eex n2 @ !! eex y @ !! eex z2 @ Lcom12 @
						exp @ Lmpd (Lsyl ir_reachCases (Lsyl anr anr)) @ eord
						(exp @ sylc ir_snRen (Lsyl an3lr (Lsyl anr anl)) @ mpbird
							(Lsyl opCongP @ Lsyl anl @ sylc opInject (Lsyl an5l (Lsyl anr anl))
								(mpbird (Lsyl opCongP anr) (Lsyl anlr (Lsyl anr anl))))
							(Lsyl an4lr (Lsyl anr anl)))
						(Lsyl absurd @ nexd @ Lsyl (con3 anl) @ sylc ir_tyStop anl (Lsyl an5l anr)))
					(Lcom12 @ !! eex s @ !! eex n @ Lcom12 @ exp @ !! ir_use c (La1i orderedPairExists) @ Lsyl
						(!! iex c) @ !! put d @ Lcom12 @ exp @ Lsyl (!! iex s) @ Lsyl (!! iex n) @ !! put y @
						Lcom12 @ exp @ !! put z2 @ Lcom12 @ exp @ iand
						(iand
							(iand
								(iand (iand (Lsyl anr an3l) (mpbird (Lsyl opCongP anlr) (Lsyl anrr (Lsyl anl an3l)))) (Lsyl anrl (Lsyl anl an3l)))
								(mpbird (Lsyl emptyCong anr) (Lsyl anll an3l)))
							(mpbird (Lsyl opCongA anlr) @ mpbird (Lsyl opCongB anr) @ mpbird
								(Lsyl opCongP anllr) (Lsyl anr an3l)))
						(mpbiri reachRefl (Lsyl reachCongR anllr))))))
		(theorem F ir_typedCong ((V P class) (l L l2 L2 set))
			#"l =s l2 -> L =s L2 -> (ir_typed V P l L <-> ir_typed V P l2 L2)"
			(fresh
				'(exp @ !! exeqd c @ !! exeqd d @ !! exeqd s @ !! exeqd n @ !! exeqd y @ !! exeqd z @ aneq1d @
					aneq1d @ aneq1d @ aneq1d @ aneq1d @ bitrd (Lsyl opCongA anl) (Lsyl opCongB anr))))
		(theorem F ir_lookCong ((g i x g2 i2 x2 set))
			#"g =s g2 -> i =s i2 -> x =s x2 -> (ir_look g i x <-> ir_look g2 i2 x2)"
			(fresh
				'(exp @ exp @ !! exeqd c @ !! exeqd d @ !! exeqd z @ !! exeqd h @ !! exeqd y @ aneq1d @ aneq1d
					@ aneqd (aneq1d @ bitrd (Lsyl opCongA anlr) (Lsyl opCongB anll)) (Lsyl opCongA anr))))
		(theorem F ir_consRen ((bound u H set) (x h g set)) #"zOp x h g -> E. u E. H zOp u H g"
			'(!! put u @ exp @ !! put H @ exp @ mpbird (Lsyl opCongA (Lsyl anl anr)) @ mpbird
				(Lsyl opCongB anl) (Lsyl anr anr)))
		# A list with a successful lookup is a cons
		(theorem F ir_lookNE ((bound u H set) (g i x set)) #"ir_look g i x -> E. u E. H zOp u H g"
			(fresh
				'(!! eex c @ !! eex d @ !! eex z @ !! eex h @ !! eex y @ Lmpd (Lsyl ir_reachCases anr) @ eord
					(exp @ Lsyl ir_consRen @ mpbird
						(Lsyl opCongP @ Lsyl anr @ sylc opInject (Lsyl an4l anl)
							(mpbird (Lsyl opCongP anr) (Lsyl anlr anl))) (Lsyl anllr anl))
					(Lcom12 @ !! eex w @ Lcom12 @ exp @ Lmpd (Lsyl (bi1i ir_lkStepE) anrl) @ Lcom12 @ !! eex
						i2 @ !! eex g2 @ !! eex j2 @ !! eex h2 @ !! eex x2 @ Lcom12 @ exp @ Lsyl ir_consRen @
						mpbid
						(Lsyl opCongP @ Lsyl anr @ sylc opInject (Lsyl an3l anr) (Lsyl an4l (Lsyl anl anl)))
						(Lsyl anr anr)))))
		(theorem F ir_tlMem ((bound c j h H set) (V P class) (t e set))
			#"e ec. {c | E. j E. h E. H (zOp j h c /\ ir_typed V P h H /\ ir_look H j t)} <-> E. j E. h E. H (zOp j h e /\ ir_typed V P h H /\ ir_look H j t)"
			'(clabE @ !! exeqd j @ !! exeqd h @ !! exeqd H @ aneq1d @ aneq1d opCongP))
		(theorem F ir_tlRen ((bound j h H j2 h2 H2 set) (V P class) (t c set))
			#"E. j E. h E. H (zOp j h c /\ ir_typed V P h H /\ ir_look H j t) -> E. j2 E. h2 E. H2 (zOp j2 h2 c /\ ir_typed V P h2 H2 /\ ir_look H2 j2 t)"
			'(!! eex j @ !! eex h @ !! eex H @ !! put j2 @ Lcom12 @ exp @ !! put h2 @ Lcom12 @ exp @ !! put H2
				@ Lcom12 @ exp @ iand
				(iand (mpbird (Lsyl opCongA anllr) @ mpbird (Lsyl opCongB anlr) (Lsyl anll an3l))
					(mpbird (sylc ir_typedCong anlr anr) (Lsyl anlr an3l)))
				(mpbird (Lmpd eqidd @ sylc ir_lookCong anr anllr) (Lsyl anr an3l))))
		(theorem F ir_tlClosed ((bound c j h H set) (V P class) (t a b set))
			#"a ec. {c | E. j E. h E. H (zOp j h c /\ ir_typed V P h H /\ ir_look H j t)} -> yStep ir_lkW a b -> b ec. {c | E. j E. h E. H (zOp j h c /\ ir_typed V P h H /\ ir_look H j t)}"
			(fresh
				'(sylbi ir_tlMem @ syl6 (bi2i ir_tlMem) @ Lsyl
					(!! eex j2 @ !! eex h2 @ !! eex H2 @ exp @ Lmpd (Lsyl (bi1i ir_lkStepE) anr) @ Lcom12 @ !!
						eex i @ !! eex g @ !! eex j3 @ !! eex h3 @ !! eex x3 @ Lcom12 @ exp @ Lmpd
						(Lsyl ir_lookNE (Lsyl anr (Lsyl anl anl))) @ Lcom12 @ !! eex u @ !! eex H3 @ Lcom12 @
						exp @ !! put j @ Lcom12 @ exp @ !! put h @ Lcom12 @ exp @ !! put H @ Lcom12 @ exp @
						iand
						(iand
							(mpbird (Lsyl opCongA anllr) @ mpbird (Lsyl opCongB anlr)
								(Lsyl anllr (Lsyl anr (Lsyl anl an3l))))
							(mpbird (sylc ir_typedCong anlr anr) @ Lsyl anr @ mpbid
								(sylc ir_typedCons (mpbid (Lsyl opCongP @ Lsyl anr @ sylc opInject (Lsyl an3l (Lsyl anr (Lsyl anl an3l))) (Lsyl anll (Lsyl anl (Lsyl anl (Lsyl anl an3l))))) (Lsyl anr (Lsyl anr (Lsyl anl an3l)))) (Lsyl anr an3l))
								(Lsyl anlr (Lsyl anl (Lsyl anl (Lsyl anl an3l))))))
						(mpbird (Lmpd eqidd @ sylc ir_lookCong anr anllr) @ mpbid
							(sylc ir_lookSucc
								(mEqTrd (Lsyl ir_eqcom @ Lsyl (bi2i mSetEq) @ Lsyl anl @ sylc opInject (Lsyl an3l (Lsyl anr (Lsyl anl an3l))) (Lsyl anll (Lsyl anl (Lsyl anl (Lsyl anl an3l))))) (Lsyl anlr (Lsyl anr (Lsyl anl an3l))))
								(Lsyl anr an3l)) (Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl an3l)))))) ir_tlRen)))
		(theorem F ir_tlEnd ((bound c j h H set) (V P class) (t x d z y m set))
			#"zEmpty z -> zOp z y d -> zOp x m y -> d ec. {c | E. j E. h E. H (zOp j h c /\ ir_typed V P h H /\ ir_look H j t)} -> ir_val V P t x"
			(fresh
				'(exp @ exp @ syl5 (bi1i ir_tlMem) @ Lcom12 @ !! eex j @ !! eex h @ !! eex H @ Lcom12 @ exp @
					Lmpd (Lsyl ir_lookNE (Lsyl anr anr)) @ Lcom12 @ !! eex u @ !! eex H2 @ Lcom12 @ exp @
					mpbird
					(sylc ir_valCong
						(mpbid
							(sylc ir_lookZero
								(mpbird (Lsyl emptyCong @ Lsyl anl @ sylc opInject (Lsyl anll (Lsyl anr anl)) (Lsyl anlr (Lsyl anl anl))) (Lsyl anll (Lsyl anl anl)))
								anr) (Lsyl anr (Lsyl anr anl))) eqidd) @ Lsyl anl @ mpbid
					(sylc ir_typedCons
						(mpbird
							(Lsyl opCongP @ Lsyl anr @ sylc opInject (Lsyl anll (Lsyl anr anl))
								(Lsyl anlr (Lsyl anl anl))) (Lsyl anr (Lsyl anl anl))) anr)
					(Lsyl anlr (Lsyl anr anl)))))
		(theorem F ir_tlStart ((bound c j h H set) (V P class) (t g G i e set))
			#"zOp i g e -> ir_typed V P g G -> ir_look G i t -> e ec. {c | E. j E. h E. H (zOp j h c /\ ir_typed V P h H /\ ir_look H j t)}"
			'(exp @ exp @ sylibr ir_tlMem @ !! put j @ Lcom12 @ exp @ !! put h @ Lcom12 @ exp @ !! put H @
				Lcom12 @ exp @ iand
				(iand (mpbird (Lsyl opCongA anllr) @ mpbird (Lsyl opCongB anlr) (Lsyl anll an3l))
					(mpbird (sylc ir_typedCong anlr anr) (Lsyl anlr an3l)))
				(mpbird (Lmpd eqidd @ sylc ir_lookCong anr anllr) (Lsyl anr an3l))))
		# A lookup in a typed list has the type found at the same index of its signature
		(theorem F ir_typedLook ((V P class) (g G i t x set))
			#"ir_typed V P g G -> ir_look G i t -> ir_look g i x -> ir_val V P t x"
			(fresh
				'(exp @ Lcom12 @ !! eex c @ !! eex d @ !! eex z @ !! eex h @ !! eex y @ Lcom12 @ exp @ Lmpd
					(sylc (reachInd ir_tlClosed)
						(Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anl anl) @ Lsyl ir_tlStart (Lsyl an4l anr))
						(Lsyl anr anr)) @ Lmpd (Lsyl anllr anr) @ Lmpd (Lsyl anlr anr) @ Lsyl ir_tlEnd
					(Lsyl an3lr anr))))
		(theorem F ir_tailCong ((c d a b set)) #"c =s a -> d =s b -> (ir_tailStep c d <-> ir_tailStep a b)"
			(fresh
				'(exp @ aneqd (!! exeqd x @ bitrd (Lsyl opCongB anr) (Lsyl opCongP anl))
					(noteqd (Lsyl emptyCong anr)))))
		(theorem F ir_tailStepE ((a b set)) #"yStep ir_tailW a b <-> ir_tailStep a b"
			(fresh '(ir_relStep ir_tailCong)))
		(theorem F ir_tailStop ((w n e v set)) #"zEmpty n -> zOp w n e -> ~ yStep ir_tailW e v"
			(fresh
				'(exp @ Lsyl (con3 (bi1i ir_tailStepE)) @ sylibr notan2 @ syl6 notnot1 @ Lcom12 @ !! eex x @
					Lcom12 @ exp @ mpbird (Lsyl emptyCong @ Lsyl anr @ sylc opInject anr (Lsyl anr anl))
					(Lsyl anl anl))))
		(theorem F ir_lastOne ((e w n u set)) #"zEmpty n -> zOp w n e -> (ir_last e u <-> u =s w)"
			(fresh
				'(exp @ ibid
					(Lcom12 @ !! eex d @ !! eex n2 @ Lcom12 @ exp @ Lmpd (Lsyl ir_reachCases (Lsyl anr anr)) @
						eord
						(exp @ Lsyl anl @ sylc opInject (mpbird (Lsyl opCongP anr) (Lsyl anll (Lsyl anr anl)))
							(Lsyl anr (Lsyl anl anl)))
						(Lsyl absurd @ nexd @ Lsyl (con3 anl) @ sylc ir_tailStop (Lsyl anl anl) (Lsyl anr anl)))
					(exp @ !! put d @ Lcom12 @ exp @ !! put n2 @ Lcom12 @ exp @ iand
						(iand
							(mpbird (Lsyl opCongA anllr) @ mpbird (Lsyl opCongB anr) @ mpbird
								(Lsyl opCongP anlr) (Lsyl anr an3l))
							(mpbird (Lsyl emptyCong anr) (Lsyl anl an3l)))
						(mpbiri reachRefl (Lsyl reachCongR anlr))))))
		(theorem F ir_lastCons ((e x d u set)) #"zOp x d e -> ~ zEmpty d -> (ir_last e u <-> ir_last d u)"
			(fresh
				'(exp @ ibid
					(Lcom12 @ !! eex d2 @ !! eex n @ Lcom12 @ exp @ Lmpd (Lsyl ir_reachCases (Lsyl anr anr)) @
						eord
						(exp @ sylc absurd (Lsyl anr (Lsyl anl anl)) @ mpbird
							(Lsyl emptyCong @ Lsyl anr @ sylc opInject (Lsyl anl (Lsyl anl anl))
								(mpbird (Lsyl opCongP anr) (Lsyl anll (Lsyl anr anl))))
							(Lsyl anlr (Lsyl anr anl)))
						(Lcom12 @ !! eex w @ Lcom12 @ exp @ Lsyl (!! iex d2) @ Lsyl (!! iex n) @ iand
							(Lsyl anl (Lsyl anr anl)) @ mpbid
							(Lsyl reachCongL @ Lmpd (Lsyl anl (Lsyl (bi1i ir_tailStepE) anrl)) @ Lcom12 @ !!
								eex x2 @ Lcom12 @ exp @ Lsyl anr @ sylc opInject anr
								(Lsyl anl (Lsyl anl (Lsyl anl anl)))) anrr))
					(Lcom12 @ !! eex d2 @ !! eex n @ Lcom12 @ exp @ Lsyl (!! iex d2) @ Lsyl (!! iex n) @ iand
						(Lsyl anl anr) @ sylc reachCons
						(sylibr ir_tailStepE @ iand
							(Lsyl (!! put x2 @ exp @ mpbird (Lsyl opCongA anl) anr) (Lsyl anl anl))
							(Lsyl anr anl)) (Lsyl anr anr)))))))
