# Transpiled once from R3.4a/cover.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a cover)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a coverS) F) R3.4a/coverS:)
		(prefix (only (R3.4a coverC) F) R3.4a/coverC:)
		(prefix (only (R3.4a coverF) F) R3.4a/coverF:)
		(only (R3.1.1 stage R2.2-zf.1b core cong) ws-cw))
	(export F)
	(begin
		(define F (unit "R3.4a/cover"))
		(import-unit F R3.4a/coverS:F)
		(import-unit F R3.4a/coverC:F)
		(import-unit F R3.4a/coverF:F)
		(theorem F r34c_leNlt ((A B class)) #"pNat A -> (paLT A B \/ A = B) -> ~ paLT B A"
			'(exp @ Lmpd anr @ eord
				(exp @ mtd (Lsyl ordIrrefl anll)
					(exp @ Lmpd anr @ Lmpd (Lsyl anr anl) @ Lsyl ordTrans (Lsyl anll anl)))
				(exp @ mpbird (noteqd (Lsyl word_ltCongL (opsSym anr))) (Lsyl ordIrrefl anll))))
		(theorem F r34c_seenCong ((B X Y class)) #"X = Y -> (r34_seen B X <-> r34_seen B Y)"
			(mm1-proof (tac-bind (ws-cw '(r34_seen B X) 'X) (lambda (%v1) (fresh %v1)))))
		(theorem F r34c_sqAt ((B class) (x set)) #"x ec. r34c_sq B <-> r34_seen B x"
			(fresh '(clabE @ Lsyl r34c_seenCong (bi2i mSetEq))))
		(theorem F r34c_elSq ((B C class)) #"ws_isSet C -> r34_seen B C -> C e. r34c_sq B"
			(fresh
				'(exp @ Lmpd anl @ !! opsElim x @ exp @ Lsyl (!! iex x) @ iand anr
					(mpbird (La1i r34c_sqAt) (mpbird (Lsyl r34c_seenCong anr) (Lsyl anr anl))))))
		(theorem F r34c_elSqE ((B C class)) #"C e. r34c_sq B -> r34_seen B C"
			(fresh '(!! eex x @ mpbid (Lsyl r34c_seenCong anl) (Lsyl (bi1i r34c_sqAt) anr))))
		(theorem F r34c_sqSub ((B B2 class) (bound c x set))
			#"A. c (r34_seen B c -> r34_seen B2 c) -> A. x (x ec. r34c_sq B -> x ec. r34c_sq B2)"
			'(!! iald x @ exp @ mpbird (La1i r34c_sqAt)
				(Lmpd (mpbid (La1i r34c_sqAt) anr)
					(Lsyl
						(! get c x _ _
							(bi1d
								(imeqd (Lsyl r34c_seenCong (bi2i mSetEq)) (Lsyl r34c_seenCong (bi2i mSetEq)))))
						anl))))
		(theorem F pub r34_famEx ((M D class) (bound t set))
			#"ws_valid M -> fg_deep M D -> E. t r34_fam M D t"
			'r34c_famEx)
		(theorem F pub r34_cntNat ((M D T B class)) #"pNat (r34_cnt M D T B)"
			'r34c_cqNat)
		(theorem F pub r34_cntLe ((M D T B class))
			#"r34_fam M D T -> pNat (r34_cmax M D T) /\ ~ paLT (r34_cmax M D T) (r34_cnt M D T B)"
			(fresh
				'(La1i @ iani r34c_cqNat @ ax_mp (ax_mp (!! ax_gen x (La1i seq_univAt)) r34c_cqLe)
					(ax_mp r34c_cqNat r34c_leNlt))))
		(theorem F pub r34_cntMono ((M D T B B2 class) (bound c set))
			#"r34_fam M D T -> A. c (r34_seen B c -> r34_seen B2 c) -> ~ paLT (r34_cnt M D T B2) (r34_cnt M D T B)"
			(fresh '(La1i @ Lsyl (ax_mp r34c_cqNat r34c_leNlt) @ Lsyl r34c_cqLe r34c_sqSub)))
		(theorem F pub r34_cntInc ((M D T B B2 C class) (bound c set))
			#"ws_valid M -> fg_deep M D -> r34_fam M D T -> A. c (r34_seen B c -> r34_seen B2 c) -> C e. fe_sub M -> r34_seen B2 C -> ~ r34_seen B C -> paLT (r34_cnt M D T B) (r34_cnt M D T B2)"
			(fresh
				'(exp @ exp @ exp @ exp @ exp @ exp @ Lmpd (mtd anr (La1i r34c_elSqE)) @ Lmpd
					(sylc r34c_elSq (Lsyl fgt_tySet anllr) anlr) @ Lmpd
					(Lmpd anllr @ Lmpd an4lr @ Lsyl r34c_subPos an6l) @ Lsyl r34c_cqLt (Lsyl r34c_sqSub an3lr))))
		(theorem F pub r34_sep ((M D class))
			#"ws_valid M -> fg_deep M D -> ~ fe_aEntry e. fe_sub M /\ ~ fe_aZf e. fe_sub M /\ ~ fe_aCp e. fe_sub M /\ ~ fe_aRet e. fe_sub M"
			(fresh
				'(exp @ Lmpd (sylc r34c_famEx anl anr) @ !! opsElim t @ exp @ Lsyl r34c_helperOut
					(iand anll anr))))))
