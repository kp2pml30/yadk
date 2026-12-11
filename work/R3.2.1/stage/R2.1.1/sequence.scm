# Transpiled once from R3.2.1/stage/R2.1.1/sequence.mm1 at 970aedb02225; this is the source
(define-library (R3.2.1 stage R2.1.1 sequence)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello stage R1.1.1 model) F) R2.3.2-hello/stage/R1.1.1/model:)
		(prefix (only (R1.2.1 bytes seq) F) R1.2.1/bytes/seq:))
	(export F)
	(begin
		(define F (unit "R3.2.1/stage/R2.1.1/sequence"))
		(import-unit F R2.3.2-hello/stage/R1.1.1/model:F)
		(import-unit F R1.2.1/bytes/seq:F)
		(def F x_len ((M class) (dummy n set)) class #"pThe (pAb n (bytes_seq M n))")
		(def F x_seq ((M class)) wff #"bytes_seq M (x_len M)")
		(def F x_at ((M I class) (dummy b j k set)) class
			#"{k | E. j E. b ((j = I /\ bytes_at M j b) /\ k es. b)}")
		(theorem F xAtBit ((M I class) (k set) (bound j b set))
			#"k ec. x_at M I <-> E. j E. b ((j = I /\ bytes_at M j b) /\ k es. b)"
			(fresh '(!! mBeta t @ !! exeqd j @ !! exeqd b @ aneq2d elemEq)))
		(theorem F pub x_atCong ((M I J class)) #"I = J -> x_at M I = x_at M J"
			(fresh
				'(!! iald k @ bitr3g (bicom (!! xAtBit i b)) (bicom (!! xAtBit i b))
					(!! exeqd i @ !! exeqd b @ aneq1d @ aneq1d Teqeq2))))
		(theorem F xSqNat ((M N class)) #"bytes_seq M N -> pNat N"
			(fresh '(anwl an3l)))
		(theorem F xBelowIdx ((N class) (i j set)) #"i =s j -> (word_below N i <-> word_below N j)"
			'(aneqd bFin (Lsyl word_ltCongL (bi2i mSetEq))))
		(theorem F xBelowBound ((N K class) (i set)) #"N = K -> (word_below N i <-> word_below K i)"
			'(aneq2d ordLtCongR))
		(theorem F xSqTotal ((M N class) (i set) (bound b set))
			#"bytes_seq M N -> word_below N i -> E. b bytes_at M i b"
			(fresh '(Lsyl (!! get j @ bi1d @ imeqd xBelowIdx (!! exeqd b edgeL)) (anwl anlr))))
		(theorem F xSqBound ((M N class) (i b set)) #"bytes_seq M N -> bytes_at M i b -> word_below N i"
			(fresh
				'(syl6 anl @ Lsyl (!! get c @ bi1d @ imeqd edgeR (aneq2d xBelowIdx)) @ Lsyl
					(!! get j @ bi1d @ !! aleqd c @ imeqd edgeL (aneq1d xBelowIdx)) anlr)))
		(theorem F xSqFun ((M N class) (i b c set))
			#"bytes_seq M N -> bytes_at M i b -> bytes_at M i c -> b =s c"
			(fresh
				'(Lsyl (!! get v @ bi1d @ imeq2d @ imeqd edgeR eqeq2) @ Lsyl
					(!! get u @ bi1d @ !! aleqd v @ imeqd edgeR (imeq2d eqeq1)) @ Lsyl
					(!! get j @ bi1d @ !! aleqd u @ !! aleqd v @ imeqd edgeL (imeq1d edgeL)) anr)))
		(theorem F xSqIncl
			((G wff) (M A B class) (i set) (sa #"G -> bytes_seq M A") (sb #"G -> bytes_seq M B")
				(w #"G -> word_below A i"))
			#"G -> word_below B i"
			(fresh
				'(Lmpd (Lmpd w (Lsyl (!! xSqTotal b) sa)) @ !! opsElim b @ exp @ Lmpd anr
					(Lsyl xSqBound (anwl sb)))))
		(theorem F xSqStrict
			((G H wff) (M A B class) (sa #"G -> bytes_seq M A") (sb #"G -> bytes_seq M B")
				(lt #"G -> paLT A B"))
			#"G -> H"
			(fresh
				'(!! opsUseNat i (Lsyl xSqNat sa) @ sylc absurd (Lsyl ordIrrefl (anwl (Lsyl xSqNat sa))) @
					mpbid (Lsyl word_ltCongL anrr) @ Lsyl anr @ xSqIncl (anwl sb) (anwl sa)
					(iand anrl (mpbird (Lsyl word_ltCongL anrr) (anwl lt))))))
		(theorem F xSqLe
			((G wff) (M A B class) (sa #"G -> bytes_seq M A") (sb #"G -> bytes_seq M B")
				(le #"G -> word_le A B"))
			#"G -> A = B"
			(fresh
				'(!! opsUse d le @ Lmpd (Lsyl word_splitNat (Lsyl indNatCv anrl)) @ eord
					(exp @ mEqTrd (opsSym (Dadd02 (Lsyl xSqNat (anwll sa)))) @ mEqTrd
						(Lsyl Taddeq2 (opsSym anr)) (anwl anrr))
					(!! opsElim k @ exp @ xSqStrict (anwll sa) (anwll sb) @ word_ltI (Lsyl indNatCv anrl) @
						mEqTrd (DaddSass (Lsyl xSqNat (anwll sa)) (Lsyl indNatCv anrl)) @ mEqTrd
						(Lsyl Taddeq2 (opsSym anrr)) (anwl anrr)))))
		(theorem F xSqUnique ((M A B class)) #"bytes_seq M A -> bytes_seq M B -> A = B"
			'(exp @ Lmpd (sylc word_compare (Lsyl xSqNat anl) (Lsyl xSqNat anr)) @ eord
				(exp @ opsSym @ xSqLe anlr anll anr) (exp @ xSqStrict anll anlr anr)))
		(theorem F xSqCong ((M A B class)) #"A = B -> (bytes_seq M A <-> bytes_seq M B)"
			(fresh
				'(aneq1d @ aneqd (aneqd (aneq1d bNatCong) (!! aleqd i @ imeq1d xBelowBound))
					(!! aleqd i @ !! aleqd b @ imeq2d @ aneq1d xBelowBound))))
		(theorem F xSqAt ((M class) (y set) (bound n set))
			#"finiteNat y -> (pEl y (pAb n (bytes_seq M n)) <-> bytes_seq M y)"
			'(syl5bb (bitr bElCv (!! mBeta n @ aneqd bFin (Lsyl xSqCong (bi2i mSetEq)))) bian1))
		(theorem F xSqSingleton ((M N class) (bound n set))
			#"bytes_seq M N -> pEqs (pAb n (bytes_seq M n)) (bSingle N)"
			(fresh
				'(!! iald y @ exp @ bitrd (Lsyl (!! xSqAt n) anr) @ bitrd
					(ibid (anwl (Lcom12 xSqUnique)) (exp @ mpbird (Lsyl xSqCong anr) anll))
					(bicomd (Lsyl bSingleAt anr)))))
		(theorem F pub x_seqLength ((M N class)) #"bytes_seq M N -> x_len M = N"
			(fresh '(sylc (!! pTheid x) xSqNat (!! xSqSingleton n))))
		(theorem F x_atEdge ((M class) (i k set) (bound b set))
			#"k ec. x_at M i <-> E. b (bytes_at M i b /\ k es. b)"
			(fresh
				'(bitr (!! xAtBit j b) @ ibii
					(!! eex j @ !! eximi b @ iand (mpbid (Lsyl edgeL (Lsyl (bi1i mSetEq) anll)) anlr) anr)
					(!! put j @ !! eximd b @ exp @ iand
						(iand (Lsyl (bi2i mSetEq) anl) (mpbird (Lsyl edgeL anl) anrl)) anrr))))
		(theorem F pub x_seqView ((M N class)) #"bytes_seq M N -> x_seq M"
			'(mpbird (Lsyl xSqCong x_seqLength) Lid))
		(theorem F pub x_atRead ((M N class) (i b set)) #"bytes_seq M N -> bytes_at M i b -> x_at M i = b"
			(fresh
				'(exp @ !! iald k @ bitr3g (bicom (!! x_atEdge c)) (bicom mMember) @ ibid
					(!! opsElim c @ exp @ sylc ax_9 (Lmpd anlr (Lmpd anrl (Lsyl xSqFun anll))) anrr)
					(exp @ !! put c @ exp @ iand (mpbird (Lsyl edgeR anl) (Lsyl anlr anr))
						(sylc ax_9 (Lsyl eqcom anl) anrr)))))))
