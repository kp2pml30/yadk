# Transpiled once from R2.3.2-hello/stage/R1.1.1/laws/laws.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello stage R1.1.1 laws laws)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello stage R1.1.1 laws helpers) F) R2.3.2-hello/stage/R1.1.1/laws/helpers:)
		(prefix (only (R2.3.2-hello stage R1.1.1 concrete concrete) F) R2.3.2-hello/stage/R1.1.1/concrete/concrete:)
		(prefix (only (R1.1.1 arith laws) F) R1.1.1/arith/laws:)
		(prefix (only (R1.1.1 order pred) F) R1.1.1/order/pred:)
		(only (R0.2b library logic) foldl)
		(only (R2.3.2 yair slots) pj pjL))
	(export F word_gen word_law)
	(begin
		(define F (unit "R2.3.2-hello/stage/R1.1.1/laws/laws"))
		(import-unit F R2.3.2-hello/stage/R1.1.1/laws/helpers:F)
		(import-unit F R2.3.2-hello/stage/R1.1.1/concrete/concrete:F)
		(import-unit F R1.1.1/arith/laws:F)
		(import-unit F R1.1.1/order/pred:F)
		(define (word_gen xs pf) (if (null? xs) pf (list '!! 'ax_gen (car xs) (word_gen (cdr xs) pf))))
		(define (word_law xs pf) (mm1-lazy (fresh (word_gen xs pf))))
		(theorem F word_lawAddT () #"wLawAddT word_V c64"
			(mm1-proof
				(word_law '(a b)
					'(exp
						(Lsyl (!! eximi c (bi2i word_Add64))
							(word_addTotalD (La1i word_mod64Nat) (La1i word_m64Positive)
								(Lsyl (bi1i word_W64) anl) (Lsyl (bi1i word_W64) anr)))))))
		(theorem F word_lawAddW () #"wLawAddW word_V c64"
			(mm1-proof (word_law '(a b c) '(sylibr word_W64 (sylbi word_Add64 anlr)))))
		(theorem F word_lawSubT () #"wLawSubT word_V c64"
			(mm1-proof
				(word_law '(a b)
					'(exp
						(Lsyl (!! eximi c (bi2i word_Sub64))
							(word_subTotalD (La1i word_mod64Nat) (Lsyl (bi1i word_W64) anl)
								(Lsyl (bi1i word_W64) anr)))))))
		(theorem F word_lawSubW () #"wLawSubW word_V c64"
			(mm1-proof (word_law '(a b c) '(sylibr word_W64 (sylbi word_Sub64 anllr)))))
		(theorem F word_lawNum64Z () #"wLawNum word_V c64 cz"
			(fresh '(!! word_numLaw x word_tag0Nat word_m64Positive word_Num64 word_W64)))
		(theorem F word_lawNum64U () #"wLawNum word_V c64 c1"
			(fresh '(!! word_numLaw x word_tag1Nat word_bound1w64 word_Num64 word_W64)))
		(theorem F word_lawNum1Z () #"wLawNum word_V c1 cz"
			(fresh '(!! word_numLaw x word_tag0Nat word_bound0w1 word_Num1 word_W1)))
		(theorem F word_lawNum1U () #"wLawNum word_V c1 c1"
			(fresh '(!! word_numLaw x word_tag1Nat word_bound1w1 word_Num1 word_W1)))
		(theorem F word_lawLtW () #"wLawLtW word_V c64"
			(mm1-proof (word_law '(a b) '(sylibr word_W64 (sylbi word_Lt64 anll)))))
		(theorem F word_numBound64 ((L class) (x set)) #"wNum word_V c64 L x -> word_below word_mod64 x"
			'(sylbi word_Num64 anl))
		(theorem F word_numValue64 ((L class) (x set)) #"wNum word_V c64 L x -> x = L"
			'(sylbi word_Num64 anr))
		(theorem F word_ltBound64 ((a b set)) #"wLt word_V c64 a b -> word_below word_mod64 a"
			'(sylbi word_Lt64 anll))
		(theorem F word_ltValue64 ((a b set)) #"wLt word_V c64 a b -> paLT a b"
			'(sylbi word_Lt64 anr))
		(theorem F word_index0
			((G wff) (u i set) (one #"G -> wNum word_V c64 c1 u") (lt #"G -> wLt word_V c64 i u"))
			#"G -> i = mz"
			(fresh
				'(word_indexZeroD (Lsyl anl (Lsyl word_ltBound64 lt)) (Lsyl word_ltValue64 lt)
					(Lsyl word_numValue64 one))))
		(theorem F word_lawLtOne () #"wLawLtOne word_V c64"
			(mm1-proof
				(word_law '(u z n d)
					`(exp
						(exp
							(exp
								(exp (sylibr word_Lt64 (iand (iand (Lsyl word_ltBound64 anr) (Lsyl (bi1i word_W64) anllr)) (mpbird (Lsyl word_ltCongL (word_index0 ,(pjL 4) anr)) (sylc ordNonzero (word_belowNat (Lsyl (bi1i word_W64) anllr)) (word_nonzeroD anlr (Lsyl word_numValue64 ,(pj 3))))))))))))))
		(theorem F word_lawSelf () #"wLawSelf word_V c64"
			(mm1-proof
				(word_law '(p z)
					'(exp
						(sylibr word_Sub64
							(word_minusSelfD (La1i word_mod64Nat) (Lsyl (bi1i word_W64) anl)
								(Lsyl word_numBound64 anr) (Lsyl word_numValue64 anr)))))))
		(theorem F word_lawZeroLtOne () #"wLawZeroLtOne word_V c64"
			(mm1-proof
				(word_law '(z u)
					'(exp
						(sylibr word_Lt64
							(iand (iand (Lsyl word_numBound64 anl) (Lsyl word_numBound64 anr))
								(mpbird (bitrd (Lsyl word_ltCongL (Lsyl word_numValue64 anl)) (Lsyl ordLtCongR (Lsyl word_numValue64 anr))) (La1i (ordLtSuccSelf pZeroNat)))))))))
		(theorem F word_lawOff0 () #"wLawOff0 word_V c64"
			(mm1-proof
				(word_law '(u i a q)
					'(exp
						(exp
							(word_offsetD (La1i word_mod64Nat) (word_index0 anll anlr)
								(Lsyl (bi1i word_Add64) anr)))))))
		(theorem F word_lawByte0 () #"wLawByte0 word_V c64 c8"
			(mm1-proof
				(word_law '(u i b)
					'(exp
						(exp
							(sylibr word_Byte8
								(iand (Lsyl (bi1i word_W8) anr) (sylc word_octetZero (word_indexEmptyD (Lsyl anl (Lsyl word_ltBound64 anlr)) (Lsyl word_ltValue64 anlr) (Lsyl word_numValue64 anll)) (Lsyl (bi1i word_W8) anr)))))))))
		(theorem F word_lawBool () #"wLawBool word_V"
			(mm1-proof
				(word_law '(x)
					'(mt (mEqTrd (opsSym (Lsyl (sylbi word_Num1 anr) anr)) (Lsyl (sylbi word_Num1 anr) anl))
						word_width0Ne1))))
		(theorem F word_lawZx () #"wLawZx word_V c8 c64"
			(fresh
				'(iani
					(!! ax_gen a @ !! put b @ exp @ sylibr word_Zext8To64 @ iand
						(iand (Lsyl (bi1i word_W8) anr)
							(Lsyl (bi1i word_W64)
								(mpbird (Lsyl wWCong anl) (Lsyl (bi2i word_W64) (Lsyl word_widenBound (Lsyl (bi1i word_W8) anr))))))
						(Lsyl eqcom anl))
					(!! ax_gen a @ !! ax_gen b @ sylibr word_W64 @ sylbi word_Zext8To64 anlr))))
		(theorem F word_lawSucc () #"wLawSucc word_V c64"
			(mm1-proof
				(word_law '(u p p2 q d d2)
					'(La1i
						(exp
							(exp
								(sylibr word_Sub64 (Lmpd (Lsyl (bi1i word_Add64) anr) (Lmpd (Lsyl (bi1i word_Sub64) anlr) (Lsyl (word_addCycle word_mod64Nat) (Lsyl (bi1i word_Add64) anll)))))))))))
		(theorem F word_lawPred () #"wLawPred word_V c64"
			(mm1-proof
				(word_law '(u z n n2 d d2)
					`(exp
						(exp
							(exp
								(exp (exp (sylibr word_Lt64 (iand (iand (Lsyl anlr (Lsyl (bi1i word_Add64) anr)) (Lsyl anlr (Lsyl (bi1i word_Sub64) ,(pj 2)))) (Lmpd (Lsyl (bi1i word_Add64) anr) (Lmpd (Lsyl word_ltValue64 anlr) (Lmpd (Lsyl (bi1i word_Sub64) ,(pj 2)) (Lmpd (word_nonzeroD ,(pj 3) (Lsyl word_numValue64 ,(pj 4))) (Lsyl (word_predAt word_mod64Nat) (Lsyl word_numValue64 ,(pjL 5)))))))))))))))))
		(theorem F pub word_sumLaws () #"sumLaws word_V"
			(fresh
				(foldl
					'(word_lawAddW word_lawSubT word_lawSubW word_lawNum64Z word_lawNum64U word_lawLtW
						word_lawSucc word_lawPred word_lawLtOne word_lawSelf word_lawZeroLtOne word_lawOff0
						word_lawByte0 word_lawNum1Z word_lawNum1U word_lawBool word_lawZx) 'word_lawAddT
					(lambda (a b) (list 'iani a b)))))))
