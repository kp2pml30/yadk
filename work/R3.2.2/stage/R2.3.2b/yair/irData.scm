# Transpiled once from R3.2.2/stage/R2.3.2b/yair/irData.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 stage R2.3.2b yair irData)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R2.3.2b yair irDefs) F) R3.2.2/stage/R2.3.2b/yair/irDefs:))
	(export F ir_numSet ir_numNe)
	(begin
		(define F (unit "R3.2.2/stage/R2.3.2b/yair/irData"))
		(import-unit F R3.2.2/stage/R2.3.2b/yair/irDefs:F)
		(theorem F ir_eqcom ((A B class)) #"A = B -> B = A"
			(fresh '(!! iald i @ bicomd @ !! eal i)))
		(theorem F ir_eqtr ((A B C class)) #"A = B -> B = C -> A = C"
			'(exp (mEqTrd anl anr)))
		(theorem F ir_eqtr3 ((A B C class)) #"B = A -> B = C -> A = C"
			'(Lsyl ir_eqtr ir_eqcom))
		(theorem F ir_eqtr4 ((A B C class)) #"A = B -> C = B -> A = C"
			'(syl5 ir_eqcom ir_eqtr))
		(theorem F ir_eqeq1 ((A B C class)) #"A = B -> (A = C <-> B = C)"
			'(ibid ir_eqtr3 ir_eqtr))
		(theorem F ir_eqeq2 ((A B C class)) #"B = C -> (A = B <-> A = C)"
			'(ibid (Lcom12 ir_eqtr) (Lcom12 ir_eqtr4)))
		(theorem F ir_emptyCz ((z set)) #"zEmpty z <-> z = cz"
			(fresh '(ibii mZeroBridge (!! iald i @ mtbird (syl5bbr mMember (!! eal i)) (La1i mNoBits)))))
		(theorem F ir_czNoMem ((a set)) #"~ a ec. cz"
			(fresh 'mNoBits))
		(theorem F ir_singleAt ((a x set) (bound y set)) #"upair a a x <-> A. y (y es. x <-> y = a)"
			'(aleqi @ bieq2 @ bitr oridm (bicom mSetEq)))
		(theorem F ir_doubleAt ((a b x set) (bound y set))
			#"upair a b x <-> A. y (y es. x <-> (y = a \/ y = b))"
			'(aleqi @ bieq2 @ oreqi (bicom mSetEq) (bicom mSetEq)))
		(theorem F ir_pairMemC ((bound y set) (A B class) (s set))
			#"s ec. ir_pair A B <-> A. y (y es. s <-> y = A) \/ A. y (y es. s <-> (y = A \/ y = B))"
			(fresh '(clabE @ oreqd (!! aleqd y @ bieq1d elemEq2) (!! aleqd y @ bieq1d elemEq2))))
		(theorem F ir_pairMem ((a b x set)) #"x ec. ir_pair a b <-> upair a a x \/ upair a b x"
			(fresh '(bitr ir_pairMemC @ oreqi (bicom ir_singleAt) (bicom ir_doubleAt))))
		(theorem F ir_eqUp ((a b s x set)) #"upair a b s -> (x =s s <-> upair a b x)"
			'(ibid (Lcom12 @ bi2d upCongU) (Lcom12 upUnique)))
		(theorem F ir_upQ ((a b s t p set) (bound x set))
			#"upair a a s /\ upair a b t -> (upair s t p <-> A. x (x es. p <-> upair a a x \/ upair a b x))"
			'(!! aleqd x @ bieq2d @ bitrd (oreq1d (Lsyl ir_eqUp anl)) (oreq2d (Lsyl ir_eqUp anr))))
		(theorem F pub ir_pairOp ((a b p set)) #"zOp a b p <-> p = ir_pair a b"
			(fresh
				'(bitr4
					(ibii (!! eex s @ !! eex t @ impbi ir_upQ)
						(Lmpd (La1i pairExists) @ !! eximd s @ exp @ Lmpd (La1i pairExists) @ !! eximd t @ exp
							@ iand (iand anlr anr) (mpbird (Lsyl ir_upQ (iand anlr anr)) anll)))
					(bitr df_cleq @ aleqi @ bieq mMember ir_pairMem))))
		(theorem F pub ir_pairEq ((A B C D class)) #"A = C -> B = D -> ir_pair A B = ir_pair C D"
			(fresh
				'(exp @ mAbsCond @ bitrd (oreq1d @ !! aleqd y @ bieq2d @ Lsyl ir_eqeq2 anl)
					(oreq2d @ !! aleqd y @ bieq2d @ bitrd (oreq1d @ Lsyl ir_eqeq2 anl)
						(oreq2d @ Lsyl ir_eqeq2 anr)))))
		(theorem F ir_use ((bound x set) (G Q wff) (P (wff x)) (n #"G -> E. x P") (h #"(G /\ P) -> Q"))
			#"G -> Q"
			'(Lmpd n @ Lcom12 @ !! eex x @ Lcom12 @ exp h))
		(theorem F pub ir_pairInj ((a b c d set)) #"ir_pair a b = ir_pair c d -> a =s c /\ b =s d"
			(fresh
				'(!! ir_use p (La1i orderedPairExists) @ sylc opInject anr
					(Lsyl (bi2i ir_pairOp) @ mEqTrd (Lsyl (bi1i ir_pairOp) anr) anl))))
		(theorem F ir_setIsSet ((a set)) #"ir_isSet a"
			(fresh '(!! put x (a1d (bi2i mSetEq)) (! mEqId (cv a)))))
		(theorem F ir_czIsSet () #"ir_isSet cz"
			(fresh '(eximi (bi1i ir_emptyCz) emptySet)))
		(theorem F ir_c1IsSet () #"ir_isSet c1"
			(fresh
				'(!! eex z
					(mpi successorExists @ !! eximd b @ exp @ mEqTrd (Lsyl mSuccBridge anr)
						(mSuccEqd (Lsyl mZeroBridge anl))) emptySet)))
		(theorem F ir_pairIsSet ((A B class)) #"ir_isSet A -> ir_isSet B -> ir_isSet (ir_pair A B)"
			(fresh
				'(exp @ !! ir_use a anl @ !! ir_use b (Lsyl anr anl) @ !! ir_use p (La1i orderedPairExists) @
					Lsyl (!! iex p) @ mEqTrd (Lsyl (bi1i ir_pairOp) anr)
					(sylc ir_pairEq (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl)))))
		(theorem F ir_pairInjR ((a b set) (C D class))
			#"ir_isSet C -> ir_isSet D -> ir_pair a b = ir_pair C D -> a = C /\ b = D"
			(fresh
				'(exp @ exp @ !! ir_use c (Lsyl anl anl) @ !! ir_use d (Lsyl anr (Lsyl anl anl)) @ Lmpd
					(Lsyl ir_pairInj @ mEqTrd (Lsyl anr (Lsyl anl anl)) @ sylc ir_pairEq
						(Lsyl ir_eqcom (Lsyl anr anl)) (Lsyl ir_eqcom anr)) @ exp @ iand
					(mEqTrd (Lsyl (bi2i mSetEq) anrl) (Lsyl anr (Lsyl anl anl)))
					(mEqTrd (Lsyl (bi2i mSetEq) anrr) (Lsyl anr anl)))))
		(theorem F ir_pairInjC ((A B C D class))
			#"ir_isSet A -> ir_isSet B -> ir_isSet C -> ir_isSet D -> ir_pair A B = ir_pair C D -> A = C /\ B = D"
			(fresh
				'(exp @ exp @ exp @ exp @ !! ir_use a an4l @ !! ir_use b (Lsyl an3lr anl) @ Lmpd
					(Lmpd (mEqTrd (sylc ir_pairEq (Lsyl anr anl) anr) (Lsyl anr (Lsyl anl anl)))
						(sylc ir_pairInjR (Lsyl anllr (Lsyl anl anl)) (Lsyl anlr (Lsyl anl anl)))) @ exp @
					iand (sylc ir_eqtr3 (Lsyl anr (Lsyl anl anl)) anrl) (sylc ir_eqtr3 (Lsyl anr anl) anrr))))
		(theorem F ir_pairNeCz ((A B class)) #"ir_isSet A -> ~ ir_pair A B = cz"
			(fresh
				'(!! ir_use a Lid @ !! ir_use s (La1i pairExists) @ mtd (La1i ir_czNoMem) @ exp @ mpbid
					(Lsyl (!! eal s) anr) @ Lsyl
					(mpbird (La1i ir_pairMemC) @ Lsyl orl @ mpbid (Lsyl (!! aleqd y @ bieq2d ir_eqeq2) anlr)
						(Lsyl (bi1i ir_singleAt) anr)) anl)))
		# Read a set given as a class pair back into its components
		(theorem F ir_pairOpC ((bound a c set) (A C class) (b set))
			#"ir_isSet A -> ir_isSet C -> b = ir_pair A C -> E. a E. c (a = A /\ c = C /\ zOp a c b)"
			'(exp @ exp @ Lmpd anll @ !! eximd a @ exp @ Lmpd (Lsyl anlr anl) @ !! eximd c @ exp @ iand
				(iand anlr anr)
				(sylibr ir_pairOp @ mEqTrd (Lsyl anr (Lsyl anl anl))
					(sylc ir_pairEq (Lsyl ir_eqcom anlr) (Lsyl ir_eqcom anr)))))
		(theorem F ir_sIsSet ((A class)) #"ir_isSet A -> ir_isSet (ir_s A)"
			'(ir_pairIsSet ir_czIsSet))
		(theorem F ir_n1IsSet () #"ir_isSet ir_n1"
			'(ir_sIsSet ir_czIsSet))
		(theorem F ir_n2IsSet () #"ir_isSet ir_n2"
			'(ir_sIsSet ir_n1IsSet))
		(theorem F ir_n3IsSet () #"ir_isSet ir_n3"
			'(ir_sIsSet ir_n2IsSet))
		(theorem F ir_n4IsSet () #"ir_isSet ir_n4"
			'(ir_sIsSet ir_n3IsSet))
		(theorem F ir_n5IsSet () #"ir_isSet ir_n5"
			'(ir_sIsSet ir_n4IsSet))
		(theorem F ir_n6IsSet () #"ir_isSet ir_n6"
			'(ir_sIsSet ir_n5IsSet))
		(theorem F ir_n7IsSet () #"ir_isSet ir_n7"
			'(ir_sIsSet ir_n6IsSet))
		(theorem F ir_n8IsSet () #"ir_isSet ir_n8"
			'(ir_sIsSet ir_n7IsSet))
		(theorem F ir_n9IsSet () #"ir_isSet ir_n9"
			'(ir_sIsSet ir_n8IsSet))
		(theorem F ir_n10IsSet () #"ir_isSet ir_n10"
			'(ir_sIsSet ir_n9IsSet))
		(theorem F ir_n11IsSet () #"ir_isSet ir_n11"
			'(ir_sIsSet ir_n10IsSet))
		(theorem F ir_n12IsSet () #"ir_isSet ir_n12"
			'(ir_sIsSet ir_n11IsSet))
		(theorem F ir_n13IsSet () #"ir_isSet ir_n13"
			'(ir_sIsSet ir_n12IsSet))
		(theorem F ir_sNeCz ((A class)) #"~ ir_s A = cz"
			'(ir_pairNeCz ir_czIsSet))
		(theorem F ir_czNeS ((A class)) #"~ cz = ir_s A"
			'(mt ir_eqcom ir_sNeCz))
		(theorem F ir_sInj ((A B class)) #"ir_isSet A -> ir_isSet B -> ir_s A = ir_s B -> A = B"
			'(exp @ exp @ Lsyl anr @ Lmpd anr @ Lmpd (Lsyl anr anl) @ Lmpd (La1i ir_czIsSet) @ Lsyl
				(ir_pairInjC ir_czIsSet) anll))
		(theorem F ir_sInjS ((a b set)) #"ir_s a = ir_s b -> a =s b"
			'(Lsyl (bi1i mSetEq) (ir_sInj ir_setIsSet ir_setIsSet)))
		(theorem F ir_sNe ((A B class)) #"ir_isSet A -> ir_isSet B -> ~ A = B -> ~ ir_s A = ir_s B"
			'(syl6 con3 ir_sInj))
		(theorem F ir_pairNe1 ((A B C D class))
			#"ir_isSet A -> ir_isSet B -> ir_isSet C -> ir_isSet D -> ~ A = C -> ~ ir_pair A B = ir_pair C D"
			'(exp @ exp @ exp @ Lsyl con3 @ Lsyl (imim2i anl) @ Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lmpd an3l
				@ La1i ir_pairInjC))
		(theorem F ir_pairNe2 ((A B C D class))
			#"ir_isSet A -> ir_isSet B -> ir_isSet C -> ir_isSet D -> ~ B = D -> ~ ir_pair A B = ir_pair C D"
			'(exp @ exp @ exp @ Lsyl con3 @ Lsyl (imim2i anr) @ Lmpd anr @ Lmpd anlr @ Lmpd anllr @ Lmpd an3l
				@ La1i ir_pairInjC))
		# `(ir_numSet k)` proves `ir_isSet` of the numeral `k` (0 is `cz`)
		(define (ir_numSet k)
			(if (= k 0) 'ir_czIsSet (string->symbol (string-append "ir_n" (mm1-string k) "IsSet"))))
		# `(ir_numNe m n)` proves `~ A = B` for distinct numerals `m`, `n` (0 is `cz`, else `ir_nK`)
		(define (ir_numNe m n)
			(if (= m 0) 'ir_czNeS
				(if (= n 0) 'ir_sNeCz
					(list 'ir_sNe (ir_numSet (- m 1)) (ir_numSet (- n 1)) (ir_numNe (- m 1) (- n 1))))))))
