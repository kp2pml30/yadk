# Transpiled once from R3.2.2/stage/R3.3.1/writer/code.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 stage R3.3.1 writer code)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R3.3.1 writer list) F) R3.2.2/stage/R3.3.1/writer/list:))
	(export F)
	(begin
		(define F (unit "R3.2.2/stage/R3.3.1/writer/code"))
		(import-unit F R3.2.2/stage/R3.3.1/writer/list:F)
		# Address of instruction K; instruction N is the data base
		(def F wr_rip ((T K class)) class #"x_addr (pAdd x_elf78 (wr_off T K))")
		(def F wr_imm ((T V F N K class)) class #"pAdd (x_at V K) (pMul (x_at F K) (wr_rip T N))")
		(def F wr_encSys () class #"bytes_cat (bytes_one x_escape) u1 (bytes_one x_syscall)")
		(def F wr_encMov ((I X class)) class
			#"bytes_cat (bytes_cat (bytes_one x_rexW) u1 (bytes_one I)) u2 (wr_le64 X)")
		(def F wr_enc ((T V F N K class)) class
			#"wr_ite (wr_sys T K) wr_encSys (wr_encMov (x_at T K) (wr_imm T V F N K))")
		# The first M instructions, instruction k at offset wr_off T k
		(def F wr_code ((T V F N M class) (dummy b i j k set)) class
			#"relationClass i b (E. k (word_below M k /\ E. j (pAdd (wr_off T k) j = i /\ bytes_at (wr_enc T V F N k) j b)))")
		(def F wr_tagOk ((I class)) wff #"x_movOp I \/ I = x_syscall")
		(def F wr_insOk ((T V F N K class)) wff
			#"(wr_tagOk (x_at T K) /\ (x_at F K = mz \/ x_at F K = u1)) /\ ((pNat (x_at V K) /\ paLT (wr_imm T V F N K) word_mod64) /\ (wr_sys T K -> (x_at V K = mz /\ x_at F K = mz)))")
		(def F wr_list ((T V F N class) (dummy k set)) wff
			#"pNat N /\ A. k (word_below N k -> wr_insOk T V F N k)")
		(theorem F wrCode_immCong ((T V F N K J class)) #"K = J -> wr_imm T V F N K = wr_imm T V F N J"
			'(Taddeqd x_atCong (Lsyl Tmuleq1 x_atCong)))
		(theorem F wrCode_insOkCong ((T V F N K J class))
			#"K = J -> (wr_insOk T V F N K <-> wr_insOk T V F N J)"
			'(aneqd
				(aneqd
					(oreqd
						(oreqd (oreqd (Teqeq1d x_atCong) (Teqeq1d x_atCong))
							(oreqd (Teqeq1d x_atCong) (Teqeq1d x_atCong))) (Teqeq1d x_atCong))
					(oreqd (Teqeq1d x_atCong) (Teqeq1d x_atCong)))
				(aneqd (aneqd (Lsyl bNatCong x_atCong) (Lsyl word_ltCongL wrCode_immCong))
					(imeqd (Teqeq1d x_atCong) (aneqd (Teqeq1d x_atCong) (Teqeq1d x_atCong))))))
		(theorem F wrCode_listSet ((T V F N class) (x set))
			#"wr_list T V F N -> word_below N x -> wr_insOk T V F N x"
			(fresh '(Lsyl (!! get k @ bi1d @ imeqd xBelowIdx (Lsyl wrCode_insOkCong (bi2i mSetEq))) anr)))
		(theorem F wr_listAt ((T V F N K class))
			#"wr_list T V F N -> pNat K -> paLT K N -> wr_insOk T V F N K"
			(fresh
				'(exp @ exp @ !! opsUseNat x anlr @ mpbid (Lsyl wrCode_insOkCong anrr) @ sylc wrCode_listSet
					(anwl anll) (iand anrl (mpbird (Lsyl word_ltCongL anrr) (anwl anr))))))
		(theorem F wr_ripNat ((T K class)) #"pNat K -> pNat (wr_rip T K)"
			'(Lsyl (pAddNat tu400000) @ Lsyl (pAddNat x_elf78Nat) wr_offNat))
		(theorem F wrCode_flagNat ((X class)) #"X = mz \/ X = u1 -> pNat X"
			'(eori (mpbird bNatCong (La1i pZeroNat)) (mpbird bNatCong (La1i tu1))))
		(theorem F wr_immNat ((T V F N K class)) #"pNat N -> wr_insOk T V F N K -> pNat (wr_imm T V F N K)"
			'(exp @ sylc pAddNat (Lsyl anl (Lsyl anrl anr))
				(sylc pMulNat (Lsyl wrCode_flagNat (Lsyl anlr anr)) (Lsyl wr_ripNat anl))))
		(theorem F wr_immSys ((T V F N K class))
			#"pNat N -> wr_insOk T V F N K -> wr_sys T K -> wr_imm T V F N K = mz"
			'(exp @ exp @ mEqTrd
				(Taddeqd (Lsyl anl @ Lmpd anr (Lsyl anrr (Lsyl anr anl)))
					(mEqTrd (Lsyl Tmuleq1 @ Lsyl anr @ Lmpd anr (Lsyl anrr (Lsyl anr anl)))
						(Dmul01 (Lsyl wr_ripNat anll)))) (La1i (Tadd0 pZeroNat))))
		(theorem F wr_encSysEq ((T V F N K class)) #"wr_sys T K -> wr_enc T V F N K = wr_encSys"
			'wr_iteT)
		(theorem F wr_encMovEq ((T V F N K class))
			#"~ wr_sys T K -> wr_enc T V F N K = wr_encMov (x_at T K) (wr_imm T V F N K)"
			'wr_iteF)
		(theorem F wrCode_byteEsc () #"pNat x_escape /\ paLT x_escape word_mod8"
			'(iani (gd1 (gd1 (gd1 (gd1 pZeroNat))))
				(gLt (gd0 (gd0 (gd0 (gd0 (gd1 (gd1 (gd1 (gd1 pZeroNat))))))))
					(Teqtr
						(Taddeq1
							(Teqtr (Tsucb1 (gd1 (gd1 (gd1 pZeroNat))))
								(Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 pZeroNat))) (Tb0eq (Teqtr (Tsucb1 (gd1 pZeroNat)) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))
						(Teqtr
							(Taddb00 (gd0 (gd0 (gd0 (gd1 pZeroNat))))
								(gd0 (gd0 (gd0 (gd1 (gd1 (gd1 (gd1 pZeroNat))))))))
							(Tb0eq
								(Teqtr (Taddb00 (gd0 (gd0 (gd1 pZeroNat))) (gd0 (gd0 (gd1 (gd1 (gd1 (gd1 pZeroNat))))))) (Tb0eq (Teqtr (Taddb00 (gd0 (gd1 pZeroNat)) (gd0 (gd1 (gd1 (gd1 (gd1 pZeroNat)))))) (Tb0eq (Teqtr (Taddb00 (gd1 pZeroNat) (gd1 (gd1 (gd1 (gd1 pZeroNat))))) (Tb0eq (Teqtr (Taddb11 pZeroNat (gd1 (gd1 (gd1 pZeroNat)))) (Tb0eq (Teqtr (Tsuceq (Tadd01 (gd1 (gd1 (gd1 pZeroNat))))) (Teqtr (Tsucb1 (gd1 (gd1 pZeroNat))) (Tb0eq (Teqtr (Tsucb1 (gd1 pZeroNat)) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))
		(theorem F wrCode_byteSys () #"pNat x_syscall /\ paLT x_syscall word_mod8"
			'(iani (gd1 (gd0 (gd1 pZeroNat)))
				(gLt (gd0 (gd1 (gd0 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))))))
					(Teqtr (Taddeq1 (Teqtr (Tsucb1 (gd0 (gd1 pZeroNat))) (Tb0eq (Tsucb0 (gd1 pZeroNat)))))
						(Teqtr
							(Taddb00 (gd1 (gd1 pZeroNat)) (gd1 (gd0 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))))))
							(Tb0eq
								(Teqtr (Taddb11 (gd1 pZeroNat) (gd0 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))))) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 pZeroNat (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat)))))) (Tb1eq (Tadd01 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))))))) (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat)))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 pZeroNat)))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 pZeroNat))) (Tb0eq (Teqtr (Tsucb1 (gd1 pZeroNat)) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))
		(theorem F wrCode_byteRex () #"pNat x_rexW /\ paLT x_rexW word_mod8"
			'(iani (gd0 (gd0 (gd0 (gd1 (gd0 (gd0 (gd1 pZeroNat)))))))
				(gLt (gd1 (gd1 (gd1 (gd0 (gd1 (gd1 (gd0 (gd1 pZeroNat))))))))
					(Teqtr (Taddeq1 (Tsucb0 (gd0 (gd0 (gd1 (gd0 (gd0 (gd1 pZeroNat))))))))
						(Teqtr
							(Taddb11 (gd0 (gd0 (gd1 (gd0 (gd0 (gd1 pZeroNat))))))
								(gd1 (gd1 (gd0 (gd1 (gd1 (gd0 (gd1 pZeroNat))))))))
							(Tb0eq
								(Teqtr (Tsuceq (Teqtr (Taddb01 (gd0 (gd1 (gd0 (gd0 (gd1 pZeroNat))))) (gd1 (gd0 (gd1 (gd1 (gd0 (gd1 pZeroNat))))))) (Tb1eq (Teqtr (Taddb01 (gd1 (gd0 (gd0 (gd1 pZeroNat)))) (gd0 (gd1 (gd1 (gd0 (gd1 pZeroNat)))))) (Tb1eq (Teqtr (Taddb10 (gd0 (gd0 (gd1 pZeroNat))) (gd1 (gd1 (gd0 (gd1 pZeroNat))))) (Tb1eq (Teqtr (Taddb01 (gd0 (gd1 pZeroNat)) (gd1 (gd0 (gd1 pZeroNat)))) (Tb1eq (Teqtr (Taddb01 (gd1 pZeroNat) (gd0 (gd1 pZeroNat))) (Tb1eq (Teqtr (Taddb10 pZeroNat (gd1 pZeroNat)) (Tb1eq (Tadd01 (gd1 pZeroNat))))))))))))))) (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat)))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 pZeroNat)))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 pZeroNat))) (Tb0eq (Teqtr (Tsucb1 (gd1 pZeroNat)) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))
		(theorem F wrCode_byteRax () #"pNat x_movRax /\ paLT x_movRax word_mod8"
			'(iani (gd0 (gd0 (gd0 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat))))))))
				(gLt (gd1 (gd1 (gd1 (gd0 (gd0 (gd0 (gd1 pZeroNat)))))))
					(Teqtr (Taddeq1 (Tsucb0 (gd0 (gd0 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat)))))))))
						(Teqtr
							(Taddb11 (gd0 (gd0 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat)))))))
								(gd1 (gd1 (gd0 (gd0 (gd0 (gd1 pZeroNat)))))))
							(Tb0eq
								(Teqtr (Tsuceq (Teqtr (Taddb01 (gd0 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat)))))) (gd1 (gd0 (gd0 (gd0 (gd1 pZeroNat)))))) (Tb1eq (Teqtr (Taddb01 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat))))) (gd0 (gd0 (gd0 (gd1 pZeroNat))))) (Tb1eq (Teqtr (Taddb10 (gd1 (gd1 (gd0 (gd1 pZeroNat)))) (gd0 (gd0 (gd1 pZeroNat)))) (Tb1eq (Teqtr (Taddb10 (gd1 (gd0 (gd1 pZeroNat))) (gd0 (gd1 pZeroNat))) (Tb1eq (Teqtr (Taddb10 (gd0 (gd1 pZeroNat)) (gd1 pZeroNat)) (Tb1eq (Teqtr (Taddb01 (gd1 pZeroNat) pZeroNat) (Tb1eq (Tadd0 (gd1 pZeroNat))))))))))))))) (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat)))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 pZeroNat)))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 pZeroNat))) (Tb0eq (Teqtr (Tsucb1 (gd1 pZeroNat)) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))
		(theorem F wrCode_byteRdx () #"pNat x_movRdx /\ paLT x_movRdx word_mod8"
			'(iani (gd0 (gd1 (gd0 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat))))))))
				(gLt (gd1 (gd0 (gd1 (gd0 (gd0 (gd0 (gd1 pZeroNat)))))))
					(Teqtr (Taddeq1 (Tsucb0 (gd1 (gd0 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat)))))))))
						(Teqtr
							(Taddb11 (gd1 (gd0 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat)))))))
								(gd0 (gd1 (gd0 (gd0 (gd0 (gd1 pZeroNat)))))))
							(Tb0eq
								(Teqtr (Tsuceq (Teqtr (Taddb10 (gd0 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat)))))) (gd1 (gd0 (gd0 (gd0 (gd1 pZeroNat)))))) (Tb1eq (Teqtr (Taddb01 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat))))) (gd0 (gd0 (gd0 (gd1 pZeroNat))))) (Tb1eq (Teqtr (Taddb10 (gd1 (gd1 (gd0 (gd1 pZeroNat)))) (gd0 (gd0 (gd1 pZeroNat)))) (Tb1eq (Teqtr (Taddb10 (gd1 (gd0 (gd1 pZeroNat))) (gd0 (gd1 pZeroNat))) (Tb1eq (Teqtr (Taddb10 (gd0 (gd1 pZeroNat)) (gd1 pZeroNat)) (Tb1eq (Teqtr (Taddb01 (gd1 pZeroNat) pZeroNat) (Tb1eq (Tadd0 (gd1 pZeroNat))))))))))))))) (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat)))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 pZeroNat)))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 pZeroNat))) (Tb0eq (Teqtr (Tsucb1 (gd1 pZeroNat)) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))
		(theorem F wrCode_byteRsi () #"pNat x_movRsi /\ paLT x_movRsi word_mod8"
			'(iani (gd0 (gd1 (gd1 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat))))))))
				(gLt (gd1 (gd0 (gd0 (gd0 (gd0 (gd0 (gd1 pZeroNat)))))))
					(Teqtr (Taddeq1 (Tsucb0 (gd1 (gd1 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat)))))))))
						(Teqtr
							(Taddb11 (gd1 (gd1 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat)))))))
								(gd0 (gd0 (gd0 (gd0 (gd0 (gd1 pZeroNat)))))))
							(Tb0eq
								(Teqtr (Tsuceq (Teqtr (Taddb10 (gd1 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat)))))) (gd0 (gd0 (gd0 (gd0 (gd1 pZeroNat)))))) (Tb1eq (Teqtr (Taddb10 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat))))) (gd0 (gd0 (gd0 (gd1 pZeroNat))))) (Tb1eq (Teqtr (Taddb10 (gd1 (gd1 (gd0 (gd1 pZeroNat)))) (gd0 (gd0 (gd1 pZeroNat)))) (Tb1eq (Teqtr (Taddb10 (gd1 (gd0 (gd1 pZeroNat))) (gd0 (gd1 pZeroNat))) (Tb1eq (Teqtr (Taddb10 (gd0 (gd1 pZeroNat)) (gd1 pZeroNat)) (Tb1eq (Teqtr (Taddb01 (gd1 pZeroNat) pZeroNat) (Tb1eq (Tadd0 (gd1 pZeroNat))))))))))))))) (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 (gd1 pZeroNat)))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 pZeroNat))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 pZeroNat)))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 pZeroNat))) (Tb0eq (Teqtr (Tsucb1 (gd1 pZeroNat)) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))
		(theorem F wrCode_byteRdi () #"pNat x_movRdi /\ paLT x_movRdi word_mod8"
			'(iani (gd1 (gd1 (gd1 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat))))))))
				(gLt (gd0 (gd0 (gd0 (gd0 (gd0 (gd0 (gd1 pZeroNat)))))))
					(Teqtr
						(Taddeq1
							(Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat))))))))
								(Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat))))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd1 (gd0 (gd1 pZeroNat)))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd1 (gd0 (gd1 pZeroNat))))) (Tb0eq (Teqtr (Tsucb1 (gd1 (gd0 (gd1 pZeroNat)))) (Tb0eq (Teqtr (Tsucb1 (gd0 (gd1 pZeroNat))) (Tb0eq (Tsucb0 (gd1 pZeroNat)))))))))))))))
						(Teqtr
							(Taddb00 (gd0 (gd0 (gd0 (gd0 (gd0 (gd1 (gd1 pZeroNat)))))))
								(gd0 (gd0 (gd0 (gd0 (gd0 (gd1 pZeroNat)))))))
							(Tb0eq
								(Teqtr (Taddb00 (gd0 (gd0 (gd0 (gd0 (gd1 (gd1 pZeroNat)))))) (gd0 (gd0 (gd0 (gd0 (gd1 pZeroNat)))))) (Tb0eq (Teqtr (Taddb00 (gd0 (gd0 (gd0 (gd1 (gd1 pZeroNat))))) (gd0 (gd0 (gd0 (gd1 pZeroNat))))) (Tb0eq (Teqtr (Taddb00 (gd0 (gd0 (gd1 (gd1 pZeroNat)))) (gd0 (gd0 (gd1 pZeroNat)))) (Tb0eq (Teqtr (Taddb00 (gd0 (gd1 (gd1 pZeroNat))) (gd0 (gd1 pZeroNat))) (Tb0eq (Teqtr (Taddb00 (gd1 (gd1 pZeroNat)) (gd1 pZeroNat)) (Tb0eq (Teqtr (Taddb11 (gd1 pZeroNat) pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 (gd1 pZeroNat))) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))
		(theorem F wrCode_tagByte ((I class)) #"x_movOp I -> pNat I /\ paLT I word_mod8"
			'(eori
				(eori (mpbird (aneqd bNatCong word_ltCongL) (La1i wrCode_byteRax))
					(mpbird (aneqd bNatCong word_ltCongL) (La1i wrCode_byteRdx)))
				(eori (mpbird (aneqd bNatCong word_ltCongL) (La1i wrCode_byteRsi))
					(mpbird (aneqd bNatCong word_ltCongL) (La1i wrCode_byteRdi)))))
		(theorem F wrCode_atCong ((A B class) (i b set)) #"A = B -> (bytes_at A i b <-> bytes_at B i b)"
			(fresh '(!! exeqd p @ aneq2d bCEval)))
		(theorem F wrCode_seqCongL ((A B N class)) #"A = B -> (bytes_seq A N <-> bytes_seq B N)"
			(fresh
				'(aneqd
					(aneqd
						(aneqd (aneq2d (!! aleqd t @ imeq1d bCEval))
							(!! aleqd i @ imeq2d @ !! exeqd b wrCode_atCong))
						(!! aleqd i @ !! aleqd b @ imeq1d wrCode_atCong))
					(!! aleqd i @ !! aleqd b @ !! aleqd c @ imeqd wrCode_atCong (imeq1d wrCode_atCong)))))
		(theorem F wrCode_seqEq
			((G wff) (A B N M class) (h #"G -> A = B") (k #"G -> N = M") (s #"G -> bytes_seq B M"))
			#"G -> bytes_seq A N"
			'(mpbird (Lsyl wrCode_seqCongL h) (mpbird (Lsyl xSqCong k) s)))
		(theorem F wrCode_one ((L class)) #"pNat L -> paLT L word_mod8 -> bytes_seq (bytes_one L) u1"
			'(exp @ mpbid (La1i (xSqCong (Teqcom Tb10))) (sylc bytes_oneSeqC anl anr)))
		(theorem F wrCode_pair ((A B class))
			#"pNat A -> paLT A word_mod8 -> pNat B -> paLT B word_mod8 -> bytes_seq (bytes_cat (bytes_one A) u1 (bytes_one B)) u2"
			'(exp @ exp @ exp @ mpbid
				(La1i
					(xSqCong
						(Teqtr (Taddb11 pZeroNat pZeroNat)
							(Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))
				(sylc bytes_catSeq (sylc wrCode_one an3l anllr) (sylc wrCode_one anlr anr))))
		(theorem F wrCode_sysSeq () #"bytes_seq wr_encSys u2"
			'(wrCode_pair (anl wrCode_byteEsc) (anr wrCode_byteEsc) (anl wrCode_byteSys) (anr wrCode_byteSys)))
		(theorem F wrCode_movSeq ((I X class))
			#"x_movOp I -> pNat X -> paLT X word_mod64 -> bytes_seq (wr_encMov I X) x_lenMov"
			'(exp @ exp @ mpbid
				(La1i
					(xSqCong
						(Teqtr (Taddb00 (gd1 pZeroNat) (gd0 (gd0 (gd1 pZeroNat))))
							(Tb0eq
								(Teqtr (Taddb10 pZeroNat (gd0 (gd1 pZeroNat))) (Tb1eq (Tadd01 (gd0 (gd1 pZeroNat)))))))))
				(sylc bytes_catSeq
					(Lmpd (Lsyl anr (Lsyl wrCode_tagByte anll)) @ Lmpd (Lsyl anl (Lsyl wrCode_tagByte anll)) @
						La1i (wrCode_pair (anl wrCode_byteRex) (anr wrCode_byteRex)))
					(sylc wr_le64Seq anlr anr))))
		(theorem F wr_encSeq ((T V F N K class))
			#"pNat N -> wr_insOk T V F N K -> bytes_seq (wr_enc T V F N K) (wr_insLen T K)"
			'(exp @ casesd
				(exp @ wrCode_seqEq (Lsyl wr_encSysEq anr) (Lsyl wr_insLenSys anr) (La1i wrCode_sysSeq))
				(exp @ wrCode_seqEq (Lsyl wr_encMovEq anr) (Lsyl wr_insLenMov anr) @ Lmpd
					(Lsyl anr (Lsyl anrl (Lsyl anr anl))) @ Lmpd (Lsyl (imp wr_immNat) anl) @ Lsyl
					wrCode_movSeq @ Lmpd (Lsyl anll (Lsyl anr anl)) @ eord (La1i Lid) (Lsyl absurd anr))))
		(theorem F wrCode_relCong ((bound i b set) (G wff) (P Q (wff i b)) (h #"G -> (P <-> Q)"))
			#"G -> relationClass i b P = relationClass i b Q"
			(fresh '(mAbsCond @ !! exeqd i @ !! exeqd b @ aneq2d h)))
		(theorem F wrCode_theCong ((C D class)) #"C = D -> pThe C = pThe D"
			(fresh
				'(mAbsCond @ !! exeqd y @ aneq1d @ aneq2d @ !! aleqd x @ imeq2d @ bieq1d @ !! exeqd z @ aneq2d
					bCEval)))
		(theorem F wrCode_loCong ((X Y class)) #"X = Y -> wr_lo X = wr_lo Y"
			(fresh '(Lsyl wrCode_theCong @ mAbsCond @ aneq2d @ aneq2d @ !! exeqd q @ aneq2d Teqeq2)))
		(theorem F wrCode_hiCong ((X Y class)) #"X = Y -> wr_hi X = wr_hi Y"
			(fresh
				'(Lsyl wrCode_theCong @ mAbsCond @ aneq2d @ Teqeqd (Taddeqd wrCode_loCong (La1i mEqId)) Lid)))
		(theorem F wrCode_hiD ((G wff) (X Y class) (h #"G -> X = Y")) #"G -> wr_hi X = wr_hi Y"
			'(Lsyl wrCode_hiCong h))
		(theorem F wrCode_oneCong ((L M class)) #"L = M -> bytes_one L = bytes_one M"
			(fresh '(wrCode_relCong @ aneq2d Teqeq2)))
		(theorem F wrCode_octD ((G wff) (X Y class) (h #"G -> X = Y"))
			#"G -> bytes_one (wr_lo X) = bytes_one (wr_lo Y)"
			'(Lsyl wrCode_oneCong (Lsyl wrCode_loCong h)))
		(theorem F wrCode_catCong ((G wff) (A B N C D class) (h #"G -> A = B") (k #"G -> C = D"))
			#"G -> bytes_cat A N C = bytes_cat B N D"
			(fresh
				'(wrCode_relCong @ oreqd (Lsyl wrCode_atCong h) @ !! exeqd j @ aneq1d (Lsyl wrCode_atCong k))))
		(theorem F wrCode_le64Cong ((X Y class)) #"X = Y -> wr_le64 X = wr_le64 Y"
			'(wrCode_catCong
				(wrCode_catCong (wrCode_catCong (wrCode_octD Lid) (wrCode_octD (wrCode_hiD Lid)))
					(wrCode_catCong (wrCode_octD (wrCode_hiD (wrCode_hiD Lid)))
						(wrCode_octD (wrCode_hiD (wrCode_hiD (wrCode_hiD Lid))))))
				(wrCode_catCong
					(wrCode_catCong (wrCode_octD (wrCode_hiD (wrCode_hiD (wrCode_hiD (wrCode_hiD Lid)))))
						(wrCode_octD (wrCode_hiD (wrCode_hiD (wrCode_hiD (wrCode_hiD (wrCode_hiD Lid)))))))
					(wrCode_catCong
						(wrCode_octD
							(wrCode_hiD (wrCode_hiD (wrCode_hiD (wrCode_hiD (wrCode_hiD (wrCode_hiD Lid)))))))
						(Lsyl wrCode_oneCong
							(wrCode_hiD
								(wrCode_hiD (wrCode_hiD (wrCode_hiD (wrCode_hiD (wrCode_hiD (wrCode_hiD Lid))))))))))))
		(theorem F wrCode_movCong ((G wff) (I J X Y class) (h #"G -> I = J") (k #"G -> X = Y"))
			#"G -> wr_encMov I X = wr_encMov J Y"
			'(wrCode_catCong (wrCode_catCong (La1i mEqId) (Lsyl wrCode_oneCong h)) (Lsyl wrCode_le64Cong k)))
		(theorem F wrCode_iteCong
			((G p q wff) (A B C D class) (hp #"G -> (p <-> q)") (ha #"G -> A = B") (hb #"G -> C = D"))
			#"G -> wr_ite p A C = wr_ite q B D"
			(fresh '(mAbsCond @ oreqd (aneqd hp (Lsyl bCEval ha)) (aneqd (noteqd hp) (Lsyl bCEval hb)))))
		(theorem F wrCode_encCong ((T V F N K J class)) #"K = J -> wr_enc T V F N K = wr_enc T V F N J"
			'(wrCode_iteCong (Teqeq1d x_atCong) (La1i mEqId) (wrCode_movCong x_atCong wrCode_immCong)))
		(theorem F wrCode_offCong ((T K J class)) #"K = J -> wr_off T K = wr_off T J"
			(fresh
				'(mAbsCond @ !! exeqd z @ !! exeqd e @ !! exeqd n @ !! exeqd v @ !! exeqd o @ aneq1d @ aneq2d
					@ aneq1d Teqeq2)))
		(theorem F wrCode_rowCong ((T V F N K J class) (i b set) (bound j set))
			#"K = J -> (E. j (pAdd (wr_off T K) j = i /\ bytes_at (wr_enc T V F N K) j b) <-> E. j (pAdd (wr_off T J) j = i /\ bytes_at (wr_enc T V F N J) j b))"
			'(!! exeqd j @ aneqd (Teqeq1d @ Lsyl Taddeq1 wrCode_offCong) (Lsyl wrCode_atCong wrCode_encCong)))
		(theorem F wrCode_codeAt ((T V F N M class) (n v set) (bound k j set))
			#"bytes_at (wr_code T V F N M) n v <-> E. k (word_below M k /\ E. j (pAdd (wr_off T k) j = n /\ bytes_at (wr_enc T V F N k) j v))"
			(fresh
				'(!! relationAt a c @ exp @ !! exeqd k @ aneq2d @ !! exeqd j @ aneqd
					(Lsyl Teqeq2 (Lsyl (bi2i mSetEq) anl)) (Lsyl edgeR anr))))
		(theorem F wrCode_belowSucc ((M class) (k set))
			#"pNat M -> (word_below (ms M) k <-> word_below M k \/ k = M)"
			'(ibida
				(Lmpd (sylc ordSuccBound (Lsyl indNatCv anrl) anrr) @ eord
					(exp @ orrd @ mpbid (sylc pPeano2 (Lsyl indNatCv (anwl anrl)) (anwl anl)) anr)
					(exp @ orld @ iand (anwl anrl) (ordSuccDown (Lsyl indNatCv (anwl anrl)) (anwl anl) anr)))
				(Lmpd anr @ eord
					(exp @ iand (Lsyl anl anr) (word_cmpLtStep (Lsyl indNatCv (Lsyl anl anr)) (Lsyl anr anr)))
					(exp @ iand (bytes_catFin (anwl anl) (opsSym anr))
						(mpbird (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf (anwl anl)))))))
		(theorem F wrCode_succRow ((T V F N M class) (i b set) (bound k j set))
			#"pNat M -> (E. k (word_below (ms M) k /\ E. j (pAdd (wr_off T k) j = i /\ bytes_at (wr_enc T V F N k) j b)) <-> E. k (word_below M k /\ E. j (pAdd (wr_off T k) j = i /\ bytes_at (wr_enc T V F N k) j b)) \/ E. j (bytes_at (wr_enc T V F N M) j b /\ pAdd (wr_off T M) j = i))"
			'(bitrd (!! exeqd k @ aneq1d wrCode_belowSucc) @ bitrd (La1i @ bitr (exeqi andir) exor) @ oreq2d @
				bitrd
				(ibid (!! opsElim k @ exp @ mpbid (Lsyl wrCode_rowCong anrl) anrr)
					(exp @ !! opsUseNat y anl @ !! put k @ exp @ iand
						(mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr))
						(mpbird (Lsyl wrCode_rowCong (mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anrr anr)))
							(Lsyl anlr anr)))) (La1i @ exeqi ancomb)))
		(theorem F wr_codeZero ((T V F N class)) #"wr_code T V F N mz = bytes_empty"
			(fresh
				'(!! ax_gen t @ ibii
					(Lsyl (!! eex a @ !! eex c @ Lsyl (!! eex k @ Lsyl (absurd bytes_noZeroIndex) anl) anr)
						(bi1i relationBit)) (absurd mNoBits))))
		(theorem F wr_codeSucc ((T V F N M class))
			#"pNat M -> wr_code T V F N (ms M) = bytes_cat (wr_code T V F N M) (wr_off T M) (wr_enc T V F N M)"
			(fresh '(wrCode_relCong @ bitr4d wrCode_succRow (oreq1d (La1i wrCode_codeAt)))))
		(theorem F wrCode_codeCong ((T V F N A B class)) #"A = B -> wr_code T V F N A = wr_code T V F N B"
			(fresh '(wrCode_relCong @ !! exeqd k @ aneq1d xBelowBound)))
		(theorem F wrCode_seqStmtCong ((T V F N A B class))
			#"A = B -> (((A = N \/ paLT A N) -> bytes_seq (wr_code T V F N A) (wr_off T A)) <-> ((B = N \/ paLT B N) -> bytes_seq (wr_code T V F N B) (wr_off T B)))"
			'(imeqd (oreqd Teqeq1 word_ltCongL)
				(bitrd (Lsyl wrCode_seqCongL wrCode_codeCong) (Lsyl xSqCong wrCode_offCong))))
		(theorem F wrCode_predLt
			((G wff) (A N class) (na #"G -> pNat A") (g #"G -> (ms A = N \/ paLT (ms A) N)"))
			#"G -> paLT A N"
			'(Lmpd g @ eord (exp @ mpbid (Lsyl ordLtCongR anr) (Lsyl ordLtSuccSelf (anwl na)))
				(exp @ Lmpd anr @ Lmpd (Lsyl ordLtSuccSelf (anwl na)) @ Lsyl ordTrans (anwl na))))
		(theorem F wrCode_seqStep ((T V F N M class))
			#"wr_list T V F N /\ pNat M -> ((M = N \/ paLT M N) -> bytes_seq (wr_code T V F N M) (wr_off T M)) -> (ms M = N \/ paLT (ms M) N) -> bytes_seq (wr_code T V F N (ms M)) (wr_off T (ms M))"
			(fresh
				'(exp @ exp @ wrCode_seqEq (Lsyl wr_codeSucc anllr) (Lsyl wr_offSucc anllr) @ sylc
					bytes_catSeq (Lmpd (orrd @ wrCode_predLt anllr anr) anlr)
					(sylc wr_encSeq (Lsyl anl an3l) @ Lmpd (wrCode_predLt anllr anr) @ Lmpd anllr @ Lsyl
						wr_listAt an3l))))
		(theorem F wr_codeSeq ((T V F N M class))
			#"wr_list T V F N -> pNat M -> (M = N \/ paLT M N) -> bytes_seq (wr_code T V F N M) (wr_off T M)"
			(fresh
				'(!! interpIndD x y wrCode_seqStmtCong wrCode_seqStmtCong wrCode_seqStmtCong
					wrCode_seqStmtCong
					(La1i @ wrCode_seqEq (La1i wr_codeZero) (La1i wr_offZero) (La1i bytes_emptySeq))
					wrCode_seqStep)))
		(theorem F wrCode_readAt
			((G wff) (T V F N K J class) (k i j b set) (hc #"G -> bytes_seq (wr_code T V F N N) (wr_off T N)")
				(he #"G -> bytes_seq (wr_enc T V F N K) (wr_insLen T K)") (hk #"G -> word_below N k")
				(ek #"G -> k = K") (ei #"G -> i = pAdd (wr_off T K) J") (ej #"G -> j = J")
				(at #"G -> bytes_at (wr_enc T V F N K) j b"))
			#"G -> x_at (wr_code T V F N N) (pAdd (wr_off T K) J) = x_at (wr_enc T V F N K) J"
			(fresh
				'(mEqTrd (Lsyl x_atCong (opsSym ei)) @ mEqTrd
					(sylc x_atRead hc @ Lsyl (bi2i (!! wrCode_codeAt k2 j2)) @ Lsyl
						(!! put k2 @ exp @ iand (mpbird (Lsyl xBelowIdx anl) (Lsyl anl anr))
							(mpbird (Lsyl wrCode_rowCong (Lsyl (bi2i mSetEq) anl)) (Lsyl anr anr))) @ iand hk
						@ Lsyl
						(!! put j2 @ exp @ mpbird
							(aneqd (Teqeq1d @ Lsyl Taddeq2 (Lsyl (bi2i mSetEq) anl)) (Lsyl edgeL anl)) anr) @
						iand (mEqTrd (Taddeqd (Lsyl wrCode_offCong ek) ej) (opsSym ei))
						(mpbird (Lsyl wrCode_atCong (Lsyl wrCode_encCong ek)) at)) @ opsSym @ mEqTrd
					(Lsyl x_atCong (opsSym ej)) (sylc x_atRead he at))))
		(theorem F wr_codeRead ((T V F N K J class))
			#"wr_list T V F N -> pNat K -> paLT K N -> pNat J -> paLT J (wr_insLen T K) -> x_at (wr_code T V F N N) (pAdd (wr_off T K) J) = x_at (wr_enc T V F N K) J"
			(fresh
				'(exp @ exp @ exp @ exp @ !! opsUseNat k (Lsyl anr an3l) @ !! opsUseNat i
					(sylc pAddNat (Lsyl (! wr_offNat T K) (anwl (Lsyl anr an3l))) (anwl anlr)) @ !! opsUseNat
					j (anwll anlr) @ !! opsUse b
					(sylc (!! bytes_total j b)
						(Lsyl
							(sylc wr_encSeq (Lsyl anl (Lsyl anl an3l))
								(Lmpd anllr @ Lmpd (Lsyl anr an3l) @ Lsyl wr_listAt (Lsyl anl an3l))) an3l)
						(iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (Lsyl anr an3l)))) @
					wrCode_readAt
					(Lsyl
						(Lmpd (La1i (orl mEqId)) @ Lmpd (Lsyl anl (Lsyl anl an3l)) @ Lsyl wr_codeSeq
							(Lsyl anl an3l)) an4l)
					(Lsyl
						(sylc wr_encSeq (Lsyl anl (Lsyl anl an3l))
							(Lmpd anllr @ Lmpd (Lsyl anr an3l) @ Lsyl wr_listAt (Lsyl anl an3l))) an4l)
					(iand (Lsyl anl an3lr) (mpbird (Lsyl word_ltCongL (Lsyl anr an3lr)) (Lsyl anllr an4l)))
					(Lsyl anr an3lr) (Lsyl anr (Lsyl anlr anl)) (Lsyl anr anlr) anr)))))
