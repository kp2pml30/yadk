# Transpiled once from R3.2.1/stage/R2.1.1/entry.mm1 at 970aedb02225; this is the source
(define-library (R3.2.1 stage R2.1.1 entry)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.1 stage R2.1.1 loader loader) F) R3.2.1/stage/R2.1.1/loader/loader:)
		(prefix (only (R3.2.1 stage R2.1.1 cpu host) F) R3.2.1/stage/R2.1.1/cpu/host:))
	(export F entryGrowN)
	(begin
		(define F (unit "R3.2.1/stage/R2.1.1/entry"))
		(import-unit F R3.2.1/stage/R2.1.1/loader/loader:F)
		(import-unit F R3.2.1/stage/R2.1.1/cpu/host:F)
		(theorem F entryLt128 () #"paLT x_elf78 u80"
			'(gLt tu7 @ Teqtr (Taddeq1 (Tsucb0 (gd0 (gd0 tuf)))) @ Teqtr (Taddb11 (gd0 (gd0 tuf)) tu3) @ Tb0eq
				@ Teqtr
				(Tsuceq @ Teqtr (Taddb01 (gd0 tuf) tu1) @ Tb1eq @ Teqtr (Taddb01 tuf pZeroNat)
					(Tb1eq (Tadd0 tuf))) @ Teqtr (Tsucb1 tu1f) @ Tb0eq @ Teqtr (Tsucb1 tuf) @ Tb0eq @ Teqtr
				(Tsucb1 tu7) @ Tb0eq @ Teqtr (Tsucb1 tu3) @ Tb0eq @ Teqtr (Tsucb1 tu1) @ Tb0eq @ Teqtr
				(Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))
		(theorem F entryGrow ((A B class) (na #"pNat A") (h #"pNat B /\ paLT A B"))
			#"pNat (Tb0 B) /\ paLT A (Tb0 B)"
			(fresh
				'(iani (gd0 (anli h)) @ ax_mp (anri h) @ !! eex k @ word_ltI
					(sylc pAddNat (Lsyl indNatCv anl) (La1i (anli h))) @ mEqTrd
					(opsSym (Daddass (La1i (pSuccNat na)) (Lsyl indNatCv anl) (La1i (anli h))))
					(Lsyl Taddeq1 anr))))
		(define (entryGrowN n na h) (if (= n 0) h (list 'entryGrow na (entryGrowN (- n 1) na h))))
		(theorem F entryOffBound () #"pNat u400000 /\ paLT x_elf78 u400000"
			(entryGrowN 15 'x_elf78Nat '(iani tu80 entryLt128)))
		(theorem F entryAddLt ((A B C class) (na #"pNat A") (nb #"pNat B") (lt #"paLT B C"))
			#"paLT (pAdd A B) (pAdd A C)"
			(fresh
				'(ax_mp lt @ !! eex k @ word_ltI (Lsyl indNatCv anl) @ mEqTrd
					(Lsyl Taddeq1 (opsSym (DaddS2 (La1i na) (La1i nb)))) @ mEqTrd
					(Daddass (La1i na) (La1i (pSuccNat nb)) (Lsyl indNatCv anl)) (Lsyl Taddeq2 anr))))
		(theorem F entryNat () #"pNat x_entry"
			'(pAddNat tu400000 x_elf78Nat))
		(theorem F entryBound () #"pNat word_mod64 /\ paLT x_entry word_mod64"
			(entryGrowN 41 'entryNat
				'(iani (gd0 tu400000) (entryAddLt tu400000 x_elf78Nat (anri entryOffBound)))))
		(theorem F pub x_entryWord () #"x_word x_entry"
			'(iani entryNat (anri entryBound)))
		(theorem F entryWordCong ((A B class)) #"A = B -> (x_word A <-> x_word B)"
			'(aneqd bNatCong word_ltCongL))
		(theorem F pub x_startState ((M P R class) (bound j set))
			#"x_start M P -> (A. j (word_below (ms u10) j -> x_word (x_reg R j))) -> x_state M P R"
			(fresh '(exp @ iand (iand (anwll an3l) (mpbiri x_entryWord (Lsyl entryWordCong anlr))) anr)))
		(theorem F entryNoEdge ((i b set)) #"~ bytes_at mz i b"
			(fresh '(!! nexi t @ mt anr mNoBits)))
		(theorem F pub x_emptyReg ((J class)) #"x_reg mz J = mz"
			(fresh
				'(!! ax_gen k @ ibii
					(Lsyl (!! eex i @ !! eex b @ Lsyl (absurd entryNoEdge) anlr) (bi1i (!! xAtBit i b)))
					(absurd mNoBits))))
		(theorem F entryZeroWord () #"x_word mz"
			'(iani pZeroNat word_m64Positive))
		(theorem F entryZeroRegs ((bound j set)) #"A. j (word_below (ms u10) j -> x_word (x_reg mz j))"
			'(!! ax_gen j @ La1i @ mpbir (entryWordCong x_emptyReg) entryZeroWord))
		(theorem F pub x_elfInitial ((M class)) #"x_elf M -> x_start M x_entry /\ x_state M x_entry mz"
			(fresh '(iand x_elfStart (mpi (!! entryZeroRegs j) (Lsyl (!! x_startState j) x_elfStart)))))))
