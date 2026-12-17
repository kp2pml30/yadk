# Transpiled once from R3.2.2/stage/R2.1.1/fixture/run.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 stage R2.1.1 fixture run)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R2.1.1 fixture fixture) F) R3.2.2/stage/R2.1.1/fixture/fixture:)
		(prefix (only (R3.2.2 stage R2.1.1 request) F) R3.2.2/stage/R2.1.1/request:)
		(prefix (only (R3.2.2 stage R2.1.1 entry) F) R3.2.2/stage/R2.1.1/entry:)
		(prefix (only (R3.2.2 stage R2.1.1 cpu bank) F) R3.2.2/stage/R2.1.1/cpu/bank:))
	(export F)
	(begin
		(define F (unit "R3.2.2/stage/R2.1.1/fixture/run"))
		(import-unit F R3.2.2/stage/R2.1.1/fixture/fixture:F)
		(import-unit F R3.2.2/stage/R2.1.1/request:F)
		(import-unit F R3.2.2/stage/R2.1.1/entry:F)
		(import-unit F R3.2.2/stage/R2.1.1/cpu/bank:F)
		(theorem F fxNext () #"pAdd x_entry u1 = x_addr (ms x_elf78)"
			'(Teqtr (Taddass tu400000 fx_nat120 tu1) (Taddeq2 (Teqtr (Taddeq2 Tb10) (Tadd12 fx_nat120)))))
		(theorem F fxMapped0 () #"x_byte x_fixture x_entry = x_escape"
			'(Teqtr (x_atMapped fx_nat120) x_fixtureTail0))
		(theorem F fxMapped1 () #"x_codeAt x_fixture x_entry u1 = x_syscall"
			'(Teqtr (x_byteCong fxNext) (Teqtr (x_atMapped (pSuccNat fx_nat120)) x_fixtureTail1)))
		(theorem F fxFetch
			((M P B class) (r #"x_rx M P") (e #"x_byte M P = B") (n #"pNat B") (l #"paLT B word_mod8"))
			#"x_fetch M P"
			'(iani (iani r (bi2i (bNatCong e) n)) (bi2i (word_ltCongL e) l)))
		(theorem F pub x_fixtureSys () #"x_sysPrefix x_fixture x_entry"
			'(iani
				(iani (fxFetch (x_startExecutable (x_elfStart x_fixtureElf)) fxMapped0 fx_nat15 fxEscapeFits)
					(fxFetch (bi2i (x_rxCong fxNext) (x_mapped (pSuccNat fx_nat120) fxNextFits)) fxMapped1
						fx_nat5 fxSysFits)) (iani fxMapped0 (Teqcom fxMapped1))))
		(def F x_fixtureBank () class #"x_put mz x_rax x_exitNr")
		(theorem F fxEffect () #"x_movEffect mz x_fixtureBank x_rax x_exitNr"
			'(x_putMove pZeroNat fx_nat60))
		(theorem F fxRdi () #"x_reg x_fixtureBank x_rdi = mz"
			'(ax_mp tru @ !! opsUseNat j (La1i fx_nat7) @ mEqTrd (Lsyl x_atCong (opsSym anrr)) @ mEqTrd
				(Lsyl x_putFrame @ mpbird (noteqd (Lsyl Teqeq1 anrr))
					(La1i (mt Teqcom (lit_lessNe pZeroNat fxZeroLtRdi)))) (La1i x_emptyReg)))
		(theorem F pub x_fixtureExitState () #"x_state x_fixture x_entry x_fixtureBank"
			(with-dummies (aux1 aux2)
				'(iani (iani (x_seqView fxSequence) x_entryWord)
					(ax_gen
						(hPoint (hWordAt (bi2i (hWordCong (anli fxEffect)) (iani fx_nat60 fxExitFits)))
							(eal (anri fxEffect)) (eal (anr (anri (x_elfInitial x_fixtureElf)))))))))
		(theorem F pub x_fixtureExit () #"x_exitStep x_fixture x_entry x_fixtureBank mz"
			(with-dummies (aux1) '(iani (iani x_fixtureSys (anli fxEffect)) (iani fxRdi (orl mEqId)))))))
