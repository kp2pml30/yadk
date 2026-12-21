# Transpiled once from R3.1.3/backend/isaRun.mm1 at 53d8059; this is the source
(define-library (backend amd64 layout isaRun)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 layout isaDecode) F) backend/amd64/layout/isaDecode:)
		(prefix (only (backend amd64 layout frame) F) backend/amd64/layout/frame:)
		(only (model amd64 mem sem) bkM-ne))
	(export F)
	(begin
		(define F (unit "backend/amd64/layout/isaRun"))
		(import-unit F backend/amd64/layout/isaDecode:F)
		(import-unit F backend/amd64/layout/frame:F)
		(theorem F pub p4_alRem ((R class))
			#"pNat (x_reg R x_rax) -> paRem (x_reg R x_rax) word_mod8 (p4_al R)"
			'(Lsyl anr wrLe_lo))
		(theorem F pub p4_alByte ((R class))
			#"pNat (x_reg R x_rax) -> pNat (p4_al R) /\ paLT (p4_al R) word_mod8"
			'wrLe_byte)
		(theorem F pub p4_runLoad8
			((M P R class) (slot #"bk_slot M P p4_eLoad8") (rd #"x_fetchAt M (p4_idx R) mz"))
			#"p4_ins M P R (pAdd P u4) (x_put R x_rax (x_codeAt M (p4_idx R) mz)) M"
			'(mpbir (p4_decLoad8 slot)
				(iani (iani mEqId mEqId) (iani rd (x_putMove pZeroNat (ax_mp rd anlr))))))
		(theorem F pub p4_runZx8 ((M P R class) (slot #"bk_slot M P p4_eZx8") (n #"pNat (x_reg R x_rax)"))
			#"p4_ins M P R (pAdd P (Tb1 u1)) (x_put R x_rax (p4_al R)) M"
			'(mpbir (p4_decZx8 slot) (iani (iani mEqId mEqId) (x_putMove pZeroNat (ax_mp (p4_alByte n) anl)))))
		(theorem F p4_flagsRcx ((R V class)) #"x_reg (x_put R x_rcx V) x_flags = x_reg R x_flags"
			`(ax_mp tru @ !! opsUseNat i (La1i bankFlagsNat) @ mEqTrd (opsSym (Lsyl x_atCong anrr)) @
				mEqTrd (Lsyl x_putFrame (mtbird (Lsyl Teqeq1 anrr) (La1i ,(bkM-ne 16 1))))
				(Lsyl x_atCong anrr)))
		(theorem F pub p4_runShl32
			((M P R class) (slot #"bk_slot M P p4_eShl32") (f #"x_word (x_reg R x_flags)"))
			#"p4_ins M P R (pAdd P u4) (x_put R x_rcx (p4_shl32 R)) M"
			(with-dummies (aux1)
				'(mpbir (p4_decShl32 slot)
					(iani (iani mEqId mEqId)
						(iani (iani (bankValue bankRcxNat pTheNat) (mpbir (hWordCong p4_flagsRcx) f))
							(!! ax_gen j (Lsyl ax_1 x_putFrame)))))))
		(theorem F p4_wr8Addr ((M A B V W class)) #"A = B -> (p4_wr8 M A V W <-> p4_wr8 M B V W)"
			(mm1-proof
				(let* ((o '(Lsyl x_offsetCong Lid)))
					(refine
						`(aneqd (aneq2d (bkM_atD (La1i mEqId) Lid))
							(!! aleqd i
								(imeq2d (imeq1d (oreqd (Lsyl ordLtCongR ,o) (noteqd (Lsyl ordLtCongR (Lsyl Taddeq1 ,o))))))))))))
		(theorem F pub p4_runStore8
			((M P R Q T N class) (slot #"bk_slot M P p4_eStore8") (addr #"p4_idx R = x_addr Q")
				(s #"bytes_seq M N") (r #"pNat (x_reg R x_rax)") (q #"pNat Q") (t #"pNat T")
				(end #"pAdd (pAdd Q u1) T = N"))
			#"p4_ins M P R (pAdd P (Tb1 u1)) R (p4_put8 M Q (p4_al R))"
			'(mpbir (p4_decStore8 slot)
				(iani (iani mEqId mEqId) (mpbir (p4_wr8Addr addr) (p4_store8 s (p4_alByte r) q t end)))))
		# No new step shares an opcode with any old step, even with unrelated register banks and successors
		(theorem F pub p4_newNotLegacy ((M P R N S W R2 N2 S2 W2 class))
			#"p4_new M P R N S W -> ~ a64_ins M P R2 N2 S2 W2"
			'(eori (Lsyl p4_noOldLoad8 anl)
				(eori (Lsyl p4_noOldStore8 anl)
					(eori (Lsyl p4_noOldZx8 anl)
						(eori (Lsyl p4_noOldShl32 anl) (eori (Lsyl p4_noOldLoad64 anl) (Lsyl p4_noOldStore64 anl)))))))
		(theorem F pub p4_legacyOnly ((M P R N S W R2 N2 S2 W2 class))
			#"a64_ins M P R2 N2 S2 W2 -> (p4_ins M P R N S W <-> a64_ins M P R N S W)"
			'(Lsyl bior2 (con2 p4_newNotLegacy)))))
