(define-library (R3.4b noLoop)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4b r34bTerm) F) R3.4b/r34bTerm:)
		(only (R3.2.3 a64 sem) bkM-ne))
	(export F)
	(begin
		(define F (unit "R3.4b/noLoop"))
		(import-unit F R3.4b/r34bTerm:F)
		# From rip `p` and bank `r`, every run of image `Y` stays silent, does not stop before step `n`, takes no more than `n`
		# steps, and at step `n` is at the Linux `exit` call with status `bit`. So no run diverges, emits an event or gets stuck.
		# `Y` is a set, so that a run exists at all
		(def F r34b_must ((Y class) (p r bit set) (dummy y n tr j w q s m w2 o set)) wff
			#"E. y y = Y /\ E. n (pNat n /\ A. tr A. j A. w (pNat j -> a64_reach Y p r tr j w -> (~ paLT n j /\ E. q E. s E. m (a64_cfg q s m tr w /\ ((j = n -> x_exitStep m q s bit) /\ (paLT j n -> E. w2 E. o (zOp w w2 o /\ o e. a64_step)))))))")

		# The `exit` call has no successor: `0F` is no silent instruction, and a write needs rax = 1
		(theorem F r34b_sysAt ((M P class)) #"x_sysPrefix M P -> a64_at M P mz x_escape"
			(proof
				(fetched #"x_sysPrefix M P -> x_fetch M P" (Lsyl anl anl))
				(zero #"x_sysPrefix M P -> pAdd P mz = P" (Dadd02 (Lsyl ripNat (Lsyl anll fetched))))
				(octet #"x_sysPrefix M P -> x_byte M (pAdd P mz) = x_escape" (mEqTrd (Lsyl x_byteCong zero) (Lsyl anl anr)))
				(iand (mpbird (bkM_fetchD (La1i mEqId) zero) fetched) octet)))
		(theorem F r34b_sysIns ((M P R N S M2 class)) #"x_sysPrefix M P -> ~ a64_ins M P R N S M2"
			'(Lsyl bkM_tEsc r34b_sysAt))
		(theorem F r34b_exitNr () #"~ x_exitNr = u1" (bkM-ne 60 1))
		(theorem F r34b_exitEmit ((M P R N S B Z D class) (e set))
			#"x_reg R x_rax = x_exitNr -> ~ x_emitStep M P R N S B Z D e"
			'(Lsyl (con3 bkM_emitRax) (mpbird (noteqd (Teqeq1d Lid)) (La1i r34b_exitNr))))
		(theorem F r34b_exitOut ((M P R class) (bit tr w set))
			#"x_exitStep M P R bit -> ~ bkM_out M P R tr w"
			(fresh '(nexd @ nexd @ nexd @ Lsyl (con3 anr) (Lsyl r34b_sysIns anll))))
		(theorem F r34b_exitEm ((M P R class) (bit set))
			#"x_exitStep M P R bit -> ~ bkM_em M P R"
			(fresh '(nexd @ nexd @ nexd @ nexd @ nexd @ nexd @ Lsyl r34b_exitEmit (Lsyl anr anl))))
		(theorem F r34b_edge ((w w2 set) (bound o set))
			#"E. o (zOp w w2 o /\ o e. a64_step) <-> iterEdge w w2 a64_step"
			'(!! exeqi o (aneq2i bElCv)))
		(theorem F pub r34b_exitHalts ((q s m t w bit set) (bound w2 o set))
			#"a64_cfg q s m t w -> x_exitStep m q s bit -> ~ E. w2 E. o (zOp w w2 o /\ o e. a64_step)"
			(proof
				(neither #"x_exitStep m q s bit -> ~ (bkM_out m q s t w2 \/ bkM_em m q s)"
					(Lsyl (bi2i notor) (iand r34b_exitOut r34b_exitEm)))
				(stuck #"a64_cfg q s m t w /\ x_exitStep m q s bit -> ~ iterEdge w w2 a64_step"
					(mtand (Lsyl neither anr) (sylc bkM_steps anll anr)))
				(exp (!! nexd w2 (Lsyl (con3 (bi1i r34b_edge)) stuck)))))))
