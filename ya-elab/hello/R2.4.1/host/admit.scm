# Transpiled from R2.4.1/host/admit.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.4.1 host admit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.4.1 host ground) F) R2.4.1/host/ground:)
		(prefix (only (hello R1.2.1 bytes slice) F) R1.2.1/bytes/slice:))
	(export F)
	(begin
		(define F (unit "R2.4.1/host/admit.mm1"))
		(import-unit F R2.4.1/host/ground:F)
		(import-unit F R1.2.1/bytes/slice:F)
		(theorem F pub sys_fitsWord ((N class)) #"sys_fits N -> paLT N word_mod64"
			'(Lmpd (La1i sys_capWord) (sylc ordTrans anl anr)))
		(theorem F pub sys_countI ((B N R class))
			#"bytes_seq B N -> sys_fits N -> sys_count N R -> sys_response B N R (bytes_slice B mz R)"
			'(exp @ exp @ iand anl (orld (iand anr (La1i mEqId)))))
		(theorem F pub sys_full ((B N class))
			#"bytes_seq B N -> sys_fits N -> sys_response B N N (bytes_slice B mz N)"
			'(exp @ Lmpd (iand (iand anrl (Lsyl sys_fitsWord anr)) (La1i (orl mEqId)))
				(sylc sys_countI anl anr)))
		(theorem F pub sys_short ((B N R class))
			#"bytes_seq B N -> sys_fits N -> pNat R -> paLT R N -> sys_response B N R (bytes_slice B mz R)"
			'(exp @ exp @ exp @ Lmpd
				(iand (iand anlr (Lmpd (Lsyl sys_fitsWord anllr) (sylc ordTrans anlr anr))) (orrd anr))
				(sylc sys_countI an3l anllr)))
		(theorem F sys_zeroLe ((N class)) #"pNat N -> (mz = N \/ paLT mz N)"
			(fresh
				'(Lmpd word_splitNat @ eord (La1i (orld (opsSym Lid)))
					(!! opsElim k @ exp @ orrd @ word_ltI (Lsyl indNatCv anrl)
						(mEqTrd (Dadd11 (Lsyl indNatCv anrl)) (opsSym anrr))))))
		(theorem F pub sys_zero ((B N class))
			#"bytes_seq B N -> sys_fits N -> sys_response B N mz (bytes_slice B mz mz)"
			'(exp @ Lmpd (iand (La1i (iani pZeroNat sys_zeroWord)) (Lsyl sys_zeroLe anrl))
				(sylc sys_countI anl anr)))
		(theorem F pub sys_error ((B N R class))
			#"bytes_seq B N -> sys_fits N -> sys_errno R -> sys_response B N R bytes_empty"
			'(exp @ exp @ iand anl (orrd (iand anr (La1i mEqId)))))
		(theorem F pub sys_errnoEintr () #"sys_errno sys_eintr"
			'(iani (iani sys_eintrNat sys_eintrWord) (orl (orl (orl (orl sys_eintrAdd))))))
		(theorem F pub sys_errorEintr ((B N class))
			#"bytes_seq B N -> sys_fits N -> sys_response B N sys_eintr bytes_empty"
			'(exp @ Lmpd (La1i sys_errnoEintr) (sylc sys_error anl anr)))))
