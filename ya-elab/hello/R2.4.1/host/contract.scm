# Transpiled from R2.4.1/host/contract.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.4.1 host contract)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.4.1 host delivery) F) R2.4.1/host/delivery:))
	(export F)
	(begin
		(define F (unit "R2.4.1/host/contract.mm1"))
		(import-unit F R2.4.1/host/delivery:F)
		(theorem F pub sys_wrongByte ((B N R D class) (bound i b c set))
			#"sys_response B N R D -> bytes_at B i c -> ~ b =s c -> ~ bytes_at D i b"
			'(exp @ con3d @ exp @ Lmpd anlr (sylc (!! sys_sameByte i b c) anll anr)))
		(theorem F sys_fullCount ((N class)) #"sys_fits N -> sys_count N N"
			'(iand (iand anl sys_fitsWord) (La1i (orl mEqId))))
		(theorem F pub sys_fullEq ((B N class)) #"bytes_seq B N -> sys_fits N -> B = bytes_slice B mz N"
			(fresh
				'(exp @ Lmpd
					(!! iald i @ !! iald b @ ibid
						(exp @ Lsyl (bi2i sys_prefixAt)
							(iand (Lsyl anl (sylc (!! bytes_bound i b) anll anr)) anr))
						(La1i (Lsyl anr (bi1i sys_prefixAt))))
					(sylc (!! bytes_ext i b) anl (sylc sys_prefixSeq anl (Lsyl sys_fullCount anr))))))
		(theorem F pub sys_fullExact ((B N class)) #"bytes_seq B N -> sys_fits N -> sys_response B N N B"
			'(exp @ iand Lid (orld (iand (Lsyl sys_fullCount anr) (sylc sys_fullEq anl anr)))))
		(theorem F sys_zeroCount ((N class)) #"sys_fits N -> sys_count N mz"
			'(iand (La1i (iani pZeroNat sys_zeroWord)) (Lsyl sys_zeroLe anl)))
		(theorem F pub sys_zeroEq ((B N class))
			#"bytes_seq B N -> sys_fits N -> bytes_empty = bytes_slice B mz mz"
			(fresh
				'(exp @ Lmpd
					(La1i
						(!! ax_gen i @ !! ax_gen b @ ibii (absurd bytes_emptyAt)
							(Lsyl (absurd bytes_noZeroIndex) (Lsyl anl (bi1i sys_prefixAt)))))
					(sylc (!! bytes_ext i b) (La1i bytes_emptySeq)
						(sylc sys_prefixSeq anl (Lsyl sys_zeroCount anr))))))
		(theorem F pub sys_zeroExact ((B N class))
			#"bytes_seq B N -> sys_fits N -> sys_response B N mz bytes_empty"
			'(exp @ iand Lid (orld (iand (Lsyl sys_zeroCount anr) (sylc sys_zeroEq anl anr)))))))
