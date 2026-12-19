# Byte-string bridges of the compiler: the writer's, and R3.1.3's `bk_4` on Nat octets
(define-library (SX bridge cc bytes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (SX bridge bytes) sxb-bridge sxb-proj sxb-exps sxb-decl-value)
		(prefix (only (SX bridge cc wr) F) SX/bridge/cc/wr:)
		(prefix (only (SX cc export bk emit) F) SX/cc/export/bk/emit:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/bytes"))
		(import-unit F SX/bridge/cc/wr:F)
		(import-unit F SX/cc/export/bk/emit:F)
		(theorem F pub sxc_bk_4 ((B C D E class))
			#"sx_isNat B -> sx_isNat C -> sx_isNat D -> sx_isNat E -> sxb_bytes (c_bk_4 B C D E) = bk_4 (natv B) (natv C) (natv D) (natv E)"
			(mm1-proof
				(mm1-lazy
					(tac-bind (sxb-decl-value 'bk_4 '((natv B) (natv C) (natv D) (natv E)))
						(λ (ov) (tac-return
							`(exp @ exp @ exp ,(sxb-bridge (map (λ (k) (cons (sxb-proj k 4) '(La1i mEqId))) '(1 2 3 4)) ov))))))))
		# `c-bk-le32` is not exported (`c-wr-lo`, `c-wr-hi` recurse): its shape on `c_bk_4`, the octets' bridges as premises
		(theorem F pub sxc_bk_le32S ((A B C D E class))
			#"sx_isNat B -> sx_isNat C -> sx_isNat D -> sx_isNat E -> natv B = wr_lo A -> natv C = wr_lo (wr_hi A) -> natv D = wr_lo (wr_hi (wr_hi A)) -> natv E = wr_lo (wr_hi (wr_hi (wr_hi A))) -> sxb_bytes (c_bk_4 B C D E) = bk_le32 A"
			(mm1-proof
				(mm1-lazy
					(tac-bind (sxb-decl-value 'bk_le32 '(A))
						(λ (v) (tac-bind (sxb-decl-value 'bk_4 (cdr v))
							(λ (ov) (tac-return
								(sxb-exps 7 (sxb-bridge (map (λ (k) (cons (sxb-proj k 8) (sxb-proj (+ k 4) 8))) '(1 2 3 4)) ov))))))))))))
