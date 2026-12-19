# Bridges of the bk and p4 constants of R3.1.3's backend (`bk/defs`, `backend/isa`): `natv c_bk_K = bk_K`
(define-library (SX bridge cc bk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (SX bridge bridge) sxb-isnat sxb-natv)
		(only (SX bridge bytes) sxb-bridge sxb-proj sxb-decl-value)
		(prefix (only (SX bridge bytes) F) SX/bridge/bytes:)
		(prefix (only (SX bridge cc x86) F) SX/bridge/cc/x86:)
		(prefix (only (SX cc export bk emit) F) SX/cc/export/bk/emit:))
	(export F)
	(begin
		# the old defs come with R3.1.3's backend, under SX/bridge/bridge
		(define F (unit "SX/bridge/cc/bk"))
		(import-unit F SX/bridge/bytes:F)
		(import-unit F SX/bridge/cc/x86:F)
		(import-unit F SX/cc/export/bk/emit:F)
		# a literal: natv of the value as its numeral, in the context of a true premise
		(define (lit n) `(ax_mp sx_isNat_Z ,(sxb-natv n)))
		(theorem F pub sxc_bk_fs () #"natv c_bk_fs = bk_fs" (lit 64))
		(theorem F pub sxc_bk_ltN () #"natv c_bk_ltN = bk_ltN" (lit 14))
		(theorem F pub sxc_bk_ten () #"natv c_bk_ten = bk_ten" 'sxc_x_lenMov)
		(theorem F pub sxc_bk_nopB () #"natv c_bk_nopB = bk_nopB" (lit 144))
		(theorem F pub sxc_bk_oLd () #"natv c_bk_oLd = bk_oLd" (lit 139))
		(theorem F pub sxc_bk_oSt () #"natv c_bk_oSt = bk_oSt" (lit 137))
		(theorem F pub sxc_bk_sh63 () #"natv c_bk_sh63 = bk_sh63" (lit 63))
		(theorem F pub sxc_p4_b6 () #"natv c_p4_b6 = p4_b6" (lit 182))
		(theorem F pub sxc_p4_b88 () #"natv c_p4_b88 = p4_b88" (lit 136))
		(theorem F pub sxc_p4_bc0 () #"natv c_p4_bc0 = p4_bc0" (lit 192))
		(theorem F pub sxc_p4_bc1 () #"natv c_p4_bc1 = p4_bc1" (lit 193))
		(theorem F pub sxc_p4_be1 () #"natv c_p4_be1 = p4_be1" (lit 225))
		# byte strings: `sxb_bytes (c_bk_4 B C D E) = bk_4 (natv B) ..` on Nats
		(theorem F pub sxc_bk_4 ((B C D E class))
			#"sx_isNat B -> sx_isNat C -> sx_isNat D -> sx_isNat E -> sxb_bytes (c_bk_4 B C D E) = bk_4 (natv B) (natv C) (natv D) (natv E)"
			(mm1-proof
				(mm1-lazy
					(tac-bind (sxb-decl-value 'bk_4 '((natv B) (natv C) (natv D) (natv E)))
						(λ (ov) (tac-return
							`(exp @ exp @ exp ,(sxb-bridge (map (λ (k) (cons (sxb-proj k 4) '(La1i mEqId))) '(1 2 3 4)) ov))))))))))
