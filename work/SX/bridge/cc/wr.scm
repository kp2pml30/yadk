# Bridges of R3.3.1's writer (R3.1.3's staged `writer`): `sxb_bytes c_wr_K = wr_K` for the byte strings
(define-library (SX bridge cc wr)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (SX bridge bridge) sxb-isnat)
		(only (SX bridge bytes) sxb-bridge sxb-lit-elem sxb-sx-list sxb-sx-numv sxb-decl-value)
		(prefix (only (SX bridge bytes) F) SX/bridge/bytes:)
		(prefix (only (SX bridge cc x86) F) SX/bridge/cc/x86:)
		(prefix (only (SX cc export wr) F) SX/cc/export/wr:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/wr"))
		(import-unit F SX/bridge/bytes:F)
		(import-unit F SX/bridge/cc/x86:F)
		(import-unit F SX/cc/export/wr:F)
		# a list of literals against the old tree of the same name
		(define (lits sx old)
			(mm1-proof
				(mm1-lazy
					(tac-bind (sxb-decl-value sx '())
						(λ (sv) (tac-bind (sxb-decl-value old '())
							(λ (ov) (tac-return `(ax_mp tru ,(sxb-bridge (map (λ (e) (sxb-lit-elem (sxb-sx-numv e))) (sxb-sx-list sv)) ov))))))))))
		(theorem F pub sxc_wr_ehdr () #"sxb_bytes c_wr_ehdr = wr_ehdr" (lits 'c_wr_ehdr 'wr_ehdr))
		(theorem F pub sxc_wr_align () #"sxb_bytes c_wr_align = wr_align" (lits 'c_wr_align 'wr_align))
		# `x_escape`, `x_syscall` by their bridges
		(theorem F pub sxc_wr_encSys () #"sxb_bytes c_wr_encSys = wr_encSys"
			(mm1-proof
				(mm1-lazy
					(tac-bind (sxb-decl-value 'c_x_escape '())
						(λ (esc) (tac-bind (sxb-decl-value 'c_x_syscall '())
							(λ (sys) (tac-bind (sxb-decl-value 'wr_encSys '())
								(λ (ov) (tac-return
									`(ax_mp tru ,(sxb-bridge (list (cons `(La1i ,(sxb-isnat (sxb-sx-numv esc))) '(La1i sxc_x_escape))
										(cons `(La1i ,(sxb-isnat (sxb-sx-numv sys))) '(La1i sxc_x_syscall))) ov))))))))))))))
