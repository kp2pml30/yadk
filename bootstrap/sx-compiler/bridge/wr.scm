# Bridges of R3.3.1's writer (R3.1.3's staged `writer`): `sxb_bytes c_wr_K = wr_K` for the byte strings
(define-library (bootstrap sx-compiler bridge wr)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(only (bootstrap sx-compiler decode bytes) sxb-bridge sxb-lit-elem sxb-sx-list sxb-sx-numv sxb-decl-value sxb-proj sxb-exps)
		(prefix (only (bootstrap sx-compiler decode bytes) F) bootstrap/sx-compiler/decode/bytes:)
		(prefix (only (bootstrap sx-compiler bridge x86) F) bootstrap/sx-compiler/bridge/x86:)
		(prefix (only (bootstrap sx-compiler export wr) F) bootstrap/sx-compiler/export/wr:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/wr"))
		(import-unit F bootstrap/sx-compiler/decode/bytes:F)
		(import-unit F bootstrap/sx-compiler/bridge/x86:F)
		(import-unit F bootstrap/sx-compiler/export/wr:F)
		# a list of literals against the old tree of the same name
		(define (lits sx old)
			(mm1-proof
				(mm1-lazy
					(tac-bind (sxb-decl-value sx '())
						(λ (sv) (tac-bind (sxb-decl-value old '())
							(λ (ov) (tac-return `(ax_mp tru ,(sxb-bridge (map (λ (e) (sxb-lit-elem (sxb-sx-numv e))) (sxb-sx-list sv)) ov))))))))))
		(theorem F pub sxc_wr_ehdr () #"sxb_bytes c_wr_ehdr = wr_ehdr" (lits 'c_wr_ehdr 'wr_ehdr))
		(theorem F pub sxc_wr_align () #"sxb_bytes c_wr_align = wr_align" (lits 'c_wr_align 'wr_align))
		# `c-wr-le64` is not exported (`c-wr-lo`, `c-wr-hi` recurse): its shape, the octets' bridges as premises
		(theorem F pub sxc_wr_le64S ((X A0 A1 A2 A3 A4 A5 A6 A7 class))
			#"sx_isNat A0 -> sx_isNat A1 -> sx_isNat A2 -> sx_isNat A3 -> sx_isNat A4 -> sx_isNat A5 -> sx_isNat A6 -> sx_isNat A7 -> natv A0 = wr_lo X -> natv A1 = wr_lo (wr_hi X) -> natv A2 = wr_lo (wr_hi (wr_hi X)) -> natv A3 = wr_lo (wr_hi (wr_hi (wr_hi X))) -> natv A4 = wr_lo (wr_hi (wr_hi (wr_hi (wr_hi X)))) -> natv A5 = wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X))))) -> natv A6 = wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X)))))) -> natv A7 = wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi X)))))) -> sxb_bytes (sx_Cons A0 (sx_Cons A1 (sx_Cons A2 (sx_Cons A3 (sx_Cons A4 (sx_Cons A5 (sx_Cons A6 (sx_Cons A7 sx_Nil)))))))) = wr_le64 X"
			(mm1-proof
				(mm1-lazy
					(tac-bind (sxb-decl-value 'wr_le64 '(X))
						(λ (ov) (tac-return
							(sxb-exps 15 (sxb-bridge (map (λ (k) (cons (sxb-proj k 16) (sxb-proj (+ k 8) 16))) '(1 2 3 4 5 6 7 8)) ov))))))))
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
