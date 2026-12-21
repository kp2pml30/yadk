# Transpiled once from R3.1.3/stage/R3.1.2/fg/sCall.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sCall)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module sCallI) F) frontend/wasm/module/sCallI:)
		(rename (only (frontend wasm tactic rules) call-cw) (call-cw ws-cw))
		(only (model yair irTyping) irt-app irt-pj irt-up))
	(export F fgk-U fgk-hy fgk-code fgk-CC fgk-V fgk-hyA fgk-codeA fgk-CCA)
	(begin
		(define F (unit "frontend/wasm/module/sCall"))
		(import-unit F frontend/wasm/module/sCallI:F)
		(theorem F fgk_fnOfC ((M F F2 class)) #"F = F2 -> (fg_fnOf M F <-> fg_fnOf M F2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2) (ws-cw '(fg_fnOf M F) 'F))))
		(define (fgk-U i) (list 'Lsyl (irt-pj 4 i) '(Lsyl anr anl)))
		(define fgk-hy '(Lsyl anl (Lsyl anl anl)))
		(define fgk-code '(Lsyl anr (Lsyl anl anl)))
		(define fgk-CC (list 'mEqTrd (list 'Lsyl 'Teqcom (list 'Lsyl 'fgc_codeOf (fgk-U 1))) fgk-code))
		(define (fgk-V i) (list 'Lsyl (irt-pj 4 i) '(Lsyl anr (Lsyl anl anl))))
		(define fgk-hyA '(Lsyl anl (Lsyl anl (Lsyl anl anl))))
		(define fgk-codeA '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
		(define fgk-CCA (list 'mEqTrd (list 'Lsyl 'Teqcom (list 'Lsyl 'fgc_codeOf (fgk-V 1))) fgk-codeA))
		# `call`: a missing callee is impossible in a valid module; the budget compare decides between the WASM budget trap
		# and the callee activation behind its zero-filled locals
		(theorem F pub fg_sCall ((M B D S I R class) (d set))
			#"fg_hyp M B D -> fg_rel M B D S d -> ws_code S = ws_cons (ws_inst ws_tCall I) R -> fg_ok M B D S d"
			(mm1-proof
				(let*
					((Rt (lambda (i) (list 'Lsyl (irt-pj 8 i) 'anr)))
						(Aa (lambda (i) (list 'Lsyl (irt-pj 8 i) 'anr))) (r '(La1i mEqId))
						(W (lambda (p) (list 'anwl p))))
					(let*
						((ROOT
								(list 'Lmpd (Rt 7) (list 'eord (list 'exp (list 'Lmpd (list 'Lsyl 'fg_validF0 (list 'Lsyl (irt-pj 5 1) (W fgk-hy))) (list 'sem_eexd (list 'sem_eexd (list 'exp (let* ((L (lambda (p) (irt-up 2 p))) (ci '(Lsyl anl (Lsyl anr anl)))) (list 'fgk_sCallRoot (L fgk-hy) (list 'mEqTrd (L (fgk-U 1)) (list 'ws_runEqd ci r (L (Rt 3)) (L (Rt 1)) (L (Rt 2)) (L (Rt 4)) r)) (list 'mEqTrd (L (fgk-U 2)) (irt-app 'fgk_cfgEq ci r (L (Rt 5)) (L (Rt 6)) (L (Rt 4)))) (L (fgk-U 3)) (list 'mpbid (irt-app 'fgk_regsEq r (L (Rt 5)) (L (Rt 6)) (L (Rt 4))) (L (fgk-U 4))) '(Lsyl anr (Lsyl anr anl)) (L (Rt 8)) (list 'mpbird '(Lsyl fgk_fnOfC (Lsyl anr anr)) (list 'Lsyl 'fg_validF0 (list 'Lsyl (irt-pj 5 1) (L fgk-hy)))) '(Lsyl anr anr)))))))) (list 'exp (list 'sylc 'absurd '(La1i ws_prNe) (list 'mEqTrd (list 'opsSym (W fgk-CC)) '(Lsyl anl anr)))))))
							(ACT
								(let* ((L (lambda (p) (irt-up 4 p))) (L2 (lambda (p) (irt-up 2 p)))) (list 'Lmpd (list 'Lsyl 'fg_ctCall (list 'mpbid (list 'Lsyl 'fgc_ctC fgk-CCA) (Aa 4))) (list 'sem_eexd (list 'sem_eexd (list 'impd (list 'exp (list 'sem_eexd (list 'exp (list 'Lmpd '(La1i fgl_fAddSet) (list 'sem_eexd (list 'exp (list 'Lmpd '(La1i fgl_fAddSet) (list 'sem_eexd (list 'exp (list 'fgk_sCallAct (L fgk-hyA) (L (fgk-V 1)) (L (fgk-V 2)) (L (fgk-V 3)) (L (fgk-V 4)) (L '(Lsyl anr anl)) (L (Aa 1)) (L (Aa 2)) (L (Aa 3)) (L (Aa 4)) (L (Aa 5)) (L (Aa 6)) (L (Aa 7)) (L (Aa 8)) (L fgk-CCA) (L2 '(Lsyl anll (Lsyl anr anl))) (L2 '(Lsyl anlr (Lsyl anr anl))) (L2 '(Lsyl anr (Lsyl anr anl))) (L2 '(Lsyl anl anr)) (L2 '(Lsyl anr anr)) '(Lsyl anr anl) 'anr)))))))))))))))))
						(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25)
							(list 'exp
								(list 'exp (list 'Lmpd 'anlr (list 'Lsyl (list 'fgc_relE ROOT ACT) '(iand anll anr))))))))))))
