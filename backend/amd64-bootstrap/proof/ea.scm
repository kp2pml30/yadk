# The operands of the forms: a displacement or immediate of 1 octet or 4, and the address of `[B + disp]`
(define-library (backend amd64-bootstrap proof ea)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-ne)
		(prefix (only (model amd64 ins) F) model/amd64/ins:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/ea"))
		(import-unit F model/amd64/ins:F)
		(define (pth steps) (fold (λ (acc st) (list 'Lsyl st acc)) (car steps) (cdr steps)))
		(define (rep n x) (if (= n 0) '() (cons x (rep (- n 1) x))))
		# hypothesis L from the last, then STEPS; the first of the context below L of them
		(define (h l . steps) (pth (append (rep l 'anl) (cons 'anr steps))))
		(define (b l . steps) (pth (append (rep l 'anl) steps)))
		(theorem F pub abp_imm1 ((V P I W X class)) #"W = u1 -> cpu_imm V P I W X -> x_fetchAt V P I /\ cpu_sx (x_codeAt V P I) u80 X"
			`(exp @ Lmpd anr @ eord (exp ,(h 0 'anr))
				(exp @ Lsyl (absurd ,(bkM-ne 1 4)) @ sylc Teqtr3 ,(b 1 'anl) ,(h 0 'anl))))
		(theorem F pub abp_imm4 ((V P I W X class))
			#"W = u4 -> cpu_imm V P I W X -> cpu_four V P I /\ cpu_sx (cpu_d4 V P I) u80000000 X"
			`(exp @ Lmpd anr @ eord
				(exp @ Lsyl (absurd ,(bkM-ne 4 1)) @ sylc Teqtr3 ,(b 1 'anl) ,(h 0 'anl))
				(exp ,(h 0 'anr))))
		(theorem F abp_modNe ((X class)) #"pNat X -> ~ pAdd u40 X = pAdd u80 X"
			(let ((n40 `(La1i ,(bkM-nat 64))) (n80 `(La1i ,(bkM-nat 128))))
				`(mtd (La1i ,(bkM-ne 64 128))
					(exp @ Lmpd (mEqTrd (Daddcom anl ,n40) (mEqTrd anr (Daddcom ,n80 anl))) @ Lmpd anl @ sylc word_cancel ,n40 ,n80))))
		# the ModRM at I is X past 0x40 (MOD 01) if NEAR, else past 0x80; IMM the operand of the case
		(define (ea near imm)
			(let* ((case-ok
						`(exp @ iand (sylc ,imm ,(h 0 'anl) ,(h 1 'anl 'anr))
							(iand ,(h 1 'anr 'anl) (mEqTrd ,(h 1 'anr 'anr) (Taddeq2d ,(h 0 'anl))))))
					(no (λ (x y) `(exp @ sylc absurd (Lsyl abp_modNe ,(b 3 'anl)) (sylc Teqtr3 (Lsyl anr ,x) (Lsyl anr ,y)))))
					(case-no (no (b 3 'anr) (h 0 'anr)))
					(case-no2 (no (h 0 'anr) (b 3 'anr)))
					(cases (if near (list case-ok case-no) (list case-no2 case-ok))))
				`(exp @ Lmpd anr @ Lcom12 @ !! eex w @ Lcom12 @ !! eximd d @ exp @ Lmpd ,(h 0 'anl 'anl)
					(eord ,(car cases) ,(cadr cases)))))
		(theorem F pub abp_eaNear ((V P R I G B A J class) (bound d set))
			#"pNat (pAdd (pMul u8 G) B) /\ a64_at V P I (pAdd u40 (pAdd (pMul u8 G) B)) -> cpu_ea V P R I G B A J -> E. d ((x_fetchAt V P (pAdd I u1) /\ cpu_sx (x_codeAt V P (pAdd I u1)) u80 d) /\ (A = a64_wrap (pAdd (x_reg R B) d) /\ J = pAdd (pAdd I u1) u1))"
			(ea #t 'abp_imm1))
		(theorem F pub abp_eaNot ((V P R I G B A J O class))
			#"(~ pAdd u40 (pAdd (pMul u8 G) B) = O /\ ~ pAdd u80 (pAdd (pMul u8 G) B) = O) /\ a64_at V P I O -> ~ cpu_ea V P R I G B A J"
			(let ((no (λ (ne) `(exp @ sylc absurd ,ne (sylc Teqtr3 ,(h 0 'anr 'anr) ,(b 3 'anr 'anr))))))
				`(Lsyl inot @ exp @ Lmpd anr @ Lcom12 @ !! eex we @ !! eex de @ Lcom12 @ exp @
					Lmpd ,(h 0 'anl 'anl) @ eord ,(no (b 3 'anl 'anl)) ,(no (b 3 'anl 'anr)))))
		(theorem F pub abp_eaFar ((V P R I G B A J class) (bound d set))
			#"pNat (pAdd (pMul u8 G) B) /\ a64_at V P I (pAdd u80 (pAdd (pMul u8 G) B)) -> cpu_ea V P R I G B A J -> E. d ((cpu_four V P (pAdd I u1) /\ cpu_sx (cpu_d4 V P (pAdd I u1)) u80000000 d) /\ (A = a64_wrap (pAdd (x_reg R B) d) /\ J = pAdd (pAdd I u1) u4))"
			(ea #f 'abp_imm4))))
