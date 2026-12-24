# The exit: the word of its name in rdi and its number in rax, then SYSCALL
(define-library (backend amd64-baseline proof exits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof eval) equation)
		(only (backend object proof tac) at up pth fst snd)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (model amd64 mem sem) bkM-ne)
		(only (backend amd64-baseline proof every) at-form)
		(only (backend amd64-baseline proof bodyat) site-mem site-names site-end site-sizes site-regs world-labels)
		(prefix (only (backend amd64-bootstrap proof sitebi) F) backend/amd64-bootstrap/proof/sitebi:)
		(prefix (only (backend amd64-baseline proof sizes) F) backend/amd64-baseline/proof/sizes:)
		(prefix (only (backend amd64-baseline proof bodyat) F) backend/amd64-baseline/proof/bodyat:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/exits"))
		(import-unit F backend/amd64-bootstrap/proof/sitebi:F)
		(import-unit F backend/amd64-baseline/proof/sizes:F)
		(import-unit F backend/amd64-baseline/proof/bodyat:F)
		(define same '(La1i mEqId))
		(define nil-t '(La1i sx_isList_Nil))
		(generate F (λ (env mutation) (list (equation env '(abj_endExit (S C P Q) () (bl_end S (sx_bExit C) P Q)) 'bl_mov 'bl_low 'ab_raw))))

		# -- What the bottom says

		(theorem F abj_exitTy ((C class)) #"sx_isBTerm (sx_bExit C) -> sx_isNat C" `(mpbid (Lsyl sx_indCong (La1i sx_arg1Node)) ,(at-form 'bExit 'Lid '(La1i sx_headNode))))
		(theorem F abj_exitOf ((A C class)) #"A = C -> linux_amd64_exit A = linux_amd64_exit C" '(:steps (by congr)))
		(theorem F abj_nameCg ((G C A T W class)) #"A = C -> (yb_at G A T W <-> yb_at G C T W)" '(:steps (by congr)))
		(theorem F abj_exitWord ((P L C class) (m g b set) (bound t w set))
			#"sx_isNat C /\ b = yb_state m g (sxd_term (sx_bExit C)) -> E. t pr b t e. yb_step P L -> E. w yb_at g (natv C) (yb_bv u40) w"
			`(!! opsUse n (La1i sxd_natvSet) (!! opsElim t (exp
				(Lmpd (Lsyl (!! abp_ybExitE e r w) (mpbid (Lsyl abj_posCg ,(tr (pth (up 2) 'anr) `(Lsyl abj_restCg ,(tr `(Lsyl sxd_termExit ,(pth (up 2) 'anl)) `(Lsyl abj_exitOf ,(sym (pth 'anl 'anr))))))) anr))
					(!! opsElim e (!! opsElim r (impd (exp (!! eximd w(exp (mpbid (Lsyl abj_nameCg ,(pth (up 3) 'anr)) (Lsyl anl anr)))))))))))))
		(theorem F abj_exitsIs ((G J R class) (bound c w set))
			#"abl_atExit G J R <-> E. c E. w ((J = linux_amd64_exit c /\ yb_at G c (yb_bv u40) w) /\ (x_reg R x_rax = x_exitNr /\ x_reg R x_rdi = w))" 'biid)
		(theorem F abj_exitsCg ((G J R A C W U class))
			#"A = C /\ W = U -> (((J = linux_amd64_exit A /\ yb_at G A (yb_bv u40) W) /\ (x_reg R x_rax = x_exitNr /\ x_reg R x_rdi = W)) <-> ((J = linux_amd64_exit C /\ yb_at G C (yb_bv u40) U) /\ (x_reg R x_rax = x_exitNr /\ x_reg R x_rdi = U)))"
			'(:steps (by congr)))
		(theorem F abj_exitsI ((G J C R class) (w set))
			#"(J = linux_amd64_exit (natv C) /\ yb_at G (natv C) (yb_bv u40) w) /\ (x_reg R x_rax = x_exitNr /\ x_reg R x_rdi = w) -> abl_atExit G J R"
			`(Lsyl (bi2i (!! abj_exitsIs c u)) (!! xPut c sxd_natvSet (!! xPut u xSetS (mpbird (Lsyl abj_exitsCg (iand anlr anr)) ,(up 2))))))

		# -- The code

		(define (num k) `(iani ,(sxb-isnat k) (ax_mp tru (mpbird (Lsyl word_ltCongL ,(sxb-natv k)) (La1i ,(lt k 16))))))
		(define sixty `(iani ,(sxb-isnat 60) (ax_mp tru (mpbird (Lsyl word_ltCongL ,(sxb-natv 60)) (La1i ,(lt 60 (expt 2 32)))))))
		(define facts #"(abj_facts V B L Ls /\ sx_isBTerm (sx_bExit C))")
		(theorem F abj_toCg ((R S J I W class)) #"J = I -> (x_movEffect R S J W <-> x_movEffect R S I W)" '(:steps (by congr)))
		(theorem F abj_memExit ((N V M R K class)) #"((xSet V /\ elf_image K N = V) /\ abp_mem N K M) /\ x_reg R x_rax = x_exitNr -> abl_mem N V M R K"
			`(Lsyl abj_memI (iand anl (mpbird (Lsyl bNatCong anr) (La1i ,(nat 60))))))
		(theorem F abj_exitCode ((V B L Ls M G I R K S D E Q Z C class))
			(string-append facts #" /\ abj_site V B Ls M G (sx_bExit C) I R K S D E Q Z -> bl_code (sx_bExit C) S Z Ls Q = ab_puts (bl_end S (sx_bExit C) Ls Q) Ls sx_Nil")
			(let ((set (λ (p) `(Lsyl sx_indSet ,p))) (typed (pth 'anl 'anr)))
				(mp* 'abg_codeExit `(Lsyl sx_isBTermSized ,typed) (set typed) (set (site-regs 'anr)) (set (site-sizes 'anr)) (set (world-labels (pth 'anl 'anl))) (set (site-end 'anr)))))
		(theorem F abj_exitName ((V B L Ls M G I R K S D E Q Z C class) (w set))
			(string-append "(" facts #" /\ abj_site V B Ls M G (sx_bExit C) I R K S D E Q Z) /\ yb_at G (natv C) (yb_bv u40) w -> x_word w /\ abl_held (bl_place (sx_arg1 S) C) Ls R K C w")
			`(Lsyl anr (Lsyl abl_knownAt (iand (Lsyl (bi1i abl_knownNames) ,(site-names (pth 'anl 'anr)))
				(iand (iand (Lsyl abj_exitTy ,(pth 'anl 'anl 'anr)) (La1i (iani (xSetP (xSetN pZeroNat) (xSetN ,(nat 64))) xSetS))) anr)))))
		(theorem F abj_exitRegs ((R S T W class))
			#"x_movEffect R S (natv (sx_B1 (sx_B1 (sx_B1 sx_Z)))) W /\ x_movEffect S T (natv sx_Z) (natv (sx_B0 (sx_B0 (sx_B1 (sx_B1 (sx_B1 (sx_B1 sx_Z))))))) -> x_reg T x_rax = x_exitNr /\ x_reg T x_rdi = W"
			(let ((to (λ (k p) `(mpbid (Lsyl abj_toCg ,(sxb-natv k)) ,p))))
				`(iand ,(tr `(Lsyl abl_movHas ,(to 0 'anr)) (sxb-natv 60)) ,(tr `(Lsyl abl_movKeep (iand ,(to 0 'anr) (La1i (iani ,(nat 7) ,(bkM-ne 7 0))))) `(Lsyl abl_movHas ,(to 7 'anl))))))
		(theorem F pub abj_exitOk ((V B L Ls C class)) (string-append facts " -> abl_bodyOk (x_len V) V B L Ls (sx_bExit C)")
			(let* ((nC (λ (g) `(Lsyl abj_exitTy ,(pth g 'anl 'anl 'anl 'anr))))
					# at SYSCALL, in the context (((the word of the name /\ the move to rdi) /\ the one to rax) /\ _)
					(start (up 3)) (regs `(Lsyl abj_exitRegs (iand ,(pth 'anl 'anl 'anr) ,(pth 'anl 'anr)))) (mem `(Lsyl abj_memE ,(site-mem `(Lsyl anlr ,start))))
					(end `(Lsyl (abj_relAt (ax_mp sxd_trSet Lid)) (iand
						(iand ,(pth start 'anl 'anl 'anl 'anr) (Lsyl abj_memExit (iand ,(fst mem) ,(fst regs))))
						(orrd (iand ,(pth 'anr 'anr) (orld (Lsyl abj_exitsI (iand (iand (Lsyl sxd_termExit ,(nC (pth start 'anl))) ,(pth start 'anr)) ,regs)))))))))
				`(!! abj_endAt m g b w s d e q z i r k Lid abj_exitCode
					(Lmpd (Lmpd ,(pth 'anl 'anr) (Lsyl (!! abj_exitWord w v) (iand ,(nC 'Lid) ,(pth 'anl 'anl 'anr))))
						(!! opsElim v (exp (mpbird (Lsyl abl_doesOf (La1i abj_endExit))
							(!! abl_doOpMov t (iand (La1i ,(num 7)) (Lsyl abj_exitName (iand (iand ,(pth 'anl 'anl 'anl 'anl) ,(pth 'anl 'anr)) anr)))
								(!! abl_doLow u (iand (La1i ,(num 0)) (Lsyl abl_fourQuad (La1i ,sixty)))
									(!! abl_doSyscall n p ,end))))))))))
))
