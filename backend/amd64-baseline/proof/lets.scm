# The induction over a body at a let of no system call
(define-library (backend amd64-baseline proof lets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend amd64-baseline proof oplets) F) backend/amd64-baseline/proof/oplets:)
		(prefix (only (backend amd64-baseline proof onward) F) backend/amd64-baseline/proof/onward:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/lets"))
		(import-unit F backend/amd64-baseline/proof/oplets:F)
		(import-unit F backend/amd64-baseline/proof/onward:F)
		(define same '(La1i mEqId))
		(define set '(La1i ws_setSet))
		(define (s . xs) (string-concatenate xs))

		# -- The types

		(theorem F abl_nameLt ((X class)) #"sx_isNat X /\ ab_name X = sx_True -> paLT (natv X) u1000"
			`(mpbid (Lsyl ordLtCongR ,(sxb-natv 4096)) (mpbid (sylc sxa_ltV anl (La1i ,(sxb-isnat 4096))) anr)))
		(theorem F abl_fitsI ((B J S E class)) #"(sx_isBTerm J /\ sx_isList sxt_Bind E) /\ (ab_fits J (list_len B) E = sx_True /\ abl_regsOk S) -> abl_fits B J S E" 'Lid)
		(theorem F pub abl_letFits ((B X F J S D class))
			(s "(abl_fits B (sx_bLet X F J) S D /\\ sx_isList sxt_BBlock B) /\\ (sx_isNat X /\\ (sx_isBOp F /\\ sx_isBTerm J)) -> "
				"(paLT (natv X) u1000 /\\ ab_fits_op F (list_len B) D = sx_True) /\\ abl_fits B J (bl_after S X F) (sx_Cons (sx_bind X (ab_ty F D)) D)")
			(let* ((nX (pth 'anr 'anl)) (tF (pth 'anr 'anr 'anl)) (typed `(Lsyl abj_fitsE ,(pth 'anl 'anl))) (tD (pth typed 'anl 'anr))
					(len `(sylc list_lenTy ,(pth 'anl 'anr) (La1i sxt_BBlockSized)))
					(split `(Lsyl abs_ifT ,(tr (sym (mp* 'abs_fitsLet (pth typed 'anl 'anl) len tD)) (pth typed 'anr 'anl))))
					(names (mp* 'abs_boolT `(Lsyl ab_nameTy ,nX) (fst split))))
				`(iand (iand (Lsyl abl_nameLt (iand ,nX ,(fst names))) ,(snd names))
					(Lsyl abl_fitsI (iand (iand ,(pth 'anr 'anr 'anr) (sylc sx_isList_Cons (Lsyl sx_isBind_el (sylc sx_isBind_bind ,nX (sylc ab_tyTy ,tF ,tD))) ,tD))
						(iand ,(snd split) ,(mp* 'abl_opAfterOk tF `(iand ,(pth typed 'anr 'anr) ,nX))))))))
		(theorem F abl_widthsCg ((D H A V W class)) "V = W -> (abl_widths D (yb_set H A V) <-> abl_widths D (yb_set H A W))" '(:steps (by congr)))
		(theorem F abl_widthsNew ((D H A F V E class) (bound t w set))
			#"((sx_isList sxt_Bind D /\ abl_widths D H) /\ (sx_isNat A /\ sx_isBOp F)) /\ (abl_named F D V E /\ abp_narrow V) -> abl_widths (sx_Cons (sx_bind A (ab_ty F D)) D) (yb_set H (natv A) V)"
			`(Lmpd (Lsyl anr (Lsyl (bi1i (!! abl_namedIs t w)) (Lsyl anl anr)))(!! opsElim t (!! opsElim w (exp
				(mpbird (Lsyl abl_widthsCg (Lsyl anl anr)) (Lsyl abl_widthsLet (iand
					(iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anl 'anl 'anr 'anl) (sylc ab_tyTy ,(pth 'anl 'anl 'anr 'anr) ,(pth 'anl 'anl 'anl 'anl))))
					(iand (iand (iand (La1i xSetS) (La1i xSetS)) (mpbid (Lsyl abp_narrowCg (Lsyl anl anr)) ,(pth 'anl 'anr 'anr))) (Lsyl anr anr))))))))))

		# -- The code

		(define of-let #"((abj_facts V B L Ls /\ (sx_isNat X /\ (sx_isBOp F /\ sx_isBTerm J))) /\ (~ abl_isCall F /\ sx_head (bl_fuse X F J) = sym_Z))")
		(define stepped #"(yb_op (sxd_prog B) L (sxd_op F) g m v n O /\ ~ v = mz)")
		(theorem F abl_atStepI ((N X V E Ls T S A Z D H M F R K P L W O J class))
			(s #"(((abl_regsOk S /\ ((abl_names Ls S R K H /\ abl_words (sx_arg1 S) R) /\ abl_mem N V M R K)) /\ (sx_isNat A /\ paLT (natv A) u1000)) /\ ((sx_isList sxt_Bind D /\ abl_widths D H) /\ ab_fits_op F Z D = sx_True)) /\ "
				#"(yb_op P L (sxd_op F) H M W O J /\ abl_cont N X V E Ls T (sx_arg1 (bl_after S A F)) (yb_set H (natv A) W) O) -> abl_atStep N X V E Ls T S A Z D H M F R K P L W O J") 'Lid)
		(theorem F abl_armsOf ((Z A B class)) "A = B -> (abl_arms Z A <-> abl_arms Z B)" '(:steps (by congr)))
		(theorem F abl_letSite ((V B L Ls X F J Y O class) (g m v n i r k set) (bound s d e q z a b c f h o t set))
			(s "((" of-let #" /\ " stepped #") /\ abl_onBody (x_len V) Y V B Ls n (yb_set g (natv X) v) J) -> "
				"abl_atBody (x_len V) V B Ls m g (sx_bLet X F J) i r k -> abl_go (x_len V) Y (x_addr i) r k")
			(let* ((letf (λ path (apply pth (append '(anl anl anl) path)))) (facts (letf 'anl 'anl)) (types (letf 'anl 'anr)) (nX (pth types 'anl)) (tF (pth types 'anr 'anl)) (tJ (pth types 'anr 'anr))
					(op (pth 'anl 'anl 'anr 'anl)) (world `(Lsyl (bi1i abj_factsAre) ,facts)) (labels (pth world 'anl 'anl 'anl)) (blocks (pth world 'anr 'anl))
					(site '(Lsyl (bi1i abj_siteIs) anr)) (fits (pth site 'anl 'anl 'anr 'anl)) (widths (pth site 'anl 'anl 'anr 'anr)) (nums (pth site 'anr 'anl))
					(typed `(Lsyl abj_fitsE ,fits)) (regs-ok (pth typed 'anr 'anr)) (binds `(iand ,(pth typed 'anl 'anr) ,widths))
					(rest `(Lsyl abl_letFits (iand (iand ,fits ,blocks) ,types))) (is-op (pth rest 'anl 'anr)) (after `(Lsyl abj_fitsE ,(snd rest)))
					(regs (λ (ok) (pth `(Lsyl (bi1i abl_regsParts) ,ok) 'anl 'anl)))
					(sized (λ (t) (list `(Lsyl sx_isBTermSized ,t) `(Lsyl sx_indSet ,t)))) (let-t (pth typed 'anl 'anl)) (fuse (letf 'anr 'anr))
					(code (apply mp* `(abg_codeLet ,@(sized let-t) ,set ,set (Lsyl sx_indSet ,labels) ,set ,fuse)))
					(arms `(Lsyl abg_armsMore (mpbid (Lsyl abl_armsOf ,(apply mp* `(abg_sizesLet ,@(sized let-t) ,set ,fuse))) ,(pth site 'anr 'anr 'anl))))
					(octets `(Lmpd ,(pth world 'anl 'anl 'anr) (Lsyl abg_codeB (iand (iand ,tJ (iand ,(regs (pth after 'anr 'anr)) ,(pth nums 'anl 'anr))) (iand (iand ,labels ,(pth nums 'anl 'anl)) ,arms)))))
					# a P that is so unless the op is a system call or has no value
					(but (λ (p) `(Lmpd ,p (eord (exp (Lmpd anr (eord (exp (sylc absurd (Lsyl ,(letf 'anr 'anl) ,(up 2)) anr)) (exp (sylc absurd (Lsyl ,(pth 'anl 'anl 'anr 'anr) ,(up 2)) anr))))) (exp anr)))))
					(named (but (mp* 'abl_opNamed tF `(iand (iand ,binds ,is-op) ,op))))
					(cont `(Lsyl (!! abl_contBody a b c f h o t) (iand (iand (iand ,(pth 'anl 'anr) (La1i xSetS)) (iand ,(snd rest) (Lsyl (!! abl_widthsNew a b) (iand (iand ,binds (iand ,nX ,tF)) (iand ,named (Lsyl abp_opNarrow ,op))))))
						(iand ,nums ,arms))))
					(now `(iand (iand ,(pth site 'anl 'anr 'anl) ,(pth site 'anl 'anr 'anr)) ,(pth site 'anl 'anl 'anl 'anl)))
					(step `(Lsyl abl_atStepI (iand (iand (iand (iand ,regs-ok ,now) (iand ,nX ,(pth rest 'anl 'anl))) (iand ,binds ,is-op)) (iand ,op ,cont))))
					(does (but (mp* 'abl_opDoes tF `(iand (Lsyl (!! abl_addrFrom a b c d e f h o t),facts) ,step)))))
				`(!! abj_siteAt s d e q z ,(pth 'anl 'anl 'anl 'anl)
					(Lsyl abj_siteGo (iand (iand (iand ,facts anr) (iand ,code (iand (sylc abl_opIns ,(regs regs-ok) ,tF) ,octets))) ,does)))))

		# -- The step of the bottom

		(define opened #"(t = pr e r /\ E. v E. n (yb_op P L F g m v n e /\ (~ v = mz /\ r = yb_state n (yb_set g ")
		(theorem F abl_openedCg ((P L F X J Y K class) (m g t set) (bound e r v n set))
			(s #"X = Y /\ J = K -> (E. e E. r " opened "X v) J))) <-> E. e E. r " opened "Y v) K))))") '(:steps (by congr)))
		(theorem F abl_letOpened ((P L F X J class) (m g b t set) (bound e r v n x j set) (hf "xSet F") (hx "xSet X") (hj "xSet J"))
			(s #"b = yb_state m g (yb_let X F J) /\ pr b t e. yb_step P L -> E. e E. r " opened "X v) J)))")
			`(!! opsUse x (La1i hx) (!! opsUse j (La1i hj) (mpbid (Lsyl (!! abl_openedCg e r v n) (iand anlr anr)) (Lsyl (!! abp_letEF e r v n hf)
				(mpbid (Lsyl abj_posCg ,(tr (pth 'anl 'anl 'anl) `(Lsyl abj_letCg (iand (iand (opsSym anlr) ,same) (opsSym anr))))) ,(pth 'anl 'anl 'anr)))))))
		(define at-let "yb_state m g (sxd_term (sx_bLet X F J))")
		(define goes "abl_goesOn V B L Ls m g (sx_bLet X F J) b")
		(theorem F abl_letTaken ((V B L Ls X F J class) (m g set) (bound i r k s d set))
			#"(abj_facts V B L Ls /\ (sx_isNat X /\ (sx_isBOp F /\ sx_isBTerm J))) /\ E. i E. r E. k abl_atBody (x_len V) V B Ls m g (sx_bLet X F J) i r k -> E. d ab_fits_op F (list_len B) d = sx_True"
			`(Lmpd anl (Lsyl (!! eex i (!! eex r (!! eex k (exp (Lmpd (Lsyl (bi1i (!! abj_atIs s d)) anl) (!! opsElim s (!! eximd d (exp
				,(pth `(Lsyl abl_letFits (iand (iand ,(pth 'anr 'anr 'anl 'anl) ,(pth `(Lsyl (bi1i abj_factsAre) ,(pth 'anl 'anr 'anl)) 'anr 'anl)) ,(pth 'anl 'anr 'anr))) 'anl 'anr))))))))) anr)))
		(theorem F abl_takenSilent ((B F P L H M V N E class) (bound d set))
			#"E. d ab_fits_op F (list_len B) d = sx_True -> sx_isBOp F /\ yb_op P L (sxd_op F) H M V N E -> abl_isCall F \/ E = mz"
			`(!! eex d (exp ,(mp* 'abl_opSilent (pth 'anr 'anl) `(iand anl ,(pth 'anr 'anr))))))
		(theorem F abl_letGoes ((V B L Ls X F J class) (m g b p set) (bound q i r k e c v n x j s d w z a f h o t u set))
			(s "((" of-let #" /\ abl_bodyOk (x_len V) V B L Ls J) /\ b = " at-let #") /\ (pr b p e. yb_step (sxd_prog B) L /\ E. d ab_fits_op F (list_len B) d = sx_True) -> " goes)
			(let* ((g (λ path `(Lsyl ,(apply pth path) ,(up 2)))) (types (λ path (apply g (append '(anl anl anl anl anr) path)))) (op (pth 'anr 'anl))
					(term `(Lsyl abj_restCg (sxn_syl3 sxd_termLet ,(pth 'anl 'anl 'anl 'anl 'anr 'anl) ,(pth 'anl 'anl 'anl 'anl 'anr 'anr 'anl) ,(pth 'anl 'anl 'anl 'anl 'anr 'anr 'anr))))
					(silent `(Lmpd ,(mp* '(!! abl_takenSilent d) (g 'anr 'anr) `(iand ,(types 'anr 'anl) ,op)) (eord (exp (sylc absurd (Lsyl ,(g 'anl 'anl 'anl 'anr 'anl) anl) anr)) (exp anr)))))
				`(Lmpd (Lsyl (!! abl_letOpened e c v n x j (ax_mp sxd_opSet Lid) sxd_natvSet (ax_mp sxd_trSet Lid)) (iand ,(tr (pth 'anl 'anr) term) anrl)) (!! opsElim e (!! opsElim c (impd
					(exp (!! opsElim v (!! opsElim n (exp (Lsyl (!! abl_onward q i r k (!! abl_letSite s d w x z a f h o t u j)) (iand
						(iand ,(g 'anl 'anl 'anl) (iand ,op ,(pth 'anr 'anr 'anl)))
						(iand (iand ,(g 'anl 'anl 'anr) (iand (La1i (abp_setSet xSetS (xSetP sxd_natvSet xSetS))) ,(pth 'anr 'anr 'anr)))
							(sylc xElL (Lsyl xEq2 ,(tr (pth 'anl 'anr) `(sylc xPairEq ,silent ,same))) ,(g 'anr 'anl)))))))))))))))
		(theorem F pub abl_letBody ((V B L Ls X F J class) (bound m g b p i r k q e c v n x j s d w z a f h o t u set))
			(s of-let #" /\ abl_bodyOk (x_len V) V B L Ls J -> abl_bodyOk (x_len V) V B L Ls (sx_bLet X F J)")
			`(!! abl_bodyBy m g b p i r k q (Lmpd (iand ,(pth 'anl 'anl) (Lsyl (!! abl_letTaken i r k s d) (iand ,(pth 'anl 'anl 'anl 'anl 'anl) anr)))
				(Lsyl (!! eex p (exp (Lsyl (!! abl_letGoes q i r k e c v n x j s d w z a f h o t u) (iand anrl (iand anl anrr))))) ,(pth 'anl 'anr)))))
))
