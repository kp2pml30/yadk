# The process's jump to a block is matched by the bottom's
(define-library (backend amd64-baseline proof leap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd num pS)
		(only (bootstrap sx lib context) tr sym)
		(prefix (only (backend amd64-baseline proof enter) F) backend/amd64-baseline/proof/enter:)
		(prefix (only (backend amd64-baseline proof hops) F) backend/amd64-baseline/proof/hops:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/leap"))
		(import-unit F backend/amd64-baseline/proof/enter:F)
		(import-unit F backend/amd64-baseline/proof/hops:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))
		(define step "(yb_step (sxd_prog B) L)")
		(define blocks "((sx_isList sxt_BBlock B /\\ abl_placedOk V B L Ls) /\\ abl_bodiesOk V B L Ls)")
		(define next (s "E. d (pr b (pr e d) e. " step " /\\ abp_simAhead (elf_regStep (x_len V)) " step " (abl_rel (x_len V) V B L Ls) c d)"))

		(theorem F pub abj_orStuck ((G Q wff) (S class) (b set) (bound u set) (ne #"G -> ~ b = mz") (h #"G /\ E. u pr b u e. S -> Q")) #"G -> Q \/ run_ub S b"
			'(casesd (exp (orld h)) (exp (orrd (iand (Lsyl ne anl) anr)))))
		(theorem F pub abj_someState ((G J class) (m b set)) #"b = yb_state m G J -> ~ b = mz" '(mtbird (Lsyl Teqeq1 Lid) (La1i (xPairNe xSetS))))

		# -- To the block I, with the arguments X

		(define there (s blocks " /\\ ((abl_mem (x_len V) V m r k /\\ (abl_placed Ls r k (yb_args g x) /\\ abl_typed (yb_args g x))) /\\ (e = mz /\\ c = elf_state w r k))"))
		(theorem F abj_eventCg ((A D E H T S class)) #"E = H /\ D = T -> (pr A (pr E D) e. S <-> pr A (pr H T) e. S)" '(:steps (by congr)))
		(define args-set 'abj_argsSet)
		(define types-set '(ax_mp abj_argsSet abj_typesSet))
		(theorem F abj_jumpTo ((V B L Ls class) (b c e m g r k w x i t set) (bound d set))
			(s there " /\\ ((pr i (pr (yb_types (yb_args g x)) t) e. sxd_prog B /\\ pr i w e. L) /\\ pr b (pr mz (yb_state m (yb_args g x) t)) e. " step ") -> " next)
			(let ((g (up 2)))
				`(!! xPut d (xSetP xSetS (xSetP ,args-set xSetS)) (iand
					(mpbird (Lsyl abj_eventCg (iand ,(pth g 'anr 'anr 'anl) anr)) ,(pth 'anl 'anr 'anr))
					(Lsyl (abj_enter ,args-set ,types-set) (iand ,(pth g 'anl) (iand ,(pth 'anl 'anr 'anl) (iand ,(pth g 'anr 'anl) (iand ,(pth g 'anr 'anr 'anr) anr)))))))))
		(theorem F abj_jumpBlock ((V B L Ls class) (b c e m g r k w x i set) (bound d u t set))
			(s there " /\\ (b = yb_state m g (yb_jump i x) /\\ pr i w e. L) -> E. u pr b u e. " step " -> " next)
			`(!! opsElim u (exp
				(Lmpd (Lsyl (!! abj_stepJump t) (mpbid (Lsyl abj_posCg ,(pth 'anl 'anr 'anl)) anr)) (!! opsElim t (exp
					(Lsyl (!! abj_jumpTo d) (iand ,(pth (up 2) 'anl) (iand (iand ,(pth 'anr 'anr 'anr) ,(pth (up 2) 'anr 'anr))
						(mpbid (Lsyl abj_inCg (Lsyl anl anr)) (Lsyl anr anl)))))))))))

		# -- To the block of a code value

		(theorem F abj_mapIs ((G class) (bound x v u set)) #"abp_ybMap G <-> A. x A. v A. u (pr x v e. G -> pr x u e. G -> v = u)" 'biid)
		(theorem F abj_edgeCg ((A B C D G class)) #"A = B /\ C = D -> (pr A C e. G <-> pr B D e. G)" '(:steps (by congr)))
		(theorem F abj_mapAt ((G class) (a b c set)) #"abp_ybMap G /\ (pr a b e. G /\ pr a c e. G) -> b = c"
			(let ((g (up 3)) (edge (λ (k side) `(mpbird (Lsyl abj_edgeCg (iand ,(at 3 1) ,(at 3 k))) ,(pth (up 3) 'anr side)))))
				`(!! opsUse x (La1i xSetS) (!! opsUse y (La1i xSetS) (!! opsUse z (La1i xSetS)
					,(tr (sym (at 3 2)) `(Lmpd ,(edge 3 'anr) (Lmpd ,(edge 2 'anl)
						(Lsyl (!! eal z) (Lsyl (!! eal y) (Lsyl (!! eal x) (Lsyl (bi1i (!! abj_mapIs x y z)) ,(pth g 'anl))))))) (at 3 3)))))))
		(theorem F abj_oneWord ((G S T class) (a v w set) (hs #"xSet S") (ht #"xSet T")) #"abp_ybMap G /\ (yb_at G a S v /\ yb_at G a T w) -> v = w"
			`(!! opsUse x (La1i (xSetP hs xSetS)) (!! opsUse y (La1i (xSetP ht xSetS))
				(Lsyl anr (xInjD hs xSetS ht xSetS (mEqTrd (opsSym anlr) (mEqTrd
					(Lsyl abj_mapAt (iand ,(pth (up 2) 'anl) (iand (mpbird (Lsyl abj_inCg anlr) ,(pth (up 2) 'anr 'anl)) (mpbird (Lsyl abj_inCg anr) ,(pth (up 2) 'anr 'anr))))) anr)))))))
		(theorem F abj_wordCg ((I W U L class)) #"W = U -> (pr I W e. L <-> pr I U e. L)" 'abj_inCg)
		(theorem F abj_jumpCode ((V B L Ls class) (b c e m g r k w x n s set) (bound d u t v i set))
			(s "(abp_ybMap g /\\ (" there ")) /\\ (b = yb_state m g (yb_jumpInd n x) /\\ yb_at g n (yb_code s) w) -> E. u pr b u e. " step " -> " next)
			`(!! opsElim u (exp
				(Lmpd (Lsyl (!! abj_stepJumpInd t v) (mpbid (Lsyl abj_posCg ,(pth 'anl 'anr 'anl)) anr)) (!! opsElim t (!! opsElim v (exp
					(Lmpd ,(pth 'anr 'anr 'anr 'anr) (!! opsElim i (exp ,(let ((g (up 3)) (go '(Lsyl anr anl)))
						`(Lsyl (!! abj_jumpTo d) (iand ,(pth g 'anl 'anr) (iand
							(iand ,(pth 'anr 'anr) (mpbird (Lsyl abj_wordCg (Lsyl (abj_oneWord (xSetP ,(num 1) xSetS) (xSetP ,(num 1) ,types-set))
								(iand ,(pth g 'anl 'anl) (iand ,(pth g 'anr 'anr) ,(pth go 'anr 'anr 'anl))))) ,(pth 'anr 'anl)))
							(mpbid (Lsyl abj_inCg ,(pth go 'anl)) ,(pth (up 2) 'anr))))))))))))))))

		# -- From a jump, as the relation has it

		(theorem F abj_typedOf ((G class) (bound y b t v set)) #"abl_typed G <-> A. y A. b (pr y b e. G -> (E. t E. v b = pr t v) /\ abp_narrow b)" 'biid)
		(theorem F abj_typedArgsS ((g x set)) #"abl_typed g -> abl_typed (yb_args g x)"
			'(Lsyl (bi2i (!! abj_typedOf y b t v)) (!! iald y (!! ialda b (Lmpd (mpbid (La1i (!! abpD_argsAt z xSetS)) anr) (!! opsElim z (exp
				(Lmpd (Lsyl anr anr) (Lsyl (!! eal b) (Lsyl (!! eal z) (Lsyl (bi1i (!! abj_typedOf z b t v)) (Lsyl anl anl))))))))))))
		(theorem F abj_typedArgsCg ((G X Y class)) "X = Y -> (abl_typed (yb_args G X) <-> abl_typed (yb_args G Y))" '(:steps (by congr)))
		(theorem F pub abj_typedArgs ((X class) (g set)) #"abl_typed g /\ xSet X -> abl_typed (yb_args g X)"
			'(!! opsUse x anr (mpbid (Lsyl abj_typedArgsCg anr) (Lsyl abj_typedArgsS (Lsyl anl anl)))))
		(theorem F abj_atJumpIs ((N V L Ls G J P R K class) (bound x w i n s set))
			(s "abl_atJump N V L Ls G J P R K <-> E. x E. w ((abl_jumps N V P R K w /\\ (abl_placed Ls R K (yb_args G x) /\\ abl_typed (yb_args G x))) /\\ "
				"(E. i (J = yb_jump i x /\\ pr i w e. L) \\/ E. n E. s (J = yb_jumpInd n x /\\ yb_at G n (yb_code s) w)))") 'biid)
		(theorem F pub abj_leapHas ((N V L Ls G J class) (p r k set) (bound u set)) #"abl_atJump N V L Ls G J p r k -> E. u pr (elf_state p r k) u e. elf_regStep N"
			`(Lsyl (!! eex x (!! eex w (Lsyl (!! abl_jumpsHas u) (iand (Lsyl anl anl) (La1i xSetS))))) (bi1i (!! abj_atJumpIs x w i n s))))
		(theorem F pub abj_leap ((V B L Ls class) (p r k m g j b e c set) (bound d set))
			(s "(abp_ybEnv g /\\ " blocks ") /\\ ((abl_mem (x_len V) V m r k /\\ abl_atJump (x_len V) V L Ls g j p r k) /\\ b = yb_state m g j) -> "
				"pr (elf_state p r k) (pr e c) e. elf_regStep (x_len V) -> " next " \\/ run_ub " step " b")
			(let* ((g (up 2)) (is (pth g 'anr 'anr)) (at-end (pth 'anl 'anr 'anr))
					(there `(iand ,(pth g 'anl 'anr) (iand (iand ,(pth g 'anr 'anl 'anl) ,(pth 'anr 'anr)) (Lmpd (Lsyl anr anl) (Lsyl abl_jumpsStep ,(pth 'anr 'anl))))))
					# in one of the 2 cases, and where the bottom has a step
					(arm (λ (q) `(exp (abj_orStuck (Lsyl abj_someState (Lsyl ,is anl)) (Lmpd anr ,q)))))
					(here `(iand ,(tr `(Lsyl ,is ,(up 2)) `(Lsyl abj_restCg ,(pth 'anl 'anr 'anl))) ,at-end)))
				`(exp (Lmpd (Lsyl (bi1i (!! abj_atJumpIs x w i n s)) ,(pth 'anl 'anr 'anl 'anr)) (!! opsElim x (!! opsElim w (impd (exp (eord
					(!! opsElim i ,(arm `(Lsyl (!! abj_jumpBlock d u t) (iand (Lsyl ,there ,(up 2)) ,here))))
					(!! opsElim n (!! opsElim s ,(arm `(Lsyl (!! abj_jumpCode d u t v y) (iand (iand (Lsyl ,(pth g 'anl 'anl 'anl) ,(up 2)) (Lsyl ,there ,(up 2))) ,here))))))))))))))))
