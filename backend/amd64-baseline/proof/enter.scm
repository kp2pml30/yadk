# The process at a block is ahead of the bottom there
(define-library (backend amd64-baseline proof enter)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(prefix (only (backend amd64-baseline proof params) F) backend/amd64-baseline/proof/params:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/enter"))
		(import-unit F backend/amd64-baseline/proof/params:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))
		(define step "(yb_step (sxd_prog B) L)")
		(define (ahead a b) (s "abp_simAhead (elf_regStep (x_len V)) " step " (abl_rel (x_len V) V B L Ls) " a " " b))

		# -- The induction hypothesis at a body

		(theorem F abj_bodiesIs ((V B L Ls class) (bound j set)) #"abl_bodiesOk V B L Ls <-> A. j (sx_isBTerm j -> abl_bodyOk (x_len V) V B L Ls j)" 'biid)
		(theorem F abj_bodyIs ((N V B L Ls J class) (bound m g b q i r k set))
			(s "abl_bodyOk N V B L Ls J <-> A. m A. g A. b (b = yb_state m g (sxd_term J) -> E. q (abp_simSilentRun " step " b q /\\ (run_ub " step
				" q \\/ A. i A. r A. k (abl_atBody N V B Ls m g J i r k -> abl_go N (abp_simTo (abl_rel N V B L Ls) q) (x_addr i) r k))))") 'biid)
		(theorem F abj_goIs ((N X P R K class) (bound a set)) #"abl_go N X P R K <-> A. a (a = elf_state P R K -> abp_simSure (elf_regStep N) X a)" 'biid)
		(theorem F abj_landS ((V B L Ls class) (bound a b m g j q i r k set))
			(s "(abl_bodiesOk V B L Ls /\\ (sx_isBTerm j /\\ abl_atBody (x_len V) V B Ls m g j i r k)) /\\ (a = elf_state (x_addr i) r k /\\ b = yb_state m g (sxd_term j)) -> " (ahead "a" "b"))
			`(Lmpd (Lmpd ,(pth 'anr 'anr) (Lsyl (!! eal b) (Lsyl (!! eal g) (Lsyl (!! eal m) (Lsyl (bi1i (!! abj_bodyIs m g b q i r k))
					(Lmpd ,(pth 'anl 'anr 'anl) (Lsyl (!! eal j) (Lsyl (bi1i (!! abj_bodiesIs j)) (Lsyl anl anl)))))))))
				(!! eximd q (exp (iand (Lsyl anl anr) (Lmpd (Lsyl anr anr) (eord (exp (orrd anr)) (exp (orld
					(Lmpd ,(pth (up 2) 'anr 'anl) (Lsyl (!! eal a) (Lsyl (bi1i (!! abj_goIs a)) (Lmpd ,(pth (up 2) 'anl 'anr 'anr)
						(Lsyl (!! eal k) (Lsyl (!! eal r) (Lsyl (!! eal i) anr))))))))))))))))
		(theorem F abj_termCg ((A B class)) #"A = B -> (sx_isBTerm A <-> sx_isBTerm B)" '(:steps (by congr)))
		(theorem F abj_atCg ((N V B Ls M M2 G H J T I I2 R R2 K K2 class))
			#"((J = T /\ G = H) /\ M = M2) /\ ((I = I2 /\ R = R2) /\ K = K2) -> (abl_atBody N V B Ls M G J I R K <-> abl_atBody N V B Ls M2 H T I2 R2 K2)" '(:steps (by congr)))
		(theorem F abj_stateCg ((M M2 G H J T class)) #"(J = T /\ G = H) /\ M = M2 -> yb_state M G (sxd_term J) = yb_state M2 H (sxd_term T)" '(:steps (by congr)))
		(theorem F abj_procCg ((I I2 R R2 K K2 class)) #"(I = I2 /\ R = R2) /\ K = K2 -> elf_state (x_addr I) R K = elf_state (x_addr I2) R2 K2" '(:steps (by congr)))
		(theorem F abj_procP ((P Q R K class)) #"P = Q -> elf_state P R K = elf_state Q R K" '(:steps (by congr)))
		(theorem F pub abj_land ((V B L Ls P G J class) (a b m i r k set))
			(s "(abl_bodiesOk V B L Ls /\\ ((sx_isBTerm J /\\ xSet G) /\\ abl_atBody (x_len V) V B Ls m G J i r k)) /\\ ((a = elf_state P r k /\\ P = x_addr i) /\\ b = yb_state m G (sxd_term J)) -> " (ahead "a" "b"))
			(let* ((g (up 8)) (eq (λ (i) (at 8 i))) (src `(iand (iand ,(eq 1) ,(eq 2)) ,(eq 5))) (tgt `(iand (iand ,(eq 6) ,(eq 7)) ,(eq 8)))
					(own (λ (x p) `(!! opsUse ,x (La1i xSetS) ,p))))
				`(!! opsUse j (Lsyl sx_indSet ,(pth 'anl 'anr 'anl 'anl)) (!! opsUse g (Lsyl ,(pth 'anl 'anr 'anl 'anr) anl)
					,(own 'x (own 'y (own 'n (own 'u (own 's (own 't
						`(mpbid (Lsyl abl_aheadC (iand ,(eq 3) ,(eq 4))) (Lsyl (!! abj_landS x y n g j q u s t)
							(iand (iand ,(pth g 'anl 'anl) (iand (mpbird (Lsyl abj_termCg ,(eq 1)) ,(pth g 'anl 'anr 'anl 'anl)) (mpbird (Lsyl abj_atCg (iand ,src ,tgt)) ,(pth g 'anl 'anr 'anr))))
								(iand ,(tr (eq 3) (pth g 'anr 'anl 'anl) `(Lsyl abj_procP ,(pth g 'anr 'anl 'anr)) (sym `(Lsyl abj_procCg ,tgt)))
									,(tr (eq 4) (pth g 'anr 'anr) (sym `(Lsyl abj_stateCg ,src)))))))))))))))))

		# -- The start of a block

		(define (start x e)
			(s "((abl_mem N V M R K /\\ (pNat I /\\ abl_code V Ls sx_Nil J " x " I mz)) /\\ ((abl_fits B J " x " " e " /\\ abl_widths " e " G) /\\ (abl_names Ls " x " R K G /\\ abl_words (sx_arg1 " x ") R)))"))
		(theorem F abj_atIs ((N V B Ls M G J I R K class) (bound s e set)) (s "abl_atBody N V B Ls M G J I R K <-> E. s E. e " (start "s" "e")) 'biid)
		(theorem F abj_startCg ((N V B Ls M G J I R K S T E H class)) (s "S = T /\\ E = H -> (" (start "S" "E") " <-> " (start "T" "H") ")") '(:steps (by congr)))
		(theorem F pub abj_atBodyI ((N V B Ls M G J I R K S E class))
			(s "(ws_isSet S /\\ ws_isSet E) /\\ " (start "S" "E") " -> abl_atBody N V B Ls M G J I R K")
			`(!! opsUse s (Lsyl anl anl) (!! opsUse e (Lsyl (Lsyl anr anl) anl)
				(Lsyl (bi2i (!! abj_atIs s e)) (Lsyl (!! iex s) (Lsyl (!! iex e) (mpbird (Lsyl abj_startCg (iand anlr anr)) (Lsyl anr ,(up 2)))))))))

		(theorem F abj_placedCg ((Ls R K G S T class))
			#"S = T -> ((sx_isList sxt_BTy S /\ sxd_from1 (sxd_ty S) = yb_types G -> abl_names Ls (bl_enter S) R K G /\ abl_words (sx_arg1 (bl_enter S)) R) <-> (sx_isList sxt_BTy T /\ sxd_from1 (sxd_ty T) = yb_types G -> abl_names Ls (bl_enter T) R K G /\ abl_words (sx_arg1 (bl_enter T)) R))"
			'(:steps (by congr)))
		(theorem F abj_placedAt ((Ls R K G S class)) #"abl_placed Ls R K G /\ (sx_isList sxt_BTy S /\ sxd_from1 (sxd_ty S) = yb_types G) -> abl_names Ls (bl_enter S) R K G /\ abl_words (sx_arg1 (bl_enter S)) R"
			'(Lmpd anr (!! opsUse t (Lsyl sx_indSet (Lsyl anl anr)) (mpbid (Lsyl abj_placedCg anr) (Lsyl (!! eal t) (Lsyl anl anl))))))
		(define (block i h)
			(s "(pr " i " " h " e. sxd_elems B -> E. n E. w E. j ("
				"((sx_isNat n /\\ natv n = " i ") /\\ (A. b (pr " i " b e. L <-> b = w) /\\ (abl_fourI Ls (sx_iLab n) w /\\ natv (bl_address (ab_quad_at Ls n)) = w))) /\\ "
				"(((pNat j /\\ w = x_addr j) /\\ paLT w elf_codeEnd) /\\ "
				"(abl_code V Ls sx_Nil (sx_arg2 " h ") (bl_enter (sx_arg1 " h ")) j mz /\\ abl_fits B (sx_arg2 " h ") (bl_enter (sx_arg1 " h ")) (ab_params (sx_arg1 " h ") (sx_B1 sx_Z))))))"))
		(theorem F abj_blocksIs ((V B L Ls class) (bound i h n w j b set)) (s "abl_placedOk V B L Ls <-> A. i A. h " (block "i" "h")) 'biid)
		(theorem F abj_blockCg ((V B L Ls I J H T class) (bound n w j b set)) (s "I = J /\\ H = T -> (" (block "I" "H") " <-> " (block "J" "T") ")") '(:steps (by congr)))
		(theorem F abj_blockAt ((V B L Ls class) (x y set) (bound n w j b set)) (s "abl_placedOk V B L Ls -> " (block "x" "y"))
			`(!! opsUse i (La1i xSetS) (!! opsUse h (La1i xSetS)
				(mpbid (Lsyl (!! abj_blockCg n w j b) (iand anlr anr)) (Lsyl (!! eal h) (Lsyl (!! eal i) (Lsyl (bi1i (!! abj_blocksIs i h n w j b)) ,(up 2))))))))
		(theorem F abj_inCg ((A B C L class)) #"B = C -> (pr A B e. L <-> pr A C e. L)" '(:steps (by congr)))
		(theorem F abj_isOne ((L U class) (i w set) (bound b set)) #"A. b (pr i b e. L <-> b = U) /\ pr i w e. L -> w = U"
			'(mpbid (Lsyl (!! get b (bi1d (bieqd (Lsyl abj_inCg (bi2i mSetEq)) (Lsyl Teqeq1 (bi2i mSetEq))))) anl) anr))
		(define blocks "((sx_isList sxt_BBlock B /\\ abl_placedOk V B L Ls) /\\ abl_bodiesOk V B L Ls)")
		(theorem F abj_posCg ((A B C L class)) #"A = B -> (pr A C e. L <-> pr B C e. L)" '(:steps (by congr)))
		(theorem F abj_blockTy ((B class) (i h set)) #"sx_isList sxt_BBlock B /\ pr i h e. sxd_elems B -> sx_isList sxt_BTy (sx_arg1 h) /\ sx_isBTerm (sx_arg2 h)"
			'(Lsyl anr (Lsyl sx_isBBlockInv (Lsyl sx_isBBlock_elE (!! opsUse x (La1i xSetS)
				(sylc (!! abs_elTy x) (Lsyl anl anl) (mpbird (Lsyl abj_posCg anr) (Lsyl anr anl))))))))
		(theorem F abj_enterAt((V B L Ls G class) (a b m r k w i h set) (hg #"xSet G"))
			(s blocks " /\\ (((pr i h e. sxd_elems B /\\ pr i w e. L) /\\ sxd_from1 (sxd_ty (sx_arg1 h)) = yb_types G) /\\ "
				"((abl_mem (x_len V) V m r k /\\ (abl_placed Ls r k G /\\ abl_typed G)) /\\ (a = elf_state w r k /\\ b = yb_state m G (sxd_term (sx_arg2 h))))) -> " (ahead "a" "b"))
			(let* ((el (pth 'anr 'anl 'anl 'anl)) (types `(Lsyl abj_blockTy (iand ,(pth 'anl 'anl 'anl) ,el)))
					(s-ty (fst types)) (names `(Lsyl abj_placedAt (iand ,(pth 'anr 'anr 'anl 'anr 'anl) (iand ,s-ty ,(pth 'anr 'anl 'anr)))))
					(known '(Lsyl anr anr)) (pos (pth known 'anl 'anl))
					(at-w `(Lsyl (!! abj_isOne z) (iand ,(pth 'anr 'anl 'anr 'anl) ,(pth 'anl 'anr 'anl 'anl 'anr)))))
				`(Lmpd (Lmpd ,el (Lsyl (!! abj_blockAt n u j z) ,(pth 'anl 'anl 'anr)))
					(!! opsElim n (!! opsElim u (!! opsElim j (exp (Lsyl abj_land (iand
						(iand ,(pth 'anl 'anl 'anr) (iand (iand (Lsyl ,(snd types) anl) (La1i hg))
							(Lsyl abj_atBodyI (iand (iand (Lsyl sx_indSet (Lsyl bl_enterTy (Lsyl ,s-ty anl))) (Lsyl sx_indSet (sylc ab_paramsTy (Lsyl ,s-ty anl) (La1i ,(sxb-isnat 1)))))
								(iand (iand ,(pth 'anl 'anr 'anr 'anl 'anl) (iand ,(fst pos) ,(pth known 'anr 'anl)))
									(iand (iand ,(pth known 'anr 'anr) (Lsyl abj_paramWidths (iand (iand (Lsyl ,s-ty anl) ,(sym (pth 'anl 'anr 'anl 'anr))) ,(pth 'anl 'anr 'anr 'anl 'anr 'anr)))) (Lsyl ,names anl)))))))
						(iand (iand ,(pth 'anl 'anr 'anr 'anr 'anl) ,(tr at-w (snd pos))) ,(pth 'anl 'anr 'anr 'anr 'anr)))))))))))
		(theorem F abj_restCg ((M G J T class)) #"J = T -> yb_state M G J = yb_state M G T" '(:steps (by congr)))
		(theorem F pub abj_enter ((V B L Ls G class) (a b m r k w i t set) (hg #"xSet G") (ht #"xSet (yb_types G)"))
			(s blocks " /\\ ((pr i (pr (yb_types G) t) e. sxd_prog B /\\ pr i w e. L) /\\ "
				"((abl_mem (x_len V) V m r k /\\ (abl_placed Ls r k G /\\ abl_typed G)) /\\ (a = elf_state w r k /\\ b = yb_state m G t))) -> " (ahead "a" "b"))
			`(!! opsUse p (La1i (xSetP ht xSetS)) (Lmpd
				(sylc (!! abs_progEl h) ,(pth (up 1) 'anl 'anl 'anl) (sylc xElL (Lsyl xEq2 (opsSym anr)) ,(pth (up 1) 'anr 'anl 'anl)))
				(!! opsElim h (exp ,(let* ((g (up 2)) (parts `(xInjD ht xSetS (ax_mp (ax_mp sxd_trSet sxd_from1Set) Lid) (ax_mp sxd_trSet Lid) (mEqTrd (opsSym anlr) (Lsyl anr anr)))))
					`(Lsyl (abj_enterAt hg) (iand (Lsyl anl ,g) (iand (iand (iand (Lsyl anl anr) ,(pth g 'anr 'anl 'anr)) ,(sym (fst parts)))
						(iand ,(pth g 'anr 'anr 'anl) (iand ,(pth g 'anr 'anr 'anr 'anl) (mEqTrd ,(pth g 'anr 'anr 'anr 'anr) (Lsyl abj_restCg ,(snd parts))))))))))))))))
