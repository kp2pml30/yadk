# After a system call the process is ahead of the bottom at the body behind it
(define-library (backend amd64-baseline proof back)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd num pS)
		(only (bootstrap sx lib context) tr sym mp*)
		(prefix (only (backend amd64-baseline proof after) F) backend/amd64-baseline/proof/after:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/back"))
		(import-unit F backend/amd64-baseline/proof/after:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))
		(define step "(yb_step (sxd_prog B) L)")
		(define rel "(abl_rel (x_len V) V B L Ls)")

		# -- The bottom goes to 1 state, whatever body state the process comes to

		(theorem F abj_goCg ((N V B Ls M M2 G H J T I I2 R R2 K K2 X class))
			#"((J = T /\ G = H) /\ M = M2) /\ ((I = I2 /\ R = R2) /\ K = K2) -> ((abl_atBody N V B Ls M G J I R K -> abl_go N X (x_addr I) R K) <-> (abl_atBody N V B Ls M2 H T I2 R2 K2 -> abl_go N X (x_addr I2) R2 K2))"
			'(:steps (by congr)))
		(theorem F abj_bodyGo ((N V B Ls M G J X class) (u v w set) (bound i r k set))
			#"(A. i A. r A. k (abl_atBody N V B Ls M G J i r k -> abl_go N X (x_addr i) r k)) -> abl_atBody N V B Ls M G J u v w -> abl_go N X (x_addr u) v w"
			(let* ((is '(bi2i mSetEq)) (own `(iand (iand ,same ,same) ,same)) (cg (λ (i r k) `(Lsyl abj_goCg (iand ,own (iand (iand ,i ,r) ,k))))))
				`(Lsyl (!! get k (bi1d ,(cg same same is))) (Lsyl (!! get r (bi1d (!! aleqd k ,(cg same is same))))
					(!! get i (bi1d (!! aleqd r (!! aleqd k ,(cg is same same)))))))))
		(theorem F abj_viaBody ((H wff) (V B L Ls J G class) (a b m set) (bound q i r k set)
				(h #"H /\ (A. i A. r A. k (abl_atBody (x_len V) V B Ls m G J i r k -> abl_go (x_len V) (abp_simTo (abl_rel (x_len V) V B L Ls) q) (x_addr i) r k)) -> abp_simSure (elf_regStep (x_len V)) (abp_simTo (abl_rel (x_len V) V B L Ls) q) a"))
			(s "H -> (abl_bodiesOk V B L Ls /\\ (sx_isBTerm J /\\ xSet G)) /\\ b = yb_state m G (sxd_term J) -> abp_simAhead (elf_regStep (x_len V)) " step " " rel " a b")
			(let* ((g (pth (up 4) 'anr)) (eqs `(iand (iand ,(at 4 1) ,(at 4 2)) ,(at 4 3)))
					(at-b (tr (at 4 4) (pth g 'anr) (sym `(Lsyl abj_stateCg ,eqs))))
					(run `(Lmpd ,at-b (Lsyl (!! eal b2) (Lsyl (!! eal g) (Lsyl (!! eal n) (Lsyl (bi1i (!! abj_bodyIs n g b2 q i r k))
						(Lmpd (mpbird (Lsyl abj_termCg ,(at 4 1)) ,(pth g 'anl 'anr 'anl)) (Lsyl (!! eal j) (Lsyl (bi1i (!! abj_bodiesIs j)) ,(pth g 'anl 'anl)))))))))))
				`(exp (!! opsUse j (Lsyl sx_indSet ,(pth 'anr 'anl 'anr 'anl)) (!! opsUse g (Lsyl ,(pth 'anr 'anl 'anr 'anr) anl) (!! opsUse n (La1i xSetS) (!! opsUse b2 (La1i xSetS)
					(mpbid (Lsyl abl_aheadC (iand ,same anr)) (Lmpd ,run (!! eximd q (exp (iand (Lsyl anl anr) (Lmpd (Lsyl anr anr) (eord (exp (orrd anr)) (exp (orld
						(Lsyl h (iand ,(pth (up 6) 'anl) (mpbid (Lsyl (!! aleqd i (!! aleqd r (!! aleqd k (Lsyl abj_goCg (iand ,eqs (iand (iand ,same ,same) ,same)))))) ,(up 2)) anr)))))))))))))))))))

		# -- The result of the call goes from rax to the register of the new name

		(theorem F abj_codeIs ((V Ls Js J S I K class) (bound e q z set))
			(s "abl_code V Ls Js J S I K <-> sx_isList abs_ins Js /\\ E. e E. q E. z (((sx_isNat q /\\ sx_isSizes z) /\\ (natv q = pAdd u400000 e /\\ paLT (natv q) elf_codeEnd)) /\\ "
				"(abl_arms z (bl_sizes J S) /\\ abl_text V e (ab_puts Js Ls (bl_code J S z Ls q)) I K))") 'biid)
		(theorem F abj_doBack ((G wff) (N X V Ls D J S class) (p i s k set) (bound t n u e q z set)
				(h0 #"G -> (((sx_isLabels Ls /\ abs_lb Ls) /\ (pNat N /\ ~ paLT elf_codeEnd (pAdd u400000 N))) /\ ((xSet V /\ elf_image k N = V) /\ mem_raw_readable k elf_cells u10000)) /\ (((abl_num D /\ (sx_isBTerm J /\ sx_isRegs S)) /\ (pNat i /\ p = x_addr i)) /\ abl_code V Ls (bl_rr (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) D sx_Z sx_Nil) J S i u2)")
				(hx #"G /\ (x_movEffect s t (natv D) (x_reg s (natv sx_Z)) /\ (pNat n /\ abl_code V Ls sx_Nil J S n mz)) -> abl_go N X (x_addr n) t k"))
			#"G -> abl_go N X (pAdd p u2) s k"
			(let* ((own (λ steps `(Lsyl ,(apply pth (cons 'h0 steps)) ,(up 2)))) (nums (pth 'anr 'anl 'anl)) (arms (pth 'anr 'anr 'anl))
					(bytes `(Lmpd ,(own 'anl 'anl 'anl 'anr) (Lsyl abg_codeB (iand (iand ,(own 'anr 'anl 'anl 'anr 'anl) (iand ,(own 'anr 'anl 'anl 'anr 'anr) ,(snd nums)))
						(iand (iand ,(own 'anl 'anl 'anl 'anl) ,(fst nums)) ,arms)))))
					(set `(iand (iand ,(own 'anl 'anr 'anl) (iand ,(own 'anl 'anr 'anr) ,(own 'anl 'anl 'anr))) (iand ,(own 'anl 'anl 'anl) ,bytes)))
					(rest `(Lsyl (bi2i (!! abj_codeIs e q z)) (iand ,(pth 'anr 'anl 'anr) (Lsyl (!! iex e) (Lsyl (!! iex q) (Lsyl (!! iex z)
						(iand ,(pth (up 2) 'anr 'anl) (iand (Lsyl ,arms ,(up 2)) ,(pth 'anr 'anr 'anr)))))))))
					(does `(!! abl_doMov t (iand ,(own 'anr 'anl 'anl 'anl) (La1i (ax_mp abl_numLit anl))) (!! abl_doesI n u
						(mpbird (Lsyl abl_goEq (iand ,(pth 'anr 'anr 'anl 'anr) (iand ,same ,same)))
							(Lsyl hx (iand ,(up 4) (iand anlr (iand ,(pth 'anr 'anr 'anl 'anl) ,rest)))))))))
				`(Lmpd (Lsyl (bi1i (!! abj_codeIs e q z)) ,(pth 'h0 'anr 'anr)) (impd (exp (!! opsElim e (!! opsElim q (!! opsElim z (exp
					,(mp* 'abl_doesOn does `(iand (iand ,set anlr) (iand (iand ,(own 'anr 'anl 'anr) (La1i ,(cadr (num 2)))) ,(pth 'anr 'anr 'anr)))))))))))))
		(theorem F abj_goSure ((N X P R K class) (c set) (bound a set)) #"abl_go N X P R K /\ c = elf_state P R K -> abp_simSure (elf_regStep N) X c"
			`(!! opsUse a (La1i xSetS) (mpbid (Lsyl ahhSureC (Lsyl (bi1i mSetEq) anr)) (Lmpd ,(tr 'anr (pth 'anl 'anr)) (Lsyl (!! eal a) (Lsyl (bi1i (!! abj_goIs a)) ,(pth 'anl 'anl)))))))
		(theorem F abj_movCg ((R S J V W class)) #"V = W -> (x_movEffect R S J V <-> x_movEffect R S J W)" '(:steps (by congr)))

		# -- Back at the body

		(theorem F abj_backE ((N V P R K D S K2 M2 class))
			#"abl_back N V P R K D S K2 M2 -> (D = elf_state (pAdd P u2) S K2 /\ elf_image K2 N = V) /\ (x_callEffect R S (x_reg S x_rax) /\ (abp_mem N K2 M2 /\ abp_cellsEq K K2))" 'Lid)
		(theorem F abj_fitsE ((B J S E class)) #"abl_fits B J S E -> (sx_isBTerm J /\ sx_isList sxt_Bind E) /\ (ab_fits J (list_len B) E = sx_True /\ abl_regsOk S)" 'Lid)
		(theorem F abj_memI ((N V M R K class)) #"((xSet V /\ elf_image K N = V) /\ abp_mem N K M) /\ pNat (x_reg R x_rax) -> abl_mem N V M R K" 'Lid)
		(theorem F pub abj_back ((V B L Ls P E class) (b c p r k n g x j d i s m set))
			(s "(((abl_bodiesOk V B L Ls /\\ ((sx_isLabels Ls /\\ abs_lb Ls) /\\ (pNat (x_len V) /\\ ~ paLT elf_codeEnd (pAdd u400000 (x_len V))))) /\\ xSet V) /\\ "
				"(((sx_isNat x /\\ paLT (natv x) u1000) /\\ abl_fits B j P E) /\\ "
				"(((abl_names Ls P r k (abl_but g (natv x)) /\\ abl_widths E (abl_but g (natv x))) /\\ natv (ab_width E x) = u40) /\\ "
				"((bl_place (sx_arg1 P) x = sx_pReg d /\\ abj_lost (sx_arg1 P) x r) /\\ "
				"((pNat i /\\ p = x_addr i) /\\ abl_code V Ls (bl_rr (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) d sx_Z sx_Nil) j P i u2))))) /\\ "
				"((abl_back (x_len V) V p r k c s m n /\\ x_word (x_reg s x_rax)) /\\ b = yb_state n (yb_set g (natv x) (pr (yb_bv u40) (x_reg s x_rax))) (sxd_term j)) -> "
				"abp_simAhead (elf_regStep (x_len V)) " step " " rel " c b")
			(let* ((site (pth 'anl 'anr)) (world (pth 'anl 'anl 'anl 'anr)) (x-set (pth 'anl 'anl 'anr)) (name (pth site 'anl 'anl)) (it (pth site 'anr 'anr 'anl))
					(fits (pth site 'anl 'anr)) (typed `(Lsyl abj_fitsE ,fits)) (regs-ok (pth typed 'anr 'anr)) (regs `(Lsyl anl (Lsyl anl (Lsyl (bi1i abl_regsParts) ,regs-ok))))
					(back `(Lsyl abj_backE ,(pth 'anr 'anl 'anl))) (mem (pth back 'anr 'anr 'anl)) (word (pth 'anr 'anl 'anr))
					(slot `(Lsyl abl_homesAt (iand (Lsyl anl (Lsyl anr (Lsyl (bi1i abl_regsParts) ,regs-ok))) (iand (iand (La1i ws_setSet) ,(fst name)) ,(fst it)))))
					(home `(Lmpd ,slot (Lsyl abj_slotHome (iand (Lsyl anr (Lsyl anr (Lsyl (bi1i abl_regsParts) ,regs-ok))) (iand (La1i ws_setSet) (Lsyl sx_indSet ,(fst name)))))))
					# behind the move
					(own (λ (p) `(Lsyl ,p ,(up 2)))) (mov `(mpbid (Lsyl abj_movCg (Lsyl abl_regOf (La1i natv_Z))) ,(pth 'anr 'anl)))
					(after `(Lsyl abj_after (iand (iand (iand (iand ,(own regs-ok) ,(own name)) (iand (iand (La1i ws_setSet) ,(own (fst it))) ,(own (snd it)))) (iand ,(own (pth back 'anr 'anl)) ,mov))
						(iand (iand ,(own word) ,(own (pth back 'anr 'anr 'anr))) ,(own (pth site 'anr 'anl))))))
					(rax (tr `(Lsyl abl_movKeep (iand ,mov (iand (La1i pZeroNat) (mtd ,(own (pth home 'anr 'anl 'anl)) (exp (opsSym anr)))))) same))
					(at-body `(Lsyl abj_atBodyI (iand (iand (Lsyl sx_indSet ,(own regs)) (Lsyl sx_indSet ,(own (pth typed 'anl 'anr))))
						(iand (iand (Lsyl abj_memI (iand (iand (iand ,(own x-set) ,(own (pth back 'anl 'anr))) ,(own mem)) (mpbird (Lsyl bNatCong ,rax) (Lsyl anl ,(own word))))) ,(pth 'anr 'anr))
							(iand (iand ,(own fits) ,(pth after 'anl 'anr)) (iand ,(pth after 'anl 'anl) (Lsyl anr ,after)))))))
					(h0 `(iand (iand ,world (iand (iand ,x-set ,(pth back 'anl 'anr)) (Lsyl abp_memRd ,mem)))
						(iand (iand (iand (Lsyl anl ,home) (iand ,(pth typed 'anl 'anl) ,regs)) ,(pth site 'anr 'anr 'anr 'anl)) ,(pth site 'anr 'anr 'anr 'anr)))))
				`(Lmpd (iand (iand ,(pth 'anl 'anl 'anl 'anl) (iand ,(pth typed 'anl 'anl)
							(La1i (abp_setSet xSetS (xSetP sxd_natvSet (xSetP ,(pS (num 0) (num 64)) abl_regSet)))))) ,(pth 'anr 'anr))
					(!! abj_viaBody q i2 r2 k2 (Lsyl (!! abj_goSure a) (iand
						(!! abj_doBack t y u e w z (Lsyl ,h0 anl) (Lmpd ,at-body (Lsyl (!! abj_bodyGo i2 r2 k2) anlr)))
						(Lsyl ,(pth back 'anl 'anl) anl)))))))))
