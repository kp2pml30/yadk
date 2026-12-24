# The branch: its test tells which arm the bottom goes to, and there the arm's own case speaks
(define-library (backend amd64-baseline proof branches)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (model amd64 mem sem) bkM-ne)
		(only (backend amd64-baseline proof every) at-form)
		(only (backend amd64-baseline proof forks) fork-code fork-first fork-second fork-jump fork-middle)
		(only (backend amd64-baseline proof bodyat) site-mem site-place site-fits site-widths site-names site-words site-end site-sizes site-below site-arms site-text site-regs world-labels world-quads)
		(prefix (only (backend amd64-bootstrap proof sitebi) F) backend/amd64-bootstrap/proof/sitebi:)
		(prefix (only (backend amd64-baseline proof tests) F) backend/amd64-baseline/proof/tests:)
		(prefix (only (backend amd64-baseline proof forks) F) backend/amd64-baseline/proof/forks:)
		(prefix (only (backend amd64-baseline proof letbody) F) backend/amd64-baseline/proof/letbody:)
		(prefix (only (backend amd64-baseline proof doops) F) backend/amd64-baseline/proof/doops:)
		(prefix (only (backend amd64-baseline proof bodyat) F) backend/amd64-baseline/proof/bodyat:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/branches"))
		(import-unit F backend/amd64-bootstrap/proof/sitebi:F)
		(import-unit F backend/amd64-baseline/proof/tests:F)
		(import-unit F backend/amd64-baseline/proof/forks:F)
		(import-unit F backend/amd64-baseline/proof/letbody:F)
		(import-unit F backend/amd64-baseline/proof/doops:F)
		(import-unit F backend/amd64-baseline/proof/bodyat:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))
		(define step "(yb_step (sxd_prog B) L)")
		(define (to q) (s "(abl_to (abl_rel (x_len V) V B L Ls) " q ")"))

		# -- Silent steps of the bottom

		(theorem F abj_silentEdge ((S class) (a c set)) #"iterEdge a c (abp_simSilent S) <-> pr a (pr mz c) e. S"
			`(!! relationAt x y (exp (Lsyl abl_elL (sylc xPairEq (Lsyl (bi2i mSetEq) anl) (Lsyl xEq2 (Lsyl (bi2i mSetEq) anr)))))))
		(theorem F abj_silentStep ((S class) (b c d set)) #"pr b (pr mz c) e. S /\ abp_simSilentRun S c d -> abp_simSilentRun S b d"
			`(Lsyl abl_runsTrans (iand (Lsyl abl_snoc (iand (Lsyl abl_runs0 ,same) (Lsyl (bi2i abj_silentEdge) anl))) anr)))
		# what the case of a body gives behind a silent run to its start
		(define (goes m g b j) (s "E. q (abp_simSilentRun " step " " b " q /\\ (run_ub " step " q \\/ abl_onBody (x_len V) " (to "q") " V B Ls " m " " g " " j "))"))
		(theorem F abj_bodyRun ((V B L Ls J class) (bound m h d q i r k set) (b set))
			(s "(abp_simSilentRun " step " b d /\\ d = yb_state m h (sxd_term J)) /\\ abl_bodyOk (x_len V) V B L Ls J -> " (goes "m" "h" "b" "J"))
			`(Lmpd (Lmpd ,(pth 'anl 'anr) (Lsyl (!! eal d) (Lsyl (!! eal h) (Lsyl (!! eal m) (Lsyl (bi1i (!! abj_bodyIs m h d q i r k)) anr)))))
				(!! eximd q (exp (iand (Lsyl abl_runsTrans (iand ,(pth 'anl 'anl 'anl) ,(pth 'anr 'anl)))
					(mpbird (oreqd (La1i Lbiid) (La1i (!! abl_onBodyIs i r k))) ,(pth 'anr 'anr)))))))
		(theorem F abj_bodyStep ((H wff) (V B L Ls J class) (bound m g b w q i r k set)
				(h #"(H /\ b = yb_state m g (sxd_term J)) /\ E. w pr b w e. yb_step (sxd_prog B) L -> E. q (abp_simSilentRun (yb_step (sxd_prog B) L) b q /\ (run_ub (yb_step (sxd_prog B) L) q \/ abl_onBody (x_len V) (abl_to (abl_rel (x_len V) V B L Ls) q) V B Ls m g J))"))
			"H -> abl_bodyOk (x_len V) V B L Ls J"
			`(Lsyl (bi2i (!! abj_bodyIs m g b q i r k)) (!! iald m (!! iald g (!! iald b (exp (casesda
				(mpbid (!! exeqd q (aneqd (La1i Lbiid) (oreqd (La1i Lbiid) (La1i (!! abl_onBodyIs i r k))))) h)
				(!! xPut q xSetS (iand (Lsyl abp_simSilent0 anr) (orld (mpbird (Lsyl abpS_ubCong anr)
					(Lsyl (!! abj_ubI w) (iand (Lsyl abj_someState (Lsyl anr (Lsyl anl anl))) (Lsyl anr anl))))))))))))))
		(theorem F abj_branchTy ((C U W class)) #"sx_isBTerm (sx_bBranch C U W) -> sx_isNat C /\ (sx_isBTerm U /\ sx_isBTerm W)"
			(let ((typed (at-form 'bBranch 'Lid '(La1i sx_headNode))))
				`(iand (mpbid (Lsyl sx_indCong (La1i sx_arg1Node)) ,(fst typed))
					(iand (mpbid (Lsyl sx_indCong (La1i sx_arg2Node)) ,(pth typed 'anr 'anl)) (mpbid (Lsyl sx_indCong (La1i sx_arg3Node)) ,(pth typed 'anr 'anr))))))
		(theorem F abj_branchOf ((A I J C U W class)) #"(A = C /\ I = U) /\ J = W -> yb_branch A I J = yb_branch C U W" '(:steps (by congr)))
		(define (arm c i j) (s "(yb_at g " c " (yb_bv u1) u1 /\\ r = yb_state m g " i " \\/ yb_at g " c " (yb_bv u1) mz /\\ r = yb_state m g " j ")"))
		(theorem F abj_armOf ((A I J C U W class) (m g r set)) (s "(A = C /\\ I = U) /\\ J = W -> (" (arm "A" "I" "J") " <-> " (arm "C" "U" "W") ")") '(:steps (by congr)))
		(theorem F abj_branchStep ((P L C U W class) (m g b set) (bound t r e c i j set))
			(s "sx_isBTerm (sx_bBranch C U W) /\\ b = yb_state m g (sxd_term (sx_bBranch C U W)) -> E. t pr b t e. yb_step P L -> "
				"E. r (pr b (pr mz r) e. yb_step P L /\\ " (arm "(natv C)" "(sxd_term U)" "(sxd_term W)") ")")
			(let* ((g (up 3)) (typed (λ (d) `(Lsyl abj_branchTy ,(pth (up d) 'anl)))) (eqs `(iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)))
					(is (tr (pth g 'anr) `(Lsyl abj_restCg ,(tr (mp* 'sxd_termBranch (fst (typed 3)) (pth (typed 3) 'anr 'anl) (pth (typed 3) 'anr 'anr)) (sym `(Lsyl abj_branchOf ,eqs)))))))
				`(!! opsUse c (La1i sxd_natvSet) (!! opsUse i (La1i sxd_trSet) (!! opsUse j (La1i sxd_trSet) (!! opsElim t (exp
					(Lmpd (Lsyl (!! abp_ybBranchE e r) (mpbid (Lsyl abj_posCg (Lsyl ,is anl)) anr))
						(!! opsElim e (!! eximd r (exp (iand
							(mpbid (Lsyl abl_elL (Lsyl xEq2 ,(tr (pth 'anr 'anl) `(Lsyl xEq1 ,(pth 'anr 'anr 'anl))))) (Lsyl anr anl))
							(mpbid (Lsyl abj_armOf (Lsyl ,eqs ,(up 2))) ,(pth 'anr 'anr 'anr))))))))))))))

		# -- The code

		(theorem F abj_nowRax ((N V Ls Q H M R S K class)) #"abl_now N V Ls Q H M R K /\ abl_spare x_rax R S -> abl_now N V Ls Q H M S K"
			(let ((mem `(Lsyl abj_memE ,(pth 'anl 'anr))))
				`(iand (iand (Lsyl abl_knownRax (iand (iand ,(pth 'anl 'anl 'anl) anr) (La1i (ax_mp tru (Lsyl (bi2i (!! abl_cellsEqIs y v)) (!! iald y (!! iald v (exp (La1i Lid)))))))))
						(Lsyl abl_wordsRax (iand ,(pth 'anl 'anl 'anr) anr)))
					(Lsyl abj_memI (iand ,(fst mem) (Lmpd ,(snd mem) (Lsyl abl_spareRax anr)))))))
		(theorem F abj_siteNow ((V B Ls M G J I R K S D E Q Z class)) #"abj_site V B Ls M G J I R K S D E Q Z -> abl_now (x_len V) V Ls (sx_arg1 S) G M R K"
			`(iand (iand (Lsyl (bi1i abl_knownNames) ,(site-names 'Lid)) ,(site-words 'Lid)) ,(site-mem 'Lid)))
		# a name of the bottom's at its place
		(theorem F abj_nowHas ((N V Ls Q H M R K C T U class))
			#"abl_now N V Ls Q H M R K /\ ((sx_isNat C /\ (xSet T /\ xSet U)) /\ yb_at H (natv C) T U) -> x_word U /\ abl_held (bl_place Q C) Ls R K C U"
			`(Lsyl anr (Lsyl abl_knownAt (iand ,(pth 'anl 'anl 'anl) anr))))

		(define fork "abj_fork V Ls T J U S W P Y R Q E I")
		(define (arm-of b places d) (s "((abl_onBody N X V B Ls M G " b " /\\ (abl_fits B " b " " places " " d " /\\ abl_widths " d " G)) /\\ abl_now N V Ls (sx_arg1 " places ") G M r k)"))
		(define (body-does e e-set q sizes arms ends)
			`(Lsyl (!! abl_contAt s m) (iand (Lsyl (!! abl_contBody s m i p e q z)
				(iand (iand (iand ,(pth 'anr 'anl 'anl) ,e-set) ,(pth 'anr 'anl 'anr)) (iand (iand (iand ,q ,sizes) ,ends) ,arms))) ,(pth 'anr 'anr))))
		(define (of lemma . path) `(Lsyl ,(apply pth (cons `(Lsyl ,lemma Lid) path)) anl))
		(theorem F abj_forkSpan ((V Ls T J U S W P Y R Q E I class)) (s fork " -> sx_isNat Q /\\ (natv Q = pAdd u400000 E /\\ paLT (natv Q) u10000000)") (pth 'anl 'anr 'anr))
		(theorem F abj_forkSecond ((N X V B Ls T J U S W P Y R Q E I M G D class) (r k set))
			(s fork " /\\ " (arm-of "W" "P" "D") " -> abl_does N X V E Ls " fork-second " sx_Nil r k")
			(body-does "E" `(Lsyl abl_natSet ,(of 'abj_forkEnd)) (of 'abj_forkSpan 'anl) (of 'abj_forkTypes 'anl 'anr) (of 'abj_forkArms 'anr) (of 'abj_forkSpan 'anr)))
		(theorem F abj_forkFirst ((N X V B Ls T J U S W P Y R Q E I M G D class) (r k set))
			(s fork " /\\ " (arm-of "U" "S" "D") " -> abl_does N X V " fork-middle " Ls " fork-first " sx_Nil r k")
			(body-does fork-middle `(Lsyl abl_natSet ,(of 'abj_forkEnds 'anl 'anl)) (of 'abj_forkTypes 'anr) (of 'abj_forkTypes 'anl 'anl) (of 'abj_forkArms 'anl) (of 'abj_forkEnds 'anr)))

		# -- The branch

		(define site "abj_site V B Ls M G (sx_bBranch C U W) I R K S D E Q Z")
		(define facts #"(abj_facts V B L Ls /\ sx_isBTerm (sx_bBranch C U W))")
		(define x84 "(sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))))")
		(define its-fork (s "abj_fork V Ls (bl_test S (sx_bWord C)) " x84 " U S W S (sx_arg2 Z) (sx_arg3 Z) Q E I"))
		(define its-code (s "(bl_fork (bl_test S (sx_bWord C)) Ls " x84 " (bl_total (sx_arg2 Z)) (bl_code U S (sx_arg2 Z) Ls (nat_sub Q (bl_total (sx_arg3 Z)))) (bl_code W S (sx_arg3 Z) Ls Q))"))
		(define (set p) `(Lsyl sx_indSet ,p))
		(define octet-84 `(sylc abs_byteI (La1i ,(sxb-isnat 132)) (mpbird (Lsyl word_ltCongL ,(sxb-natv 132)) (La1i ,(lt 132 256)))))
		(theorem F abj_branchArms ((V B L Ls M G I R K S D E Q Z C U W class))
			(s facts " /\\ " site " -> sx_head Z = sym_fork /\\ (sx_arg2 Z = bl_sizes U S /\\ sx_arg3 Z = bl_sizes W S)")
			(let ((typed (pth 'anl 'anr)))
				`(Lsyl abg_armsBoth (mpbid (Lsyl abg_armsEq (iand ,same ,(mp* 'abg_sizesBranch `(Lsyl sx_isBTermSized ,typed) (set typed) (set (site-regs 'anr))))) ,(site-arms 'anr)))))
		(theorem F abj_branchCode ((V B L Ls M G I R K S D E Q Z C U W class))
			(s facts " /\\ " site " -> bl_code (sx_bBranch C U W) S Z Ls Q = " its-code)
			(let ((typed (pth 'anl 'anr)))
				(mp* 'abg_codeBranch `(Lsyl sx_isBTermSized ,typed) (set typed) (set (site-regs 'anr)) (set (site-sizes 'anr)) (set (world-labels (pth 'anl 'anl))) (set (site-end 'anr)) '(Lsyl anl abj_branchArms))))
		(theorem F abj_branchFork ((V B L Ls M G I R K S D E Q Z C U W class)) (s facts " /\\ " site " -> " its-fork)
			(let ((ty `(Lsyl abj_branchTy ,(pth 'anl 'anr))) (regs (site-regs 'anr)) (world (pth 'anl 'anl)))
				`(iand (iand (iand (iand ,(pth ty 'anr 'anl) ,regs) (iand ,(pth ty 'anr 'anr) ,regs)) (iand (iand ,(world-labels world) ,(world-quads world)) (iand ,(site-end 'anr) ,(site-below 'anr))))
					(iand (iand (Lsyl anr abj_branchArms) (iand (sylc abl_testIns ,regs (Lsyl sx_isBOp_bWord ,(fst ty))) ,octet-84))
						(iand ,(site-place 'anr) (mpbid (Lsyl abl_textEq abj_branchCode) ,(site-text 'anr)))))))
		(theorem F abj_branchFits ((B C U W S D class)) #"sx_isList sxt_BBlock B /\ abl_fits B (sx_bBranch C U W) S D -> abl_fits B U S D /\ abl_fits B W S D"
			(let* ((fits '(Lsyl abj_fitsE anr)) (typed (pth fits 'anl 'anl)) (widths (pth fits 'anl 'anr)) (regs (pth fits 'anr 'anr)) (ty `(Lsyl abj_branchTy ,typed))
					(both `(Lsyl anr (Lsyl abs_ifT ,(tr (sym (mp* 'abs_fitsBranch typed '(sylc list_lenTy anl (La1i sxt_BBlockSized)) widths)) (pth fits 'anr 'anl))))) (arms `(Lsyl abs_ifT ,both)))
				`(iand (iand (iand ,(pth ty 'anr 'anl) ,widths) (iand ,(fst arms) ,regs)) (iand (iand ,(pth ty 'anr 'anr) ,widths) (iand ,(snd arms) ,regs)))))
		(define arms (s "((A = mz -> abl_onBody (x_len V) X V B Ls M G W) /\\ (~ A = mz -> abl_onBody (x_len V) X V B Ls M G U))"))
		(define go-fork '(Lsyl abj_branchFork anl))
		(define at-site (pth 'anl 'anr))
		(define go-fits `(Lsyl abj_branchFits (iand ,(pth `(Lsyl (bi1i abj_factsAre) ,(pth 'anl 'anl 'anl)) 'anr 'anl) ,(site-fits at-site))))
		(define (go-arm lemma onto fits)
			`(exp (Lsyl ,lemma (iand (Lsyl ,go-fork ,(up 2)) (iand (iand (Lmpd anr (Lsyl ,onto ,(up 2))) (iand (Lsyl ,fits ,(up 2)) (Lsyl ,(site-widths at-site) ,(up 2))))
				(Lsyl abj_nowRax (iand (Lsyl (Lsyl abj_siteNow ,at-site) ,(up 2)) ,(pth 'anl 'anr 'anl))))))))
		(theorem F abj_branchGo ((V B L Ls X M G I S D E Q Z C U W A class) (r k set))
			(s "(" facts " /\\ abj_site V B Ls M G (sx_bBranch C U W) I r k S D E Q Z) /\\ ((yb_at G (natv C) (yb_bv u1) A /\\ xSet A) /\\ " arms ") -> abl_go (x_len V) X (x_addr I) r k")
			`(Lsyl abj_siteGo (iand (iand (iand ,(pth 'anl 'anl 'anl) ,at-site) (iand (Lsyl abj_branchCode anl) (iand ,(pth go-fork 'anr 'anl 'anr 'anl) (Lsyl (Lsyl anr (Lsyl anr abj_forkIns)) ,go-fork))))
				(!! abj_doWord s
					(Lsyl abj_nowHas (iand (Lsyl abj_siteNow ,at-site) (iand (iand (Lsyl (Lsyl anl abj_branchTy) ,(pth 'anl 'anl 'anr)) (iand (La1i (xSetP (xSetN pZeroNat) (xSetN ,(nat 1)))) ,(pth 'anr 'anl 'anr))) ,(pth 'anr 'anl 'anl))))
					(Lsyl abj_forkSure (iand (iand (Lsyl ,go-fork anl) (Lsyl abj_jumpE (iand ,(sxb-natv 132) ,(pth 'anr 'anr))))
						(iand ,(go-arm 'abj_forkSecond (pth 'anr 'anr 'anl) (snd go-fits)) ,(go-arm 'abj_forkFirst (pth 'anr 'anr 'anr) (fst go-fits)))))))))
		(theorem F abj_branchOn ((V B L Ls X M G C U W A class))
			(s facts " /\\ ((yb_at G (natv C) (yb_bv u1) A /\\ xSet A) /\\ " arms ") -> abl_onBody (x_len V) X V B Ls M G (sx_bBranch C U W)")
			`(Lsyl (bi2i (!! abl_onBodyIs i r k)) (!! iald i (!! iald r (!! iald k (!! abj_siteAt s d e q z (Lsyl anl anl) (Lsyl abj_branchGo (iand (iand (Lsyl anl anl) anr) (Lsyl anr anl)))))))))
		# in G /\ (the step to c /\ the arms) /\ 1 of the arms: from its case OK, and ON, what is so there of the name's value, a number by NAT
		(define (goes-on ok nat on)
			(let ((g (pth 'anl 'anl 'anl 'anl)))
				`(exp (Lmpd (Lsyl (!! abj_bodyRun m g c q i r k) (iand (iand (Lsyl abj_silentStep (iand ,(pth 'anl 'anr 'anl) (La1i (ax_mp mEqId abp_simSilent0)))) ,(pth 'anr 'anr)) (Lsyl ,(pth 'anr ok) ,g)))
					(!! eximd q (exp (iand (Lsyl anl anr) (Lmpd (Lsyl anr anr) (eord (exp (orld anr)) (exp (orrd (Lsyl abj_branchOn
						(iand (Lsyl (Lsyl anl ,g) ,(up 2)) (iand (iand (Lsyl (Lsyl anl anr) ,(up 2)) (La1i (xSetN ,nat))) ,on))))))))))))))
		(theorem F pub abj_branchOk ((V B L Ls C U W class))
			(s facts " /\\ (abl_bodyOk (x_len V) V B L Ls U /\\ abl_bodyOk (x_len V) V B L Ls W) -> abl_bodyOk (x_len V) V B L Ls (sx_bBranch C U W)")
			`(!! abj_bodyStep m g b w q i r k
				(Lmpd (Lmpd anr (Lsyl (!! abj_branchStep w c e x i j) (iand ,(pth 'anl 'anl 'anl 'anr) (Lsyl anr anl))))
					(!! opsElim c (exp (Lmpd ,(pth 'anr 'anr) (eord
						,(goes-on 'anl (nat 1) `(iand (exp (sylc absurd (La1i ,(bkM-ne 1 0)) anr)) (a1d anr)))
						,(goes-on 'anr 'pZeroNat `(iand (a1d anr) (exp (sylc absurd anr ,same)))))))))))
))
