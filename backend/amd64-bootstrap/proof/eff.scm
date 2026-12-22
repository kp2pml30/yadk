# The ops' code on the ELF, state by state: each step from a state of the op, and the result after its last
(define-library (backend amd64-bootstrap proof eff)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-mul)
		(prefix (only (backend amd64-bootstrap proof sym) F) backend/amd64-bootstrap/proof/sym:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/eff"))
		(import-unit F backend/amd64-bootstrap/proof/sym:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		(define same '(La1i mEqId))
		(theorem F pub abp_elfStep ((N V class) (p r k u set) (bound q r2 k2 set))
			#"elf_image k N = V -> (~ x_byte V p = x_escape \/ ~ a64_at V p u1 x_syscall) -> pr (elf_state p r k) u e. elf_step N -> E. q E. r2 E. k2 (u = pr mz (elf_state q r2 k2) /\ (cpu_ins V p r k q r2 k2 /\ elf_image k2 N = V))"
			# in the context of the 3 hypotheses and a disjunct, at depth 3
			(let* ((img (λ (c) `(Lsyl ,(up 3) ,c)))
					(ne1 `(mtd ,(at 3 3) (exp (mEqTrd (opsSym (Lsyl congr_x_byte (iand ,(img 'anl) ,same))) anr))))
					(ne2 `(mtd ,(at 3 3) (exp (mpbid (Lsyl congr_a64_at (iand ,(img 'anl) (iand ,same (iand ,same ,same)))) anr))))
					(b (at 4 4))
					(k `(iand ,(fst b) (iand (mpbid (Lsyl abp_insC2 (iand (iand ,(up 4) ,same) (iand ,same ,same))) ,(fst (snd b)))
						(mEqTrd ,(snd (snd b)) ,(up 4)))))
					(keep `(!! eximd q (!! eximd r2 (!! eximd k2 (exp ,k)))))
					(case (λ (lem ne) `(exp (Lmpd (sylc (!! ,lem q r2 k2) ,ne ,(at 3 2)) ,keep)))))
				`(exp @ exp @ Lmpd ,(at 2 1) @ eord ,(case 'abp_elfOne ne1) ,(case 'abp_elfIns ne2))))
		# instantiate `A. v` at `V`, a set by HV, by P of `phi -> v = V -> D`
		(define (inst hv p) `(Lsyl (eex Lid) (Lmpd (La1i ,hv) (Lsyl exim (alimi ,p)))))
		(theorem F abp_cellC ((K G T y t v Y U V class))
			#"(y = Y /\ t = U) /\ v = V -> ((yb_at G y t v -> (pr y t e. T /\ (pNat y /\ paLT y u1000)) /\ mem_raw_loadRel K (abp_cell y) u8 v) <-> (yb_at G Y U V -> (pr Y U e. T /\ (pNat Y /\ paLT Y u1000)) /\ mem_raw_loadRel K (abp_cell Y) u8 V))"
			(proof (by congr)))
		(theorem F abp_cellOfJ ((K G T Y U V class) (y t v set))
			#"(yb_at G y t v -> (pr y t e. T /\ (pNat y /\ paLT y u1000)) /\ mem_raw_loadRel K (abp_cell y) u8 v) -> v = V -> t = U -> y = Y -> (yb_at G Y U V -> (pr Y U e. T /\ (pNat Y /\ paLT Y u1000)) /\ mem_raw_loadRel K (abp_cell Y) u8 V)"
			`(exp @ exp @ exp @ mpbid (Lsyl abp_cellC (iand (iand ,(at 3 3) ,(at 3 2)) ,(at 3 1))) ,(up 3)))
		(theorem F pub abp_cellOf ((K G T Y U V class) (hy #"xSet Y") (hu #"xSet U") (hv #"xSet V"))
			#"abp_cells K G T -> yb_at G Y U V -> (pr Y U e. T /\ (pNat Y /\ paLT Y u1000)) /\ mem_raw_loadRel K (abp_cell Y) u8 V"
			(with-dummies (y t v) (inst 'hy (inst 'hu (inst 'hv 'abp_cellOfJ)))))
		(theorem F pub abp_cellVal ((K G T Y U V X class) (hy #"xSet Y") (hu #"xSet U") (hv #"xSet V"))
			#"abp_cells K G T -> yb_at G Y U V -> mem_raw_loadRel K (abp_cell Y) u8 X -> X = V"
			'(exp @ exp @ sylc abp_loadUniq anr (Lsyl anr (sylc (abp_cellOf hy hu hv) (Lsyl anl anl) (Lsyl anr anl)))))
		(def F abp_inWin ((N Q D M C class) (dummy p r k set)) wff
			#"E. p E. r E. k (C = elf_state p r k /\ ((paLT Q p /\ paLT p (pAdd Q D)) /\ abp_mem N k M))")
		(def F abp_opElf ((N Q D M A H class) (bound e c set) (F (wff c)) (dummy p r k set)) wff
			#"(H = mz /\ E. p E. r E. k (A = elf_state p r k /\ abp_mem N k M)) /\ A. e A. c (pr A (pr e c) e. elf_step N -> e = mz /\ (abp_inWin N Q D M c \/ F))")
		(theorem F pub abp_opElfW ((N Q D M A H class) (bound e c set) (G wff) (F1 F2 (wff c)) (h #"G -> F1 -> F2"))
			#"G -> abp_opElf N Q D M A H e c F1 -> abp_opElf N Q D M A H e c F2"
			(with-dummies (p r k) '(anim2d @ !! alimd e @ !! alimd c @ imim2d @ anim2d @ orim2d h)))
		(theorem F pub abp_runCopyI ((W N Y class) (q r k z n w set) (bound p1 s1 m1 set))
			#"pNat q /\ ((abp_cGet W q /\ abp_disp W q (Tb1 u1) Y) /\ abp_cPut W (pAdd q (Tb1 (Tb1 u1)))) -> abp_regs r -> elf_image k N = W -> z = pr (elf_state q r k) mz -> foldVal z (abp_go N q (Tb0 (Tb1 (Tb1 u1)))) n w -> w = pr (elf_state q r k) mz \/ E. p1 E. s1 E. m1 ((w = pr (elf_state p1 s1 m1) mz /\ elf_image m1 N = W) /\ ((p1 = pAdd q (Tb1 (Tb1 u1)) /\ m1 = k) /\ (abp_regs s1 /\ mem_raw_loadRel k (abp_cell Y) u8 (x_reg s1 x_rax))))"
			(let* ((h (up 4)) (octs `(iand ,(fst h) (iand ,(fst (fst (snd h))) ,(snd (snd h)))))
					(run `(Lmpd ,(at 4 4) (Lmpd ,(at 4 3) (Lmpd ,(at 4 2) (Lsyl (!! abp_runCopy p1 s1 m1) ,octs)))))
					(b (at 5 5)) (h5 (up 5))
					(sg `(Lmpd ,(fst (snd (fst b))) (Lmpd ,(at 5 1) (Lmpd ,(snd (fst (snd h5))) (Lsyl abp_sGet ,(fst (fst (snd h5))))))))
					(k `(iand (iand ,(snd b) ,(snd (snd (fst b)))) ,sg))
					(keep `(sylc (!! eximd p1 (!! eximd s1 (!! eximd m1 (exp ,k)))) anl anr)))
				(with-dummies (a x d) `(exp @ exp @ exp @ exp @ Lmpd ,run @ eord (exp (Lsyl orl anr)) (exp (Lsyl orr ,keep))))))
		(theorem F abp_atC ((N W C Q D A B R K M G J T R2 K2 M2 G2 J2 T2 class))
			#"((R = R2 /\ K = K2) /\ (M = M2 /\ G = G2)) /\ (J = J2 /\ T = T2) -> ((((A = elf_state Q R K /\ B = yb_state M G J) /\ (elf_image K N = W /\ (pr J (pr T (pr Q D)) e. C /\ paLT mz D))) /\ (abp_regs R /\ (abp_cells K G T /\ abp_mem N K M))) <-> (((A = elf_state Q R2 K2 /\ B = yb_state M2 G2 J2) /\ (elf_image K2 N = W /\ (pr J2 (pr T2 (pr Q D)) e. C /\ paLT mz D))) /\ (abp_regs R2 /\ (abp_cells K2 G2 T2 /\ abp_mem N K2 M2))))"
			(proof (by congr)))
		(theorem F pub abp_atI ((N W C Q D R K M G J T class) (hr #"xSet R") (hk #"xSet K") (hm #"xSet M") (hg #"xSet G") (hj #"xSet J") (ht #"xSet T"))
			#"elf_image K N = W -> pr J (pr T (pr Q D)) e. C /\ paLT mz D -> abp_regs R -> abp_cells K G T -> abp_mem N K M -> abp_at N W C (elf_state Q R K) (yb_state M G J) Q D"
			(let* ((g0 (λ (i) `(Lsyl ,(if (= i 0) (up 4) (at 4 i)) ,(up 6))))
					(eq (λ (i) (at 6 i)))
					(eqs `(iand (iand (iand ,(eq 1) ,(eq 2)) (iand ,(eq 3) ,(eq 4))) (iand ,(eq 5) ,(eq 6))))
					(body `(iand (iand (iand ,same ,same) (iand ,(g0 0) ,(g0 1))) (iand ,(g0 2) (iand ,(g0 3) ,(g0 4))))))
				(with-dummies (r k m g j t)
					`(exp @ exp @ exp @ exp @ xPut hr @ xPut hk @ xPut hm @ xPut hg @ xPut hj @ xPut ht @
						mpbird (Lsyl abp_atC ,eqs) ,body))))
		(theorem F abp_cellsKeepJ ((K K2 G T class) (y t v set))
			#"((pNat y /\ paLT y u1000) -> mem_raw_loadRel K (abp_cell y) u8 v -> mem_raw_loadRel K2 (abp_cell y) u8 v) -> (yb_at G y t v -> (pr y t e. T /\ (pNat y /\ paLT y u1000)) /\ mem_raw_loadRel K (abp_cell y) u8 v) -> (yb_at G y t v -> (pr y t e. T /\ (pNat y /\ paLT y u1000)) /\ mem_raw_loadRel K2 (abp_cell y) u8 v)"
			(let ((c '(Lmpd anr (Lsyl anr anl))))
				`(exp @ exp @ iand ,(fst c) (Lmpd ,(snd c) (Lmpd ,(snd (fst c)) (Lsyl anl anl))))))
		(theorem F pub abp_cellsKeep ((K K2 G T class))
			#"abp_cellsEq K K2 -> abp_cells K G T -> abp_cells K2 G T"
			'(!! al2imi y @ !! alimd t @ !! al2imi v abp_cellsKeepJ))
		(theorem F abp_msC ((A B class)) #"A = B -> ms A = ms B" (proof (by congr)))
		(theorem F abp_pow1 () #"word_pow u2 u1 = u2"
			`(Teqtr (word_powSucc ,(bkM-nat 2) (pAddNat pZeroNat pZeroNat))
				(Teqtr (Tmuleq1 (Teqtr (word_powIdx (pAdd0 pZeroNat)) (word_powZero ,(bkM-nat 2))))
					(Teqtr (Tmuleq1 (abp_msC (Teqcom (pAdd0 pZeroNat)))) ,(bkM-mul 1 2)))))
		# word_pow u2 (2 n) from P, that of n
		(define (pow-double n p)
			`(Teqtr (word_powAdd ,(bkM-nat 2) ,(bkM-nat n) ,(bkM-nat n))
				(Teqtr (Tmuleq1 ,p) (Teqtr (Tmuleq2 ,p) ,(bkM-mul (expt 2 n) (expt 2 n))))))
		(theorem F pub abp_pow64 () #"pow2 u40 = word_mod64"
			(fold (λ (p n) (pow-double n p)) 'abp_pow1 '(1 2 4 8 16 32)))
		(theorem F abp_remC ((X A B S class)) #"A = B -> (paRem X A S <-> paRem X B S)" (proof (by congr)))
		(theorem F pub abp_remWrap ((X S class)) #"pNat S -> paRem X (pow2 u40) S -> a64_wrap X = S"
			'(exp @ Lsyl bkM_wrapEq @ iand anl @ Lsyl (bi1i (abp_remC abp_pow64)) anr))
		(theorem F abp_setEl ((G X U W class) (a set) (hw #"xSet W"))
			#"pr a W e. yb_set G X U <-> (a = X /\ W = U \/ ~ a = X /\ pr a W e. G)"
			'(ibii
				(Lsyl (!! eex a1 @ !! eex w1 @ mpbid (Lsyl abpD_setBC anl) anr) (!! xRelE a1 w1 xSetS hw))
				(Lsyl (!! xRelI a1 w1 xSetS hw) @ !! xPut a1 xSetS @ !! xPut w1 hw @
					iand (iand (Lsyl anr anl) anr) (mpbird (Lsyl abpD_setBC (iand (Lsyl anr anl) anr)) (Lsyl anl anl)))))
		(theorem F pub abp_cellsSet ((K G T K2 class) (x u z set))
			#"pNat x /\ paLT x u1000 -> abp_cells K G T -> abp_cellsBut K K2 x -> mem_raw_loadRel K2 (abp_cell x) u8 z -> abp_cells K2 (yb_set G x (pr u z)) (yb_set T x u)"
			(let* ((h (at 5 5)) (ey (fst h))
					(tv (λ (i) `(Lsyl ,i (xInjD xSetS xSetS xSetS xSetS ,(snd h)))))
					(in-t (λ (p) `(Lsyl (bi2i (abp_setEl xSetS)) ,p)))
					(yes `(iand (iand ,(in-t `(Lsyl orl (iand ,ey ,(tv 'anl))))
							(iand (mpbird (Lsyl bNatCong ,ey) ,(fst (up 5))) (mpbird (Lsyl word_ltCongL ,ey) ,(snd (up 5)))))
						(mpbird (Lsyl congr_mem_raw_loadRel (iand ,same (iand (Lsyl Taddeq2 (Lsyl Tmuleq2 ,ey)) (iand ,same ,(tv 'anr)))))
							,(at 5 3))))
					(ne (fst h)) (cr `(Lmpd ,(snd h) (Lsyl eal (Lsyl eal (Lsyl eal ,(at 5 1))))))
					(but `(Lsyl eal (Lsyl eal ,(at 5 2))))
					(no `(iand (iand ,(in-t `(Lsyl orr (iand ,ne ,(fst (fst cr))))) ,(snd (fst cr)))
						(Lmpd ,(snd cr) (Lmpd ,ne (Lmpd ,(snd (fst cr)) ,but))))))
				`(exp @ exp @ exp @ !! iald y @ !! iald t @ !! iald v @ exp @
					Lmpd (Lsyl (bi1i (abp_setEl (xSetP xSetS xSetS))) anr) @ eord (exp ,yes) (exp ,no))))
		(theorem F abp_letC ((P L class) (m g x f j set) (V N E V2 N2 E2 class))
			#"(V = V2 /\ N = N2) /\ E = E2 -> ((yb_op P L f g m V N E /\ ~ V = mz -> pr (yb_state m g (yb_let x f j)) (pr E (yb_state N (yb_set g x V) j)) e. yb_step P L) <-> (yb_op P L f g m V2 N2 E2 /\ ~ V2 = mz -> pr (yb_state m g (yb_let x f j)) (pr E2 (yb_state N2 (yb_set g x V2) j)) e. yb_step P L))"
			(proof (by congr)))
		(theorem F abp_mzSet () #"xSet mz" '(ax_mp pZeroNat (!! eximi a anr)))
		# `let` steps with no event, memory kept and the value `V`
		(define (let-inst h eqs) (inst h `(exp @ mpbid (Lsyl abp_letC ,eqs) anl)))
		(define id '(La1i mEqId))
		(theorem F abp_ybLet0 ((P L class) (bound m g x f j n v set))
			#"yb_op P L f g m v n mz /\ ~ v = mz -> pr (yb_state m g (yb_let x f j)) (pr mz (yb_state n (yb_set g x v) j)) e. yb_step P L"
			`(ax_mp (!! ax_gen e abp_ybLet) ,(let-inst 'abp_mzSet `(iand (iand ,id ,id) anr))))
		(theorem F abp_ybLet1 ((P L class) (bound m g x f j v set))
			#"yb_op P L f g m v m mz /\ ~ v = mz -> pr (yb_state m g (yb_let x f j)) (pr mz (yb_state m (yb_set g x v) j)) e. yb_step P L"
			`(ax_mp (!! ax_gen n abp_ybLet0) ,(let-inst 'xSetS `(iand (iand ,id anr) ,id))))
		(theorem F abp_ybLetV ((P L class) (V class) (bound m g x f j set) (hv #"xSet V"))
			#"yb_op P L f g m V m mz /\ ~ V = mz -> pr (yb_state m g (yb_let x f j)) (pr mz (yb_state m (yb_set g x V) j)) e. yb_step P L"
			`(ax_mp (!! ax_gen v abp_ybLet1) ,(let-inst 'hv `(iand (iand anr ,id) ,id))))
		(theorem F pub abp_letOut ((P L N W C class) (bound m g x f j set) (r2 k2 k t q d v s set))
			#"(yb_op P L f g m (pr v s) m mz /\ (pNat x /\ paLT x u1000)) /\ (pr j (pr (yb_set t x v) (pr q d)) e. C /\ paLT mz d) -> ((abp_regs r2 /\ elf_image k2 N = W) /\ (abp_mem N k2 m /\ (abp_cellsBut k k2 x /\ mem_raw_loadRel k2 (abp_cell x) u8 s))) -> abp_cells k g t -> pr (yb_state m g (yb_let x f j)) (pr mz (yb_state m (yb_set g x (pr v s)) j)) e. yb_step P L /\ abp_at N W C (elf_state q r2 k2) (yb_state m (yb_set g x (pr v s)) j) q d"
			(let* ((h (up 2)) (e (at 2 1)) (c (at 2 2)) (vs '(xSetP xSetS xSetS))
					(step `(Lsyl (abp_ybLetV ,vs) (iand ,(fst (fst h)) (La1i (xPairNe xSetS)))))
					(cells `(Lmpd ,(snd (snd (snd e))) (Lmpd ,(fst (snd (snd e))) (Lmpd ,c (Lsyl abp_cellsSet ,(snd (fst h)))))))
					(at `(Lmpd ,(fst (snd e)) (Lmpd ,cells (Lmpd ,(fst (fst e)) (Lmpd ,(snd h)
						(Lsyl (abp_atI xSetS xSetS xSetS (abp_setSet xSetS (xSetP xSetS ,vs)) xSetS (abp_setSet xSetS ,vs)) ,(snd (fst e)))))))))
				`(exp @ exp @ iand ,step ,at)))))
