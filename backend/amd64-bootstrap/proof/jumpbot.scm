# The bottom side of the jump sites: the bottom's lack of a step, its steps from a jump, and the state that the moves reach
(define-library (backend amd64-bootstrap proof jumpbot)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core tactic) tac-orelse)
		(prefix (only (backend amd64-bootstrap proof moves) F) backend/amd64-bootstrap/proof/moves:)
		(prefix (only (backend amd64-bootstrap proof sitebi) F) backend/amd64-bootstrap/proof/sitebi:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/jumpbot"))
		(import-unit F backend/amd64-bootstrap/proof/moves:F)
		(import-unit F backend/amd64-bootstrap/proof/sitebi:F)
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		# instantiate `A. k` at `K`, a set by HK, by P of `phi -> k = K -> D`
		(define (inst hk p) `(Lsyl (eex Lid) (Lmpd (La1i ,hk) (Lsyl exim (alimi ,p)))))
		# CTX -> Q from PATH of CTX -> E. VS M and K of CTX /\ M -> Q, VS not in CTX or Q
		(define (drop path vs k) `(Lmpd ,path (Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs))))
		(define hyp-b "(abp_regs r /\\ (abp_cells k g t /\\ abp_mem N k m))")
		(theorem F pub abp_siteStuck ((P L N W C A Q D class) (m g k set) (bound u set))
			#"~ E. u pr (yb_state m g k) u e. yb_step P L -> abp_siteOk P L N W C A (yb_state m g k) Q D"
			(let* ((hy 'anr) (st 'anl)
					(beq0 `(sylc (!! abp_letNoStep e u) ,st ,(snd (fst hy))))
					(ne `(mpbird (noteqd (Lsyl Teqeq1 ,beq0)) (La1i (xPairNe xSetS))))
					(none `(iand ,ne (mtd ,st (Lsyl abp_letStepC ,beq0)))))
				`(!! iald a (!! iald h (!! iald b (exp (orld ,none)))))))
		(define (jump-e lem names concl)
			`(exp ,(drop '(Lsyl abpD_stepE anr) '(e r)
				`(Lmpd (Lsyl ,lem (iand ,(fst (up 1)) ,(snd 'anr)))
					,(foldr (λ (x k) `(!! eximd ,x ,k)) `(exp ,concl) names)))))
		(define tq `(mEqTrd ,(fst (snd (up 1))) (Lsyl congr_pr (iand ,(fst 'anr) ,(snd (fst (snd 'anr)))))))
		(theorem F abp_jbJ ((P L class) (m g k b a t set) (bound j set))
			#"k = yb_jump b a -> pr (yb_state m g k) t e. yb_step P L -> E. j (t = pr mz (yb_state m (yb_args g a) j) /\ (yb_argsOk g a /\ pr b (pr (yb_types (yb_args g a)) j) e. P))"
			(jump-e 'abpD_jumpE '(j) `(iand ,tq (iand ,(fst (fst (snd 'anr))) ,(snd (snd 'anr))))))
		(theorem F pub abp_ybJumpE ((P L class) (m g b a t set) (bound j set))
			#"pr (yb_state m g (yb_jump b a)) t e. yb_step P L -> E. j (t = pr mz (yb_state m (yb_args g a) j) /\ (yb_argsOk g a /\ pr b (pr (yb_types (yb_args g a)) j) e. P))"
			`(ax_mp (!! ax_gen k abp_jbJ)
				,(inst '(xSetP (xSetN (gd0 (gd0 (gd0 (gd1 pZeroNat))))) (xSetP xSetS xSetS))
					'(exp @ Lmpd (La1i mEqId) @ mpbid (Lsyl abp_letKC anr) anl))))
		(theorem F abp_jbI ((P L class) (m g k c a t set) (bound j w set))
			#"k = yb_jumpInd c a -> pr (yb_state m g k) t e. yb_step P L -> E. j E. w (t = pr mz (yb_state m (yb_args g a) j) /\ (yb_argsOk g a /\ (yb_at g c (yb_code (yb_types (yb_args g a))) w /\ yb_blockAt P L (yb_types (yb_args g a)) w j)))"
			(jump-e 'abpD_jumpIndE '(j w) `(iand ,tq (iand ,(fst (fst (snd 'anr))) ,(snd (snd 'anr))))))
		(theorem F pub abp_ybJumpIndE ((P L class) (m g c a t set) (bound j w set))
			#"pr (yb_state m g (yb_jumpInd c a)) t e. yb_step P L -> E. j E. w (t = pr mz (yb_state m (yb_args g a) j) /\ (yb_argsOk g a /\ (yb_at g c (yb_code (yb_types (yb_args g a))) w /\ yb_blockAt P L (yb_types (yb_args g a)) w j)))"
			`(ax_mp (!! ax_gen k abp_jbI)
				,(inst '(xSetP (xSetN (gd1 (gd0 (gd0 (gd1 pZeroNat))))) (xSetP xSetS xSetS))
					'(exp @ Lmpd (La1i mEqId) @ mpbid (Lsyl abp_letKC anr) anl))))
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define same '(La1i mEqId))
		(define (exps n e) (if (= n 0) e `(exp ,(exps (- n 1) e))))
		(theorem F abp_jbRegC ((S R J J2 class)) #"J = J2 -> (x_reg S J = x_reg R J <-> x_reg S J2 = x_reg R J2)" (proof (by congr)))
		(def F local abp_jbRegEq ((s r class) (dummy j set)) wff #"A. j x_reg s j = x_reg r j")
		(def F local abp_jbPos ((A class) (dummy p q set)) wff #"A. p A. q (pr p q e. A -> pNat p)")
		(theorem F abp_jbRegAt ((J class) (s r set) (hj #"xSet J")) #"abp_jbRegEq s r -> x_reg s J = x_reg r J"
			`(!! opsUse a (La1i hj) (mpbid (Lsyl abp_jbRegC anr) (Lsyl (!! eal a) anl))))
		# the registers after the moves are the registers before them
		(theorem F abp_jbReg ((s r set)) #"abp_jbRegEq s r -> abp_regs r -> abp_regs s"
			`(exp (iand (mEqTrd (Lsyl (abp_jbRegAt (xSetN (gd1 (gd1 pZeroNat)))) anl) ,(fst 'anr))
				(mEqTrd (Lsyl (abp_jbRegAt (xSetN (gd0 (gd0 (gd1 pZeroNat))))) anl) ,(snd 'anr)))))
		# the memory kept keeps the memory of the bottom
		(theorem F abp_jbMem ((N W K X M class)) #"abp_mvKeep N W K X -> abp_mem N K M -> abp_mem N X M"
			(let* ((keep (up 3)) (fcond (snd (snd keep))) (b (at 3 3)) (psi (at 3 2))
					(pair `(Lmpd ,b ,psi))
					(cond `(Lsyl dne (Lsyl (con3 orr) ,(snd pair))))
					(inst `(Lsyl (!! eal o1) (Lsyl (!! eal i1) ,fcond)))
					(bx `(mpbird (Lmpd ,cond ,inst) ,(fst pair))))
				(with-dummies (p1 p2 p3) `(exp (iand ,(fst (snd 'anl))
					(Lmpd ,(snd 'anr) (!! alimd i1 (!! alimd o1 (exp (exp (iand ,bx ,(snd pair))))))))))))
		(theorem F abp_jbNatC ((A B class)) #"A = B -> (pNat A <-> pNat B)" (proof (by congr)))
		(theorem F abp_jbLtL ((A B C class)) #"A = B -> (paLT A C <-> paLT B C)" (proof (by congr)))
		(theorem F abp_jbPrC ((A B X Y class)) #"A = B -> (pr A X e. Y <-> pr B X e. Y)" (proof (by congr)))
		(theorem F abp_jbLdC ((K A B V class)) #"A = B -> (mem_raw_loadRel K (abp_cell A) u8 V <-> mem_raw_loadRel K (abp_cell B) u8 V)" (proof (by congr)))
		(theorem F abp_jbCong ((A G class) (i y x w t v set))
			#"(i = y /\ w = pr t v) -> ((pr i x e. A /\ pr x w e. G) <-> (pr y x e. A /\ pr x (pr t v) e. G))" (proof (by congr)))
		(theorem F abp_jbAtC ((G a b c a2 b2 c2 class)) #"(a = a2 /\ b = b2) /\ c = c2 -> (yb_at G a b c <-> yb_at G a2 b2 c2)" (proof (by congr)))
		# the predecessor of a natural successor is a natural
		(theorem F abp_jbMsNat ((bound x n i set)) #"pNat (ms x) -> pNat x"
			(let ((zs `(!! iald i @ bitrd (La1i (bicom mMember)) @ bitrd (Lsyl (!! eal i) ,(snd 'anr)) (La1i mSuccBit))))
				`(!! opsUseNat n Lid @ Lsyl indNatCv (sylc finitePred ,zs ,(fst 'anr)))))
		(theorem F abp_jbLt ((k n class)) #"pNat k -> paLT k n -> paLT n u1000 -> paLT (ms k) u1000"
			(let ((disj `(Lmpd ,(at 2 1) (Lsyl ordSuccBound ,(up 2))))
					(c1 `(mpbird (Lsyl abp_jbLtL ,(at 3 3)) ,(at 3 2)))
					(c2 `(Lmpd ,(at 3 2) (Lmpd ,(at 3 3) (Lsyl ordTrans (Lsyl pSuccNat ,(up 3)))))))
				`(exp (exp (Lmpd ,disj (eord (exp ,c1) (exp ,c2)))))))
		(theorem F abp_jbAll ((A G class) (i y w t v set) (bound z set))
			#"(i = y /\ w = pr t v) -> A. z (pr i z e. A /\ pr z w e. G -> pr y z e. A /\ pr z (pr t v) e. G)"
			'(!! iald z (bi1d (Lsyl abp_jbCong Lid))))
		# a name of the arguments' environment is that of a position, whose argument has the value
		(theorem F abp_jbArgsE ((A g class) (y t v set) (bound x0 set))
			#"yb_at (yb_args g A) y t v -> E. x0 (pr y x0 e. A /\ pr x0 (pr t v) e. g)"
			(drop '(!! xRelE i1 w1 xSetS (xSetP xSetS xSetS)) '(i1 w1)
				`(Lmpd ,(snd 'anr) (Lsyl exim (Lsyl abp_jbAll ,(fst 'anr))))))
		# the cells of the arguments' environment, from the cells and the moves
		(theorem F abp_jbCells ((N W Q A n class) (r k s x g t set))
			#"abp_mvEnd N W A r k s x -> abp_cells k g t -> abp_kArgs W Q A n -> abp_jbPos A -> abp_cells x (yb_args g A) (yb_types (yb_args g A))"
			(let* ((path1 `(Lsyl abp_jbArgsE ,(at 4 4)))
					(path3 `(Lmpd ,(fst (at 5 5)) (Lsyl (!! eal x0) (Lsyl (!! eal y1) ,(fst (snd (at 5 2)))))))
					(yeq (fst (at 6 6))) (lt0 (snd (at 6 6)))
					(pyA (fst (at 6 5))) (ygx (snd (at 6 5)))
					(ynat `(Lmpd ,pyA (Lsyl (!! eal x0) (Lsyl (!! eal y1) ,(at 6 3)))))
					(k0nat `(Lsyl (!! abp_jbMsNat k0 n9 i9) (mpbid (Lsyl abp_jbNatC ,yeq) ,ynat)))
					(nlt (snd (fst (at 6 2))))
					(lt `(mpbird (Lsyl abp_jbLtL ,yeq) (Lmpd ,nlt (Lmpd ,lt0 (Lsyl abp_jbLt ,k0nat)))))
					(cres `(Lmpd ,ygx (Lsyl (!! eal v1) (Lsyl (!! eal t1) (Lsyl (!! eal x0) ,(at 6 1))))))
					(inst1 `(Lsyl (!! eal v1) (Lsyl (!! eal x0) (Lsyl (!! eal k0) ,(snd (snd (up 6)))))))
					(arg1 `(iand ,k0nat (mpbid (Lsyl abp_jbPrC ,yeq) ,pyA)))
					(ld `(Lmpd ,(snd cres) (Lmpd ,(snd (fst cres)) (Lmpd ,arg1 ,inst1))))
					(ldy `(mpbird (Lsyl abp_jbLdC ,yeq) ,ld))
					(relT `(Lsyl (xRelI xSetS xSetS)
						(!! xPut i2 xSetS (!! xPut t2 xSetS (iand (iand ,(at 8 7) ,(at 8 8))
							(!! xPut x2 xSetS (mpbid (Lsyl abp_jbAtC (iand (iand (opsSym ,(at 9 7)) (opsSym ,(at 9 8))) (opsSym ,(at 9 9)))) ,(at 9 4))))))))
					(k3 `(iand (iand ,relT (iand ,ynat ,lt)) ,ldy))
					(k2 (drop path3 '(k0) k3)))
				(with-dummies (xd d1 d2 d3 d4 d5) (exps 3 `(!! iald y1 (!! iald t1 (!! iald v1 (exp ,(drop path1 '(x0) k2)))))))))
		# the ELF at the code of the target with the state `u` of the bottom
		(theorem F abp_jbFin ((N W C Q D G T class) (r k m j u set) (hg #"xSet G") (ht #"xSet T"))
			#"elf_image k N = W -> pr j (pr T (pr Q D)) e. C /\ paLT mz D -> abp_regs r -> abp_cells k G T -> abp_mem N k m -> u = yb_state m G j -> abp_at N W C (elf_state Q r k) u Q D"
			(exps 5 `(mpbid (Lsyl abp_letAtC (iand (iand ,same (opsSym ,(at 5 5))) (iand ,same ,same)))
				(Lmpd ,(at 5 4) (Lmpd ,(at 5 3) (Lmpd ,(at 5 2) (Lmpd ,(at 5 1) (Lsyl (abp_atI xSetS xSetS xSetS hg xSetS ht) ,(up 5)))))))))
		(define (dummies n) (map (λ (i) (string->symbol (string-append "q" (number->string i)))) (iota 1 1 (+ n 1))))
		# PRE with as many fresh names as the unfolded definitions leave
		(define (named pre) (fold (λ (t n) (tac-orelse t (with-dummies ,(dummies n) pre))) (with-dummies ,(dummies 0) pre) (iota 1 1 20)))
		(theorem F abp_jbMvR ((N W A class) (r k s x set)) #"abp_mvEnd N W A r k s x -> abp_jbRegEq s r"
			(named 'anl))
		(theorem F abp_jbMvK ((N W A class) (r k s x set)) #"abp_mvEnd N W A r k s x -> abp_mvKeep N W k x"
			(named '(Lsyl anl anr)))
		(theorem F abp_jbKeepI ((N W K X class)) #"abp_mvKeep N W K X -> elf_image X N = W"
			(named 'anl))
		(theorem F pub abp_jumpAt ((N W C A Q n B D class) (r k s x m g t j u set) (bound i y set)
				(hg #"xSet (yb_args g A)") (ht #"xSet (yb_types (yb_args g A))"))
			#"abp_mvEnd N W A r k s x -> (abp_regs r /\ (abp_cells k g t /\ abp_mem N k m)) -> abp_kArgs W Q A n -> (A. i A. y (pr i y e. A -> pNat i)) -> u = yb_state m (yb_args g A) j -> pr j (pr (yb_types (yb_args g A)) (pr B D)) e. C /\ paLT mz D -> abp_at N W C (elf_state B s x) u B D"
			(let* ((h1 (up 5)) (h2 (at 5 1))
					(cells `(Lmpd ,(at 5 3) (Lmpd ,(at 5 2) (Lmpd ,(fst (snd h2)) (Lsyl abp_jbCells ,h1)))))
					(keep `(Lsyl abp_jbMvK ,h1))
					(regs `(Lmpd ,(fst h2) (Lsyl abp_jbReg (Lsyl abp_jbMvR ,h1))))
					(mem `(Lmpd ,(snd (snd h2)) (Lsyl abp_jbMem ,keep)))
					(image `(Lsyl abp_jbKeepI ,keep))
					(ati `(Lmpd ,(at 5 4) (Lmpd ,mem (Lmpd ,cells (Lmpd ,regs (Lmpd ,(at 5 5) (Lsyl (abp_jbFin hg ht) ,image))))))))
				(named (exps 5 ati))))
	))
