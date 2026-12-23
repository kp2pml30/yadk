# The operands of an op, wherever their names are: in a register, in the name's cell, or known
(define-library (backend amd64-baseline proof operand)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(only (backend amd64-baseline proof doesconst) branch down)
		(prefix (only (backend amd64-baseline proof immop) F) backend/amd64-baseline/proof/immop:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/operand"))
		(import-unit F backend/amd64-baseline/proof/immop:F)
		(define same '(La1i mEqId))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (is k) `(La1i ,(sxb-isnat k)))

		(def F abl_home ((D class)) wff #"abl_num D /\ ((~ natv D = mz /\ ~ natv D = u1) /\ (~ natv D = cpu_rsp /\ ~ natv D = cpu_r12))")
		(def F abl_held ((P L R K Y U class) (dummy d set)) wff
			#"(E. d (P = sx_pReg d /\ (abl_home d /\ x_reg R (natv d) = U)) \/ P = sx_pCell /\ (abl_cellNo Y /\ mem_raw_loadRel K (abp_cell (natv Y)) u8 U)) \/ (E. d (P = sx_pConst d /\ (sx_isNat d /\ natv d = U)) \/ E. d (P = sx_pLab d /\ (abl_fourI L (sx_iLab d) U /\ paLT U u80000000)))")

		# from P: G -> held, the 4 places in the context G /\ what is there, its first part the equation of the place
		(define (some-d body) `(Lcom12 (!! eex d (Lcom12 (exp ,body)))))
		(define (places p reg cell const lab)
			`(Lmpd ,p (eord (eord ,(some-d reg) (exp ,cell)) (eord ,(some-d const) ,(some-d lab)))))
		(define head-is (tr '(Lsyl sx_headEq (Lsyl anl anr)) '(La1i sx_headNode)))
		(define arg-is (tr '(Lsyl sxx_arg1Eq (Lsyl anl anr)) '(La1i sx_arg1Node)))
		(define (head-not a b) `(mtbird (Lsyl Teqeq1 ,head-is) (La1i ,(sx-sym-ne a b))))
		# the branch of the place C in a function that asks for the places in this order, as far as LAST
		(define order '(pReg pCell pConst pLab))
		(define (chosen c last)
			(let loop ((os order) (acc #f))
				(cond
					((eq? (car os) c) (let ((t `(Lsyl ws_ifT ,head-is))) (if (eq? c 'pLab) acc (if acc (tr acc t) t))))
					(else (let* ((f `(Lsyl ws_ifF ,(head-not c (car os)))) (acc (if acc (tr acc f) f))) (if (eq? (car os) last) acc (loop (cdr os) acc)))))))

		(theorem F abl_homeCg ((D C class)) #"D = C -> (abl_home D <-> abl_home C)" '(:steps (by congr)))
		(theorem F abl_regNo ((R D C class)) #"D = C -> x_reg R (natv D) = x_reg R (natv C)" '(:steps (by congr)))
		(theorem F pub abl_heldReg ((P L R K Y U class))
			#"abl_held P L R K Y U /\ sx_head P = sym_pReg -> abl_home (sx_arg1 P) /\ x_reg R (natv (sx_arg1 P)) = U"
			(let ((no (λ (c) `(sylc absurd ,(head-not c 'pReg) ,(pth 'anl 'anr)))))
				(places 'anl
					`(iand (mpbird (Lsyl abl_homeCg ,arg-is) ,(pth 'anr 'anr 'anl)) ,(tr `(Lsyl abl_regNo ,arg-is) (pth 'anr 'anr 'anr)))
					(no 'pCell) (no 'pConst) (no 'pLab))))

		(def F abl_others ((J R S class) (dummy i set)) wff #"A. i (~ i = J -> x_reg S i = x_reg R i) /\ (pNat (x_reg R x_rax) -> pNat (x_reg S x_rax))")
		(theorem F pub abl_doOpMov ((G wff) (N X V E L T Q R Y J U class) (r k set) (bound s set)
				(hr #"G -> abl_num R /\ (x_word U /\ abl_held (bl_place Q Y) L r k Y U)")
				(hx #"G /\ x_movEffect r s (natv R) U -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_mov Q R Y J) r k"
			(let* ((h (λ path `(Lsyl (Lsyl ,(apply pth path) hr) anl))) (num (h 'anl)) (word (h 'anr 'anl))
					(code (λ (eq do) `(mpbird (Lsyl abl_doesOf ,eq) ,do)))
					(then (λ (e) `(Lsyl hx (iand (Lsyl anl anl) (mpbid ,(cg 'congr_x_movEffect same same same `(Lsyl ,e anl)) anr))))))
				(places '(Lsyl anr (Lsyl anr hr))
					(code (tr (chosen 'pReg 'pReg) (mp* 'bl_rrEq same same arg-is same))
						`(!! abl_doMov s (iand ,num (Lsyl anl ,(pth 'anr 'anr 'anl))) ,(then (pth 'anr 'anr 'anr))))
					(code (chosen 'pCell 'pConst)
						`(!! abl_doGet s (iand ,num ,(pth 'anr 'anr 'anl)) (iand (Lsyl abl_natSet (Lsyl anl ,word)) ,(pth 'anr 'anr 'anr)) ,down))
					(code (tr (chosen 'pConst 'pConst) (mp* 'bl_constEq same arg-is same))
						`(!! abl_doConst s (iand ,num (iand ,(pth 'anr 'anr 'anl) (mpbird (Lsyl word_ltCongL ,(pth 'anr 'anr 'anr)) (Lsyl anr ,word)))) ,(then (pth 'anr 'anr 'anr))))
					(code (tr (chosen 'pLab 'pConst) (mp* 'bl_lowEq same `(Lsyl sx_iLab_eq ,arg-is) same))
						`(!! abl_doLow s (iand ,num ,(pth 'anr 'anr 'anl)) ,down)))))

		(theorem F abl_othersSame ((J R S class)) #"S = R -> abl_others J R S"
			`(iand (!! iald i (exp (Lsyl congr_x_reg (iand anl ,same)))) (exp (mpbird (Lsyl bNatCong (Lsyl congr_x_reg (iand anl ,same))) anr))))
		(theorem F abl_othersOf ((J I R S V class)) #"(x_movEffect R S I V /\ I = J) /\ pNat V -> abl_others J R S"
			`(iand (mpbid (!! aleqd i (imeq1d (noteqd (Lsyl Teqeq2 (Lsyl anr anl))))) ,(pth 'anl 'anl 'anr))
				(exp (casesda
					(mpbird (Lsyl bNatCong ,(tr `(Lsyl congr_x_reg (iand ,same anr)) `(Lsyl abl_movHas ,(pth 'anl 'anl 'anl 'anl)))) ,(pth 'anl 'anl 'anr))
					(mpbird (Lsyl bNatCong (Lsyl abl_movKeep (iand ,(pth 'anl 'anl 'anl 'anl) (iand (La1i pZeroNat) anr)))) ,(pth 'anl 'anr))))))
		(theorem F abl_doesReg ((N X V E L T J R S K class)) #"S = R -> (abl_does N X V E L T J S K <-> abl_does N X V E L T J R K)" '(:steps (by congr)))
		(theorem F abl_numOf ((D C class)) #"D = C -> (abl_num D <-> abl_num C)" '(:steps (by congr)))
		(theorem F pub abl_doOpLoad ((G wff) (N X V E L T Q D Y J U class) (r k set) (bound s set)
				(hr #"G -> abl_num D /\ (x_word U /\ abl_held (bl_place Q Y) L r k Y U)")
				(hx #"G /\ (abl_others (natv D) r s /\ (abl_num (bl_reg Q Y D) /\ x_reg s (natv (bl_reg Q Y D)) = U)) -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_load Q Y D J) r k"
			(let* ((held `(Lsyl abl_heldReg (iand (Lsyl (Lsyl anr (Lsyl anr hr)) ,(up 2)) (Lsyl anr anl)))) (is-arg '(Lsyl ws_ifT (Lsyl anr anl))) (is-d '(Lsyl ws_ifF (Lsyl anr anl))))
				`(casesd
					,(branch 'ws_ifT self `(!! opsUse s (La1i xSetS) (mpbid (Lsyl abl_doesReg anr) (Lsyl hx (iand ,(up 2) (iand (Lsyl abl_othersSame anr)
						(iand (mpbird (Lsyl abl_numOf ,is-arg) (Lsyl anl ,(fst held)))
							,(tr `(Lsyl abl_regNo ,is-arg) '(Lsyl congr_x_reg (iand anr (La1i mEqId))) (snd held)))))))))
					,(branch 'ws_ifF self `(!! abl_doOpMov s (Lsyl hr anl) (Lsyl hx (iand ,(up 2) (iand (Lsyl abl_othersOf (iand (iand anr ,same) (Lsyl (Lsyl anl ,(pth 'anr 'anl)) (Lsyl hr ,(up 2)))))
						(iand (mpbird (Lsyl abl_numOf ,is-d) (Lsyl (Lsyl anl hr) ,(up 2))) ,(tr `(Lsyl abl_regNo ,is-d) '(Lsyl abl_movHas anr)))))))))))

		(theorem F abl_numOne () #"abl_num (sx_B1 sx_Z)"
			`(iani ,(sxb-isnat 1) (ax_mp tru (mpbird (Lsyl word_ltCongL ,(sxb-natv 1)) (La1i ,(lt 1 16))))))
		(theorem F abl_groupQuad ((G O class)) #"abl_group G O -> abl_quad O"
			'(eori (eori (Lsyl orl (Lsyl orr anr)) (eori (Lsyl orr (Lsyl orr (Lsyl orr (Lsyl orl anr)))) (Lsyl orr (Lsyl orr (Lsyl orl anr)))))
				(eori (Lsyl orr (Lsyl orl anr)) (Lsyl orr (Lsyl orr (Lsyl orr (Lsyl orr anr)))))))
		(theorem F pub abl_doOpAlu ((G wff) (N X V E L T Q O M R Y J U class) (r k set) (bound t s s3 set)
				(hr #"G -> (((abl_num M /\ nat_lt M (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))) = sx_True) /\ (sx_isNat O /\ abl_group (natv M) (natv O))) /\ abl_num R) /\ (x_word U /\ abl_held (bl_place Q Y) L r k Y U)")
				(hs #"G /\ abl_others u1 r t -> E. s3 cpu_quadOp t s3 (natv O) (natv R) U")
				(hx #"G /\ (abl_others u1 r t /\ cpu_quadOp t s (natv O) (natv R) U) -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_alu Q O M R Y J) r k"
			(let* (# D hypotheses over G
					(h (λ (d . path) `(Lsyl (Lsyl ,(apply pth path) hr) ,(up d))))
					(quad (λ (d) `(iand ,(h d 'anl 'anl 'anr 'anl) (Lsyl abl_groupQuad ,(h d 'anl 'anl 'anr 'anr)))))
					(code (λ (eq do) `(mpbird (Lsyl abl_doesOf ,eq) ,do)))
					# with t = r the last of D hypotheses
					(start (λ (do) `(!! opsUse t (La1i xSetS) (mpbid (Lsyl abl_doesReg anr) ,do))))
					(kept (λ (d) `(Lsyl abl_othersSame (Lsyl anr ,(up d)))))
					# the operand is U by E, over the D hypotheses, of which the first tells that rcx alone has changed: KEPT
					(has (λ (d kept e) `(mpbird (!! exeqd s3 ,(cg 'congr_cpu_quadOp same same same same e)) (Lsyl hs (iand ,(up d) ,kept)))))
					(then (λ (d kept e) `(Lsyl hx (iand ,(up (+ d 1)) (iand ,kept (mpbid ,(cg 'congr_cpu_quadOp same same same same `(Lsyl ,e anl)) anr))))))
					(imm (λ (d four low) `(!! abl_doImm s s3 (iand ,(h d 'anl) (iand ,four ,low))))))
				(places '(Lsyl anr (Lsyl anr hr))
					(code (tr (chosen 'pReg 'pReg) (mp* 'bl_rrEq same same arg-is same))
						(start (let ((e (tr '(Lsyl congr_x_reg (iand anr (La1i mEqId))) (pth 'anl 'anr 'anr 'anr))))
							`(!! abl_doRR s s3 (iand ,(quad 2) (iand ,(h 2 'anl 'anr) (Lsyl anl ,(pth 'anl 'anr 'anr 'anl)))) ,(has 2 (kept 0) e) ,(then 2 (kept 1) e)))))
					(code (chosen 'pCell 'pConst)
						(start `(!! abl_doLoad s s3 (iand ,(quad 2) (iand ,(h 2 'anl 'anr) ,(pth 'anl 'anr 'anr 'anl)))
							(iand (Lsyl abl_natSet (Lsyl anl ,(h 2 'anr 'anl))) ,(pth 'anl 'anr 'anr 'anr)) ,(has 2 (kept 0) same) ,(then 2 (kept 1) same))))
					`(mpbird (Lsyl abl_doesOf ,(chosen 'pConst 'pConst)) (casesd
						,(branch 'ws_ifT (λ (p) (tr p (mp* 'bl_riEq same same `(Lsyl sx_iQuad_eq (Lsyl ,arg-is anl)) same)))
							(start (let* ((n-is (pth 'anl 'anl 'anr 'anr 'anr)) (nat-d (pth 'anl 'anl 'anr 'anr 'anl))
										(low `(mpbid (Lsyl ordLtCongR ,(sxb-natv #x80000000)) (mpbid (sylc sxa_ltV ,nat-d ,(is #x80000000))
											,(tr `(sylc nat_ltEq ,(sym `(Lsyl ,arg-is ,(up 2))) ,same) '(Lsyl anr anl))))))
								`(!! abl_doImm s s3 (iand ,(h 3 'anl) (iand (Lsyl abl_fourQuad (iand ,nat-d ,(mp* 'ordTrans `(Lsyl natvNat ,nat-d) low `(La1i ,(lt #x80000000 #x100000000))))) ,low))
									,(has 3 (kept 0) n-is) ,(then 3 (kept 1) n-is)))))
						,(branch 'ws_ifF (λ (p) (tr p (mp* 'bl_constEq same `(Lsyl ,arg-is anl) same)))
							(let* ((n-is (λ (d) `(Lsyl ,(pth 'anl 'anr 'anr 'anr) ,(up d)))) (t-rcx (λ (d) `(Lsyl ,(tr '(Lsyl abl_movHas anr) (n-is 1)) ,(up d))))
									(kept (λ (d) `(Lsyl abl_othersOf (Lsyl (iand (iand anr ,(sxb-natv 1)) (Lsyl natvNat ,(pth 'anl 'anl 'anr 'anr 'anl))) ,(up d))))))
								`(!! abl_doConst t
									(iand (La1i abl_numOne) (iand ,(pth 'anl 'anr 'anr 'anl) (mpbird (Lsyl word_ltCongL ,(n-is 0)) (Lsyl anr ,(h 2 'anr 'anl)))))
									(!! abl_doRR s s3 (iand ,(quad 3) (iand ,(h 3 'anl 'anr) (La1i abl_numOne))) ,(has 3 (kept 0) (t-rcx 0)) ,(then 3 (kept 1) (t-rcx 0))))))))
					(code (tr (chosen 'pLab 'pConst) (mp* 'bl_riEq same same `(Lsyl sx_iLab_eq ,arg-is) same))
						(start `(!! abl_doImm s s3 (iand ,(h 2 'anl) ,(pth 'anl 'anr 'anr)) ,(has 2 (kept 0) same) ,(then 2 (kept 1) same)))))))

		(theorem F pub abl_doSpill ((G wff) (N X V E L T Q D Y J class) (r k set) (bound m set)
				(hr #"G /\ bl_holds Q D Y = sx_True -> (abl_num D /\ x_word (x_reg r (natv D))) /\ abl_cellNo Y")
				(h1 #"G /\ (bl_holds Q D Y = sx_True /\ mem_raw_storeRel k (abp_cell (natv Y)) u8 (x_reg r (natv D)) m) -> abl_does N X V E L T J r m")
				(h0 #"G /\ ~ bl_holds Q D Y = sx_True -> abl_does N X V E L T J r k"))
			#"G -> abl_does N X V E L T (bl_spill Q D Y J) r k"
			`(casesd ,(branch 'ws_ifT self `(!! abl_doStore m hr (Lsyl h1 (iand ,(up 2) (iand (Lsyl anr anl) anr))))) ,(branch 'ws_ifF self 'h0)))))
