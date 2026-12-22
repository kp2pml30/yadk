# The steps of the instructions of the ops on what the code keeps: rbx at the cells, rsp, the cells, the values
(define-library (backend amd64-bootstrap proof sym)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-ne bkM-add)
		(prefix (only (backend amd64-bootstrap proof code) F) backend/amd64-bootstrap/proof/code:)
		(prefix (only (backend amd64-bootstrap proof mem) F) backend/amd64-bootstrap/proof/mem:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sym"))
		(import-unit F backend/amd64-bootstrap/proof/code:F)
		(import-unit F backend/amd64-bootstrap/proof/mem:F)
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		# x_reg X j = x_reg X I from j = I at E
		(define (rx x e) `(Lsyl congr_x_reg (iand (La1i (! mEqId ,x)) ,e)))
		# from j = I at E and the frame at depth 2, x_reg S I = x_reg R I given ~ j = J by NE
		(define (keep-at ne e) `(mEqTrd (opsSym ,(rx 'S e)) (mEqTrd ,ne ,(rx 'R e))))
		(define (not-j e ne) `(mpbird (noteqd (Lsyl Teqeq1 ,e)) ,ne))
		(theorem F abp_regKeepJ ((S R J I class) (j set))
			#"(~ j = J -> x_reg S j = x_reg R j) -> j = I -> ~ I = J -> x_reg S I = x_reg R I"
			`(exp @ exp ,(keep-at `(Lmpd ,(not-j (at 2 1) (at 2 2)) ,(up 2)) (at 2 1))))
		(theorem F pub abp_regKeep ((S R J I class) (bound j set) (hi #"xSet I"))
			#"A. j (~ j = J -> x_reg S j = x_reg R j) -> ~ I = J -> x_reg S I = x_reg R I"
			'(Lsyl (!! eex j Lid) @ Lmpd (La1i hi) @ Lsyl exim @ alimi abp_regKeepJ))
		(theorem F abp_regKeep2J ((S R J L I class) (j set))
			#"(~ j = J -> ~ j = L -> x_reg S j = x_reg R j) -> j = I -> ~ I = J /\ ~ I = L -> x_reg S I = x_reg R I"
			`(exp @ exp ,(keep-at `(Lmpd ,(not-j (at 2 1) (snd (at 2 2))) (Lmpd ,(not-j (at 2 1) (fst (at 2 2))) ,(up 2))) (at 2 1))))
		(theorem F pub abp_regKeep2 ((S R J L I class) (bound j set) (hi #"xSet I"))
			#"A. j (~ j = J -> ~ j = L -> x_reg S j = x_reg R j) -> ~ I = J /\ ~ I = L -> x_reg S I = x_reg R I"
			'(Lsyl (!! eex j Lid) @ Lmpd (La1i hi) @ Lsyl exim @ alimi abp_regKeep2J))
		(def F abp_base ((R T class)) wff #"x_reg R cpu_rbx = u10000000 /\ x_reg R cpu_rsp = T")
		(def F abp_disp ((V P I Y class)) wff #"(cpu_four V P I /\ cpu_d4 V P I = pMul u8 Y) /\ (pNat Y /\ paLT Y u1000)")
		(theorem F pub abp_cellEa ((V P I R Y D class))
			#"x_reg R cpu_rbx = u10000000 -> abp_disp V P I Y -> cpu_sx (cpu_d4 V P I) u80000000 D -> a64_wrap (pAdd (x_reg R cpu_rbx) D) = abp_cell Y"
			(let ((sx `(mpbid (Lsyl congr_cpu_sx (iand ,(snd (fst (at 2 1))) (iand (La1i mEqId) (La1i mEqId)))) ,(at 2 2))))
				`(exp @ exp @ mEqTrd (Lsyl bkM_wrapCong (Lsyl Taddeq1 ,(up 2)))
					(Lmpd ,sx (Lmpd ,(snd (snd (at 2 1))) (Lsyl abp_cellAt ,(fst (snd (at 2 1)))))))))
		(define (reg-ne a b) `(La1i ,(bkM-ne a b)))
		(define (reg-set n) `(xSetN ,(bkM-nat n)))
		# rbx 3 and rsp 4 are not register N
		(define (base-ne n) `(iand ,(reg-ne 3 n) ,(reg-ne 4 n)))
		# x_reg S I = x_reg R I for I of number N from the frame at FR
		(define (kept n ne fr) `(Lmpd ,ne (Lsyl (abp_regKeep ,(reg-set n)) ,fr)))
		(define (kept2 n ne fr) `(Lmpd ,ne (Lsyl (abp_regKeep2 ,(reg-set n)) ,fr)))
		(theorem F pub abp_baseMov ((R S J V T class))
			#"~ cpu_rbx = J /\ ~ cpu_rsp = J -> abp_base R T -> x_movEffect R S J V -> abp_base S T"
			(with-dummies (j k) `(exp @ exp @ iand (mEqTrd ,(kept 3 (fst (up 2)) (snd (at 2 2))) ,(fst (at 2 1)))
				(mEqTrd ,(kept 4 (snd (up 2)) (snd (at 2 2))) ,(snd (at 2 1))))))
		(theorem F pub abp_baseArith ((R S J V T class))
			#"~ cpu_rbx = J /\ ~ cpu_rsp = J -> abp_base R T -> a64_arith R S J V -> abp_base S T"
			(with-dummies (j k) `(exp @ exp @ iand (mEqTrd ,(kept2 3 `(iand ,(fst (up 2)) ,(reg-ne 3 16)) (snd (at 2 2))) ,(fst (at 2 1)))
				(mEqTrd ,(kept2 4 `(iand ,(snd (up 2)) ,(reg-ne 4 16)) (snd (at 2 2))) ,(snd (at 2 1))))))
		# CTX -> E. VS M by PATH, then Q at CTX /\ M by K, VS not in Q
		(define (drop path vs k) `(Lmpd ,path (Lcom12 ,(foldr (λ (v e) `(!! eex ,v ,e)) `(Lcom12 (exp ,k)) vs))))
		# CTX -> E. PRE E. V E. POST M by PATH, then E. V Q at CTX /\ M by K of Q
		(define (drop-keep path pre v post k)
			(let ((in (foldr (λ (w e) `(!! eex ,w ,e)) `(Lcom12 (exp ,k)) post)))
				`(Lmpd ,path (Lcom12 ,(foldr (λ (w e) `(!! eex ,w ,e)) `(Lcom12 (!! eximd ,v (Lcom12 ,in))) pre)))))
		# a step on a cell: octets at 3, the displacement at 1, rbx and rsp at 2, cpu_ins at 3; the conclusion by
		# K of the body B, under E. a E. x E. d, of LEMMA with bound VS, at depth 4, and its part E. x by KX
		(define (cell-step-ex lem vs ex k . kx)
			(let* ((path `(sylc (!! ,lem ,@vs) ,(up 3) ,(at 3 3)))
					(pre (let loop ((l ex)) (if (eq? (car l) 'x) '() (cons (car l) (loop (cdr l))))))
					(post (cdr (memq 'x ex))))
				`(exp @ exp @ exp ,(if (null? kx) (drop path ex (k (at 4 4)))
					(k (λ (f) (drop path ex (f (at 4 4)))) (drop-keep path pre 'x post ((car kx) (at 4 4))))))))
		(define (cell-step lem vs k . kx) (apply cell-step-ex (append (list lem vs '(a x d) k) kx)))
		# the model's displacement at `P + (O + 1)` is that at `P + 3` or `P + 2`, and its next rip `P + ((O + 1) + 4)`
		(define same '(La1i mEqId))
		(define (sx-at sx o)
			`(mpbid (Lsyl congr_cpu_sx (iand (Lsyl congr_cpu_d4 (iand ,same (iand ,same (La1i ,(bkM-add o 1))))) (iand ,same ,same))) ,sx))
		(define (cell-ea b d . o)
			(let ((o (if (null? o) 2 (car o))))
				`(mEqTrd ,(fst (snd (fst b))) (Lmpd ,(sx-at (snd (fst (fst b))) o) (sylc abp_cellEa ,(fst (at d 2)) ,(at d 1))))))
		# the load from the cell at LD, with the value X = X2 by E
		(define (load-at ld ea e) `(mpbid (Lsyl congr_mem_raw_loadRel (iand ,same (iand ,ea (iand ,same ,e)))) ,ld))
		(define (store-at st ea) `(mpbid (Lsyl congr_mem_raw_storeRel (iand ,same (iand ,ea (iand ,same (iand ,same ,same))))) ,st))
		(define (neq b . o)
			(let ((o (if (null? o) 2 (car o))))
				`(mEqTrd ,(snd (snd (fst b))) (La1i (Taddeq2 (Teqtr (Taddeq1 ,(bkM-add o 1)) ,(bkM-add (+ o 1) 4)))))))
		(theorem F pub abp_sGet ((V P R K N S K2 Y T class) (bound a x d set))
			#"abp_cGet V P -> abp_disp V P (Tb1 u1) Y -> abp_base R T -> cpu_ins V P R K N S K2 -> (N = pAdd P (Tb1 (Tb1 u1)) /\ K2 = K) /\ (abp_base S T /\ mem_raw_loadRel K (abp_cell Y) u8 (x_reg S x_rax))"
			(with-dummies (j) (cell-step 'abp_ldCell '(a x d) (λ (b) (let ((mov (fst (snd (snd b)))))
				`(iand (iand ,(neq b) ,(snd (snd (snd b))))
					(iand (Lmpd ,mov (Lmpd ,(at 4 2) (Lsyl abp_baseMov ,(base-ne 0))))
						,(load-at (fst (snd b)) (cell-ea b 4) `(opsSym ,(fst mov))))))))))
		(theorem F pub abp_sAdd ((V P R K N S K2 Y T class) (bound a x d set))
			#"abp_cAdd V P -> abp_disp V P (Tb1 u1) Y -> abp_base R T -> cpu_ins V P R K N S K2 -> (N = pAdd P (Tb1 (Tb1 u1)) /\ K2 = K) /\ (abp_base S T /\ E. x (mem_raw_loadRel K (abp_cell Y) u8 x /\ x_reg S x_rax = a64_wrap (pAdd (x_reg R x_rax) x)))"
			(with-dummies (j) (cell-step 'abp_addCell '(a x d)
				(λ (dr ex) `(iand ,(dr (λ (b) `(iand ,(neq b) ,(snd (snd (snd b))))))
					(iand ,(dr (λ (b) `(Lmpd ,(fst (snd (snd b))) (Lmpd ,(at 4 2) (Lsyl abp_baseArith ,(base-ne 0)))))) ,ex)))
				(λ (b) `(iand ,(load-at (fst (snd b)) (cell-ea b 4) '(La1i mEqId)) ,(fst (fst (fst (snd (snd b))))))))))
		# the value of SUB, and the flags of CMP, out of their lemmas' E.
		(theorem F abp_subOut ((R S X V T class) (bound y set))
			#"E. y ((x_word y /\ a64_wrap (pAdd y X) = V) /\ a64_arith R S x_rax y) -> abp_base R T -> abp_base S T /\ (x_word (x_reg S x_rax) /\ a64_wrap (pAdd (x_reg S x_rax) X) = V)"
			(let ((ry '(Lsyl anl (Lsyl anl (Lsyl anr anl)))))
				(with-dummies (j k) `(!! eex y @ exp @ iand (Lmpd (Lsyl anr anl) (Lmpd anr (Lsyl abp_baseArith ,(base-ne 0))))
					(iand (mpbird (Lsyl congr_x_word ,ry) (Lsyl anl (Lsyl anl anl)))
						(mEqTrd (Lsyl bkM_wrapCong (Lsyl Taddeq1 ,ry)) (Lsyl anr (Lsyl anl anl))))))))
		(theorem F abp_cmpOut ((R S X T class) (bound f set))
			#"E. f (cpu_cmpFlags f (x_reg R x_rax) X /\ x_movEffect R S x_flags f) -> abp_base R T -> abp_base S T /\ cpu_cmpFlags (x_reg S x_flags) (x_reg R x_rax) X"
			(with-dummies (j) `(!! eex f @ exp @ iand (Lmpd (Lsyl anr anl) (Lmpd anr (Lsyl abp_baseMov ,(base-ne 16))))
				(mpbird (Lsyl congr_cpu_cmpFlags (iand (Lsyl anl (Lsyl anr anl)) (iand (La1i mEqId) (La1i mEqId)))) (Lsyl anl anl)))))
		(theorem F pub abp_sSub ((V P R K N S K2 Y T class) (bound a x d y set))
			#"abp_cSub V P -> abp_disp V P (Tb1 u1) Y -> abp_base R T -> cpu_ins V P R K N S K2 -> (N = pAdd P (Tb1 (Tb1 u1)) /\ K2 = K) /\ (abp_base S T /\ E. x (mem_raw_loadRel K (abp_cell Y) u8 x /\ (x_word (x_reg S x_rax) /\ a64_wrap (pAdd (x_reg S x_rax) x) = x_reg R x_rax)))"
			(let ((out (λ (b) `(Lmpd ,(at 4 2) (Lsyl abp_subOut ,(fst (snd (snd b))))))))
				(cell-step 'abp_subCell '(a x d y)
					(λ (dr ex) `(iand ,(dr (λ (b) `(iand ,(neq b) ,(snd (snd (snd b))))))
						(iand ,(dr (λ (b) (fst (out b)))) ,ex)))
					(λ (b) `(iand ,(load-at (fst (snd b)) (cell-ea b 4) '(La1i mEqId)) ,(snd (out b)))))))
		(theorem F pub abp_sCmp ((V P R K N S K2 Y T class) (bound a x d f set))
			#"abp_cCmp V P -> abp_disp V P (Tb1 u1) Y -> abp_base R T -> cpu_ins V P R K N S K2 -> (N = pAdd P (Tb1 (Tb1 u1)) /\ K2 = K) /\ (abp_base S T /\ E. x (mem_raw_loadRel K (abp_cell Y) u8 x /\ cpu_cmpFlags (x_reg S x_flags) (x_reg R x_rax) x))"
			(let ((out (λ (b) `(Lmpd ,(at 4 2) (Lsyl abp_cmpOut ,(fst (snd (snd b))))))))
				(cell-step 'abp_cmpCell '(a x d f)
					(λ (dr ex) `(iand ,(dr (λ (b) `(iand ,(neq b) ,(snd (snd (snd b))))))
						(iand ,(dr (λ (b) (fst (out b)))) ,ex)))
					(λ (b) `(iand ,(load-at (fst (snd b)) (cell-ea b 4) '(La1i mEqId)) ,(snd (out b)))))))
		(theorem F pub abp_sPut ((V P R K N S K2 X T class) (bound a x d set))
			#"abp_cPut V P -> abp_disp V P (Tb1 u1) X -> abp_base R T -> cpu_ins V P R K N S K2 -> (N = pAdd P (Tb1 (Tb1 u1)) /\ S = R) /\ mem_raw_storeRel K (abp_cell X) u8 (x_reg R x_rax) K2"
			(cell-step 'abp_stCell '(a x d) (λ (b)
				`(iand (iand ,(neq b) ,(snd (snd b)))
					,(store-at (fst (snd b)) (cell-ea b 4))))))
		(theorem F pub abp_sShl ((V P R K N S K2 C T class))
			#"abp_cShl V P -> a64_at V P (Tb1 u1) C -> abp_base R T -> cpu_ins V P R K N S K2 -> (N = pAdd P u4 /\ K2 = K) /\ (abp_base S T /\ x_reg S x_rax = a64_wrap (pMul (x_reg R x_rax) (a64_pow2 C)))"
			(let ((l `(sylc abp_shl ,(up 3) ,(at 3 3))))
				(with-dummies (j) `(exp @ exp @ exp @ iand ,(fst (snd l))
					(iand (Lmpd ,(snd (snd l)) (Lmpd ,(at 3 2) (Lsyl abp_baseArith ,(base-ne 0))))
						(mEqTrd ,(fst (fst (snd (snd l)))) (Lsyl bkM_wrapCong (Lsyl Tmuleq2 (Lsyl congr_a64_pow2 ,(snd (at 3 1)))))))))))
		(theorem F pub abp_sShr ((V P R K N S K2 C T class) (bound q t set))
			#"abp_cShr V P -> a64_at V P (Tb1 u1) C -> abp_base R T -> cpu_ins V P R K N S K2 -> (N = pAdd P u4 /\ K2 = K) /\ (abp_base S T /\ E. t ((pNat (x_reg S x_rax) /\ (pNat t /\ paLT t (a64_pow2 C))) /\ x_reg R x_rax = pAdd (pMul (x_reg S x_rax) (a64_pow2 C)) t))"
			(let* ((l `(sylc (!! abp_shr q t) ,(up 3) ,(at 3 3))) (ex (snd (snd l)))
					(b (at 4 4)) (rq (fst (fst (snd (snd b))))) (pw `(Lsyl congr_a64_pow2 ,(snd (at 4 1)))))
				(with-dummies (j k) `(exp @ exp @ exp @ iand ,(fst (snd l))
					(iand ,(drop ex '(q t) `(Lmpd ,(snd (snd b)) (Lmpd ,(at 4 2) (Lsyl abp_baseArith ,(base-ne 0)))))
						,(drop-keep ex '(q) 't '()
							`(iand (iand (mpbird (Lsyl bNatCong ,rq) ,(fst (fst b)))
									(iand ,(fst (snd (fst b))) (mpbid (Lsyl ordLtCongR ,pw) ,(snd (snd (fst b))))))
								(mEqTrd ,(fst (snd b)) (Lsyl Taddeq1 (mEqTrd (Lsyl Tmuleq1 (opsSym ,rq)) (Lsyl Tmuleq2 ,pw)))))))))))
		(theorem F pub abp_sPush ((V P R K N S K2 Y class) (bound a x d set))
			#"abp_cPush V P -> abp_disp V P u2 Y -> abp_regs R -> cpu_ins V P R K N S K2 -> (N = pAdd P (Tb0 (Tb1 u1)) /\ abp_base S abp_slot) /\ E. x (mem_raw_loadRel K (abp_cell Y) u8 x /\ mem_raw_storeRel K abp_slot u8 x K2)"
			(let ((pt (λ (b) `(Lmpd ,(snd (snd b)) (Lsyl abp_pushTop ,(snd (at 4 2)))))))
				(with-dummies (j k) (cell-step 'abp_pushCell '(a x d)
					(λ (dr ex) `(iand (iand ,(dr (λ (b) (neq b 1)))
						,(dr (λ (b) `(iand (mEqTrd ,(kept 3 (reg-ne 3 4) (snd (snd (pt b)))) ,(fst (at 4 2))) ,(fst (snd (pt b))))))) ,ex))
					(λ (b) `(iand ,(load-at (fst (snd b)) (cell-ea b 4 1) same) ,(fst (pt b))))))))
		(theorem F pub abp_sPop ((V P R K N S K2 X class) (bound a x t d set))
			#"abp_cPop V P -> abp_disp V P u2 X -> abp_base R abp_slot -> cpu_ins V P R K N S K2 -> (N = pAdd P (Tb0 (Tb1 u1)) /\ abp_regs S) /\ E. x (mem_raw_loadRel K abp_slot u8 x /\ mem_raw_storeRel K (abp_cell X) u8 x K2)"
			(let* ((pop (λ (b) (fst (fst (snd b))))) (mov (λ (b) (snd (fst (snd b))))) (base (at 4 2))
					(regs (λ (b) `(iand (mEqTrd ,(kept 3 (reg-ne 3 4) (snd (mov b))) ,(fst base))
						(mEqTrd ,(fst (mov b)) (mEqTrd ,(snd (pop b))
							(mEqTrd (Lsyl bkM_wrapCong (Lsyl Taddeq1 ,(snd base))) (La1i abp_slotUp))))))))
				(with-dummies (j k) (cell-step-ex 'abp_popCell '(a x t d) '(a x t d)
					(λ (dr ex) `(iand (iand ,(dr (λ (b) (neq b 1))) ,(dr regs)) ,ex))
					(λ (b) `(iand ,(load-at (fst (pop b)) (snd base) same) ,(store-at (snd (snd b)) (cell-ea b 4 1))))))))))
