# The process at a move of a number to a register. The old model has some of the registers, the new one the others
(define-library (backend amd64-baseline proof goconst)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) up at fst snd pth)
		(only (model amd64 mem sem) bkM-nat bkM-ne bkM-add bkM-cl1 bkM-bit0)
		(only (bootstrap sx lib context) tr sym)
		(prefix (only (backend amd64-bootstrap proof form) F) backend/amd64-bootstrap/proof/form:)
		(prefix (only (backend amd64-baseline proof number) F) backend/amd64-baseline/proof/number:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/goconst"))
		(import-unit F backend/amd64-bootstrap/proof/form:F)
		(import-unit F backend/amd64-baseline/proof/number:F)
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(binds 'eex xs `(Lcom12 (exp ,body))))))
		(define (put x p e) `(!! abl_put ,x (Lsyl abl_natSet ,p) ,e))
		(define (hc . path) `(Lsyl ,(apply pth path) hc))

		(theorem F pub abl_movTo ((G wff) (r set) (J D class) (bound s set) (hj #"G -> pNat J") (hd #"G -> pNat D")) #"G -> E. s x_movEffect r s J D"
			`(!! opsUse j (Lsyl abl_natSet hj) (!! opsUse d (Lsyl (Lsyl abl_natSet hd) anl)
				(Lmpd (La1i (!! abp_movSet s xSetS xSetS xSetS)) (!! eximd s (exp (mpbid ,(cg 'congr_x_movEffect same same (at 3 1) (at 3 2)) anr)))))))
		(theorem F abl_noCall ((V B class) (p set) (ne #"~ x_escape = B")) #"a64_at V p mz B -> ~ x_byte V p = x_escape \/ ~ a64_at V p u1 x_syscall"
			`(orld (mtd (La1i ne) (exp ,(tr (sym 'anr) (cg 'congr_x_byte same (sym '(La1i abl_add0))) (pth 'anl 'anr))))))
		(theorem F abl_opcodeOne ((V P K L J class)) #"(pNat J /\ pNat L) /\ (a64_at V P K (pAdd x_movRax J) /\ a64_at V P K (pAdd x_movRax L)) -> J = L"
			`(Lmpd (bkM_atFun ,(pth 'anr 'anl) ,(pth 'anr 'anr)) (Lmpd ,(n 184) (sylc word_cancel ,(pth 'anl 'anl) ,(pth 'anl 'anr)))))

		# `cpu_regLow` at the octets of L, (given /\ the form) /\ its body /\ 1 of the 2 prefixes: HIGH? tells which is there
		(define (low-inv high?)
			(let* ((given (λ path (apply pth (append '(anl anl anl) path)))) (body (λ path (apply pth (append '(anl anr) path))))
					(alt (λ path (apply pth (cons 'anr path))))
					(o41 (λ (p) `(bkM_rgC ,(bkM-nat 65) ,p))) (op (λ (l p) `(bkM_rgOp ,l ,p)))
					(low-j (body 'anl 'anl)) (low-l (given 'anl 'anl)) (ats (given 'anl 'anr))
					(l-is (λ (p g) `(Lsyl abl_opcodeOne (iand (iand ,(fst low-j) ,(fst low-l)) (iand ,p ,g)))))
					(done (λ (i j) `(iand
						(iand ,(tr (body 'anr 'anr 'anl) `(sylc pAddEq (sylc pAddEq ,same ,i) ,same)) ,(body 'anr 'anr 'anr))
						(mpbid ,(cg 'congr_x_movEffect same same j (tr (cg 'congr_cpu_d4 same same i) (given 'anr))) ,(body 'anr 'anl 'anr))))))
				(cases-ex 'anr '(l i j) `(Lmpd ,(pth 'anr 'anl 'anr) ,(if high?
					`(eord
						(exp ,(bkM-cl1 65 1 (o41 (fst ats)) 184 (op low-j (alt 'anl 'anl))))
						(exp ,(done (alt 'anr 'anl 'anl) (tr (alt 'anr 'anl 'anr) `(sylc pAddEq ,same ,(l-is (alt 'anl 'anr) (snd ats)))))))
					`(eord
						(exp ,(done (alt 'anl 'anr 'anl) (tr (alt 'anl 'anr 'anr) (l-is (alt 'anl 'anl) ats))))
						(exp ,(bkM-cl1 65 1 (o41 (alt 'anl 'anl)) 184 (op low-l ats)))))))))
		(theorem F abl_lowInv ((V P L R K N S K2 D class))
			#"((a64_low L /\ a64_at V P mz (pAdd x_movRax L)) /\ cpu_d4 V P u1 = D) /\ cpu_regLow V P R K N S K2 -> (N = pAdd (pAdd P u1) u4 /\ K2 = K) /\ x_movEffect R S L D"
			(low-inv #f))
		(theorem F abl_highInv ((V P L R K N S K2 D class))
			#"((a64_low L /\ (a64_at V P mz cpu_x41 /\ a64_at V P u1 (pAdd x_movRax L))) /\ cpu_d4 V P u2 = D) /\ cpu_regLow V P R K N S K2 -> (N = pAdd (pAdd P u2) u4 /\ K2 = K) /\ x_movEffect R S (pAdd u8 L) D"
			(low-inv #t))

		# The hypotheses of both `keep`s for the number at octet I and the register J, a number by NJ
		(define (next i) `(sylc pAddNat (sylc pAddNat (Lsyl anr hw) ,(n i)) ,(n 4)))
		(define (moved nj) `(!! abl_movTo s3 ,nj (mpbid (Lsyl bNatCong ,(hc 'anr 'anr)) (Lsyl abp_d4Nat ,(hc 'anr 'anl)))))
		(define nat-l (hc 'anl 'anl 'anl))
		(define nat-high `(sylc pAddNat ,(n 8) ,nat-l))
		# after the names of the form, D of them, the last 2 being i and j: the number and the move, then the next rip
		(define (effect d i j)
			(let ((g (λ path `(Lsyl ,(apply hc path) ,(up (+ d 1))))))
				`(iand (iand (mpbird ,(cg 'congr_cpu_four same same i) ,(g 'anr 'anl))
						(mpbird ,(cg 'congr_x_movEffect same same j (tr (cg 'congr_cpu_d4 same same i) (g 'anr 'anr))) (Lsyl anr ,(up d))))
					(iand (sylc pAddEq (sylc pAddEq ,same ,(sym i)) ,same) ,same))))
		(define (low-new high?)
			(let* ((i (if high? 2 1)) (g (λ path `(Lsyl ,(apply hc path) ,(up 4)))) (l (at 3 1))
					(low `(mpbird ,(cg 'congr_a64_low l) ,(g 'anl 'anl)))
					(op (λ (p) `(mpbird ,(cg 'congr_a64_at same same same `(sylc pAddEq ,same ,l)) ,p)))
					(ne `(Lsyl ne ,(up 4))) (is (λ (e) `(Lsyl Teqeq1 ,e)))
					(prefix (if high?
						`(orrd (iand (iand ,(g 'anl 'anr 'anl) ,(op (g 'anl 'anr 'anr)))
							(iand (iand ,(at 3 2) ,(tr (at 3 3) `(sylc pAddEq ,same ,(sym l)))) (mpbird (noteqd ,(is l)) ,ne))))
						`(orld (iand (iand ,(op (g 'anl 'anr)) (iand ,(at 3 2) ,(tr (at 3 3) (sym l)))) (mpbird (noteqd (oreqd ,(is l) ,(is l))) ,ne))))))
				`(!! abl_goKeep q s m q2 s2 m2 s3 hw ,(next i) ,(moved (if high? nat-high nat-l))
					(orld (orld (orrd (orrd (orld (orld ,(put 'l `(Lsyl ,nat-l anl) (put 'i (n i) (put 'j `(Lsyl ,(if high? nat-high nat-l) ,(up 3))
						`(iand (iand ,low ,prefix) ,(effect 3 (at 3 2) (at 3 3))))))))))))
					(Lsyl ,(if high? 'abl_highInv 'abl_lowInv) (iand (Lsyl (iand ,(hc 'anl) ,(hc 'anr 'anr)) anl)
						(Lmpd anr (Lsyl ,(if high? 'abl_regHighOf 'abl_regLowOf) (Lsyl ,(if high? (hc 'anl 'anr 'anl) (hc 'anl)) anl)))))
					hx)))
		(theorem F abl_goLowNew ((G wff) (N X W L D class) (p r k set) (bound s set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> (a64_low L /\ a64_at W p mz (pAdd x_movRax L)) /\ (cpu_four W p u1 /\ cpu_d4 W p u1 = D)")
				(ne #"G -> ~ (L = Tb1 u1 \/ L = u4)") (hx #"G /\ x_movEffect r s L D -> abl_go N X (pAdd (pAdd p u1) u4) s k"))
			#"G -> abl_go N X p r k"
			(low-new #f))
		(theorem F abl_goHighNew ((G wff) (N X W L D class) (p r k set) (bound s set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> (a64_low L /\ (a64_at W p mz cpu_x41 /\ a64_at W p u1 (pAdd x_movRax L))) /\ (cpu_four W p u2 /\ cpu_d4 W p u2 = D)")
				(ne #"G -> ~ L = u2") (hx #"G /\ x_movEffect r s (pAdd u8 L) D -> abl_go N X (pAdd (pAdd p u2) u4) s k"))
			#"G -> abl_go N X p r k"
			(low-new #t))

		# L is V, a register that `cpu_mov32` has, by the lemma OF; ARM is its place there
		(define (low-old high? v of arm)
			(let* ((i (if high? 2 1)) (octet (λ (p) `(mpbid ,(cg 'congr_a64_at same same same (tr `(sylc pAddEq ,same is) `(La1i ,(bkM-add 184 v)))) ,p)))
					(ats (if high? `(iand ,(hc 'anl 'anr 'anl) ,(octet (hc 'anl 'anr 'anr))) (octet (hc 'anl 'anr))))
					(j-is (if high? (tr `(sylc pAddEq ,same is) `(La1i ,(bkM-add 8 v))) 'is)) (op `(Lsyl ,ats ,(up 3)))
					(step `(Lmpd anr (Lsyl (Lsyl ,of ,ats) anl))))
				`(!! abl_goKeepIns q s m q2 s2 m2 s3 hw
					(Lsyl (abl_noCall ,(bkM-ne 15 (if high? 65 (+ 184 v)))) ,(if high? (fst ats) ats)) ,(next i) ,(moved (if high? nat-high nat-l))
					(orrd (orrd (orrd (orld ,(put 'j (n (if high? 10 v)) (put 'i (n i)
						`(iand ,(arm op (at 2 1) (at 2 2)) ,(effect 2 (at 2 2) (tr (at 2 1) (sym `(Lsyl ,j-is ,(up 3))))))))))))
					(iand ,(snd step) (mpbid ,(cg 'congr_x_movEffect same same (sym `(Lsyl ,j-is anl)) `(Lsyl ,(hc 'anr 'anr) anl)) ,(snd (fst step))))
					hx)))
		(theorem F abl_goEbx ((G wff) (N X W L D class) (p r k set) (bound s set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> (a64_low L /\ a64_at W p mz (pAdd x_movRax L)) /\ (cpu_four W p u1 /\ cpu_d4 W p u1 = D)")
				(is #"G -> L = Tb1 u1") (hx #"G /\ x_movEffect r s L D -> abl_go N X (pAdd (pAdd p u1) u4) s k"))
			#"G -> abl_go N X p r k"
			(low-old #f 3 'abp_movEbx (λ (op j i) `(orld (iand (orld (iand ,op ,j)) ,i)))))
		(theorem F abl_goEsp ((G wff) (N X W L D class) (p r k set) (bound s set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> (a64_low L /\ a64_at W p mz (pAdd x_movRax L)) /\ (cpu_four W p u1 /\ cpu_d4 W p u1 = D)")
				(is #"G -> L = u4") (hx #"G /\ x_movEffect r s L D -> abl_go N X (pAdd (pAdd p u1) u4) s k"))
			#"G -> abl_go N X p r k"
			(low-old #f 4 'abp_movEsp (λ (op j i) `(orld (iand (orrd (iand ,op ,j)) ,i)))))
		(theorem F abl_goR10 ((G wff) (N X W L D class) (p r k set) (bound s set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> (a64_low L /\ (a64_at W p mz cpu_x41 /\ a64_at W p u1 (pAdd x_movRax L))) /\ (cpu_four W p u2 /\ cpu_d4 W p u2 = D)")
				(is #"G -> L = u2") (hx #"G /\ x_movEffect r s (pAdd u8 L) D -> abl_go N X (pAdd (pAdd p u2) u4) s k"))
			#"G -> abl_go N X p r k"
			(low-old #t 2 'abp_movR10 (λ (op j i) `(orrd (iand ,op (iand ,j ,i))))))

		(define (under d lemma case) `(!! ,lemma s (Lsyl hw ,(up d)) (Lsyl hc ,(up d)) ,case (Lsyl hx (iand ,(up (+ d 1)) anr))))
		(theorem F pub abl_goLow ((G wff) (N X W L D class) (p r k set) (bound s set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> (a64_low L /\ a64_at W p mz (pAdd x_movRax L)) /\ (cpu_four W p u1 /\ cpu_d4 W p u1 = D)")
				(hx #"G /\ x_movEffect r s L D -> abl_go N X (pAdd (pAdd p u1) u4) s k"))
			#"G -> abl_go N X p r k"
			`(casesd (exp ,(under 1 'abl_goEbx 'anr)) (exp
				(casesd (exp ,(under 2 'abl_goEsp 'anr)) (exp ,(under 2 'abl_goLowNew '(mpbird (La1i notor) (iand (Lsyl anr anl) anr))))))))
		(theorem F pub abl_goHigh ((G wff) (N X W L D class) (p r k set) (bound s set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> (a64_low L /\ (a64_at W p mz cpu_x41 /\ a64_at W p u1 (pAdd x_movRax L))) /\ (cpu_four W p u2 /\ cpu_d4 W p u2 = D)")
				(hx #"G /\ x_movEffect r s (pAdd u8 L) D -> abl_go N X (pAdd (pAdd p u2) u4) s k"))
			#"G -> abl_go N X p r k"
			`(casesd (exp ,(under 1 'abl_goR10 'anr)) (exp ,(under 1 'abl_goHighNew 'anr))))

		(theorem F abl_wordInv ((V P H L R N S class))
			#"((a64_bit H /\ a64_low L) /\ (a64_at V P mz (a64_rex mz H) /\ a64_at V P u1 (pAdd x_movRax L))) /\ a64_movI V P R N S -> N = pAdd P x_lenMov /\ x_movEffect R S (a64_gpr H L) (x_imm V P)"
			(let* ((given (λ path (apply pth (append '(anl anl) path)))) (its (λ path (apply pth (cons 'anr path))))
					(h-is (snd `(bkM_rexInj ,bkM-bit0 ,(its 'anl 'anl) ,bkM-bit0 ,(given 'anl 'anl) (bkM_atFun ,(its 'anr 'anl 'anl) ,(given 'anr 'anl)))))
					(l-is `(Lsyl abl_opcodeOne (iand (iand ,(its 'anl 'anr 'anl) ,(given 'anl 'anr 'anl)) (iand ,(its 'anr 'anl 'anr) ,(given 'anr 'anr))))))
				(cases-ex 'anr '(h l) `(iand ,(its 'anr 'anr 'anr 'anl)
					(mpbid ,(cg 'congr_x_movEffect same same `(bkM_gprD ,h-is ,l-is) same) ,(its 'anr 'anr 'anr 'anr))))))
		(theorem F abl_wordDo ((V P H L R S class))
			#"((a64_bit H /\ a64_low L) /\ (a64_at V P mz (a64_rex mz H) /\ a64_at V P u1 (pAdd x_movRax L))) /\ (x_fetchImm V P /\ x_movEffect R S (a64_gpr H L) (x_imm V P)) -> a64_movI V P R (pAdd P x_lenMov) S"
			(let ((g (λ path `(Lsyl ,(apply pth path) ,(up 2)))) (h (at 2 1)) (l (at 2 2)))
				(put 'h `(Lsyl anl (bkM_bit ,(pth 'anl 'anl 'anl))) (put 'l `(Lsyl ,(pth 'anl 'anl 'anr 'anl) anl)
					`(iand (iand (mpbird ,(cg 'congr_a64_bit h) ,(g 'anl 'anl 'anl)) (mpbird ,(cg 'congr_a64_low l) ,(g 'anl 'anl 'anr)))
						(iand (iand (mpbird ,(cg 'congr_a64_at same same same `(Lsyl abl_rexCg (iand ,same ,h))) ,(g 'anl 'anr 'anl))
								(mpbird ,(cg 'congr_a64_at same same same `(sylc pAddEq ,same ,l)) ,(g 'anl 'anr 'anr)))
							(iand ,(g 'anr 'anl) (iand ,same (mpbird ,(cg 'congr_x_movEffect same same `(bkM_gprD ,h ,l) same) ,(g 'anr 'anr))))))))))
		(theorem F pub abl_goWord ((G wff) (N X W H L class) (p r k set) (bound s set) (hw #"G -> abl_atCode N W p k")
				(hc #"G -> ((a64_bit H /\ a64_low L) /\ (a64_at W p mz (a64_rex mz H) /\ a64_at W p u1 (pAdd x_movRax L))) /\ (x_fetchImm W p /\ pNat (x_imm W p))")
				(hx #"G /\ x_movEffect r s (a64_gpr H L) (x_imm W p) -> abl_go N X (pAdd p x_lenMov) s k"))
			#"G -> abl_go N X p r k"
			(let* ((g (λ path `(Lsyl ,(apply hc path) anl)))
					(nj `(sylc pAddNat (sylc pMulNat ,(n 8) (Lsyl anl (bkM_bit ,(g 'anl 'anl 'anl)))) ,(g 'anl 'anl 'anr 'anl)))
					(does `(Lsyl abl_wordDo (iand (Lsyl ,(g 'anl) anl) (iand (Lsyl ,(g 'anr 'anl) anl) anr))))
					(only (λ (movI keep) `(Lmpd (Lsyl abl_wordInv (iand (Lsyl ,(g 'anl) anl) ,movI)) (exp (iand (iand ,(pth 'anr 'anl) (Lsyl ,keep anl)) ,(pth 'anr 'anr))))))
					(old `(Lmpd anr (Lsyl abp_movIOf (Lsyl anr anl)))) (new `(Lmpd anr (Lsyl abl_regWordOf (Lsyl ,(g 'anl) anl))))
					(rest (λ (do its) (list `(sylc pAddNat (Lsyl anr (Lsyl hw anl)) ,(n 10)) `(!! abl_movTo s3 ,nj ,(g 'anr 'anr)) do its
						`(Lsyl hx (iand ,(up 2) anr))))))
				`(casesd
					(exp (!! abl_goKeepIns q s m q2 s2 m2 s3 (Lsyl hw anl) (Lsyl (abl_noCall ,(bkM-ne 15 72)) ,(pth 'anr 'anl))
						,@(rest `(orld (orrd (orrd (orld (iand (Lsyl anr anl) (iand ,does ,same)))))) (only (fst (snd old)) (snd (snd old))))))
					(exp (!! abl_goKeep q s m q2 s2 m2 s3 (Lsyl hw anl)
						,@(rest `(orld (orld (orrd (orrd (orld (orrd (iand (iand ,does ,same) (Lsyl anr anl)))))))) (only (fst (fst new)) (snd (fst new)))))))))))
