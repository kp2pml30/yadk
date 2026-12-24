# The forms of `cpu_reg` against each other: from its first octets, known in ranges, a step is that of 1 form
(define-library (backend amd64-baseline proof form)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) pth)
		(only (model amd64 mem sem) bkM-nat bkM-cl1)
		(prefix (only (backend amd64-baseline proof apart) F) backend/amd64-baseline/proof/apart:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/form"))
		(import-unit F backend/amd64-baseline/proof/apart:F)
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(def F abl_quad ((O class)) wff #"(O = cpu_x8B \/ O = cpu_x03) \/ (O = cpu_x2B \/ (O = cpu_x23 \/ (O = cpu_x0B \/ O = cpu_x3B)))")

		# -- What is seen of a form: a REX.W octet and the opcode O; the ModRM or the 2nd octet H of the opcode too; and the
		# ModRM for each opcode of `cpu_quadOp`

		(def F local abl_op ((V P O class)) wff #"bkM_rg V P mz x_rexW u8 /\ bkM_rg V P u1 O u1")
		(def F local abl_opM ((V P O M class)) wff #"abl_op V P O /\ bkM_rg V P u2 M u40")
		(def F local abl_op2 ((V P H class)) wff #"abl_op V P x_escape /\ bkM_rg V P u2 H u1")
		(def F local abl_opAny ((V P M class)) wff
			#"(abl_opM V P cpu_x8B M \/ abl_opM V P cpu_x03 M) \/ (abl_opM V P cpu_x2B M \/ (abl_opM V P cpu_x23 M \/ (abl_opM V P cpu_x0B M \/ abl_opM V P cpu_x3B M)))")
		(theorem F abl_opI ((V P I M J B O class) (no #"pNat O")) #"a64_at V P u1 O /\ cpu_two V P I M J B -> abl_op V P O"
			'(iand (Lsyl anl (Lsyl abl_two anr)) (bkM_rgC no anl)))
		(theorem F abl_opMI ((V P M J B O class) (no #"pNat O")) #"a64_at V P u1 O /\ cpu_two V P u2 M J B -> abl_opM V P O M"
			'(iand (abl_opI no) (Lsyl anr (Lsyl abl_two anr))))
		(theorem F abl_op2I ((V P I M J B H class) (no #"pNat H"))
			#"(a64_at V P u1 x_escape /\ a64_at V P u2 H) /\ cpu_two V P I M J B -> abl_op2 V P H"
			`(iand (Lsyl (abl_opI ,(bkM-nat 15)) (iand ,(pth 'anl 'anl) anr)) (bkM_rgC no ,(pth 'anl 'anr))))
		(theorem F abl_opAnyI ((V P M J B O class)) #"(a64_at V P u1 O /\ cpu_two V P u2 M J B) /\ abl_quad O -> abl_opAny V P M"
			(let ((of (λ (n) `(exp (Lsyl (abl_opMI ,(bkM-nat n)) (iand (iand (Lsyl anl ,(pth 'anl 'anl)) (mEqTrd (Lsyl anr ,(pth 'anl 'anl)) anr)) ,(pth 'anl 'anr)))))))
				`(Lmpd anr (Lsyl (orimd (orimd ,(of 139) ,(of 3)) (orimd ,(of 43) (orimd ,(of 35) (orimd ,(of 11) ,(of 59))))) anl))))

		(theorem F abl_see1 ((V P R K N S K2 class)) #"cpu_regReg V P R K N S K2 -> abl_opAny V P cpu_xC0"
			(binds 'eex '(o j b) `(Lsyl abl_opAnyI (iand anl (Lsyl abl_ops ,(pth 'anr 'anl))))))
		(theorem F abl_see2 ((V P R K N S K2 class)) #"cpu_regCell V P R K N S K2 -> abl_opAny V P mz \/ abl_opM V P cpu_x89 mz"
			(binds 'eex '(o j a) `(Lmpd ,(pth 'anr 'anr) (eord
				(exp (orld (Lsyl abl_opAnyI (iand ,(pth 'anl 'anl 'anl) (Lsyl (!! eex x (Lsyl abl_ops anr)) ,(pth 'anr 'anl))))))
				(exp (orrd (Lsyl (abl_opMI ,(bkM-nat 137)) (iand (iand ,(pth 'anl 'anl 'anl 'anl 'anl) (mEqTrd ,(pth 'anl 'anl 'anl 'anl 'anr) ,(pth 'anr 'anl)))
					,(pth 'anl 'anl 'anl 'anr)))))))))
		(theorem F abl_see3 ((V P R K N S K2 class)) #"cpu_regImm V P R K N S K2 -> abl_opM V P cpu_x81 cpu_xC0"
			(binds 'eex '(g b o x) `(Lsyl (abl_opMI ,(bkM-nat 129)) anl)))
		(theorem F abl_see4 ((V P R K N S K2 class)) #"cpu_regAt V P R K N S K2 -> abl_opM V P cpu_x8B u40 \/ abl_opM V P cpu_x89 u40"
			(let ((of (λ (n) `(exp (Lsyl (abl_opMI ,(bkM-nat n)) (iand ,(pth 'anr 'anl) ,(pth 'anl 'anl 'anl 'anl)))))))
				(with-dummies (x) (binds'eex '(j b) `(Lmpd ,(pth 'anr 'anr) (orimd ,(of 139) ,(of 137)))))))
		(theorem F abl_see5 ((V P R K N S K2 class)) #"cpu_regOctet V P R K N S K2 -> abl_op2 V P cpu_xB6 \/ abl_op V P cpu_x88"
			(let ((zx (λ (two) `(exp (Lsyl (abl_op2I ,(bkM-nat 182)) (iand ,(pth 'anl 'anl) ,two))))))
				(binds 'eex '(j b x) `(orim
					(Lmpd ,(pth 'anr 'anr) (eord ,(zx (pth 'anr 'anl 'anl)) ,(zx (pth 'anr 'anl))))
					(Lsyl (abl_opI ,(bkM-nat 136)) (iand ,(pth 'anl 'anl) ,(pth 'anl 'anr 'anl)))))))
		(theorem F abl_see6 ((V P R K N S K2 class)) #"cpu_regShift V P R K N S K2 -> abl_op V P cpu_xC1"
			(with-dummies (q t) (binds'eex '(g b c) `(Lsyl (abl_opI ,(bkM-nat 193)) ,(pth 'anl 'anl)))))
		(theorem F abl_see7 ((V P R K N S K2 class)) #"cpu_regLow V P R K N S K2 -> bkM_rg V P mz x_movRax u8 \/ bkM_rg V P mz cpu_x41 u1"
			(binds 'eex '(l i j) `(Lmpd ,(pth 'anl 'anr) (orimd (exp (bkM_rgOp ,(pth 'anl 'anl 'anl) ,(pth 'anr 'anl 'anl)))
				(exp (bkM_rgC ,(bkM-nat 65) ,(pth 'anr 'anl 'anl)))))))
		(theorem F abl_see8 ((V P R K N S K2 class)) #"cpu_regWord V P R K N S K2 -> bkM_rg V P mz x_rexW u8 /\ bkM_rg V P u1 x_movRax u8"
			`(Lsyl (iand bkM_v0movI bkM_v1movI) ,(pth 'anl 'anl)))
		(theorem F abl_see9 ((V P R K N S K2 class)) #"cpu_jmp V P R K N S K2 -> bkM_rg V P mz cpu_xE9 u1 \/ bkM_rg V P mz cpu_xFF u1"
			(with-dummies (d) `(Lsyl (orim (bkM_rgC ,(bkM-nat 233) anl) (bkM_rgC ,(bkM-nat 255) ,(pth 'anl 'anl))) anr)))
		(theorem F abl_see10 ((V P R K N S K2 class)) #"cpu_regMul V P R K N S K2 -> abl_op2 V P cpu_xAF"
			(binds 'eex '(j b) `(Lsyl (abl_op2I ,(bkM-nat 175)) anl)))
		(theorem F abl_see11 ((V P R K N S K2 class)) #"cpu_regWide V P R K N S K2 -> abl_op V P cpu_xF7"
			(with-dummies (t) (binds 'eex '(g b h l) `(Lsyl (abl_opI ,(bkM-nat 247)) ,(pth 'anl 'anl)))))
		(theorem F abl_see12 ((V P R K N S K2 class)) #"cpu_signed V P R K N S K2 -> bkM_rg V P mz x_escape u1"
			(with-dummies (d) (binds 'eex '(b) `(bkM_rgC ,(bkM-nat 15) ,(pth 'anl 'anl 'anl)))))

		# -- The forms refuted

		# What is seen as a tree of disjunctions of lists of (K B W . PATH): octet K is one of W from B
		(define (op o) `((0 72 8 anl) (1 ,o 1 anr)))
		(define (op-m o m) `((0 72 8 anl anl) (1 ,o 1 anl anr) (2 ,m 64 anr)))
		(define (op-any m) `(or (or ,(op-m 139 m) ,(op-m 3 m)) (or ,(op-m 43 m) (or ,(op-m 35 m) (or ,(op-m 11 m) ,(op-m 59 m))))))
		(define (op-2 h) `((0 72 8 anl anl) (1 15 1 anl anr) (2 ,h 1 anr)))
		(define op-low '((0 184 8 Lid)))
		(define op-high '((0 65 1 Lid)))
		(define op-word '((0 72 8 anl) (1 184 8 anr)))
		(define op-jump '((0 233 1 Lid)))
		(define op-jump-reg '((0 255 1 Lid)))
		(define op-signed '((0 15 1 Lid)))
		(define seen
			(list (op-any 192) `(or ,(op-any 0) ,(op-m 137 0)) (op-m 129 192) `(or ,(op-m 139 64) ,(op-m 137 64)) `(or ,(op-2 182) ,(op 136))
				(op 193) `(or ,op-low ,op-high) op-word `(or ,op-jump ,op-jump-reg) (op-2 175) (op 247) op-signed))
		(define (see i) (string->symbol (string-append "abl_see" (number->string i))))
		(define (or? t) (eq? (car t) 'or))
		(define (disjoint f g)
			(let ((at (λ (f side) `(Lsyl ,(apply pth (cdddr f)) ,side))) (end (λ (f) (+ (cadr f) (caddr f)))))
				(and (= (car f) (car g))
					(cond
						((<= (end f) (cadr g)) (bkM-cl1 (cadr f) (caddr f) (at f 'anl) (cadr g) (at g 'anr)))
						((<= (end g) (cadr f)) (bkM-cl1 (cadr g) (caddr g) (at g 'anr) (cadr f) (at f 'anl)))
						(else #f)))))
		# G -> T -> Z, where G is the facts FS
		(define (refute fs t)
			(if (or? t) `(eord ,(refute fs (cadr t)) ,(refute fs (caddr t)))
				(let ((clashes (filter self (foldr append '() (map (λ (f) (map (λ (g) (disjoint f g)) t)) fs)))))
					(if (null? clashes) (error "no clash: " (list fs t)) `(exp ,(car clashes))))))
		# T -> cpu_reg -> the form N, where T is what is seen of it
		(define (only n t)
			(define (form i) (if (= i n) '(La1i Lid) `(exp (sylc ,(refute t (list-ref seen (- i 1))) anl (Lsyl ,(see i) anr)))))
			(if (or? t) `(eori ,(only n (cadr t)) ,(only n (caddr t)))
				`(eord
					(eord (eord (eord ,(form 1) ,(form 2)) (eord ,(form 3) ,(form 4)))
						(eord (eord ,(form 5) ,(form 6)) (eord (eord ,(form 7) ,(form 8)) ,(form 9))))
					(eord (eord ,(form 10) ,(form 11)) ,(form 12)))))
		(define (of-op n t v) `(Lsyl ,(only n t) (abl_opI ,(bkM-nat v))))
		(define (of-op-m n v m) `(Lsyl ,(only n (op-m v m)) (abl_opMI ,(bkM-nat v))))

		(theorem F pub abl_twoOne ((V P I M J B C D class)) #"pNat M -> cpu_two V P I M J B /\ cpu_two V P I M C D -> J = C /\ B = D"
			(let* (# pNat M /\ the 1st /\ the 2nd
					(fst (λ steps (apply pth (append '(anl anr) steps))))
					(snd (λ steps (apply pth (cons 'anr steps))))
					(low (λ (p) `(Lsyl anl ,p)))
					(lt (λ (p) `(Lsyl anr ,p)))
					(l1 (fst 'anl 'anl 'anr)) (m1 (fst 'anl 'anr 'anr)) (l2 (snd 'anl 'anl 'anr)) (m2 (snd 'anl 'anr 'anr))
					(sum (λ (l m) `(sylc pAddNat (sylc pMulNat (La1i tu8) ,(low l)) ,(low m))))
					(rex `(bkM_rexInj ,(fst 'anl 'anl 'anl) ,(fst 'anl 'anr 'anl) ,(snd 'anl 'anl 'anl) ,(snd 'anl 'anr 'anl)
						(bkM_atFun ,(fst 'anr 'anl 'anl) ,(snd 'anr 'anl 'anl))))
					(rm `(bkM_digit (La1i tu8) ,(low l1) ,(low l2) ,(low m1) ,(low m2) (La1i bkM_lt08) ,(lt m1) ,(lt m2)
						(Lmpd (bkM_atFun ,(fst 'anr 'anl 'anr) ,(snd 'anr 'anl 'anr))
							(Lmpd ,(pth 'anl 'anl) (sylc word_cancel ,(sum l1 m1) ,(sum l2 m2))))))
					(reg (λ (side)
						`(mEqTrd ,(fst 'anr 'anr side) (mEqTrd (bkM_gprD (Lsyl ,side ,rex) (Lsyl ,side ,rm)) (opsSym ,(snd 'anr 'anr side)))))))
				`(exp (Lmpd ,(pth 'anr 'anr) (Lmpd ,(pth 'anr 'anl) (Lsyl
					(Lcom12 ,(binds 'eex '(h l g m) `(Lcom12 (exp
						(Lcom12 ,(binds 'eex '(h2 l2 g2 m2) `(Lcom12 (exp (iand ,(reg 'anl) ,(reg 'anr))))))))))
					anl))))))

		(theorem F pub abl_regRegOf ((V P O J B R K N S K2 class))
			#"(a64_at V P u1 O /\ cpu_two V P u2 cpu_xC0 J B) /\ abl_quad O -> cpu_reg V P R K N S K2 -> cpu_regReg V P R K N S K2"
			`(Lsyl ,(only 1 (op-any 192)) abl_opAnyI))
		(theorem F pub abl_regCellOf ((V P O J B R K N S K2 class))
			#"(a64_at V P u1 O /\ cpu_two V P u2 mz J B) /\ abl_quad O -> cpu_reg V P R K N S K2 -> cpu_regCell V P R K N S K2"
			`(Lsyl ,(only 2 (op-any 0)) abl_opAnyI))
		(theorem F pub abl_cellRegOf ((V P J B R K N S K2 class))
			#"a64_at V P u1 cpu_x89 /\ cpu_two V P u2 mz J B -> cpu_reg V P R K N S K2 -> cpu_regCell V P R K N S K2"
			(of-op-m 2 137 0))
		(theorem F pub abl_regImmOf ((V P J B R K N S K2 class))
			#"a64_at V P u1 cpu_x81 /\ cpu_two V P u2 cpu_xC0 J B -> cpu_reg V P R K N S K2 -> cpu_regImm V P R K N S K2"
			(of-op-m 3 129 192))
		(theorem F pub abl_loadAtOf ((V P J B R K N S K2 class))
			#"a64_at V P u1 cpu_x8B /\ cpu_two V P u2 u40 J B -> cpu_reg V P R K N S K2 -> cpu_regAt V P R K N S K2"
			(of-op-m 4 139 64))
		(theorem F pub abl_storeAtOf ((V P J B R K N S K2 class))
			#"a64_at V P u1 cpu_x89 /\ cpu_two V P u2 u40 J B -> cpu_reg V P R K N S K2 -> cpu_regAt V P R K N S K2"
			(of-op-m 4 137 64))
		(theorem F pub abl_zextOf ((V P I M J B R K N S K2 class))
			#"(a64_at V P u1 x_escape /\ a64_at V P u2 cpu_xB6) /\ cpu_two V P I M J B -> cpu_reg V P R K N S K2 -> cpu_regOctet V P R K N S K2"
			`(Lsyl ,(only 5 (op-2 182)) (abl_op2I ,(bkM-nat 182))))
		(theorem F pub abl_octetAtOf ((V P I M J B R K N S K2 class))
			#"a64_at V P u1 cpu_x88 /\ cpu_two V P I M J B -> cpu_reg V P R K N S K2 -> cpu_regOctet V P R K N S K2"
			(of-op 5 (op 136) 136))
		(theorem F pub abl_regShiftOf ((V P I M J B R K N S K2 class))
			#"a64_at V P u1 cpu_xC1 /\ cpu_two V P I M J B -> cpu_reg V P R K N S K2 -> cpu_regShift V P R K N S K2"
			(of-op 6 (op 193) 193))
		(theorem F pub abl_regLowOf ((V P L R K N S K2 class))
			#"a64_low L /\ a64_at V P mz (pAdd x_movRax L) -> cpu_reg V P R K N S K2 -> cpu_regLow V P R K N S K2"
			`(Lsyl ,(only 7 op-low) (bkM_rgOp anl anr)))
		(theorem F pub abl_regHighOf ((V P R K N S K2 class)) #"a64_at V P mz cpu_x41 -> cpu_reg V P R K N S K2 -> cpu_regLow V P R K N S K2"
			`(Lsyl ,(only 7 op-high) (bkM_rgC ,(bkM-nat 65) Lid)))
		(theorem F pub abl_regWordOf ((V P H L R K N S K2 class))
			#"(a64_bit H /\ a64_low L) /\ (a64_at V P mz (a64_rex mz H) /\ a64_at V P u1 (pAdd x_movRax L)) -> cpu_reg V P R K N S K2 -> cpu_regWord V P R K N S K2"
			`(Lsyl ,(only 8 op-word) (iand (bkM_rgRex (La1i (orl mEqId)) ,(pth 'anl 'anl) ,(pth 'anr 'anl)) (bkM_rgOp ,(pth 'anl 'anr) ,(pth 'anr 'anr)))))
		(theorem F pub abl_jumpOf ((V P R K N S K2 class)) #"a64_at V P mz cpu_xE9 -> cpu_reg V P R K N S K2 -> cpu_jmp V P R K N S K2"
			`(Lsyl ,(only 9 op-jump) (bkM_rgC ,(bkM-nat 233) Lid)))
		(theorem F pub abl_jumpRegOf ((V P R K N S K2 class)) #"a64_at V P mz cpu_xFF -> cpu_reg V P R K N S K2 -> cpu_jmp V P R K N S K2"
			`(Lsyl ,(only 9 op-jump-reg) (bkM_rgC ,(bkM-nat 255) Lid)))
		(theorem F pub abl_regMulOf ((V P I M J B R K N S K2 class))
			#"(a64_at V P u1 x_escape /\ a64_at V P u2 cpu_xAF) /\ cpu_two V P I M J B -> cpu_reg V P R K N S K2 -> cpu_regMul V P R K N S K2"
			`(Lsyl ,(only 10 (op-2 175)) (abl_op2I ,(bkM-nat 175))))
		(theorem F pub abl_regWideOf ((V P I M J B R K N S K2 class))
			#"a64_at V P u1 cpu_xF7 /\ cpu_two V P I M J B -> cpu_reg V P R K N S K2 -> cpu_regWide V P R K N S K2"
			(of-op 11 (op 247) 247))
		(theorem F pub abl_signedOf ((V P R K N S K2 class))
			#"a64_at V P mz x_escape -> cpu_reg V P R K N S K2 -> cpu_signed V P R K N S K2"
			`(Lsyl ,(only 12 op-signed) (bkM_rgC ,(bkM-nat 15) Lid)))))
