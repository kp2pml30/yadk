# What the CPU of model/amd64/ins does with the octets that the backend emits: from the first octets of a form, every
# other form of `cpu_ins` is refuted on an octet
(define-library (backend amd64-bootstrap proof cpu)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core tactic) tac-orelse)
		(only (model amd64 mem sem) bkM-nat bkM-ne bkM-add bkM-mul)
		(prefix (only (model amd64 ins) F) model/amd64/ins:))
	(export F named-by)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/cpu"))
		(import-unit F model/amd64/ins:F)
		# the projection along STEPS, the first applied first
		(define (pth steps) (fold (λ (acc st) (list 'Lsyl st acc)) (car steps) (cdr steps)))
		(define (rep n x) (if (= n 0) '() (cons x (rep (- n 1) x))))
		(define (pick p l) (cond ((null? l) #f) ((p (car l)) (car l)) (else (pick p (cdr l)))))
		# renamed, so as not to meet the bound names of the conclusion
		(define (eexs vs e)
			(if (null? vs) e `(!! eex ,(string->symbol (string-append (symbol->string (car vs)) "e")) ,(eexs (cdr vs) e))))
		(define (eximds vs e) (if (null? vs) e `(!! eximd ,(car vs) ,(eximds (cdr vs) e))))

		# A context is G /\ H1 /\ ... /\ Hd, G the known octets `a64_at V P k v`, each `(k v steps)` with its steps in G;
		# a path `(l . steps)` goes into the hypothesis l from the last
		(define (hyp d p) (pth (append (rep (car p) 'anl) (cons 'anr (cdr p)))))
		(define (gat d steps) (pth (append (rep d 'anl) steps)))
		(define (known-of ks)
			(let loop ((ks ks) (pre '()))
				(cond
					((null? ks) '())
					((null? (cdr ks)) (list (list (caar ks) (cadar ks) (reverse pre))))
					(else (cons (list (caar ks) (cadar ks) (reverse (cons 'anl pre))) (loop (cdr ks) (cons 'anr pre)))))))
		# Spec of a hypothesis, the last one:
		#   (alt OPTS SPEC): refuted by an option, else SPEC (#f: none)
		#   (dis PATH S1 S2), (ex PATH VARS S): a disjunction, an existential at PATH
		#   (lab NAME S [BUILD]): a hit if NAME is one, BUILD giving Q from the paths, by default the last hypothesis
		# An option (k v path [eq]) has `a64_at V P k Y` at PATH, and EQ, from the paths, proves Y = v; else Y is v
		(define (octv h o)
			(let ((base `(Lsyl anr ,(h (caddr o)))))
				(if (null? (cdddr o)) base `(mEqTrd ,base ,((cadddr o) h)))))
		(define (clash known d opts)
			(let loop ((os opts))
				(if (null? os) #f
					(let* ((o (car os)) (kn (pick (λ (k) (and (= (car k) (car o)) (not (= (cadr k) (cadr o))))) known)))
						(if kn
							`(Lsyl (absurd ,(bkM-ne (cadr kn) (cadr o)))
								(sylc Teqtr3 (Lsyl anr ,(gat d (caddr kn))) ,(octv (λ (p) (hyp d p)) o)))
							(loop (cdr os)))))))
		(define (hits? hs s)
			(case (car s)
				((alt) (and (caddr s) (hits? hs (caddr s))))
				((dis) (or (hits? hs (caddr s)) (hits? hs (cadddr s))))
				((ex) (hits? hs (cadddr s)))
				((lab) (or (memq (cadr s) hs) (hits? hs (caddr s))))))
		(define (walk known hs s d)
			(define (go s) (walk known hs s (+ d 1)))
			(case (car s)
				((alt) (or (clash known d (cadr s)) (if (caddr s) (walk known hs (caddr s) d) (error "no clash: " s))))
				((dis) `(Lmpd ,(hyp d (cadr s)) (eord (exp ,(go (caddr s))) (exp ,(go (cadddr s))))))
				((ex)
					(if (hits? hs s)
						`(Lmpd ,(hyp d (cadr s)) ,(eximds (caddr s) `(exp ,(go (cadddr s)))))
						`(Lmpd ,(hyp d (cadr s)) (Lcom12 ,(eexs (caddr s) `(Lcom12 (exp ,(go (cadddr s)))))))))
				((lab)
					(if (memq (cadr s) hs)
						(if (null? (cdddr s)) (hyp d '(0)) ((cadddr s) (λ (p) (hyp d p))))
						(walk known hs (caddr s) d)))))

		# ModRM `B + 8 G` after a displacement of W octets, as `cpu_ea` has it
		(define (modrm base g b)
			`(mEqTrd (Taddeq2d (mEqTrd (Lsyl Taddeq1 (La1i ,(bkM-mul 8 g))) (La1i ,(bkM-add (* 8 g) b))))
				(La1i ,(bkM-add base (+ (* 8 g) b)))))
		(define (both h) `(iand ,(h '(0)) ,(h '(1))))
		(define (with-body l) (λ (h) `(iand ,(h '(0)) ,(h (list l)))))
		(define (mov32-low h) `(iand (iand ,(h '(0)) ,(h '(1 anr))) ,(h '(2))))
		# the octet 88 + k at PATH, j = k at the last hypothesis
		(define (pop-r k path) `(alt ((0 ,(+ 88 k) ,path ,(λ (h) `(mEqTrd (Taddeq2d ,(h '(0))) (La1i ,(bkM-add 88 k)))))) #f))
		(define (jcc-o o lvl) `(alt ((1 ,o (,lvl anl anr) ,(λ (h) (h '(0 anl))))) #f))
		(define (rm-opt op . steps) `(alt ((0 72 (0 ,@steps anl)) (1 ,op (0 ,@steps anr))) #f))
		# `cpu_immOp` with reg G on rbx in the immediate form at the last hypothesis: octets 0 and 1, then the ModRM
		(define (ea-reg g)
			`(ex (1 anr anl anl) (w1 d1)
				(dis (0 anl anl)
					(alt ((2 ,(+ 67 (* 8 g)) (0 anr) ,(λ (h) (modrm 64 g 3)))) #f)
					(alt ((2 ,(+ 131 (* 8 g)) (0 anr) ,(λ (h) (modrm 128 g 3)))) #f))))
		(define (imm-op g)
			`(ex (0 anl anl) (w j)
				(alt ((0 72 (0 anl anl)))
					(dis (0 anl anr) (alt ((1 131 (0 anr))) ,(ea-reg g)) (alt ((1 129 (0 anr))) ,(ea-reg g))))))
		(define forms
			`((lab pushM (ex (0) (a j b x) (alt ((0 255 (0 anl anl))) #f)))
				(lab popM (ex (0) (a j b x t) (alt ((0 143 (0 anl anl))) #f)))
				(lab movCl (ex (0) (a j x) (alt ((0 138 (0 anl anl))) #f)))
				(lab quad
					(ex (0) (a x)
						(dis (0)
							(dis (0)
								(dis (0)
									(dis (0) (lab ld ,(rm-opt 139 'anl 'anl 'anl)) (lab st ,(rm-opt 137 'anl 'anl)))
									(lab add ,(rm-opt 3 'anl 'anl 'anl)))
								(lab sub ,(rm-opt 43 'anl 'anl 'anl)))
							(lab cmp ,(rm-opt 59 'anl 'anl 'anl)))))
				(lab quadImm (ex (0) (a x y) (dis (0) (lab immAdd ,(imm-op 0)) (lab immCmp ,(imm-op 7)))))
				(lab pushI
					(ex (0) (w x)
						(dis (0 anl)
							(lab push8 (alt ((0 106 (0 anr))) #f) ,both)
							(lab push32 (alt ((0 104 (0 anr))) #f) ,both))))
				(lab movI (alt ((0 72 (0 anl anl)) (1 184 (0 anl anr))) #f))
				(lab jcc
					(ex (0) (o d)
						(alt ((0 15 (0 anl anl)))
							(dis (0 anr anr)
								(dis (0 anl) (dis (0) ,(jcc-o 131 3) ,(jcc-o 132 3)) ,(jcc-o 133 2))
								(dis (0 anl) (dis (0) ,(jcc-o 131 3) ,(jcc-o 132 3)) ,(jcc-o 133 2))))))
				(lab shift (alt ((0 72 (0 anl anl anl)) (1 193 (0 anl anl anr))) #f))
				(lab setcc
					(ex (0) (b)
						(alt ((0 15 (0 anl anl)) (2 192 (0 anl anr)))
							(dis (0 anr anl)
								(lab sete (alt ((1 148 (0 anl))) #f) ,both)
								(lab setb (alt ((1 146 (0 anl))) #f) ,both)))))
				(lab movzx
					(ex (0) (x)
						(alt ((0 15 (0 anl anl)) (1 182 (0 anl anr)))
							(dis (0 anr anr anr)
								(lab zxAl (alt ((2 192 (0 anl))) #f) ,both)
								(lab zxMem (alt ((2 0 (0 anl))) #f) ,both)))))
				(lab storeCl (alt ((0 136 (0 anl anl)) (1 8 (0 anl anr))) #f))
				(lab popR
					(ex (0) (j x t)
						(dis (0 anl)
							(dis (0 anl anr)
								(dis (0) (lab popRax ,(pop-r 0 '(2 anl anl)) ,(with-body 3)) (lab popRdx ,(pop-r 2 '(2 anl anl)) ,(with-body 3)))
								(dis (0) (lab popRsi ,(pop-r 6 '(2 anl anl)) ,(with-body 3)) (lab popRdi ,(pop-r 7 '(2 anl anl)) ,(with-body 3))))
							(lab popR8 (alt ((0 65 (0 anl anl)) (1 88 (0 anl anr))) #f) ,both))))
				(lab xor
					(ex (0) (j)
						(dis (0 anl)
							(lab xorEdi (alt ((0 49 (0 anl anl)) (1 255 (0 anl anr))) #f) ,both)
							(lab xorR9 (alt ((0 69 (0 anl anl)) (1 49 (0 anl anr anl))) #f) ,both))))
				(lab mov32
					(ex (0) (j i)
						(dis (0 anl)
							(dis (0 anl)
								(lab movEbx (alt ((0 187 (0 anl))) #f) ,mov32-low)
								(lab movEsp (alt ((0 188 (0 anl))) #f) ,mov32-low))
							(lab movR10 (alt ((0 65 (0 anl anl)) (1 186 (0 anl anr))) #f) ,both))))
				(lab ret (alt ((0 195 (0 anl))) #f))))
		(define (form name) (pick (λ (f) (eq? (cadr f) name)) forms))
		# the 16 forms in the shape of `cpu_ins`
		(define (tree ls)
			(define (e a b) `(eord ,a ,b))
			(define (l i) (list-ref ls i))
			(e (e (e (e (l 0) (l 1)) (e (l 2) (l 3))) (e (e (l 4) (l 5)) (e (l 6) (l 7))))
				(e (e (e (l 8) (l 9)) (e (l 10) (l 11))) (e (e (l 12) (l 13)) (e (l 14) (l 15))))))
		# the names of N dummies left, those of the forms not taken
		(define (dummies n) (if (= n 0) '() (append (dummies (- n 1)) (list (string->symbol (string-append "v" (number->string n)))))))
		# PRE, with as many of them as it leaves, tried by the COUNTS
		(define (named-by counts pre)
			(fold (λ (t n) (tac-orelse t (with-dummies ,(dummies n) pre))) (with-dummies ,(dummies (car counts)) pre) (cdr counts)))
		(define (named pre) (named-by '(13 11 12 10 14) pre))
		# G -> cpu_ins -> Q for the known octets KS, Q the hits HS
		(define (inv-in ks hs wrap)
			(let ((known (known-of ks))) (named (wrap (tree (map (λ (f) `(exp ,(walk known hs f 1))) forms))))))
		(define (inv ks hs) (inv-in ks hs (λ (p) p)))
		# G -> F -> Q for the form NAME
		(define (inv-form ks name hs) (named `(exp ,(walk (known-of ks) hs (caddr (form name)) 1))))

		(theorem F pub abp_ldInv ((V P R K N S K2 class) (bound a x set))
			#"a64_at V P mz x_rexW /\ a64_at V P u1 cpu_x8B -> cpu_ins V P R K N S K2 -> E. a E. x ((cpu_rm V P R cpu_x8B a N /\ mem_raw_loadRel K a u8 x) /\ (x_movEffect R S x_rax x /\ K2 = K))"
			(inv '((0 72) (1 139)) '(ld)))
		(theorem F pub abp_stInv ((V P R K N S K2 class) (bound a x set))
			#"a64_at V P mz x_rexW /\ a64_at V P u1 cpu_x89 -> cpu_ins V P R K N S K2 -> E. a E. x (cpu_rm V P R cpu_x89 a N /\ (mem_raw_storeRel K a u8 (x_reg R x_rax) K2 /\ S = R))"
			(inv '((0 72) (1 137)) '(st)))
		(theorem F pub abp_addInv ((V P R K N S K2 class) (bound a x set))
			#"a64_at V P mz x_rexW /\ a64_at V P u1 cpu_x03 -> cpu_ins V P R K N S K2 -> E. a E. x ((cpu_rm V P R cpu_x03 a N /\ mem_raw_loadRel K a u8 x) /\ (a64_arith R S x_rax (a64_wrap (pAdd (x_reg R x_rax) x)) /\ K2 = K))"
			(inv '((0 72) (1 3)) '(add)))
		(theorem F pub abp_subInv ((V P R K N S K2 class) (bound a x y set))
			#"a64_at V P mz x_rexW /\ a64_at V P u1 cpu_x2B -> cpu_ins V P R K N S K2 -> E. a E. x ((cpu_rm V P R cpu_x2B a N /\ mem_raw_loadRel K a u8 x) /\ (E. y ((x_word y /\ a64_wrap (pAdd y x) = x_reg R x_rax) /\ a64_arith R S x_rax y) /\ K2 = K))"
			(inv '((0 72) (1 43)) '(sub)))
		(theorem F pub abp_cmpInv ((V P R K N S K2 class) (bound a x f set))
			#"a64_at V P mz x_rexW /\ a64_at V P u1 cpu_x3B -> cpu_ins V P R K N S K2 -> E. a E. x ((cpu_rm V P R cpu_x3B a N /\ mem_raw_loadRel K a u8 x) /\ (E. f (cpu_cmpFlags f (x_reg R x_rax) x /\ x_movEffect R S x_flags f) /\ K2 = K))"
			(inv '((0 72) (1 59)) '(cmp)))
		(theorem F pub abp_pushMOf ((V P R K N S K2 class))
			#"a64_at V P mz cpu_xFF -> cpu_ins V P R K N S K2 -> cpu_pushM V P R K N S K2" (inv '((0 255)) '(pushM)))
		(theorem F pub abp_popMOf ((V P R K N S K2 class))
			#"a64_at V P mz cpu_x8F -> cpu_ins V P R K N S K2 -> cpu_popM V P R K N S K2" (inv '((0 143)) '(popM)))
		(theorem F pub abp_movClOf ((V P R K N S K2 class))
			#"a64_at V P mz cpu_x8A -> cpu_ins V P R K N S K2 -> cpu_movCl V P R K N S K2" (inv '((0 138)) '(movCl)))
		(theorem F pub abp_imm8Of ((V P R K N S K2 class))
			#"a64_at V P mz x_rexW /\ a64_at V P u1 cpu_x83 -> cpu_ins V P R K N S K2 -> cpu_quadImm V P R K N S K2"
			(inv '((0 72) (1 131)) '(quadImm)))
		(theorem F pub abp_imm32Of ((V P R K N S K2 class))
			#"a64_at V P mz x_rexW /\ a64_at V P u1 cpu_x81 -> cpu_ins V P R K N S K2 -> cpu_quadImm V P R K N S K2"
			(inv '((0 72) (1 129)) '(quadImm)))
		(theorem F pub abp_pushIOf ((V P R K N S K2 class))
			#"a64_at V P mz cpu_x6A -> cpu_ins V P R K N S K2 -> cpu_pushI V P R K N S K2" (inv '((0 106)) '(pushI)))
		(theorem F pub abp_pushI32Of ((V P R K N S K2 class))
			#"a64_at V P mz cpu_x68 -> cpu_ins V P R K N S K2 -> cpu_pushI V P R K N S K2" (inv '((0 104)) '(pushI)))
		(theorem F pub abp_movIOf ((V P R K N S K2 class))
			#"a64_at V P mz x_rexW /\ a64_at V P u1 x_movRax -> cpu_ins V P R K N S K2 -> cpu_movI V P R K N S K2"
			(inv '((0 72) (1 184)) '(movI)))
		(theorem F pub abp_jaeOf ((V P R K N S K2 class))
			#"a64_at V P mz x_escape /\ a64_at V P u1 cpu_x83 -> cpu_ins V P R K N S K2 -> cpu_jcc V P R K N S K2"
			(inv '((0 15) (1 131)) '(jcc)))
		(theorem F pub abp_jeOf ((V P R K N S K2 class))
			#"a64_at V P mz x_escape /\ a64_at V P u1 cpu_x84 -> cpu_ins V P R K N S K2 -> cpu_jcc V P R K N S K2"
			(inv '((0 15) (1 132)) '(jcc)))
		(theorem F pub abp_jneOf ((V P R K N S K2 class))
			#"a64_at V P mz x_escape /\ a64_at V P u1 cpu_x85 -> cpu_ins V P R K N S K2 -> cpu_jcc V P R K N S K2"
			(inv '((0 15) (1 133)) '(jcc)))
		(theorem F pub abp_shiftOf ((V P R K N S K2 class))
			#"a64_at V P mz x_rexW /\ a64_at V P u1 cpu_xC1 -> cpu_ins V P R K N S K2 -> cpu_shift V P R K N S K2"
			(inv '((0 72) (1 193)) '(shift)))
		(theorem F pub abp_seteOf ((V P R K N S K2 class))
			#"a64_at V P mz x_escape /\ a64_at V P u1 cpu_x94 -> cpu_ins V P R K N S K2 -> cpu_setcc V P R K N S K2"
			(inv '((0 15) (1 148)) '(setcc)))
		(theorem F pub abp_setbOf ((V P R K N S K2 class))
			#"a64_at V P mz x_escape /\ a64_at V P u1 cpu_x92 -> cpu_ins V P R K N S K2 -> cpu_setcc V P R K N S K2"
			(inv '((0 15) (1 146)) '(setcc)))
		(theorem F pub abp_movzxOf ((V P R K N S K2 class))
			#"a64_at V P mz x_escape /\ a64_at V P u1 cpu_xB6 -> cpu_ins V P R K N S K2 -> cpu_movzx V P R K N S K2"
			(inv '((0 15) (1 182)) '(movzx)))
		(theorem F pub abp_storeClOf ((V P R K N S K2 class))
			#"a64_at V P mz cpu_x88 -> cpu_ins V P R K N S K2 -> cpu_storeCl V P R K N S K2" (inv '((0 136)) '(storeCl)))
		(theorem F pub abp_popRaxOf ((V P R K N S K2 class))
			#"a64_at V P mz cpu_x58 -> cpu_ins V P R K N S K2 -> cpu_popR V P R K N S K2" (inv '((0 88)) '(popR)))
		(theorem F pub abp_popRdxOf ((V P R K N S K2 class))
			#"a64_at V P mz (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u2))))) -> cpu_ins V P R K N S K2 -> cpu_popR V P R K N S K2"
			(inv '((0 90)) '(popR)))
		(theorem F pub abp_popRsiOf ((V P R K N S K2 class))
			#"a64_at V P mz (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u2))))) -> cpu_ins V P R K N S K2 -> cpu_popR V P R K N S K2"
			(inv '((0 94)) '(popR)))
		(theorem F pub abp_popRdiOf ((V P R K N S K2 class))
			#"a64_at V P mz (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u2))))) -> cpu_ins V P R K N S K2 -> cpu_popR V P R K N S K2"
			(inv '((0 95)) '(popR)))
		(theorem F pub abp_popR8Of ((V P R K N S K2 class))
			#"a64_at V P mz cpu_x41 /\ a64_at V P u1 cpu_x58 -> cpu_ins V P R K N S K2 -> cpu_popR V P R K N S K2"
			(inv '((0 65) (1 88)) '(popR)))
		(theorem F pub abp_xorOf ((V P R K N S K2 class))
			#"a64_at V P mz cpu_x31 -> cpu_ins V P R K N S K2 -> cpu_xor V P R K N S K2" (inv '((0 49)) '(xor)))
		(theorem F pub abp_xorR9Of ((V P R K N S K2 class))
			#"a64_at V P mz cpu_x45 -> cpu_ins V P R K N S K2 -> cpu_xor V P R K N S K2" (inv '((0 69)) '(xor)))
		(theorem F pub abp_movEbxOf ((V P R K N S K2 class))
			#"a64_at V P mz cpu_xBB -> cpu_ins V P R K N S K2 -> cpu_mov32 V P R K N S K2" (inv '((0 187)) '(mov32)))
		(theorem F pub abp_movEspOf ((V P R K N S K2 class))
			#"a64_at V P mz cpu_xBC -> cpu_ins V P R K N S K2 -> cpu_mov32 V P R K N S K2" (inv '((0 188)) '(mov32)))
		(theorem F pub abp_movR10Of ((V P R K N S K2 class))
			#"a64_at V P mz cpu_x41 /\ a64_at V P u1 cpu_xBA -> cpu_ins V P R K N S K2 -> cpu_mov32 V P R K N S K2"
			(inv '((0 65) (1 186)) '(mov32)))
		(theorem F pub abp_retOf ((V P R K N S K2 class))
			#"a64_at V P mz cpu_xC3 -> cpu_ins V P R K N S K2 -> cpu_ret V P R K N S K2" (inv '((0 195)) '(ret)))
		(theorem F pub abp_sysNot ((V P R K N S K2 class))
			#"a64_at V P mz x_escape /\ a64_at V P u1 x_syscall -> ~ cpu_ins V P R K N S K2"
			(inv-in '((0 15) (1 5)) '() (λ (p) `(Lsyl inot ,p))))
		# ModRM 0x43, `[rbx + disp8]`: the address and the next rip
		(theorem F pub abp_rm43 ((V P R O A N class) (bound d set))
			#"a64_at V P u2 (Tb1 (Tb1 u10)) -> cpu_rm V P R O A N -> E. d (cpu_sx (x_codeAt V P (pAdd u2 u1)) u80 d /\ (A = a64_wrap (pAdd (x_reg R cpu_rbx) d) /\ N = pAdd P (pAdd (pAdd u2 u1) u1)))"
			(let* ((far `(mEqTrd (Taddeq2d (mEqTrd (Lsyl Taddeq1 (La1i (Tmul0 ,(bkM-nat 8)))) (La1i (Tadd01 ,(bkM-nat 3))))) (La1i ,(bkM-add 128 3))))
					(c2 `(Lsyl (absurd ,(bkM-ne 67 131))
						(mEqTrd (sylc Teqtr3 (Lsyl anr ,(pth '(anl anl anl anl))) (Lsyl anr ,(pth '(anr anr)))) ,far)))
					(ca `(iand ,(pth '(anr anr anr))
						(iand ,(pth '(anl anl anr anr anl))
							(mEqTrd ,(pth '(anl anl anl anr anr)) (Taddeq2d (mEqTrd ,(pth '(anl anl anr anr anr)) (Taddeq2d ,(pth '(anl anr anl)))))))))
					(cb `(Lsyl (absurd ,(bkM-ne 1 4)) (sylc Teqtr3 ,(pth '(anl anr anl)) ,(pth '(anr anl)))))
					(c1 `(Lmpd ,(pth '(anl anr anl anr)) (eord (exp ,ca) (exp ,cb))))
					(x2 `(Lmpd ,(pth '(anr anl anl)) (eord (exp ,c1) (exp ,c2))))
					(x1 `(Lmpd ,(pth '(anr anl)) (Lcom12 (!! eex w (Lcom12 (!! eximd d (exp ,x2))))))))
				`(exp (Lmpd ,(pth '(anr anr)) (Lcom12 (!! eex j (Lcom12 (exp ,x1))))))))
		# INV, then ModRM 0x43 in the branch: RM the path to `cpu_rm` in it, REST the rest of the conclusion
		(define (step inv rm rest)
			`(exp (Lmpd (sylc ,inv (Lsyl anl anl) anr) (!! eximd a (!! eximd x (exp
				(Lmpd (sylc abp_rm43 ,(pth '(anl anl anr)) ,(pth (cons 'anr rm)))
					(!! eximd d (exp (iand anr ,rest))))))))))
		(define load-rest `(iand ,(pth '(anl anr anl anr)) ,(pth '(anl anr anr))))
		(theorem F pub abp_ldStep ((V P R K N S K2 class) (bound a x d set))
			#"(a64_at V P mz x_rexW /\ a64_at V P u1 cpu_x8B) /\ a64_at V P u2 (Tb1 (Tb1 u10)) -> cpu_ins V P R K N S K2 -> E. a E. x E. d ((cpu_sx (x_codeAt V P (pAdd u2 u1)) u80 d /\ (a = a64_wrap (pAdd (x_reg R cpu_rbx) d) /\ N = pAdd P (pAdd (pAdd u2 u1) u1))) /\ (mem_raw_loadRel K a u8 x /\ (x_movEffect R S x_rax x /\ K2 = K)))"
			(step 'abp_ldInv '(anl anl) load-rest))
		(theorem F pub abp_addStep ((V P R K N S K2 class) (bound a x d set))
			#"(a64_at V P mz x_rexW /\ a64_at V P u1 cpu_x03) /\ a64_at V P u2 (Tb1 (Tb1 u10)) -> cpu_ins V P R K N S K2 -> E. a E. x E. d ((cpu_sx (x_codeAt V P (pAdd u2 u1)) u80 d /\ (a = a64_wrap (pAdd (x_reg R cpu_rbx) d) /\ N = pAdd P (pAdd (pAdd u2 u1) u1))) /\ (mem_raw_loadRel K a u8 x /\ (a64_arith R S x_rax (a64_wrap (pAdd (x_reg R x_rax) x)) /\ K2 = K)))"
			(step 'abp_addInv '(anl anl) load-rest))
		(theorem F pub abp_stStep ((V P R K N S K2 class) (bound a x d set))
			#"(a64_at V P mz x_rexW /\ a64_at V P u1 cpu_x89) /\ a64_at V P u2 (Tb1 (Tb1 u10)) -> cpu_ins V P R K N S K2 -> E. a E. x E. d ((cpu_sx (x_codeAt V P (pAdd u2 u1)) u80 d /\ (a = a64_wrap (pAdd (x_reg R cpu_rbx) d) /\ N = pAdd P (pAdd (pAdd u2 u1) u1))) /\ (mem_raw_storeRel K a u8 (x_reg R x_rax) K2 /\ S = R))"
			(step 'abp_stInv '(anl) (pth '(anl anr anr))))))
