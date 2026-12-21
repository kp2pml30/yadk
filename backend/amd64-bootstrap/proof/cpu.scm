# What the CPU of model/amd64/ins does with the octets that the backend emits: for the first octets of a form, every other
# form of `cpu_ins` is refuted on an octet
(define-library (backend amd64-bootstrap proof cpu)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-ne bkM-add)
		(prefix (only (model amd64 ins) F) model/amd64/ins:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/cpu"))
		(import-unit F model/amd64/ins:F)
		# the projection along STEPS, the first applied first
		(define (pth steps) (fold (λ (acc st) (list 'Lsyl st acc)) (car steps) (cdr steps)))
		# octet K at P is X by HX and Y by HY, X not Y
		(define (clash hx hy x y) `(Lsyl (absurd ,(bkM-ne x y)) (sylc Teqtr3 (Lsyl anr ,hx) (Lsyl anr ,hy))))
		# the same where HY gives 88 + j and J proves j = k
		(define (clash58 hx hy j x k)
			`(Lsyl (absurd ,(bkM-ne x (+ 88 k)))
				(mEqTrd (sylc Teqtr3 (Lsyl anr ,hx) (Lsyl anr ,hy)) (mEqTrd (Taddeq2d ,j) (La1i ,(bkM-add 88 k))))))
		(define (eexs vs e) (if (null? vs) e `(!! eex ,(car vs) ,(eexs (cdr vs) e))))
		# CTX -> E. VS body -> Q from (MK G2): CTX /\ body -> Q, G2 the steps to the hypotheses there
		(define (leaf g vs mk)
			(let ((x (mk (cons 'anl g)))) (if (null? vs) `(exp ,x) `(Lcom12 ,(eexs vs `(Lcom12 (exp ,x)))))))
		# CTX -> Q from PATH: CTX -> E. VS body
		(define (ex g path vs mk) `(Lmpd ,path ,(leaf g vs mk)))
		# CTX -> Q from PATH: CTX -> D1 \/ D2
		(define (dis g path mk1 mk2) `(Lmpd ,path (eord ,(leaf g '() mk1) ,(leaf g '() mk2))))
		(define (at0 g) (pth (append g '(anl))))
		(define (at1 g) (pth (append g '(anr))))
		# the body's octet at the path STEPS
		(define (in steps) (pth (cons 'anr steps)))
		# G -> F -> Q for every form F of `cpu_ins` but the hit; O0 and O1 the first 2 octets of G
		(define (refutes o0 o1 hit)
			(define (r0 g steps v) (clash (at0 g) (in steps) o0 v))
			(define (r1 g steps v) (clash (at1 g) (in steps) o1 v))
			(define (on0 vs steps v) (leaf '()vs (λ (g) (r0 g steps v))))
			(define (pop-r g)
				(dis g (in '(anl))
					(λ (g1)
						(dis g1 (pth '(anr anl anr))
							(λ (g2) (dis g2 'anr
								(λ (g3) (clash58 (at0 g3) (pth '(anl anl anr anl anl)) 'anr o0 0))
								(λ (g3) (clash58 (at0 g3) (pth '(anl anl anr anl anl)) 'anr o0 2))))
							(λ (g2) (dis g2 'anr
								(λ (g3) (clash58 (at0 g3) (pth '(anl anl anr anl anl)) 'anr o0 6))
								(λ (g3) (clash58 (at0 g3) (pth '(anl anl anr anl anl)) 'anr o0 7))))))
					(λ (g1) (r0 g1 '(anl anl) 65))))
			(list
				(on0 '(a1 j b x1) '(anl anl) 255)
				(on0 '(a1 j b x1 t) '(anl anl) 143)
				(on0 '(a1 j x1) '(anl anl) 138)
				hit
				(leaf '() '(a1 x1 y)
					(λ (g)
						(define (imm g1)
							(ex g1 (in '(anl anl)) '(w j)
								(λ (g2) (dis g2 (in '(anl anr))
									(λ (g3) (clash (at1 g3) (in '(anr)) o1 131))
									(λ (g3) (clash (at1 g3) (in '(anr)) o1 129))))))
						(dis g (in '()) imm imm)))
				(leaf '() '(w x1)
					(λ (g) (dis g (in '(anl)) (λ (g1) (r0 g1 '(anr) 106)) (λ (g1) (r0 g1 '(anr) 104)))))
				(leaf '() '() (λ (g) (r1 g '(anl anr) 184)))
				(on0 '(o d) '(anl anl) 15)
				(leaf '() '() (λ (g) (r1 g '(anl anl anr) 193)))
				(on0 '(b) '(anl anl) 15)
				(on0 '(x1) '(anl anl) 15)
				(on0 '() '(anl anl) 136)
				(leaf '() '(j x1 t) pop-r)
				(leaf '() '(j)
					(λ (g) (dis g (in '(anl)) (λ (g1) (r0 g1 '(anl anl) 49)) (λ (g1) (r0 g1 '(anl anl) 69)))))
				(leaf '() '(j i)
					(λ (g)
						(dis g (in '(anl))
							(λ (g1) (dis g1 (in '(anl))
								(λ (g2) (r0 g2 '(anl) 187))
								(λ (g2) (r0 g2 '(anl) 188))))
							(λ (g1) (r0 g1 '(anl anl) 65)))))
				(leaf '() '() (λ (g) (r0 g '(anl) 195)))))
		# the 16 forms in the shape of `cpu_ins`
		(define (tree ls)
			(define (e a b) `(eord ,a ,b))
			(define (l i) (list-ref ls i))
			(e (e (e (e (l 0) (l 1)) (e (l 2) (l 3))) (e (e (l 4) (l 5)) (e (l 6) (l 7))))
				(e (e (e (l 8) (l 9)) (e (l 10) (l 11))) (e (e (l 12) (l 13)) (e (l 14) (l 15))))))
		# the 4th form, `cpu_quad`, at the branch whose second octet is O1, as `E. a E. x branch`
		(define (quad-hit o1)
			(let* ((ref (λ (g steps v) (clash (at1 g) (in steps) o1 v)))
					(br (λ (v steps) (λ (g) (if (= v o1) 'anr (ref g steps v))))))
				`(!! eximd a (!! eximd x (exp
					,(dis '(anl) (in '())
						(λ (g1) (dis g1 (in '())
							(λ (g2) (dis g2 (in '())
								(λ (g3) (dis g3 (in '()) (br 139 '(anl anl anl anr)) (br 137 '(anl anl anr))))
								(br 3 '(anl anl anl anr))))
							(br 43 '(anl anl anl anr))))
						(br 59 '(anl anl anl anr))))))))
		(define (quad-inv o1) (with-dummies (v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12) (tree (refutes 72 o1 (quad-hit o1)))))
		(theorem F pub abp_ldInv ((V P R K N S K2 class) (bound a x set))
			#"a64_at V P mz x_rexW /\ a64_at V P u1 cpu_x8B -> cpu_ins V P R K N S K2 -> E. a E. x ((cpu_rm V P R cpu_x8B a N /\ mem_raw_loadRel K a u8 x) /\ (x_movEffect R S x_rax x /\ K2 = K))"
			(quad-inv 139))
		(theorem F pub abp_stInv ((V P R K N S K2 class) (bound a x set))
			#"a64_at V P mz x_rexW /\ a64_at V P u1 cpu_x89 -> cpu_ins V P R K N S K2 -> E. a E. x (cpu_rm V P R cpu_x89 a N /\ (mem_raw_storeRel K a u8 (x_reg R x_rax) K2 /\ S = R))"
			(quad-inv 137))
		(theorem F pub abp_addInv ((V P R K N S K2 class) (bound a x set))
			#"a64_at V P mz x_rexW /\ a64_at V P u1 cpu_x03 -> cpu_ins V P R K N S K2 -> E. a E. x ((cpu_rm V P R cpu_x03 a N /\ mem_raw_loadRel K a u8 x) /\ (a64_arith R S x_rax (a64_wrap (pAdd (x_reg R x_rax) x)) /\ K2 = K))"
			(quad-inv 3))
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
