# The octets of `cpu_reg` and `cpu_ins`: what is known of the first ones of a new form, each in a range, refutes every form
# of `cpu_ins`
(define-library (backend amd64-baseline proof apart)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core tactic) tac-orelse)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-mul bkM-lt bkM-cl1)
		(prefix (only (model amd64 mem sem) F) model/amd64/mem/sem:)
		(prefix (only (model amd64 regs) F) model/amd64/regs:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/apart"))
		(import-unit F model/amd64/regs:F)
		(import-unit F model/amd64/mem/sem:F)
		# the projection along STEPS, the first applied first
		(define (pth steps) (fold (λ (acc st) (list 'Lsyl st acc)) (car steps) (cdr steps)))
		(define (rep n x) (if (= n 0) '() (cons x (rep (- n 1) x))))
		(define (some f l) (and (pair? l) (or (f (car l)) (some f (cdr l)))))
		(define (eexs vs e) (foldr (λ (v e) `(!! eex ,v ,e)) e vs))
		(define (renamed vs) (map (λ (v) (string->symbol (string-append (symbol->string v) "e"))) vs))

		# A context is G /\ H1 /\ ... /\ Hd; a path `(l . steps)` goes into the hypothesis l from the last, `(gat d steps)` into G
		(define (hyp d p) (pth (append (rep (car p) 'anl) (cons 'anr (cdr p)))))
		(define (gat d steps) (pth (append (rep d 'anl) steps)))
		(define (lift n t) (if (= n 0) t `(Lsyl ,t ,(pth (rep n 'anl)))))
		# A fact of G is `(k b w steps)`, octet k in the range from b of w, or `(not ((k v) ..) steps build)`: BUILD makes what
		# STEPS denies from the proofs that octet k is v
		# An octet seen is `(k v d proof)`, PROOF of `a64_at V P k v` at depth d
		(define (seen-at d o)
			(let ((h (λ (p) (hyp d p))))
				(list (car o) (cadr o) d
					(if (null? (cdddr o)) (h (caddr o))
						`(mpbid (aneq2d (Lsyl Teqeq2 ,((cadddr o) h))) ,(h (caddr o)))))))
		(define (range-of d s) `(bkM_rgC ,(bkM-nat (cadr s)) ,(lift (- d (caddr s)) (cadddr s))))
		(define (clash-1 d f s)
			(let ((v (cadr s)) (b (cadr f)) (w (caddr f)) (pf (λ () (gat d (cadddr f)))))
				(cond
					((not (= (car f) (car s))) #f)
					((< v b) (bkM-cl1 v 1 (range-of d s) b (pf)))
					((>= v (+ b w)) (bkM-cl1 b w (pf) v (range-of d s)))
					(else #f))))
		(define (denied d f seen)
			(let ((ps (map (λ (o) (some (λ (s) (and (= (car s) (car o)) (= (cadr s) (cadr o)) (lift (- d (caddr s)) (cadddr s)))) seen))
							(cadr f))))
				(and (not (memq #f ps)) `(sylc absurd ,(gat d (caddr f)) ,((cadddr f) ps)))))
		(define (clash facts d seen)
			(some (λ (f) (if (eq? (car f) 'not) (denied d f seen) (some (λ (s) (clash-1 d f s)) seen))) facts))
		# Spec of a hypothesis, the last one:
		#   (alt OPTS SPEC): octets `(k v path [eq])` at paths, EQ proving that the octet there is v; refuted by them, else SPEC
		#   (dis PATH S1 S2), (ex PATH VARS S): a disjunction, an existential at PATH
		(define (walk facts s d seen)
			(define (go s) (walk facts s (+ d 1) seen))
			(case (car s)
				((alt)
					(let ((seen (append (map (λ (o) (seen-at d o)) (cadr s)) seen)))
						(or (clash facts d seen) (if (caddr s) (walk facts (caddr s) d seen) (error "no clash: " s)))))
				((dis) `(Lmpd ,(hyp d (cadr s)) (eord (exp ,(go (caddr s))) (exp ,(go (cadddr s))))))
				((ex) `(Lmpd ,(hyp d (cadr s)) (Lcom12 ,(eexs (renamed (caddr s)) `(Lcom12 (exp ,(go (cadddr s))))))))))

		# ModRM `B + 8 G` after a displacement of W octets, as `cpu_ea` has it, B by the equation EQ
		(define (modrm base g b eq)
			`(mEqTrd (Taddeq2d (mEqTrd (Lsyl Taddeq1 (La1i ,(bkM-mul 8 g))) ,(if eq `(mEqTrd (Taddeq2d ,eq) (La1i ,(bkM-add (* 8 g) b))) `(La1i ,(bkM-add (* 8 g) b)))))
				(La1i ,(bkM-add base (+ (* 8 g) b)))))
		# `cpu_ea` at PATH, its ModRM the octet k, register field g and base b, whose equation is at BPATH if any
		(define (ea path k g b bpath)
			(define (at base) `(alt ((,k ,(+ base (* 8 g) b) (0 anr) ,(λ (h) (modrm base g b (and bpath (h bpath)))))) #f))
			`(ex ,path (w1 d1)(dis (0 anl anl) ,(at 64) ,(at 128))))
		(define (rm op . steps)
			`(alt ((0 72 (0 ,@steps anl anl)) (1 ,op (0 ,@steps anl anr))) (ex (0 ,@steps anr) (j) ,(ea '(0 anl) 2 0 3 #f))))
		(define (imm-op g)
			`(ex (0 anl anl) (w j)
				(alt ((0 72 (0 anl anl)))
					(dis (0 anl anr)
						(alt ((1 131 (0 anr))) ,(ea '(1 anr anl anl) 2 g 3 #f))
						(alt ((1 129 (0 anr))) ,(ea '(1 anr anl anl) 2 g 3 #f))))))
		(define (pop-r k path) `(alt ((0 ,(+ 88 k) ,path ,(λ (h) `(mEqTrd (Taddeq2d ,(h '(0))) (La1i ,(bkM-add 88 k)))))) #f))
		(define push-m
			`(ex (0) (a j b x)
				(alt ((0 255 (0 anl anl)))
					(dis (0 anl anr) ,(ea '(1 anr anl anl) 1 6 0 '(2)) ,(ea '(1 anr anl anl) 1 6 3 '(2))))))
		# `cpu_taken` or `cpu_kept`: its opcode O is the octet 1, N hypotheses up
		(define (jcc n k) `(alt ((1 ,k (,n anl anr) ,(λ (h) (h '(0 anl))))) #f))
		(define jccs `(dis (0 anl) (dis (0) ,(jcc 3 131) ,(jcc 3 132)) ,(jcc 2 133)))
		# the 16 forms in the shape of `cpu_ins`
		(define old
			`(dis (0)
				(dis (0)
					(dis (0)
						(dis (0) ,push-m (ex (0) (a j b x t) (alt ((0 143 (0 anl anl))) #f)))
						(dis (0)
							(ex (0) (a j x) (alt ((0 138 (0 anl anl))) #f))
							(ex (0) (a x)
								(dis (0)
									(dis (0)
										(dis (0) (dis (0) ,(rm 139 'anl 'anl) ,(rm 137 'anl)) ,(rm 3 'anl 'anl))
										,(rm 43 'anl 'anl))
									,(rm 59 'anl 'anl)))))
					(dis (0)
						(dis (0)
							(ex (0) (a x y) (dis (0) ,(imm-op 0) ,(imm-op 7)))
							(ex (0) (w x) (dis (0 anl) (alt ((0 106 (0 anr))) #f) (alt ((0 104 (0 anr))) #f))))
						(dis (0)
							(alt ((0 72 (0 anl anl)) (1 184 (0 anl anr))) #f)
							(ex (0) (o d) (alt ((0 15 (0 anl anl))) (dis (0 anr anr) ,jccs ,jccs))))))
				(dis (0)
					(dis (0)
						(dis (0)
							(alt ((0 72 (0 anl anl anl)) (1 193 (0 anl anl anr)))
								(dis (0 anr anr) (alt ((2 224 (0 anl))) #f) (alt ((2 232 (0 anl))) #f)))
							(ex (0) (b)
								(alt ((0 15 (0 anl anl))) (dis (0 anr anl) (alt ((1 148 (0 anl))) #f) (alt ((1 146 (0 anl))) #f)))))
						(dis (0)
							(ex (0) (x) (alt ((0 15 (0 anl anl)) (1 182 (0 anl anr))) #f))
							(alt ((0 136 (0 anl anl))) #f)))
					(dis (0)
						(dis (0)
							(ex (0) (j x t)
								(dis (0 anl)
									(dis (0 anl anr)
										(dis (0) ,(pop-r 0 '(2 anl anl)) ,(pop-r 2 '(2 anl anl)))
										(dis (0) ,(pop-r 6 '(2 anl anl)) ,(pop-r 7 '(2 anl anl))))
									(alt ((0 65 (0 anl anl)) (1 88 (0 anl anr))) #f)))
							(ex (0) (j) (dis (0 anl) (alt ((0 49 (0 anl anl))) #f) (alt ((0 69 (0 anl anl))) #f))))
						(dis (0)
							(ex (0) (j i)
								(dis (0 anl)
									(dis (0 anl) (alt ((0 187 (0 anl))) #f) (alt ((0 188 (0 anl))) #f))
									(alt ((0 65 (0 anl anl)) (1 186 (0 anl anr))) #f)))
							(alt ((0 195 (0 anl))) #f))))))

		(theorem F abl_mapped ((M P K B W class)) #"bkM_rg M P K B W -> x_fetch M (pAdd P K)"
			'(!! eex v (Lsyl anl anr)))
		(define (dummies n) (if (= n 0) '() (append (dummies (- n 1)) (list (string->symbol (string-append "v" (number->string n)))))))
		(def F abl_call ((V P class)) wff #"x_byte V (pAdd P mz) = x_escape /\ a64_at V P u1 x_syscall")
		# G -> ~ cpu_ins /\ ~ the call, from the FACTS in G, the first of octet 0; N dummies of the forms are left
		(define (none-of n facts)
			(with-dummies ,(dummies n) `(iand (Lsyl inot (exp ,(walk facts old 1 '())))
				(Lsyl inot (exp ,(clash facts 1 (list
					(list 0 15 1 `(iand (Lsyl abl_mapped ,(gat 1 (cadddr (car facts)))) ,(pth '(anr anl)))) (list 1 5 1 (pth '(anr anr))))))))))
		(define (none facts) (none-of 13 facts))
		(define (both ps) `(iand ,(car ps) ,(cadr ps)))
		(define f0 '(0 72 8 (anl)))
		(define f1 (λ (v) (list 1 v 1 '(anr anl))))

		# A REX.W octet, the opcode and a range of the ModRM
		(define (op-2 v b) (none-of (if (memv v '(11 35 129)) 13 12) (list f0 (f1 v) (list 2 b 64 '(anr anr)))))
		(theorem F abl_mov2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x8B u1 /\ bkM_rg V P u2 cpu_xC0 u40) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-2 139 192))
		(theorem F abl_add2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x03 u1 /\ bkM_rg V P u2 cpu_xC0 u40) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-2 3 192))
		(theorem F abl_sub2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x2B u1 /\ bkM_rg V P u2 cpu_xC0 u40) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-2 43 192))
		(theorem F abl_and2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x23 u1 /\ bkM_rg V P u2 cpu_xC0 u40) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-2 35 192))
		(theorem F abl_or2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x0B u1 /\ bkM_rg V P u2 cpu_xC0 u40) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-2 11 192))
		(theorem F abl_cmp2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x3B u1 /\ bkM_rg V P u2 cpu_xC0 u40) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-2 59 192))
		(theorem F abl_imm2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x81 u1 /\ bkM_rg V P u2 cpu_xC0 u40) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-2 129 192))
		(theorem F abl_movC ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x8B u1 /\ bkM_rg V P u2 mz u40) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-2 139 0))
		(theorem F abl_addC ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x03 u1 /\ bkM_rg V P u2 mz u40) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-2 3 0))
		(theorem F abl_subC ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x2B u1 /\ bkM_rg V P u2 mz u40) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-2 43 0))
		(theorem F abl_andC ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x23 u1 /\ bkM_rg V P u2 mz u40) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-2 35 0))
		(theorem F abl_orC ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x0B u1 /\ bkM_rg V P u2 mz u40) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-2 11 0))
		(theorem F abl_cmpC ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x3B u1 /\ bkM_rg V P u2 mz u40) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-2 59 0))
		(theorem F abl_stC ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x89 u1 /\ bkM_rg V P u2 mz u40) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-2 137 0))
		# those that share octets with old forms, which G excludes
		(define (op-at v) (none (list f0 (f1 v) '(2 64 64 (anr anr anl)) (list 'not '((0 72) (2 67)) '(anr anr anr) both))))
		(theorem F abl_movA ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x8B u1 /\ (bkM_rg V P u2 u40 u40 /\ ~ (a64_at V P mz x_rexW /\ a64_at V P u2 cpu_x43))) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-at 139))
		(theorem F abl_stA ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x89 u1 /\ (bkM_rg V P u2 u40 u40 /\ ~ (a64_at V P mz x_rexW /\ a64_at V P u2 cpu_x43))) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(op-at 137))
		(theorem F abl_shift2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_xC1 u1 /\ (bkM_rg V P u2 cpu_xC0 u40 /\ ~ (a64_at V P mz x_rexW /\ (a64_at V P u2 cpu_xE0 \/ a64_at V P u2 cpu_xE8)))) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none-of 17 (list f0 (f1 193) '(2 192 64 (anr anr anl))
				(list 'not '((0 72) (2 224)) '(anr anr anr) (λ (ps) `(iand ,(car ps) (Lsyl orl ,(cadr ps)))))
				(list 'not '((0 72) (2 232)) '(anr anr anr) (λ (ps) `(iand ,(car ps) (Lsyl orr ,(cadr ps))))))))
		(theorem F abl_movW ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 x_movRax u8 /\ ~ (a64_at V P mz x_rexW /\ a64_at V P u1 x_movRax)) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none (list f0 '(1 184 8 (anr anl)) (list 'not '((0 72) (1 184)) '(anr anr) both))))
		(theorem F abl_low1 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_movRax u8 /\ (~ a64_at V P mz cpu_xBB /\ ~ a64_at V P mz cpu_xBC) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none (list '(0 184 8 (anl)) (list 'not '((0 187)) '(anr anl) car) (list 'not '((0 188)) '(anr anr) car))))
		(theorem F abl_low2 ((V P T L M U L2 class))
			#"bkM_rg V P mz cpu_x41 u1 /\ (bkM_rg V P u1 x_movRax u8 /\ ~ a64_at V P u1 cpu_xBA) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none (list '(0 65 1 (anl)) '(1 184 8 (anr anl)) (list 'not '((1 186)) '(anr anr) car))))
		# those that 1 or 2 octets decide
		(theorem F abl_zx2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ bkM_rg V P u1 x_escape u1 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none (list f0 '(1 15 1 (anr)))))
		(theorem F abl_st82 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ bkM_rg V P u1 cpu_x88 u1 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none (list f0 '(1 136 1 (anr)))))
		(theorem F abl_jmp1 ((V P T L M U L2 class))
			#"bkM_rg V P mz cpu_xE9 u1 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none '((0 233 1 (Lid)))))
		(theorem F abl_jmp2 ((V P T L M U L2 class))
			#"bkM_rg V P mz cpu_xFF u1 /\ bkM_rg V P u1 cpu_xE1 u1 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none '((0 255 1 (anl)) (1 225 1 (anr)))))
		(theorem F abl_wide2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ bkM_rg V P u1 cpu_xF7 u1 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none (list f0 '(1 247 1 (anr)))))
		(theorem F abl_setl2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_escape u1 /\ bkM_rg V P u1 cpu_x9C u1 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none '((0 15 1 (anl)) (1 156 1 (anr)))))
		(theorem F abl_jge2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_escape u1 /\ bkM_rg V P u1 cpu_x8D u1 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none '((0 15 1 (anl)) (1 141 1 (anr)))))

		# The forms
		(theorem F abl_two ((V P I M J B class))
			#"cpu_two V P I M J B -> bkM_rg V P mz x_rexW u8 /\ bkM_rg V P I M u40"
			`(!! eex h (!! eex l (!! eex g (!! eex m
				(iand (bkM_rgRex ,(pth '(anl anl anl)) ,(pth '(anl anr anl)) ,(pth '(anr anl anl)))
					(bkM_rgI (Lsyl anl (bkM_modrmV ,(pth '(anl anl anr)) ,(pth '(anl anr anr))))
						(Lsyl anr (bkM_modrmV ,(pth '(anl anl anr)) ,(pth '(anl anr anr)))) ,(pth '(anr anl anr)))))))))
		(theorem F abl_ops ((R S O J X class))
			#"cpu_quadOp R S O J X -> (O = cpu_x8B \/ O = cpu_x03) \/ (O = cpu_x2B \/ (O = cpu_x23 \/ (O = cpu_x0B \/ O = cpu_x3B)))"
			(with-dummies (y f) '(orim (orim anl anl) (orim anl (orim anl (orim anl anl))))))
		(define (eq-octet v eq at) `(bkM_rgC ,(bkM-nat v) (mpbid (aneq2d (Lsyl Teqeq2 ,eq)) ,at)))
		# with REX, the octets O of AT and the ModRM by TWO in the context, a case for each opcode by OPS
		(define (by-op ops two at)
			(define (case-of v lemma)
				`(exp (Lsyl ,lemma (iand (Lsyl anl (Lsyl abl_two ,(list 'Lsyl two 'anl)))
					(iand ,(eq-octet v 'anr (list 'Lsyl at 'anl)) (Lsyl anr (Lsyl abl_two ,(list 'Lsyl two 'anl))))))))
			(λ (mov add sub and or cmp)
				`(Lmpd (Lsyl abl_ops ,ops)
					(eord (eord ,(case-of 139 mov) ,(case-of 3 add))
						(eord ,(case-of 43 sub) (eord ,(case-of 35 and) (eord ,(case-of 11 or) ,(case-of 59 cmp))))))))
		(theorem F abl_regReg ((V P R K N S K2 T L M U L2 class))
			#"cpu_regReg V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			`(!! eex o (!! eex j (!! eex b
				,((by-op (pth '(anr anl)) (pth '(anl anr)) (pth '(anl anl))) 'abl_mov2 'abl_add2 'abl_sub2 'abl_and2 'abl_or2 'abl_cmp2)))))
		(theorem F abl_cellLoad ((V P R K S O J A T L M U L2 class) (bound x set))
			#"cpu_cellAt V P O J A -> E. x (mem_raw_loadRel K A u8 x /\ cpu_quadOp R S O J x) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			`(Lcom12 (!! eex x (Lcom12 (exp
				,((by-op (pth '(anr anr)) (pth '(anl anl anr)) (pth '(anl anl anl))) 'abl_movC 'abl_addC 'abl_subC 'abl_andC 'abl_orC 'abl_cmpC))))))
		(theorem F abl_regCell ((V P R K N S K2 T L M U L2 class))
			#"cpu_regCell V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(let ((two (pth '(anl anl anl anr))))
				(with-dummies (x) `(!! eex o (!! eex j (!! eex a
					(Lmpd ,(pth '(anr anr))
						(eord (exp (sylc abl_cellLoad ,(pth '(anl anl)) ,(pth '(anr anl))))
							(exp (Lsyl abl_stC (iand (Lsyl anl (Lsyl abl_two ,two))
								(iand ,(eq-octet 137 (pth '(anr anl)) (pth '(anl anl anl anl))) (Lsyl anr (Lsyl abl_two ,two))))))))))))))
		(theorem F abl_regImm ((V P R K N S K2 T L M U L2 class))
			#"cpu_regImm V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			`(!! eex g (!! eex b (!! eex o (!! eex x (Lsyl abl_imm2
				(iand (Lsyl anl (Lsyl abl_two ,(pth '(anl anr))))
					(iand (bkM_rgC ,(bkM-nat 129) ,(pth '(anl anl))) (Lsyl anr (Lsyl abl_two ,(pth '(anl anr))))))))))))
		(theorem F abl_regAt ((V P R K N S K2 T L M U L2 class))
			#"cpu_regAt V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(let* ((two `(Lsyl abl_two ,(pth '(anl anl anl anl))))
					(case-of (λ (v lemma)
						`(exp (Lsyl ,lemma (iand (Lsyl anl ,two)
							(iand (bkM_rgC ,(bkM-nat v) ,(pth '(anr anl))) (iand (Lsyl anr ,two) ,(pth '(anl anl anr))))))))))
				(with-dummies (x) `(!! eex j (!! eex b (Lmpd ,(pth '(anr anr)) (eord ,(case-of 139 'abl_movA) ,(case-of 137 'abl_stA))))))))
		(theorem F abl_regOctet ((V P R K N S K2 T L M U L2 class))
			#"cpu_regOctet V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(let* ((rex (λ (steps) `(Lsyl anl (Lsyl abl_two ,(pth steps)))))
					(zx (λ (steps) `(exp (Lsyl abl_zx2 (iand ,(rex steps) (bkM_rgC ,(bkM-nat 15) ,(pth '(anl anl anl)))))))))
				`(!! eex j (!! eex b (!! eex x (eor
					(Lmpd ,(pth '(anr anr)) (eord ,(zx '(anr anl anl)) ,(zx '(anr anl))))
					(Lsyl abl_st82 (iand ,(rex '(anl anr anl)) (bkM_rgC ,(bkM-nat 136) ,(pth '(anl anl)))))))))))
		(theorem F abl_regShift ((V P R K N S K2 T L M U L2 class))
			#"cpu_regShift V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(with-dummies (q t) `(!! eex g (!! eex b (!! eex c (Lsyl abl_shift2
				(iand (Lsyl anl (Lsyl abl_two ,(pth '(anl anl anr))))
					(iand (bkM_rgC ,(bkM-nat 193) ,(pth '(anl anl anl)))
						(iand (Lsyl anr (Lsyl abl_two ,(pth '(anl anl anr)))) ,(pth '(anl anr anl)))))))))))
		# the register of an octet `B8 + l`
		(theorem F abl_lowIs ((G wff) (V P K L X N class) (nn #"pNat N") (e #"pAdd x_movRax N = X")
				(hl #"G -> a64_low L") (h #"G -> a64_at V P K (pAdd x_movRax L)"))
			#"G -> ~ L = N -> ~ a64_at V P K X"
			`(Lsyl con3 (exp (Lmpd (mEqTrd (bkM_atFun (Lsyl h anl) anr) (La1i (Teqcom e)))
				(Lmpd (La1i ,(bkM-nat 184)) (sylc word_cancel (Lsyl anl (Lsyl hl anl)) (La1i nn)))))))
		(theorem F abl_regLow ((V P R K N S K2 T L M U L2 class))
			#"cpu_regLow V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(let* ((low (pth '(anl anl anl)))
					(is (λ (n at ne) `(Lmpd ,ne (abl_lowIs ,(bkM-nat n) ,(bkM-add 184 n) ,low ,at))))
					(one (pth '(anr anl anl)))
					(two (pth '(anr anl anr))))
				`(!! eex l (!! eex i (!! eex j (Lmpd ,(pth '(anl anr)) (eord
					(exp (Lsyl abl_low1 (iand (bkM_rgOp ,low ,one)
						(iand ,(is 3 one `(Lsyl (con3 orl) ,(pth '(anr anr)))) ,(is 4 one `(Lsyl (con3 orr) ,(pth '(anr anr))))))))
					(exp (Lsyl abl_low2 (iand (bkM_rgC ,(bkM-nat 65) ,(pth '(anr anl anl)))
						(iand (bkM_rgOp ,low ,two) ,(is 2 two (pth '(anr anr anr))))))))))))))
		(theorem F abl_regWord ((V P R K N S K2 T L M U L2 class))
			#"cpu_regWord V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			`(Lsyl abl_movW (iand (Lsyl bkM_v0movI ,(pth '(anl anl))) (iand (Lsyl bkM_v1movI ,(pth '(anl anl))) anr))))
		(theorem F abl_jmp ((V P R K N S K2 T L M U L2 class))
			#"cpu_jmp V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(with-dummies (d) `(Lsyl (eor (Lsyl abl_jmp1 (bkM_rgC ,(bkM-nat 233) anl))
				(Lsyl abl_jmp2 (iand (bkM_rgC ,(bkM-nat 255) ,(pth '(anl anl))) (bkM_rgC ,(bkM-nat 225) ,(pth '(anl anr)))))) anr)))
		(theorem F abl_regMul ((V P R K N S K2 T L M U L2 class))
			#"cpu_regMul V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			`(!! eex j (!! eex b (Lsyl abl_zx2 (iand (Lsyl anl (Lsyl abl_two ,(pth '(anl anr)))) (bkM_rgC ,(bkM-nat 15) ,(pth '(anl anl anl))))))))
		(theorem F abl_regWide ((V P R K N S K2 T L M U L2 class))
			#"cpu_regWide V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(with-dummies (t) `(!! eex g (!! eex b (!! eex h (!! eex l
				(Lsyl abl_wide2 (iand (Lsyl anl (Lsyl abl_two ,(pth '(anl anl anr)))) (bkM_rgC ,(bkM-nat 247) ,(pth '(anl anl anl)))))))))))
		(theorem F abl_signed ((V P R K N S K2 T L M U L2 class))
			#"cpu_signed V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(let ((case-of (λ (v lemma) `(exp (Lsyl ,lemma (iand (bkM_rgC ,(bkM-nat 15) ,(pth '(anl anl anl anl))) (bkM_rgC ,(bkM-nat v) ,(pth '(anr anl anl)))))))))
				(with-dummies (d) `(!! eex b (Lmpd anr (eord ,(case-of 156 'abl_setl2) ,(case-of 141 'abl_jge2)))))))
		# those of `cpu_regMore`
		(theorem F abl_xor2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_x33 u1 /\ bkM_rg V P u2 cpu_xC0 u40) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none-of 13 (list f0 (f1 51) '(2 192 64 (anr anr)))))
		(theorem F abl_sar2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ (bkM_rg V P u1 cpu_xC1 u1 /\ bkM_rg V P u2 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))) u8) -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none (list f0 (f1 193) '(2 248 8 (anr anr)))))
		(theorem F abl_cl2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ bkM_rg V P u1 cpu_xD3 u1 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none (list f0 '(1 211 1 (anr)))))
		(theorem F abl_sx2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u8 /\ bkM_rg V P u1 cpu_x63 u1 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none (list f0 '(1 99 1 (anr)))))
		(theorem F abl_cqo2 ((V P T L M U L2 class))
			#"bkM_rg V P mz x_rexW u1 /\ bkM_rg V P u1 cpu_x99 u1 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(none '((0 72 1 (anl)) (1 153 1 (anr)))))
		# the ModRM of `/7`
		(theorem F abl_twoSeven ((V P I B class))
			#"cpu_two V P I cpu_xC0 (Tb1 (Tb1 u1)) B -> bkM_rg V P I (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))) u8"
			(let* ((h (pth '(anl anl anl))) (l (pth '(anl anl anr))) (m (pth '(anl anr anr)))
					(num (λ (k) `(La1i ,(bkM-nat k))))
					(gpr0 `(mEqTrd (La1i (Taddeq1 ,(bkM-mul 8 0))) (La1i ,(bkM-add 0 7))))
					(l7 `(Lsyl anr (bkM_digit (La1i tu8) (Lsyl anl (bkM_bit ,h)) (La1i pZeroNat) (Lsyl anl ,l) ,(num 7) (La1i bkM_lt08) (Lsyl anr ,l) (La1i ,(bkM-lt 7 8))
						(mEqTrd (opsSym ,(pth '(anr anr anl))) (opsSym ,gpr0)))))
					(reg `(mEqTrd (Tmuleq2d ,l7) (La1i ,(bkM-mul 8 7)))))
				`(!! eex h (!! eex l (!! eex g (!! eex m
					(bkM_rgI (Lsyl anl ,m) (Lsyl anr ,m)
						(mpbid (aneq2d (Lsyl Teqeq2 (mEqTrd (Taddeq2d (Lsyl Taddeq1 ,reg))
								(mEqTrd (opsSym (Daddass ,(num 192) ,(num 56) (Lsyl anl ,m))) (La1i (Taddeq1 ,(bkM-add 192 56)))))))
							,(pth '(anr anl anr))))))))))
		(theorem F abl_regXor ((V P R K N S K2 T L M U L2 class))
			#"cpu_regXor V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(let ((two `(Lsyl abl_two ,(pth '(anl anr)))))
				`(!! eex j (!! eex b (!! eex y (Lsyl abl_xor2
					(iand (Lsyl anl ,two) (iand (bkM_rgC ,(bkM-nat 51) ,(pth '(anl anl))) (Lsyl anr ,two)))))))))
		(theorem F abl_regSar ((V P R K N S K2 T L M U L2 class))
			#"cpu_regSar V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(let ((two (pth '(anl anl anr))))
				`(!! eex b (!! eex c (!! eex y (Lsyl abl_sar2
					(iand (Lsyl anl (Lsyl abl_two ,two)) (iand (bkM_rgC ,(bkM-nat 193) ,(pth '(anl anl anl))) (Lsyl abl_twoSeven ,two)))))))))
		(theorem F abl_regShiftCl ((V P R K N S K2 T L M U L2 class))
			#"cpu_regShiftCl V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(with-dummies (t) `(!! eex g (!! eex b (!! eex c (!! eex y (Lsyl abl_cl2
				(iand (Lsyl anl (Lsyl abl_two ,(pth '(anl anl anr)))) (bkM_rgC ,(bkM-nat 211) ,(pth '(anl anl anl)))))))))))
		(theorem F abl_regSx ((V P R K N S K2 T L M U L2 class))
			#"cpu_regSx V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			`(!! eex j (!! eex b (!! eex t (!! eex x (Lsyl abl_sx2
				(iand (Lsyl anl (Lsyl abl_two ,(pth '(anl anr)))) (bkM_rgC ,(bkM-nat 99) ,(pth '(anl anl))))))))))
		(theorem F abl_cqo ((V P R K N S K2 T L M U L2 class))
			#"cpu_cqo V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			`(!! eex y (Lsyl abl_cqo2 (iand (bkM_rgC ,(bkM-nat 72) ,(pth '(anl anl))) (bkM_rgC ,(bkM-nat 153) ,(pth '(anl anr)))))))
		(theorem F abl_regIdiv ((V P R K N S K2 T L M U L2 class))
			#"cpu_regIdiv V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			(with-dummies (t) `(!! eex b (!! eex m (!! eex d (!! eex q (!! eex r (!! eex h (!! eex l
				(Lsyl abl_wide2 (iand (Lsyl anl (Lsyl abl_two ,(pth '(anl anl anr)))) (bkM_rgC ,(bkM-nat 247) ,(pth '(anl anl anl))))))))))))))
		(theorem F pub abl_apart ((V P R K N S K2 T L M U L2 class))
			#"cpu_reg V P R K N S K2 -> ~ cpu_ins V P T L M U L2 /\ ~ abl_call V P"
			'(eor
				(eor
					(eor (eor (eor abl_regReg abl_regCell) (eor abl_regImm abl_regAt))
						(eor (eor abl_regOctet abl_regShift) (eor (eor abl_regLow abl_regWord) abl_jmp)))
					(eor (eor abl_regMul abl_regWide) abl_signed))
				(eor (eor abl_regXor (eor abl_regSar abl_regShiftCl)) (eor abl_regSx (eor abl_cqo abl_regIdiv)))))))
