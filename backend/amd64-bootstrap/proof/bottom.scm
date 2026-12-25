# The steps of the bottom machine at each form of body
(define-library (backend amd64-bootstrap proof bottom)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core tactic) tac-orelse)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-name congr-lemmas)
		(prefix (only (backend amd64-bootstrap proof elf) F) backend/amd64-bootstrap/proof/elf:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/bottom"))
		# for its lemmas of `congr`
		(import-unit F backend/amd64-bootstrap/proof/elf:F)
		(define F
			(congr-lemmas F '((yb_bv 1 #f) (yb_state 3 #f) (yb_let 3 #f) (yb_add 2 #f) (yb_set 3 #f) (yb_at 4 #t) (pAdd 2 #f))))
		# The witnesses of the step, each with a proof that it is a set; the context has `w = T` for each
		(define (pS . xs) (let ((r (reverse xs))) (fold (λ (t x) (list 'xSetP x t)) (car r) (cdr r))))
		(define (n k) (list 'xSetN (bkM-nat k)))
		(define V 'xSetS)
		(define Z (n 0))
		(define FS (pS (n 1) Z V V))
		(define KS (pS (n 5) V FS V))
		(define VS (pS (pS Z (n 64)) V))
		# under `G = g`, `pr A V = k`, `zInsert g k q`, `t ec. yb_set G A V`, its `zOp a b t /\ (...)` and the case
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define tp '(Lsyl (bi1i xOp) (Lsyl anl (Lsyl anr anl))))
		(theorem F pub abp_setSet ((G A V class) (hg #"xSet G") (hp #"xSet (pr A V)")) #"xSet (yb_set G A V)"
			`(ax_mp tru @ !! opsUse g (La1i hg) @ !! opsUse k (La1i hp) @ !! opsUse q (La1i (!! insertExists q)) @
				Lsyl (!! bsSep s t) @ !! iald t @ exp @ mpbird (Lsyl (! insertAt g k q t) ,(at 4 3)) @
				Lmpd (Lsyl (bi1i (!! relationBit a b)) ,(at 4 4)) @ Lcom12 @ !! eex a @ !! eex b @ Lcom12 @ exp @ Lmpd (Lsyl anr anr) @ eord
				(exp @ orrd @ Lsyl (bi1i mSetEq) @ mEqTrd ,tp @ mEqTrd (sylc xPairEq (Lsyl anl anr) (Lsyl anr anr))
					(opsSym ,(at 6 2)))
				(exp @ orld @ Lsyl (bi1i mMember) @ Lsyl (!! eex x @ mpbid (Lsyl xClel @ Lsyl (bi1i mSetEq) anl) anr) @
					Lsyl (bi1i (!! df_clel x)) @ sylc xElL (opsSym ,tp) @ sylc xElR (opsSym ,(at 6 1)) (Lsyl anr anr))))
		(define S1 (pS V `(abp_setSet xSetS ,(pS V VS)) V))
		(define wits
			`((s ,(pS V V KS)) (t ,(pS Z S1)) (m ,V) (g ,V) (k ,KS) (e ,Z) (r ,S1) (x ,V) (f ,FS) (j ,V) (v ,VS) (n ,V)
				(n1 ,(n 64)) (z ,V) (a1 ,V) (b1 ,V) (w1 ,(n 64)) (x1 ,V) (y ,V)))
		(define d (length wits))
		(define (w name)
			(let ((i (- d (length (memq name (reverse (map car wits)))))))
				(if (= i 0) 'anr (list 'Lsyl 'anr (up i)))))
		(define (fst p) (list 'Lsyl 'anl p))
		(define (snd p) (list 'Lsyl 'anr p))
		(define hyp (up d))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,(congr-name f) ,(ands ps)))
		(define (to a b) (list 'mEqTrd a (list 'opsSym b)))
		(define (same a b) (list 'mEqTrd (w a) (list 'opsSym (w b))))
		(define (by eq p) (list 'mpbird eq p))
		(define (ex names p) (foldr (λ (x p) (list 'Lsyl (list '!! 'iex x) p)) p names))
		(define (dummies k) (map (λ (i) (string->symbol (string-append "q" (number->string i)))) (iota 1 1 (+ k 1))))
		# PRE with the bound names of the disjuncts not taken, as many as it leaves
		(define (named pre) (fold (λ (t k) (tac-orelse t (with-dummies ,(dummies k) pre))) (with-dummies ,(dummies 0) pre) (iota 1 1 13)))
		(define int2
			(ex '(a1 b1 w1 x1 y)
				`(iand
					(iand
						,(by (cg 'yb_at (w 'g) (w 'a1) (cg 'yb_bv (w 'w1)) (w 'x1)) (fst (fst hyp)))
						,(by (cg 'yb_at (w 'g) (w 'b1) (cg 'yb_bv (w 'w1)) (w 'y)) (snd (fst hyp))))
					(orld (orld (orld (orld (orld (orld
						(iand ,(to (w 'f) (cg 'yb_add (w 'a1) (w 'b1)))
							(iand ,(same 'n1 'w1)
								,(by (cg 'paRem (cg 'pAdd (w 'x1) (w 'y)) (cg 'pow2 (w 'w1)) (w 'z)) (fst (snd hyp))))))))))))))
		(define int
			(ex '(n1 z)
				`(iand
					(iand ,(to (w 'v) (cg 'pr (cg 'yb_bv (w 'n1)) (w 'z))) ,(by (cg 'yb_bits (w 'n1) (w 'z)) (snd (snd hyp))))
					(orld (orld (orld ,int2))))))
		(define body
			(ex '(s t)
				`(iand (iand ,(w 's) ,(w 't))
					,(ex '(m g k e r)
						`(iand
							(iand ,(to (w 's) (cg 'yb_state (w 'm) (w 'g) (w 'k))) ,(to (w 't) (cg 'pr (w 'e) (w 'r))))
							(orld (orld
								,(ex '(x f j v n)
									`(iand
										(orld (orld (iand (orld (orrd ,int)) (iand ,(same 'n 'm) ,(w 'e)))))
										(orld
											(iand ,(to (w 'k) (cg 'yb_let (w 'x) (w 'f) (w 'j)))
												(iand (mpbird (noteqd (Lsyl Teqeq1 ,(w 'v))) (La1i (xPairNe (xSetP ,Z ,(n 64)))))
													,(to (w 'r) (cg 'yb_state (w 'n) (cg 'yb_set (w 'g) (w 'x) (w 'v)) (w 'j)))))))))))))))
		(theorem F pub abp_ybAdd ((P L class) (mm gg xx yy zz jj vy vz sv set))
			#"(yb_at gg yy (yb_bv u40) vy /\ yb_at gg zz (yb_bv u40) vz) /\ (paRem (pAdd vy vz) (pow2 u40) sv /\ yb_bits u40 sv) -> pr (yb_state mm gg (yb_let xx (yb_add yy zz) jj)) (pr mz (yb_state mm (yb_set gg xx (pr (yb_bv u40) sv)) jj)) e. yb_step P L"
			# the bound names of the disjuncts not taken
			(with-dummies (q1 q2 q3 q4 q5)
				(foldr (λ (x body) (list '!! 'opsUse (car x) (list 'La1i (cadr x)) body))
					`(Lsyl (!! xRelI s t ,(pS V V KS) ,(pS Z S1)) ,body) wits)))
		# The step at `let` and at `do`, from the op's. The context has the premise, then s, t, k and r as their terms
		(define (step-at k-set r-set disjunct)
			(let* ((w (λ (i) (at 4 i)))
					(body
						(ex '(s t)
							`(iand (iand ,(w 1) ,(w 2))
								,(ex '(m g k e r)
									`(iand
										(iand (mEqTrd ,(w 1) (opsSym ,(cg 'yb_state '(La1i mEqId) '(La1i mEqId) (w 3))))
											(mEqTrd ,(w 2) (opsSym ,(cg 'pr '(La1i mEqId) (w 4)))))
										(orld (orld ,(ex '(x f j v n) `(iand (Lsyl anl ,(up 4)) ,(disjunct w (up 4)))))))))))
					(ws `((s ,(pS V V k-set)) (t ,(pS V r-set)) (k ,k-set) (r ,r-set))))
				(with-dummies (q1 q2 q3 q4 q5)
					(foldr (λ (x body) (list '!! 'opsUse (car x) (list 'La1i (cadr x)) body))
						`(Lsyl (!! xRelI s t ,(pS V V k-set) ,(pS V r-set)) ,body) ws))))
		(theorem F pub abp_ybLet ((P L class) (bound m g x f j v n e set))
			#"yb_op P L f g m v n e /\ ~ v = mz -> pr (yb_state m g (yb_let x f j)) (pr e (yb_state n (yb_set g x v) j)) e. yb_step P L"
			(step-at (pS (n 5) V V V) (pS V `(abp_setSet xSetS ,(pS V V)) V)
				(λ (w h) `(orld (iand ,(w 3) (iand (Lsyl anr ,h) ,(w 4)))))))
		(theorem F pub abp_ybDo ((P L class) (bound m g f j v n e set))
			#"yb_op P L f g m v n e /\ v = mz -> pr (yb_state m g (yb_do f j)) (pr e (yb_state n g j)) e. yb_step P L"
			(step-at (pS (n 6) V V) (pS V V V)
				(λ (w h) `(orrd (iand ,(w 3) (iand (Lsyl anr ,h) ,(w 4)))))))
		# The step at a body's end, the premise H, then s, t, k, e and r as their terms; the disjunct from them
		(define (step-end k-set e-set r-set disjunct)
			(let* ((w (λ (i) (at 5 i)))
					(h (up 5))
					(body
						(ex '(s t)
							`(iand (iand ,(w 1) ,(w 2))
								,(ex '(m g k e r)
									`(iand
										(iand (mEqTrd ,(w 1) (opsSym ,(cg 'yb_state '(La1i mEqId) '(La1i mEqId) (w 3))))
											(mEqTrd ,(w 2) (opsSym ,(cg 'pr (w 4) (w 5)))))
										,(disjunct w h))))))
					(ws `((s ,(pS V V k-set)) (t ,(pS e-set r-set)) (k ,k-set) (e ,e-set) (r ,r-set))))
				(named
					(foldr (λ (x body) (list '!! 'opsUse (car x) (list 'La1i (cadr x)) body))
						`(Lsyl (!! xRelI s t ,(pS V V k-set) ,(pS e-set r-set)) ,body) ws))))
		(theorem F pub abp_ybExit ((P L class) (bound m g c w set))
			#"yb_at g c (yb_bv u40) w -> pr (yb_state m g (linux_amd64_exit c)) (pr (linux_amd64_exitEvent w) mz) e. yb_step P L"
			(step-end (pS (n 4) (n 3) V) (pS (n 60) V) Z
				(λ (w h) `(orld (orrd ,(ex '(c w) `(iand ,(w 3) (iand ,h (iand ,(w 4) ,(w 5))))))))))
		(define (branch arm)
			(step-end (pS (n 7) V V V) Z (pS V V V)
				(λ (w h) `(orrd (iand ,(w 4) (orld ,(ex '(c i j) `(iand ,(w 3) (,arm (iand ,h ,(w 5)))))))))))
		(theorem F pub abp_ybBranch1 ((P L class) (bound m g c i j set))
			#"yb_at g c (yb_bv u1) u1 -> pr (yb_state m g (yb_branch c i j)) (pr mz (yb_state m g i)) e. yb_step P L"
			(branch 'orld))
		(theorem F pub abp_ybBranch0 ((P L class) (bound m g c i j set))
			#"yb_at g c (yb_bv u1) mz -> pr (yb_state m g (yb_branch c i j)) (pr mz (yb_state m g j)) e. yb_step P L"
			(branch 'orrd))
		(define (jump arm)
			(step-end (pS (n 8) V V) Z (pS V 'ha V)
				(λ (w h) `(orrd (iand ,(w 4) (orrd ,(ex '(a j) `(iand (iand (Lsyl anl ,h) ,(w 5)) ,(arm w h)))))))))
		(theorem F pub abp_ybJump ((P L class) (bound m g b a j set) (ha #"xSet (yb_args g a)"))
			#"yb_argsOk g a /\ pr b (pr (yb_types (yb_args g a)) j) e. P -> pr (yb_state m g (yb_jump b a)) (pr mz (yb_state m (yb_args g a) j)) e. yb_step P L"
			(jump (λ (w h) `(orld ,(ex '(b) `(iand ,(w 3) (Lsyl anr ,h)))))))
		(theorem F pub abp_ybJumpInd ((P L class) (bound m g c a j w set) (ha #"xSet (yb_args g a)"))
			#"yb_argsOk g a /\ (yb_at g c (yb_code (yb_types (yb_args g a))) w /\ yb_blockAt P L (yb_types (yb_args g a)) w j) -> pr (yb_state m g (yb_jumpInd c a)) (pr mz (yb_state m (yb_args g a) j)) e. yb_step P L"
			(step-end (pS (n 9) V V) Z (pS V 'ha V)
				(λ (w h) `(orrd (iand ,(w 4) (orrd ,(ex '(a j) `(iand (iand (Lsyl anl ,h) ,(w 5)) (orrd ,(ex '(c w) `(iand ,(w 3) (Lsyl anr ,h))))))))))))))
