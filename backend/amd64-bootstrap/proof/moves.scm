# The runs of the block ends that move arguments, jump and jumpInd: by induction over the moves
(define-library (backend amd64-bootstrap proof moves)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt bkM-ne bkM-mul)
		(prefix (only (backend amd64-bootstrap proof top) F) backend/amd64-bootstrap/proof/top:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/moves"))
		(import-unit F backend/amd64-bootstrap/proof/top:F)
		(define (n k) `(La1i ,(bkM-nat k)))
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (pth . steps) (fold (λ (acc st) (list 'Lsyl st acc)) (car steps) (cdr steps)))
		(define (exps k body) (if (= k 0) body (list 'exp (exps (- k 1) body))))
		# P in a context K conjuncts deeper
		(define (sh k p) (if (= k 0) p `(Lsyl ,(sh (- k 1) p) anl)))
		# pNat X -> paRem X word_mod64 (a64_wrap X), from NAT proving it in the context
		(define (wrap-rem nat)
			`(Lsyl (Lmpd (ax_mp word_m64Positive (ax_mp word_mod64Nat word_remTotal))
				(!! opsElim r (exp (mpbird (Lsyl word_remCongR (Lsyl bkM_wrapEq (iand (Lsyl indNatCv anrl) anrr))) anrr)))) ,nat))

		# CTX -> E. VS M -> Q from CORE at CTX /\ M; a var `(keep v)` stays, Q then E. v of it
		(define (elim vars core)
			(foldr (λ (v c) (if (pair? v) `(!! eximd ,(cadr v) ,c) `(Lcom12 (!! eex ,v (Lcom12 ,c))))) `(exp ,core) vars))
		(define (uses path vars core) `(Lmpd ,path ,(elim vars core)))

		# Linear sums of numeral multiples of atoms. ENV lists (ATOM NAT) or (ATOM NAT EXPR EQ), NAT proving pNat ATOM and
		# EQ ATOM = EXPR in the context. A normal form is (C . MONOS), MONOS (KEY COEF NAT) the outermost first, by KEY
		# descending; its term C + c1 a1 + ... nested to the left
		(define (num-val e)
			(cond ((eq? e 'mz) 0)
				((symbol? e) (let ((s (symbol->string e)))
					(and (> (string-length s) 1) (eq? (string-ref s 0) #\u) (string->number (substring s 1 (string-length s)) 16))))
				((and (pair? e) (memq (car e) '(Tb0 Tb1)) (pair? (cdr e)) (null? (cddr e)))
					(let ((v (num-val (cadr e)))) (and v (if (eq? (car e) 'Tb0) (* 2 v) (+ 1 (* 2 v))))))
				(else #f)))
		(define (ser x) (cond ((symbol? x) (symbol->string x)) ((pair? x) (fold (λ (a y) (string-append a " " (ser y))) "(" x))
			((number? x) (number->string x 10)) (else "?")))
		(define (key<? a b) (string<? (ser a) (ser b)))
		(define (pf-chain a b) (cond ((not a) b) ((not b) a) (else `(mEqTrd ,a ,b))))
		(define (pf-sym a) (and a `(opsSym ,a)))
		(define (add-cong l r) (cond ((and l r) `(Taddeqd ,l ,r)) (l `(Lsyl Taddeq1 ,l)) (r `(Taddeq2d ,r)) (else #f)))
		(define (nat-add a b) `(sylc pAddNat ,a ,b))
		(define (nat-mul a b) `(sylc pMulNat ,a ,b))
		(define (env-get env a) (let ((r (assoc a env))) (or r (error "moves: no natural for" (ser a)))))
		(define (nat-of e env)
			(cond ((num-val e) (n (num-val e)))
				((and (pair? e) (eq? (car e) 'pAdd)) (nat-add (nat-of (cadr e) env) (nat-of (caddr e) env)))
				((and (pair? e) (eq? (car e) 'pMul)) (nat-mul (nat-of (cadr e) env) (nat-of (caddr e) env)))
				((and (pair? e) (eq? (car e) 'ms)) `(Lsyl pSuccNat ,(nat-of (cadr e) env)))
				((and (pair? e) (eq? (car e) 'abp_cell)) (nat-of `(pAdd u10000000 (pMul u8 ,(cadr e))) env))
				(else (cadr (env-get env e)))))
		(define (mono-nat m) (nat-mul (n (cadr m)) (caddr m)))
		(define (nf-nat nf) (foldr (λ (m acc) (nat-add acc (mono-nat m))) (n (car nf)) (cdr nf)))
		(define (nf-rest nf) (cons (car nf) (cddr nf)))
		# T(NF) + K = T(NF with K more), K a numeral
		(define (ins-const nf k)
			(if (null? (cdr nf)) (cons (cons (+ (car nf) k) '()) `(La1i ,(bkM-add (car nf) k)))
				(let* ((r (ins-const (nf-rest nf) k)) (m (cadr nf)))
					(cons (cons (caar r) (cons m (cdar r)))
						(pf-chain `(abp_mvSwap ,(nf-nat (nf-rest nf)) ,(mono-nat m) ,(n k)) `(Lsyl Taddeq1 ,(cdr r)))))))
		# T(NF) + M = T(NF with M)
		(define (ins-mono nf m)
			(if (null? (cdr nf)) (cons (cons (car nf) (list m)) #f)
				(let ((top (cadr nf)) (rest (nf-rest nf)))
					(cond ((key<? (car top) (car m)) (cons (cons (car nf) (cons m (cdr nf))) #f))
						((equal? (car top) (car m))
							(let ((m2 (list (car m) (+ (cadr top) (cadr m)) (caddr m))))
								(cons (cons (car nf) (cons m2 (cddr nf)))
									(pf-chain `(Daddass ,(nf-nat rest) ,(mono-nat top) ,(mono-nat m))
										`(Taddeq2d ,(pf-chain `(opsSym (Daddmul ,(n (cadr top)) ,(n (cadr m)) ,(caddr m)))
											`(Lsyl Tmuleq1 (La1i ,(bkM-add (cadr top) (cadr m))))))))))
						(else (let ((r (ins-mono rest m)))
							(cons (cons (caar r) (cons top (cdar r)))
								(pf-chain `(abp_mvSwap ,(nf-nat rest) ,(mono-nat top) ,(mono-nat m)) (add-cong (cdr r) #f)))))))))
		(define (nf-add a b)
			(if (null? (cdr b)) (ins-const a (car b))
				(let* ((rest (nf-rest b)) (top (cadr b)) (r (nf-add a rest)) (s (ins-mono (car r) top)))
					(cons (car s) (pf-chain `(opsSym (Daddass ,(nf-nat a) ,(nf-nat rest) ,(mono-nat top)))
						(pf-chain (add-cong (cdr r) #f) (cdr s)))))))
		(define (nf-mul k a)
			(if (null? (cdr a)) (cons (cons (* k (car a)) '()) `(La1i ,(bkM-mul k (car a))))
				(let* ((rest (nf-rest a)) (top (cadr a)) (r (nf-mul k rest))
						(m2 (list (car top) (* k (cadr top)) (caddr top))))
					(cons (cons (caar r) (cons m2 (cdar r)))
						(pf-chain `(Dmuladd ,(n k) ,(nf-nat rest) ,(mono-nat top))
							(add-cong (cdr r) (pf-chain `(opsSym (Dmulass ,(n k) ,(n (cadr top)) ,(caddr top)))
								`(Lsyl Tmuleq1 (La1i ,(bkM-mul k (cadr top)))))))))))
		# (NF . EQ), EQ proving E = T(NF), #f for the same term
		(define (norm e env)
			(let ((v (num-val e)))
				(cond (v (cons (cons v '()) #f))
					((and (pair? e) (eq? (car e) 'pAdd))
						(let* ((a (norm (cadr e) env)) (b (norm (caddr e) env)) (s (nf-add (car a) (car b))))
							(cons (car s) (pf-chain (add-cong (cdr a) (cdr b)) (cdr s)))))
					((and (pair? e) (eq? (car e) 'pMul) (num-val (cadr e)))
						(let* ((a (norm (caddr e) env)) (s (nf-mul (num-val (cadr e)) (car a))))
							(cons (car s) (pf-chain (and (cdr a) `(Tmuleq2d ,(cdr a))) (cdr s)))))
					((and (pair? e) (eq? (car e) 'pMul) (num-val (caddr e)))
						(let ((a (norm `(pMul ,(caddr e) ,(cadr e)) env)))
							(cons (car a) (pf-chain `(Dmulcom ,(nat-of (cadr e) env) ,(nat-of (caddr e) env)) (cdr a)))))
					((and (pair? e) (eq? (car e) 'ms))
						(let ((a (norm `(pAdd ,(cadr e) u1) env)))
							(cons (car a) (pf-chain `(mEqTrd (opsSym (Dadd12 ,(nat-of (cadr e) env))) (Taddeq2d (opsSym Db10))) (cdr a)))))
					((and (pair? e) (eq? (car e) 'abp_cell)) (norm `(pAdd u10000000 (pMul u8 ,(cadr e))) env))
					(else (let ((r (env-get env e)))
						(if (pair? (cddr r))
							(let ((a (norm (caddr r) env))) (cons (car a) (pf-chain (cadddr r) (cdr a))))
							(cons (list 0 (list e 1 (cadr r)))
								`(opsSym (mEqTrd (Dadd01 ,(nat-mul (n 1) (cadr r))) (mEqTrd (Lsyl Tmuleq1 Db10) (Dmul11 ,(cadr r))))))))))))
		(define (nf-equal? a b)
			(and (= (car a) (car b)) (= (length a) (length b))
				(let loop ((x (cdr a)) (y (cdr b))) (or (null? x) (and (equal? (caar x) (caar y)) (= (cadar x) (cadar y)) (loop (cdr x) (cdr y)))))))
		# CTX -> A = B
		(define (eqn a b env)
			(let ((x (norm a env)) (y (norm b env)))
				(if (nf-equal? (car x) (car y)) (or (pf-chain (cdr x) (pf-sym (cdr y))) '(La1i mEqId))
					(error "moves: not equal" (ser a) (ser b)))))
		# B - A as a normal form, every coefficient of A at most that in B
		(define (nf-sub b a)
			(let loop ((bm (reverse (cdr b))) (am (reverse (cdr a))) (out '()))
				(cond ((null? am) (cons (- (car b) (car a)) (append (reverse bm) out)))
					((null? bm) (error "moves: no difference"))
					((equal? (caar bm) (caar am))
						(let ((c (- (cadar bm) (cadar am))))
							(if (< c 0) (error "moves: no difference")
								(loop (cdr bm) (cdr am) (if (= c 0) out (cons (list (caar bm) c (caddr (car bm))) out))))))
					(else (loop (cdr bm) am (cons (car bm) out))))))
		(define (lit k) (cond ((= k 0) 'mz) ((= k 1) 'u1) ((even? k) `(Tb0 ,(lit (quotient k 2)))) (else `(Tb1 ,(lit (quotient k 2))))))
		(define (nf-term nf) (foldr (λ (m acc) `(pAdd ,acc (pMul ,(lit (cadr m)) ,(car m)))) (lit (car nf)) (cdr nf)))
		# the difference D of B over A, with CTX -> pNat D and CTX -> pAdd A D = B
		(define (gap a b env)
			(let* ((d (nf-sub (car (norm b env)) (car (norm a env)))) (t (nf-term d)))
				(list t (nf-nat d) (eqn `(pAdd ,a ,t) b env))))
		# CTX -> paLT A B
		(define (lt a b env)
			(let ((g (gap `(ms ,a) b env))) `(word_ltI ,(cadr g) ,(caddr g))))
		# CTX -> A = B \/ paLT A B
		(define (le a b env)
			(let ((g (gap a b env))) `(bytes_gapCases ,(nat-of a env) ,(cadr g) ,(caddr g))))
		# CTX -> ~ paLT A B, B at most A
		(define (nlt a b env)
			(let ((g (gap b a env)))
				`(mpbid (noteqd (Lsyl word_ltCongL ,(caddr g))) (sylc ordAddNot ,(nat-of b env) ,(cadr g)))))

		(def F abp_mvKeep ((E W K M class) (dummy i o p set)) wff
			#"elf_image M E = W /\ ((mem_raw_readable M u10000000 u10000 /\ A. i A. o A. p (bytes_at M i o -> bytes_at M i p -> o = p)) /\ A. i A. o ((paLT i u10000000 \/ ~ paLT i (pAdd u10000000 u10000)) -> (bytes_at M i o <-> bytes_at K i o)))")
		(def F local abp_mvRegs ((R S class) (dummy i set)) wff #"A. i (~ i = cpu_rsp -> x_reg S i = x_reg R i)")

		(theorem F abp_mvMovC ((R S J T T2 class)) #"T = T2 -> (x_movEffect R S J T <-> x_movEffect R S J T2)" (proof (by congr)))
		(theorem F abp_mvStC ((K A A2 L X K2 class))
			#"A = A2 -> (mem_raw_storeRel K A L X K2 <-> mem_raw_storeRel K A2 L X K2)" (proof (by congr)))
		(theorem F abp_mvLdC ((K A A2 L X class)) #"A = A2 -> (mem_raw_loadRel K A L X <-> mem_raw_loadRel K A2 L X)" (proof (by congr)))
		(theorem F abp_mvSxC ((A A2 H D class)) #"A = A2 -> (cpu_sx A H D <-> cpu_sx A2 H D)" (proof (by congr)))
		(theorem F abp_mvD4C ((W P I J class)) #"I = J -> cpu_d4 W P I = cpu_d4 W P J" (proof (by congr)))

		(theorem F abp_mvRip ((Q J class))
			#"pNat Q -> pNat J -> pAdd (pAdd Q (pMul (Tb0 (Tb1 u1)) J)) (pAdd (pAdd u1 u1) u4) = pAdd Q (pMul (Tb0 (Tb1 u1)) (ms J))"
			`(exp @ mEqTrd (Taddeq2d (La1i ,(bkM-add 2 4))) @ mEqTrd (Daddass anl (sylc pMulNat ,(n 6) anr) ,(n 6))
				(Taddeq2d @ opsSym @ DmulS2 ,(n 6) anr)))
		# The registers but rsp stay those of `R`
		(theorem F abp_mvRegsT ((R S S2 T class) (bound i set))
			#"abp_mvRegs R S -> x_movEffect S S2 cpu_rsp T -> abp_mvRegs R S2 /\ x_reg S2 cpu_rsp = T"
			(with-dummies (j) '(exp @ iand
				(!! iald i @ exp @ mEqTrd (Lmpd anr @ Lsyl (!! eal i) @ Lsyl anr @ Lsyl anr anl) (Lmpd anr @ Lsyl (!! eal i) @ Lsyl anl anl))
				(Lsyl anl anr))))
		(theorem F abp_mvRegC ((S J K class)) #"J = K -> x_reg S J = x_reg S K" (proof (by congr)))
		(theorem F abp_mvRbx ((R S class) (bound i set))
			#"abp_mvRegs R S -> x_reg R cpu_rbx = u10000000 -> x_reg S cpu_rbx = u10000000"
			`(exp @ !! opsUseNat i (La1i ,(bkM-nat 3)) @ mEqTrd (opsSym @ Lsyl abp_mvRegC anrr) @
				mEqTrd (Lmpd (mpbird (noteqd @ Lsyl Teqeq1 anrr) (La1i ,(bkM-ne 3 4))) @ Lsyl (!! eal i) anll) @ mEqTrd (Lsyl abp_mvRegC anrr) anlr))
		# rsp - 8 by the wrap of PUSH, rsp being 8 or more
		(theorem F abp_mvWrap8 ((T0 H class) (bound r set))
			#"x_word T0 -> pNat H -> paLT (pAdd H u8) word_mod64 -> a64_wrap (pAdd T0 u8) = pAdd H u8 -> T0 = H"
			(let* ((xw (up 3)) (nH (at 3 1)) (lt (at 3 2)) (eq (at 3 3)) (nH8 `(sylc pAddNat ,nH ,(n 8))))
				`(exp @ exp @ exp @ word_subUniqueD (La1i word_mod64Nat) ,nH8 (Lsyl anl ,xw) ,nH ,(n 8) (Lsyl anr ,xw)
					(abp_leLt ,nH ,(n 8) (La1i mEqId) ,lt)
					(mpbid (Lsyl word_remCongR ,eq) ,(wrap-rem `(sylc pAddNat (Lsyl anl ,xw) ,(n 8))))
					(Lmpd ,lt (sylc word_remSmall (La1i word_mod64Nat) ,nH8)))))
		# PUSH [cell Y] at rsp H + 8: rsp to H, the word loaded from the cell, if it is one, stored at H
		(theorem F abp_mvPushI ((W P R K N S K2 Y H class) (bound a x d t r set))
			#"cpu_ins W P R K N S K2 -> abp_kPush W P Y -> x_reg R cpu_rbx = u10000000 -> (pNat H /\ (x_reg R cpu_rsp = pAdd H u8 /\ paLT (pAdd H u8) word_mod64)) -> E. x ((N = pAdd P (pAdd (pAdd u1 u1) u4) /\ x_movEffect R S cpu_rsp H) /\ (mem_raw_storeRel K H u8 x K2 /\ ((pNat Y /\ paLT Y u1000) -> mem_raw_loadRel K (abp_cell Y) u8 x)))"
			(let* ((ins (up 3)) (kp (at 3 1)) (rbx (at 3 2)) (rh (at 3 3))
					(m (sh 1 'anr)) (pt 'anr)
					(rh5 (sh 2 rh))
					(tH `(Lmpd (mEqTrd ,(pth pt 'anl 'anr) ,(pth rh5 'anr 'anl))
						(Lmpd ,(pth rh5 'anr 'anr) (Lmpd ,(pth rh5 'anl) (Lsyl (!! abp_mvWrap8 r) ,(pth pt 'anl 'anl))))))
					(m6 (sh 1 m)) (g 'anr)
					(d4 `(mEqTrd (Lsyl abp_mvD4C (La1i ,(bkM-add 1 1))) ,(pth (sh 3 kp) 'anr 'anr)))
					(sx `(mpbid (Lsyl abp_mvSxC ,d4) ,(pth m6 'anl 'anl 'anr)))
					(cell `(Lmpd ,sx (Lmpd ,(pth g 'anr) (Lsyl abp_cellAt ,(pth g 'anl)))))
					(a-is `(mEqTrd ,(pth m6 'anl 'anr 'anl) (mEqTrd (Lsyl bkM_wrapCong (Lsyl Taddeq1 ,(sh 3 rbx))) ,cell)))
					(core `(iand (iand ,(pth m 'anl 'anr 'anr) (mpbid (Lsyl abp_mvMovC ,tH) ,(pth pt 'anr 'anr)))
						(iand (mpbid (Lsyl abp_mvStC ,tH) ,(pth pt 'anr 'anl))
							(exp (mpbid (Lsyl abp_mvLdC ,a-is) ,(pth m6 'anr 'anl)))))))
				(exps 3 (uses `(sylc (!! abp_pushCell a x d) (Lsyl anl ,kp) ,ins) '(a (keep x) d)
					(uses (pth 'anr 'anr 'anr) '(t) core)))))
		(theorem F abp_mvStVC ((K A L X X2 K2 class))
			#"X = X2 -> (mem_raw_storeRel K A L X K2 <-> mem_raw_storeRel K A L X2 K2)" (proof (by congr)))
		# POP [cell Q0]: the word at rsp to the cell, rsp 8 up
		(theorem F abp_mvPopI ((W P R K N S K2 Q0 class) (bound a x t d set))
			#"cpu_ins W P R K N S K2 -> abp_kPop W P Q0 -> x_reg R cpu_rbx = u10000000 -> (pNat Q0 /\ paLT Q0 u1000) -> (pNat (x_reg R cpu_rsp) /\ paLT (pAdd (x_reg R cpu_rsp) u8) word_mod64) -> E. x ((N = pAdd P (pAdd (pAdd u1 u1) u4) /\ x_movEffect R S cpu_rsp (pAdd (x_reg R cpu_rsp) u8)) /\ (mem_raw_loadRel K (x_reg R cpu_rsp) u8 x /\ mem_raw_storeRel K (abp_cell Q0) u8 x K2))"
			(let* ((ins (up 4)) (kp (at 4 1)) (rbx (at 4 2)) (gq (sh 1 (at 4 3))) (rs (sh 1 (at 4 4)))
					(pop (pth 'anr 'anr 'anl 'anl))
					(t-is `(mEqTrd ,(pth pop 'anr) (sylc bkM_wrapId (sylc pAddNat ,(pth rs 'anl) ,(n 8)) ,(pth rs 'anr))))
					(d4 `(mEqTrd (Lsyl abp_mvD4C (La1i ,(bkM-add 1 1))) ,(pth (sh 1 kp) 'anr 'anr)))
					(sx `(mpbid (Lsyl abp_mvSxC ,d4) ,(pth 'anr 'anl 'anl 'anr)))
					(cell `(Lmpd ,sx (Lmpd ,(pth gq 'anr) (Lsyl abp_cellAt ,(pth gq 'anl)))))
					(a-is `(mEqTrd ,(pth 'anr 'anl 'anr 'anl) (mEqTrd (Lsyl bkM_wrapCong (Lsyl Taddeq1 ,(sh 1 rbx))) ,cell))))
				(exps 4 (uses `(sylc (!! abp_popCell a x t d) (Lsyl anl ,kp) ,ins) '(a (keep x) t d)
					`(iand (iand ,(pth 'anr 'anl 'anr 'anr) (mpbid (Lsyl abp_mvMovC ,t-is) ,(pth 'anr 'anr 'anl 'anr)))
						(iand ,(pth pop 'anl) (mpbid (Lsyl abp_mvStC ,a-is) ,(pth 'anr 'anr 'anr))))))))
		# PUSH imm32 of B below the sign bit, at rsp H + 8
		(theorem F abp_mvPush32I ((W P R K N S K2 B H class) (bound x t r set))
			#"cpu_ins W P R K N S K2 -> abp_kPush32 W P B -> paLT B u80000000 -> (pNat H /\ (x_reg R cpu_rsp = pAdd H u8 /\ paLT (pAdd H u8) word_mod64)) -> (N = pAdd (pAdd P u1) u4 /\ x_movEffect R S cpu_rsp H) /\ mem_raw_storeRel K H u8 B K2"
			(let* ((ins (up 3)) (kp (at 3 1)) (lt (at 3 2)) (rh (at 3 3)) (m (sh 1 'anr)) (pt 'anr) (rh5 (sh 2 rh))
					(xB `(Lmpd (mpbid (Lsyl abp_mvSxC ,(pth (sh 2 kp) 'anr 'anr)) ,(pth m 'anl 'anl 'anr)) (Lsyl abp_sxPos ,(sh 2 lt))))
					(tH `(Lmpd (mEqTrd ,(pth pt 'anl 'anr) ,(pth rh5 'anr 'anl))
						(Lmpd ,(pth rh5 'anr 'anr) (Lmpd ,(pth rh5 'anl) (Lsyl (!! abp_mvWrap8 r) ,(pth pt 'anl 'anl)))))))
				(exps 3 (uses `(sylc (!! abp_push32 x) (Lsyl anl ,kp) ,ins) '(x)
					(uses (pth 'anr 'anr) '(t)
						`(iand (iand ,(pth m 'anl 'anr) (mpbid (Lsyl abp_mvMovC ,tH) ,(pth pt 'anr 'anr)))
							(mpbid (Lsyl abp_mvStVC ,xB) (mpbid (Lsyl abp_mvStC ,tH) ,(pth pt 'anr 'anl)))))))))
		# RET: to the word at rsp, rsp 8 up
		(theorem F abp_mvRetI ((W P R K N S K2 class) (bound x t set))
			#"cpu_ins W P R K N S K2 -> abp_kRet W P -> (pNat (x_reg R cpu_rsp) /\ paLT (pAdd (x_reg R cpu_rsp) u8) word_mod64) -> E. x ((N = x /\ K2 = K) /\ (mem_raw_loadRel K (x_reg R cpu_rsp) u8 x /\ x_movEffect R S cpu_rsp (pAdd (x_reg R cpu_rsp) u8)))"
			(let* ((rs (sh 1 (at 2 2)))
					(t-is `(mEqTrd ,(pth 'anr 'anl 'anr) (sylc bkM_wrapId (sylc pAddNat ,(pth rs 'anl) ,(n 8)) ,(pth rs 'anr)))))
				(exps 2 (uses `(sylc (!! abp_ret x t) ,(at 2 1) ,(up 2)) '((keep x) t)
					`(iand ,(pth 'anr 'anr 'anl) (iand ,(pth 'anr 'anl 'anl) (mpbid (Lsyl abp_mvMovC ,t-is) ,(pth 'anr 'anr 'anr))))))))
		(theorem F abp_mvLtS ((A B class)) #"pNat A -> pNat B -> paLT A (ms B) -> paLT A B \/ A = B"
			'(exp @ exp @ Lmpd (sylc ordSuccBound anll anr) @ eord
				(exp @ orrd @ mpbid (sylc pPeano2 an3l anllr) anr) (exp @ orld @ ordSuccDown an3l anllr anr)))
		(theorem F abp_mvLeLt ((A B C class)) #"pNat A -> (A = B \/ paLT A B) -> paLT B C -> paLT A C"
			'(exp @ exp @ Lmpd (Lsyl anr anl) @ eord (exp @ mpbird (Lsyl word_ltCongL anr) (Lsyl anr anl))
				(exp @ Lmpd (Lsyl anr anl) @ Lmpd anr @ Lsyl ordTrans (Lsyl anl @ Lsyl anl anl))))
		(theorem F abp_mvLtLe ((A B C class)) #"pNat A -> paLT A B -> (B = C \/ paLT B C) -> paLT A C"
			'(exp @ exp @ Lmpd anr @ eord (exp @ mpbid (Lsyl ordLtCongR anr) (Lsyl anr @ Lsyl anl anl))
				(exp @ Lmpd anr @ Lmpd (Lsyl anr @ Lsyl anl anl) @ Lsyl ordTrans (Lsyl anl @ Lsyl anl anl))))
		# A window of 8 octets within the second segment holds no address outside it
		(theorem F abp_mvOut ((T0 class) (i set) (bound j set))
			#"pNat T0 -> (u10000000 = T0 \/ paLT u10000000 T0) -> (pAdd T0 u8 = pAdd u10000000 u10000 \/ paLT (pAdd T0 u8) (pAdd u10000000 u10000)) -> (paLT i u10000000 \/ ~ paLT i (pAdd u10000000 u10000)) -> ~ seq_win T0 u8 i"
			(let* ((nT (sh 2 (up 3))) (lo (sh 2 (at 3 1))) (hi (sh 2 (at 3 2))) (w (sh 1 'anr))
					(nj `(Lsyl indNatCv ,(pth w 'anl 'anl))) (eq (pth w 'anr)) (n0 (n #x10000000))
					(le `(bytes_gapCases ,nT ,nj ,eq))
					(t-lt `(Lmpd anr (Lmpd ,le (Lsyl abp_mvLeLt ,nT))))
					(k1 `(sylc absurd (Lsyl ordIrrefl ,n0) (Lmpd ,t-lt (Lmpd ,lo (Lsyl abp_mvLeLt ,n0)))))
					(nI `(mpbid (Lsyl bNatCong ,eq) (sylc pAddNat ,nT ,nj)))
					(i-lt `(mpbid (Lsyl word_ltCongL ,eq) (bytes_shiftLt ,nT ,nj ,(pth w 'anl 'anr))))
					(k2 `(sylc absurd anr (Lmpd ,hi (Lmpd ,i-lt (Lsyl abp_mvLtLe ,nI))))))
				(exps 3 `(!! nexd j @ inotda @ Lmpd ,(sh 1 (at 3 3)) @ eord (exp ,k1) (exp ,k2)))))
		# A store there keeps `abp_mvKeep`
		(theorem F abp_mvKeepSt ((E W K M M2 T0 X class) (bound i o p j set))
			#"abp_mvKeep E W K M -> elf_image M2 E = W -> pNat T0 -> (u10000000 = T0 \/ paLT u10000000 T0) -> (pAdd T0 u8 = pAdd u10000000 u10000 \/ paLT (pAdd T0 u8) (pAdd u10000000 u10000)) -> mem_raw_storeRel M T0 u8 X M2 -> abp_mvKeep E W K M2"
			(let* ((kp (up 5)) (nT (at 5 2)) (lo (at 5 3)) (hi (at 5 4)) (st (at 5 5))
					(win `(Lmpd anr (Lmpd ,(sh 1 hi) (Lmpd ,(sh 1 lo) (Lsyl (!! abp_mvOut j) ,(sh 1 nT))))))
					(old `(Lmpd anr (Lsyl (!! eal o) (Lsyl (!! eal i) ,(pth (sh 1 kp) 'anr 'anr))))))
				(with-dummies (a b c d) (exps 5 `(iand ,(at 5 1)
					(iand (iand (Lmpd ,(pth kp 'anr 'anl 'anl) (Lmpd ,st (Lsyl abp_readKeep ,nT)))
							(Lmpd ,st (Lmpd ,(pth kp 'anr 'anl 'anr) (Lsyl (!! abp_funKeep i o p) ,nT))))
						(!! iald i @ !! iald o @ exp @ bitrd (Lmpd ,(sh 1 st) (Lsyl abp_atKeep ,win)) ,old)))))))
		# A load through 2 windows of the same octets
		(theorem F abp_mvLoadT ((M A K B L V class))
			#"bytes_slice M A L = bytes_slice K B L -> mem_raw_loadRel K B L V -> mem_raw_loadRel M A L V"
			'(exp @ iand (iand (Lsyl anl @ Lsyl anl anr) (mpbird (Lsyl xSeqC anl) (Lsyl anr @ Lsyl anl anr)))
				(iand (Lsyl anl @ Lsyl anr anr) (mEqTrd anl (Lsyl anr @ Lsyl anr anr)))))
		# antecedent I of K, from 0, after `exps (K - 1)`
		(define (hyp k i) (if (= i 0) (up (- k 1)) (at (- k 1) i)))
		# an atom given by EQ as EXPR
		(define (by-def a expr eq env) (list a `(mpbird (Lsyl bNatCong ,eq) ,(nat-of expr env)) expr eq))
		(theorem F abp_mvSwap ((G wff) (X Y Z class) (hx #"G -> pNat X") (hy #"G -> pNat Y") (hz #"G -> pNat Z"))
			#"G -> pAdd (pAdd X Y) Z = pAdd (pAdd X Z) Y"
			'(mEqTrd (Daddass hx hy hz) @ mEqTrd (Taddeq2d @ Daddcom hy hz) @ opsSym @ Daddass hx hz hy))
		(theorem F abp_mvGap ((L A C B class))
			#"pNat L -> pNat A -> pNat C -> pAdd (ms A) C = B -> pAdd (pAdd (pAdd L (pMul u8 A)) u8) (pMul u8 C) = pAdd L (pMul u8 B)"
			(let* ((env0 `((L ,(hyp 4 0)) (A ,(hyp 4 1)) (C ,(hyp 4 2))))
					(env (cons (by-def 'B '(pAdd (ms A) C) `(opsSym ,(hyp 4 3)) env0) env0)))
				(exps 3 (eqn '(pAdd (pAdd (pAdd L (pMul u8 A)) u8) (pMul u8 C)) '(pAdd L (pMul u8 B)) env))))
		# F A1 ... An at CTX, each Ai proving its antecedent at CTX
		(define (app f a . as) (fold (λ (acc x) `(Lmpd ,x ,acc)) `(Lsyl ,f ,a) as))
		(define lo '(pAdd u10000000 u8000))
		(define top '(pAdd u10000000 u10000))
		(theorem F abp_mvSlC ((M M2 B L class)) #"M = M2 -> bytes_slice M B L = bytes_slice M2 B L" (proof (by congr)))
		(theorem F abp_mvSlA ((M B B2 L class)) #"B = B2 -> bytes_slice M B L = bytes_slice M B2 L" (proof (by congr)))
		(theorem F abp_mvCellC ((M Y Y2 class)) #"Y = Y2 -> bytes_slice M (abp_cell Y) u8 = bytes_slice M (abp_cell Y2) u8" (proof (by congr)))
		(theorem F abp_mvPrC ((X X2 Y A class)) #"X = X2 -> (pr X Y e. A <-> pr X2 Y e. A)" (proof (by congr)))
		(theorem F abp_mvKPushC ((W P P2 Y class)) #"P = P2 -> (abp_kPush W P Y <-> abp_kPush W P2 Y)" (proof (by congr)))
		(theorem F abp_mvKPopC ((W P P2 Y class)) #"P = P2 -> (abp_kPop W P Y <-> abp_kPop W P2 Y)" (proof (by congr)))
		(theorem F abp_mvLeC ((A B B2 class)) #"B = B2 -> ((A = B \/ paLT A B) <-> (A = B2 \/ paLT A B2))" (proof (by congr)))
		# A store elsewhere keeps a window of 8
		(theorem F abp_mvStKeep ((M A X M2 B class))
			#"pNat A -> pNat B -> (~ paLT B (pAdd A u8) \/ ~ paLT A (pAdd B u8)) -> mem_raw_storeRel M A u8 X M2 -> bytes_slice M2 B u8 = bytes_slice M B u8"
			`(exp @ exp @ exp @ mEqTrd (Lsyl abp_mvSlC ,(pth (hyp 4 3) 'anr 'anr)) @ Lmpd ,(hyp 4 2) @ sylc abp_sliceKeep ,(hyp 4 0) ,(hyp 4 1)))
		(theorem F abp_mvStAt ((M A X M2 class)) #"pNat A -> mem_raw_storeRel M A u8 X M2 -> bytes_slice M2 A u8 = mem_raw_le u8 X"
			'(exp @ Lsyl anr @ Lsyl anr @ sylc mem_raw_storeLoad anl anr))
		# A word of the stack, from 0x10008000 up, is above every cell
		(theorem F abp_mvCellLo ((Y F class) (bound d set))
			#"pNat Y -> paLT Y u1000 -> pNat F -> ~ paLT (pAdd (pAdd u10000000 u8000) F) (pAdd (abp_cell Y) u8)"
			(let* ((env `((Y ,(sh 1 (hyp 3 0))) (F ,(sh 1 (hyp 3 2))) (d (Lsyl indNatCv anrl))))
					(a2 `(pAdd (pAdd u10000000 (pMul u8 (pAdd (ms Y) d))) F))
					(eq `(Lsyl Taddeq1 (Taddeq2d (mEqTrd (Tmuleq2d anrr) (La1i ,(bkM-mul 8 #x1000)))))))
				(exps 2 `(!! opsUse d ,(hyp 3 1) (mpbid (noteqd (Lsyl word_ltCongL ,eq)) ,(nlt a2 '(pAdd (abp_cell Y) u8) env))))))
		(theorem F abp_mvCellKeep ((M F X M2 Y class) (bound d set))
			#"pNat F -> mem_raw_storeRel M (pAdd (pAdd u10000000 u8000) F) u8 X M2 -> (pNat Y /\ paLT Y u1000) -> bytes_slice M2 (abp_cell Y) u8 = bytes_slice M (abp_cell Y) u8"
			(let ((env `((F ,(hyp 3 0)) (Y ,(pth (hyp 3 2) 'anl)))))
				(exps 2 (app 'abp_mvStKeep (nat-of `(pAdd ,lo F) env) (nat-of '(abp_cell Y) env)
					`(Lsyl orr ,(app '(!! abp_mvCellLo d) (pth (hyp 3 2) 'anl) (pth (hyp 3 2) 'anr) (hyp 3 0))) (hyp 3 1)))))
		(theorem F abp_mvCellKeep2 ((M F X M2 Y class) (bound d set))
			#"pNat F -> mem_raw_storeRel M (abp_cell Y) u8 X M2 -> (pNat Y /\ paLT Y u1000) -> bytes_slice M2 (pAdd (pAdd u10000000 u8000) F) u8 = bytes_slice M (pAdd (pAdd u10000000 u8000) F) u8"
			(let ((env `((F ,(hyp 3 0)) (Y ,(pth (hyp 3 2) 'anl)))))
				(exps 2 (app 'abp_mvStKeep (nat-of '(abp_cell Y) env) (nat-of `(pAdd ,lo F) env)
					`(Lsyl orl ,(app '(!! abp_mvCellLo d) (pth (hyp 3 2) 'anl) (pth (hyp 3 2) 'anr) (hyp 3 0))) (hyp 3 1)))))
		# A word of the stack at H: within the second segment
		(theorem F abp_mvStk ((F H G class))
			#"pNat F -> pAdd (pAdd u10000000 u8000) F = H -> pNat G -> pAdd (pAdd H u8) G = pAdd u10000000 u10000 -> (pNat H /\ (u10000000 = H \/ paLT u10000000 H)) /\ ((pAdd H u8 = pAdd u10000000 u10000 \/ paLT (pAdd H u8) (pAdd u10000000 u10000)) /\ paLT (pAdd H u8) word_mod64)"
			(let* ((env0 `((F ,(hyp 4 0)) (G ,(hyp 4 2)))) (env (cons (by-def 'H `(pAdd ,lo F) `(opsSym ,(hyp 4 1)) env0) env0))
					(nh8 (nat-of '(pAdd H u8) env))
					(le-top `(bytes_gapCases ,nh8 ,(hyp 4 2) ,(hyp 4 3))))
				(exps 3 `(iand (iand ,(nat-of 'H env) ,(le 'u10000000 'H env))
					(iand ,le-top ,(app 'abp_mvLeLt nh8 le-top `(mpbird (Lsyl word_ltCongL (La1i ,(bkM-add #x10000000 #x10000))) (La1i ,(bkM-lt #x10010000 (expt 2 64))))))))))
		(theorem F abp_mvMapI ((X A class) (bound v u w set))
			#"pNat X -> abp_ybMap A -> pr X v e. A -> pr X u e. A -> v = u"
			(exps 3 `(!! opsUseNat w ,(hyp 4 0) (Lmpd (mpbird (Lsyl abp_mvPrC anrr) ,(sh 1 (hyp 4 3)))
				(Lmpd (mpbird (Lsyl abp_mvPrC anrr) ,(sh 1 (hyp 4 2)))
					(Lsyl (!! eal u) (Lsyl (!! eal v) (Lsyl (!! eal w) ,(sh 1 (hyp 4 1))))))))))
		(def F local abp_mvCells ((K M class) (dummy y set)) wff
			#"A. y ((pNat y /\ paLT y u1000) -> bytes_slice M (abp_cell y) u8 = bytes_slice K (abp_cell y) u8)")
		# The words pushed for the positions below J, those of the stack from I up
		(def F local abp_mvSlots ((A N L K M J I class) (dummy k h y set)) wff
			#"A. k A. h A. y (((pNat k /\ pNat h) /\ (paLT k J /\ pAdd (ms k) h = N)) -> ~ paLT h I -> pr (ms k) y e. A -> (pNat y /\ paLT y u1000) -> bytes_slice M (pAdd L (pMul u8 h)) u8 = bytes_slice K (abp_cell y) u8)")
		# The cells popped so far, by I pops
		(def F local abp_mvDst ((A N K M I class) (dummy k h y set)) wff
			#"A. k A. h A. y (((pNat k /\ pNat h) /\ pAdd (ms k) h = N) -> paLT h I -> pr (ms k) y e. A -> (pNat y /\ paLT y u1000) -> bytes_slice M (abp_cell (ms k)) u8 = bytes_slice K (abp_cell y) u8)")
		# The moves at Rb, rbx at the cells, the stack from L + 8N down to L, from 0x10008000 up
		(def F local abp_mvCtx ((W Rb A N L F G R class)) wff
			#"((pNat Rb /\ abp_kArgs W Rb A N) /\ (abp_ybMap A /\ x_reg R cpu_rbx = u10000000)) /\ ((pNat F /\ pAdd (pAdd u10000000 u8000) F = L) /\ (pNat G /\ pAdd (pAdd L (pMul u8 N)) G = pAdd u10000000 u10000))")
		# J pushes done, U to go; the word at L + 8N that of Z in K
		(def F local abp_mvS1 ((E W K R A N Rb L Z J U P S M class)) wff
			#"((pNat J /\ (pNat U /\ pAdd J U = N)) /\ (P = pAdd Rb (pMul (Tb0 (Tb1 u1)) J) /\ (abp_mvRegs R S /\ x_reg S cpu_rsp = pAdd L (pMul u8 U)))) /\ (abp_mvKeep E W K M /\ ((abp_mvCells K M /\ bytes_slice M (pAdd L (pMul u8 N)) u8 = bytes_slice K Z u8) /\ abp_mvSlots A N L K M J mz))")
		# I pops done, C to go
		(def F local abp_mvS2 ((E W K R A N Rb L Z I C P S M class)) wff
			#"((pNat I /\ (pNat C /\ pAdd I C = N)) /\ (P = pAdd Rb (pMul (Tb0 (Tb1 u1)) (pAdd N I)) /\ (abp_mvRegs R S /\ x_reg S cpu_rsp = pAdd L (pMul u8 I)))) /\ (abp_mvKeep E W K M /\ ((abp_mvDst A N K M I /\ bytes_slice M (pAdd L (pMul u8 N)) u8 = bytes_slice K Z u8) /\ abp_mvSlots A N L K M N I))")
		# The push of position J + 1
		(theorem F abp_mvPushK ((W Rb A N J U class) (bound k y set))
			#"abp_kArgs W Rb A N -> pNat J -> pNat U -> pAdd J (ms U) = N -> E. y (pr (ms J) y e. A /\ abp_kPush W (pAdd Rb (pMul (Tb0 (Tb1 u1)) J)) y)"
			(let* ((env0 `((J ,(sh 1 (hyp 4 1))) (U ,(sh 1 (hyp 4 2))))) (env (cons (by-def 'N '(pAdd J (ms U)) `(opsSym ,(sh 1 (hyp 4 3))) env0) env0))
					(push (pth (sh 1 (hyp 4 0)) 'anr 'anr 'anl))
					(kJ 'anrr))
				(with-dummies (m i) (exps 3 `(!! opsUseNat k ,(hyp 4 1)
					(Lmpd (Lmpd (mpbird (Lsyl word_ltCongL ,kJ) ,(lt 'J 'N env)) (Lsyl (!! eal k) ,push))
					(!! eximd y (exp (iand (mpbid (Lsyl abp_mvPrC (Lsyl Tsuceq ,(sh 1 kJ))) anrl)
						(mpbid (Lsyl abp_mvKPushC (Taddeq2d (Tmuleq2d ,(sh 1 kJ)))) anrr))))))))))
		(define (mp p . as) (fold (λ (acc x) `(Lmpd ,x ,acc)) p as))
		# ENV K conjuncts deeper
		(define (env-sh env k)
			(map (λ (e) (if (pair? (cddr e)) (list (car e) (sh k (cadr e)) (caddr e) (sh k (cadddr e))) (list (car e) (sh k (cadr e))))) env))
		(theorem F abp_mvGuardC ((A B class)) #"A = B -> ((pNat A /\ paLT A u1000) <-> (pNat B /\ paLT B u1000))" (proof (by congr)))
		# A push of the moves
		(theorem F abp_mvPushS ((E W K R A N Rb L F G Z J U P S M P2 S2 M2 class) (bound a1 x d1 t1 r1 y0 k h y d w1 e1 e2 e3 e4 set))
			#"abp_mvCtx W Rb A N L F G R -> abp_mvS1 E W K R A N Rb L Z J (ms U) P S M -> pNat U -> cpu_ins W P S M P2 S2 M2 -> elf_image M2 E = W -> abp_mvS1 E W K R A N Rb L Z (ms J) U P2 S2 M2"
			(let* ((H (λ (i) (hyp 5 i))) (c (H 0)) (s (H 1)) (nU (H 2)) (ins (H 3)) (img (H 4))
					(nRb (pth c 'anl 'anl 'anl)) (kA (pth c 'anl 'anl 'anr)) (ybm (pth c 'anl 'anr 'anl)) (rbxR (pth c 'anl 'anr 'anr))
					(nF (pth c 'anr 'anl 'anl)) (eF (pth c 'anr 'anl 'anr)) (nG (pth c 'anr 'anr 'anl)) (eG (pth c 'anr 'anr 'anr))
					(nJ (pth s 'anl 'anl 'anl)) (eJU (pth s 'anl 'anl 'anr 'anr)) (eP (pth s 'anl 'anr 'anl))
					(regs (pth s 'anl 'anr 'anr 'anl)) (rsp (pth s 'anl 'anr 'anr 'anr)) (keep (pth s 'anr 'anl))
					(cells (pth s 'anr 'anr 'anl 'anl)) (zs (pth s 'anr 'anr 'anl 'anr)) (slots (pth s 'anr 'anr 'anr))
					(env0a `((Rb ,nRb) (J ,nJ) (U ,nU) (F ,nF) (G ,nG)))
					(env0b (cons (by-def 'L `(pAdd ,lo F) `(opsSym ,eF) env0a) env0a))
					(env0c (cons (by-def 'N '(pAdd J (ms U)) `(opsSym ,eJU) env0b) env0b))
					(env0 (cons (by-def 'P '(pAdd Rb (pMul (Tb0 (Tb1 u1)) J)) eP env0c) env0c))
					(Hx '(pAdd L (pMul u8 U))) (B0 '(pAdd L (pMul u8 N)))
					# level 1: the pushed name y0
					(env1 (env-sh env0 1)) (prJ (pth 'anr 'anl)) (kpush (pth 'anr 'anr))
					(g1 (gap lo Hx env1)) (g2 (gap `(pAdd ,Hx u8) `(pAdd ,B0 G) env1))
					(stk (app 'abp_mvStk (cadr g1) (caddr g1) (cadr g2) `(mEqTrd ,(caddr g2) ,(sh 1 eG))))
					(natH (nat-of Hx env1))
					(push-i (app '(!! abp_mvPushI a1 x d1 t1 r1) (sh 1 ins) `(mpbird (Lsyl abp_mvKPushC ,(sh 1 eP)) ,kpush)
						(app '(!! abp_mvRbx w1) (sh 1 regs) (sh 1 rbxR))
						`(iand ,natH (iand (mEqTrd ,(sh 1 rsp) ,(eqn '(pAdd L (pMul u8 (ms U))) `(pAdd ,Hx u8) env1)) ,(pth stk 'anr 'anr)))))
					# level 2: the word x
					(env2 (env-sh env0 2)) (P2eq (pth 'anr 'anl 'anl)) (mov (pth 'anr 'anl 'anr)) (st (pth 'anr 'anr 'anl)) (ld (pth 'anr 'anr 'anr))
					(stk2 (sh 1 stk)) (natH2 (sh 1 natH))
					(nats `(iand (Lsyl pSuccNat ,(sh 2 nJ)) (iand ,(sh 2 nU) ,(eqn '(pAdd (ms J) U) 'N env2))))
					(rip `(mEqTrd ,P2eq ,(eqn '(pAdd P (pAdd (pAdd u1 u1) u4)) '(pAdd Rb (pMul (Tb0 (Tb1 u1)) (ms J))) env2)))
					(keepN (app '(!! abp_mvKeepSt e1 e2 e3 e4) (sh 2 keep) (sh 2 img) natH2 (pth stk2 'anl 'anr) (pth stk2 'anr 'anl) st))
					(stF `(mpbird (Lsyl abp_mvStC ,(sh 1 (caddr g1))) ,st))
					(cellsN `(!! iald y (exp (mEqTrd ,(app '(!! abp_mvCellKeep e1) (sh 2 (cadr g1)) (sh 1 stF) 'anr)
						(Lmpd anr (Lsyl (!! eal y) ,(sh 3 cells)))))))
					(zsN `(mEqTrd ,(app 'abp_mvStKeep natH2 (nat-of B0 env2) `(Lsyl orl ,(nlt B0 `(pAdd ,Hx u8) env2)) st) ,(sh 2 zs)))
					# level 6: a slot k h y, its 4 antecedents
					(a1 (sh 3 'anr)) (a2 (sh 2 'anr)) (a3 (sh 1 'anr)) (a4 'anr)
					(nk (pth a1 'anl 'anl)) (nh (pth a1 'anl 'anr)) (kLt (pth a1 'anr 'anl)) (heq (pth a1 'anr 'anr))
					(env6 (append `((k ,nk) (h ,nh)) (env-sh env0 6)))
					# below J: at level 8 with the gap d
					(env8a (cons `(d (Lsyl indNatCv anrl)) (env-sh env6 2)))
					(env8b (cons (by-def 'J '(pAdd (ms k) d) '(opsSym anrr) env8a) env8a))
					(h-is (mp (app 'word_cancel (sh 2 nh) (nat-of '(pAdd d (ms U)) env8b) (nat-of '(ms k) env8b))
						`(mEqTrd ,(sh 2 heq) ,(eqn 'N '(pAdd (ms k) (pAdd d (ms U))) env8b))))
					(env8 (cons (by-def 'h '(pAdd d (ms U)) h-is env8b) env8b))
					(old (mp (pth (sh 7 slots) '(!! eal k) '(!! eal h) '(!! eal y))
						`(iand ,(pth (sh 1 a1) 'anl) (iand anr ,(pth (sh 1 a1) 'anr 'anr))) (sh 1 a2) (sh 1 a3) (sh 1 a4)))
					(case1 `(!! opsUse d anr (mEqTrd
						,(app 'abp_mvStKeep (sh 6 natH2) (nat-of '(pAdd L (pMul u8 h)) env8) `(Lsyl orl ,(nlt '(pAdd L (pMul u8 h)) `(pAdd ,Hx u8) env8)) (sh 6 st))
						,(sh 1 old))))
					# at J: level 7
					(env7 (env-sh env6 1)) (env7k (cons (by-def 'k 'J 'anr env7) env7))
					(h-U (mp (app 'word_cancel (sh 1 nh) (sh 7 nU) (nat-of '(ms J) env7))
						`(mEqTrd ,(eqn '(pAdd (ms J) h) '(pAdd (ms k) h) env7k) (mEqTrd ,(sh 1 heq) ,(eqn 'N '(pAdd (ms J) U) env7)))))
					(y0y (app '(!! abp_mvMapI y0 y w1) (nat-of '(ms J) env7) (sh 7 ybm) (sh 6 prJ)
						`(mpbid (Lsyl abp_mvPrC (Lsyl Tsuceq anr)) ,(sh 1 a3))))
					(g0 `(mpbird (Lsyl abp_mvGuardC ,y0y) ,(sh 1 a4)))
					(case2 `(mEqTrd (Lsyl abp_mvSlA (Taddeq2d (Tmuleq2d ,h-U)))
						(mEqTrd ,(app 'abp_mvStAt (sh 5 natH2) (sh 5 st))
						(mEqTrd (opsSym ,(pth (mp (sh 5 ld) g0) 'anr 'anr))
						(mEqTrd ,(mp `(Lsyl (!! eal y0) ,(sh 7 cells)) g0) (Lsyl abp_mvCellC ,y0y))))))
					(slotsN `(!! iald k (!! iald h (!! iald y ,(exps 4
						`(Lmpd ,(app 'abp_mvLtS nk (sh 6 nJ) kLt) (eord (exp ,case1) (exp ,case2)))))))))
				(exps 4 (uses (app '(!! abp_mvPushK w1 y0) kA nJ nU eJU) '(y0) (uses push-i '(x)
					`(iand (iand ,nats (iand ,rip ,(app '(!! abp_mvRegsT e1) (sh 2 regs) mov)))
						(iand ,keepN (iand (iand ,cellsN ,zsN) ,slotsN))))))))
		(theorem F abp_mvArgsN ((W Rb A N class)) #"abp_kArgs W Rb A N -> pNat N /\ paLT N u1000" (with-dummies (i y k m) 'anl))
		(theorem F abp_mvKPopC2 ((W P P2 Y Y2 class)) #"P = P2 /\ Y = Y2 -> (abp_kPop W P Y <-> abp_kPop W P2 Y2)" (proof (by congr)))
		# The pop after I of them
		(theorem F abp_mvPopK ((W Rb A N I C class) (bound k m set))
			#"abp_kArgs W Rb A N -> pNat I -> pNat C -> pAdd I (ms C) = N -> abp_kPop W (pAdd Rb (pMul (Tb0 (Tb1 u1)) (pAdd N I))) (ms C)"
			(let* ((env0 `((I ,(sh 2 (hyp 4 1))) (C ,(sh 2 (hyp 4 2)))))
					(env1 (cons (by-def 'N '(pAdd I (ms C)) `(opsSym ,(sh 2 (hyp 4 3))) env0) env0))
					(env2 (cons (by-def 'k 'I '(Lsyl anrr anl) env1) env1))
					(env (cons (by-def 'm 'C 'anrr env2) env2))
					(pops (pth (sh 2 (hyp 4 0)) 'anr 'anr 'anr)))
				(with-dummies (i y) (exps 3 `(!! opsUseNat k ,(hyp 4 1) (!! opsUseNat m ,(sh 1 (hyp 4 2))
					(mpbid (Lsyl abp_mvKPopC2 (iand (Taddeq2d (Tmuleq2d (Taddeq2d (Lsyl anrr anl)))) (Lsyl Tsuceq anrr)))
						,(mp `(Lsyl (!! eal m) (Lsyl (!! eal k) ,pops)) (lt 'k 'N env) (eqn '(pAdd (ms m) k) 'N env)))))))))
		# Slot 0x10000000 + 8 (Y + 1), the cell below 0x10008000, and the second segment
		(theorem F abp_mvCellTop ((Y class) (bound d set))
			#"pNat Y -> paLT Y u1000 -> (pAdd (abp_cell Y) u8 = pAdd u10000000 u10000 \/ paLT (pAdd (abp_cell Y) u8) (pAdd u10000000 u10000))"
			(let ((env `((Y ,(sh 1 (hyp 2 0))) (d (Lsyl indNatCv anrl)))))
				(exps 1 `(!! opsUse d ,(hyp 2 1) (mpbid (Lsyl abp_mvLeC (mEqTrd (Lsyl Taddeq1 (Taddeq2d (mEqTrd (Tmuleq2d anrr) (La1i ,(bkM-mul 8 #x1000)))))
					,(eqn `(pAdd ,lo u8000) top '())))
					,(le '(pAdd (abp_cell Y) u8) '(pAdd (pAdd u10000000 (pMul u8 (pAdd (ms Y) d))) u8000) env))))))
		# A pop of the moves
		(theorem F abp_mvPopS ((E W K R A N Rb L F G Z I C P S M P2 S2 M2 class) (bound a1 x d1 t1 k h y d e1 e2 e3 e4 set))
			#"abp_mvCtx W Rb A N L F G R -> abp_mvS2 E W K R A N Rb L Z I (ms C) P S M -> pNat C -> cpu_ins W P S M P2 S2 M2 -> elf_image M2 E = W -> abp_mvS2 E W K R A N Rb L Z (ms I) C P2 S2 M2"
			(let* ((H (λ (i) (hyp 5 i))) (c (H 0)) (s (H 1)) (nC (H 2)) (ins (H 3)) (img (H 4))
					(nRb (pth c 'anl 'anl 'anl)) (kA (pth c 'anl 'anl 'anr)) (rbxR (pth c 'anl 'anr 'anr))
					(nF (pth c 'anr 'anl 'anl)) (eF (pth c 'anr 'anl 'anr)) (nG (pth c 'anr 'anr 'anl)) (eG (pth c 'anr 'anr 'anr))
					(ltN (pth (app 'abp_mvArgsN kA) 'anr))
					(nI (pth s 'anl 'anl 'anl)) (eIC (pth s 'anl 'anl 'anr 'anr)) (eP (pth s 'anl 'anr 'anl))
					(regs (pth s 'anl 'anr 'anr 'anl)) (rsp (pth s 'anl 'anr 'anr 'anr)) (keep (pth s 'anr 'anl))
					(dst (pth s 'anr 'anr 'anl 'anl)) (zs (pth s 'anr 'anr 'anl 'anr)) (slots (pth s 'anr 'anr 'anr))
					(env0a `((Rb ,nRb) (I ,nI) (C ,nC) (F ,nF) (G ,nG)))
					(env0b (cons (by-def 'L `(pAdd ,lo F) `(opsSym ,eF) env0a) env0a))
					(env0c (cons (by-def 'N '(pAdd I (ms C)) `(opsSym ,eIC) env0b) env0b))
					(env0 (cons (by-def 'P '(pAdd Rb (pMul (Tb0 (Tb1 u1)) (pAdd N I))) eP env0c) env0c))
					(Hx '(pAdd L (pMul u8 I))) (B0 '(pAdd L (pMul u8 N))) (cellC '(abp_cell (ms C)))
					(g1 (gap lo Hx env0)) (g2 (gap `(pAdd ,Hx u8) `(pAdd ,B0 G) env0))
					(stk (app 'abp_mvStk (cadr g1) (caddr g1) (cadr g2) `(mEqTrd ,(caddr g2) ,eG)))
					(nMsC (nat-of '(ms C) env0))
					(gC `(iand ,nMsC (abp_leLt ,nMsC ,nI ,(eqn '(pAdd (ms C) I) 'N env0) ,ltN)))
					(pop-i (app '(!! abp_mvPopI a1 x t1 d1) ins
						`(mpbird (Lsyl abp_mvKPopC2 (iand ,eP (La1i mEqId))) ,(app '(!! abp_mvPopK e1 e2) kA nI nC eIC))
						(app '(!! abp_mvRbx e1) regs rbxR) gC
						`(iand (mpbird (Lsyl bNatCong ,rsp) ,(nat-of Hx env0)) (mpbird (Lsyl word_ltCongL (Lsyl Taddeq1 ,rsp)) ,(pth stk 'anr 'anr)))))
					# level 1: the word x
					(env1 (env-sh env0 1)) (P2eq (pth 'anr 'anl 'anl)) (mov (pth 'anr 'anl 'anr)) (ldx (pth 'anr 'anr 'anl)) (st (pth 'anr 'anr 'anr))
					(gC1 (sh 1 gC)) (nCell (nat-of cellC env1))
					(nats `(iand (Lsyl pSuccNat ,(sh 1 nI)) (iand ,(sh 1 nC) ,(eqn '(pAdd (ms I) C) 'N env1))))
					(rip `(mEqTrd ,P2eq ,(eqn '(pAdd P (pAdd (pAdd u1 u1) u4)) '(pAdd Rb (pMul (Tb0 (Tb1 u1)) (pAdd N (ms I)))) env1)))
					(rt (app '(!! abp_mvRegsT e1) (sh 1 regs) mov))
					(regsN `(iand ,(pth rt 'anl) (mEqTrd ,(pth rt 'anr) (mEqTrd (Lsyl Taddeq1 ,(sh 1 rsp)) ,(eqn `(pAdd ,Hx u8) '(pAdd L (pMul u8 (ms I))) env1)))))
					(keepN (app '(!! abp_mvKeepSt e1 e2 e3 e4) (sh 1 keep) (sh 1 img) nCell (le 'u10000000 cellC env1)
						(app '(!! abp_mvCellTop e1) (pth gC1 'anl) (pth gC1 'anr)) st))
					# a window from 0x10008000 up kept by the store to the cell
					(keep2 (λ (b env k) (let ((g (gap lo b env)))
						`(mEqTrd (Lsyl abp_mvSlA (opsSym ,(caddr g)))
							(mEqTrd ,(app '(!! abp_mvCellKeep2 e1) (cadr g) (sh k st) (sh k gC1)) (Lsyl abp_mvSlA ,(caddr g)))))))
					(zsN `(mEqTrd ,(keep2 B0 env1 0) ,(sh 1 zs)))
					# level 5: a cell k h y of the pops, its 4 antecedents
					(a1 (sh 3 'anr)) (a2 (sh 2 'anr)) (a3 (sh 1 'anr)) (a4 'anr)
					(nk (pth a1 'anl 'anl)) (nh (pth a1 'anl 'anr)) (heq (pth a1 'anr))
					(env5 (append `((k ,nk) (h ,nh)) (env-sh env1 4)))
					# below I: level 7 with the gap d
					(env7a (cons `(d (Lsyl indNatCv anrl)) (env-sh env5 2)))
					(env7b (cons (by-def 'I '(pAdd (ms h) d) '(opsSym anrr) env7a) env7a))
					(k-is (mp (app 'word_cancel (sh 2 nk) (nat-of '(pAdd d (ms C)) env7b) (nat-of '(ms h) env7b))
						`(mEqTrd ,(eqn '(pAdd (ms h) k) '(pAdd (ms k) h) env7b) (mEqTrd ,(sh 2 heq) ,(eqn 'N '(pAdd (ms h) (pAdd d (ms C))) env7b)))))
					(env7 (cons (by-def 'k '(pAdd d (ms C)) k-is env7b) env7b))
					(old (mp (pth (sh 6 dst) '(!! eal k) '(!! eal h) '(!! eal y)) (sh 1 a1) 'anr (sh 1 a3) (sh 1 a4)))
					(dcase1 `(!! opsUse d anr (mEqTrd
						,(app 'abp_mvStKeep (sh 6 nCell) (nat-of '(abp_cell (ms k)) env7) `(Lsyl orl ,(nlt '(abp_cell (ms k)) `(pAdd ,cellC u8) env7)) (sh 6 st))
						,(sh 1 old))))
					# at I: level 6
					(env6 (env-sh env5 1)) (env6h (cons (by-def 'h 'I 'anr env6) env6))
					(kC (mp (app 'word_cancel (nat-of '(ms k) env6) (nat-of '(ms C) env6) (sh 1 nh))
						`(mEqTrd ,(eqn '(pAdd h (ms k)) '(pAdd (ms k) h) env6) (mEqTrd ,(sh 1 heq) ,(eqn 'N '(pAdd h (ms C)) env6h)))))
					(nlt-hI `(mpbird (noteqd (Lsyl word_ltCongL anr)) (Lsyl ordIrrefl ,(sh 6 nI))))
					(at-slot (mp (pth (sh 6 slots) '(!! eal k) '(!! eal h) '(!! eal y))
						`(iand ,(pth (sh 1 a1) 'anl) (iand (word_ltI ,(sh 1 nh) ,(sh 1 heq)) ,(sh 1 heq))) nlt-hI (sh 1 a3) (sh 1 a4)))
					(dcase2 `(mEqTrd (Lsyl abp_mvCellC ,kC)
						(mEqTrd ,(app 'abp_mvStAt (sh 5 nCell) (sh 5 st))
						(mEqTrd (opsSym ,(pth (sh 5 ldx) 'anr 'anr))
						(mEqTrd (Lsyl abp_mvSlA ,(sh 6 rsp))
						(mEqTrd (Lsyl abp_mvSlA (Taddeq2d (Tmuleq2d (opsSym anr)))) ,at-slot))))))
					(dstN `(!! iald k (!! iald h (!! iald y ,(exps 4
						`(Lmpd ,(app 'abp_mvLtS nh (sh 5 nI) a2) (eord (exp ,dcase1) (exp ,dcase2))))))))
					# level 5: a slot k h y from I + 1 up
					(s-nI `(mtd ,a2 (exp ,(app 'ordTrans (sh 1 nh) 'anr `(Lsyl ordLtSuccSelf ,(sh 6 nI))))))
					(s-old (mp (pth (sh 5 slots) '(!! eal k) '(!! eal h) '(!! eal y)) a1 s-nI a3 a4))
					(slotsN `(!! iald k (!! iald h (!! iald y ,(exps 4
						`(mEqTrd ,(keep2 '(pAdd L (pMul u8 h)) env5 4) ,s-old)))))))
				(exps 4 (uses pop-i '(x)
					`(iand (iand ,nats (iand ,rip ,regsN)) (iand ,keepN (iand (iand ,dstN ,zsN) ,slotsN)))))))
		(def F local abp_mvAr ((E W K R A N Rb L Z P S M class) (dummy j u i c set)) wff
			#"E. j E. u (pNat u /\ abp_mvS1 E W K R A N Rb L Z j (ms u) P S M) \/ E. i E. c (pNat c /\ abp_mvS2 E W K R A N Rb L Z i (ms c) P S M)")
		(theorem F abp_mvS1C ((E W K R A N Rb L Z J J2 U U2 P S M class))
			#"J = J2 /\ U = U2 -> (abp_mvS1 E W K R A N Rb L Z J U P S M <-> abp_mvS1 E W K R A N Rb L Z J2 U2 P S M)" (proof (by congr)))
		(theorem F abp_mvS2C ((E W K R A N Rb L Z I I2 C C2 P S M class))
			#"I = I2 /\ C = C2 -> (abp_mvS2 E W K R A N Rb L Z I C P S M <-> abp_mvS2 E W K R A N Rb L Z I2 C2 P S M)" (proof (by congr)))
		(theorem F abp_mvSlotsC ((A N L K M J J2 I class)) #"J = J2 -> (abp_mvSlots A N L K M J I <-> abp_mvSlots A N L K M J2 I)" (proof (by congr)))
		(theorem F abp_mvArI1 ((E W K R A N Rb L Z X Y P S M class) (bound j u set))
			#"pNat X -> pNat Y -> abp_mvS1 E W K R A N Rb L Z X (ms Y) P S M -> abp_mvAr E W K R A N Rb L Z P S M"
			(with-dummies (i2 c2) (exps 2 `(!! opsUseNat j ,(hyp 3 0) (!! opsUseNat u ,(sh 1 (hyp 3 1))
				(Lsyl orl (Lsyl (!! iex j) (Lsyl (!! iex u) (iand (mpbird (Lsyl bNatCong anrr) ,(sh 2 (hyp 3 1)))
					(mpbird (Lsyl abp_mvS1C (iand (Lsyl anrr anl) (Lsyl Tsuceq anrr))) ,(sh 2 (hyp 3 2))))))))))))
		(theorem F abp_mvArI2 ((E W K R A N Rb L Z X Y P S M class) (bound i c set))
			#"pNat X -> pNat Y -> abp_mvS2 E W K R A N Rb L Z X (ms Y) P S M -> abp_mvAr E W K R A N Rb L Z P S M"
			(with-dummies (j2 u2) (exps 2 `(!! opsUseNat i ,(hyp 3 0) (!! opsUseNat c ,(sh 1 (hyp 3 1))
				(Lsyl orr (Lsyl (!! iex i) (Lsyl (!! iex c) (iand (mpbird (Lsyl bNatCong anrr) ,(sh 2 (hyp 3 1)))
					(mpbird (Lsyl abp_mvS2C (iand (Lsyl anrr anl) (Lsyl Tsuceq anrr))) ,(sh 2 (hyp 3 2))))))))))))
		# The pushes done, the pops start
		(theorem F abp_mvS12 ((E W K R A N Rb L Z J P S M class) (bound k h y set))
			#"abp_mvS1 E W K R A N Rb L Z J mz P S M -> abp_mvS2 E W K R A N Rb L Z mz N P S M"
			(let* ((nJ (pth 'Lid 'anl 'anl 'anl)) (eJ (pth 'Lid 'anl 'anl 'anr 'anr))
					(nN `(mpbid (Lsyl bNatCong ,eJ) (sylc pAddNat ,nJ (La1i pZeroNat))))
					(JN `(mEqTrd (opsSym (Dadd02 ,nJ)) (mEqTrd ,eJ (opsSym (Dadd02 ,nN))))))
				`(iand (iand (iand (La1i pZeroNat) (iand ,nN (Dadd01 ,nN)))
						(iand (mEqTrd ,(pth 'Lid 'anl 'anr 'anl) (Taddeq2d (Tmuleq2d ,JN))) ,(pth 'Lid 'anl 'anr 'anr)))
					(iand ,(pth 'Lid 'anr 'anl) (iand (iand (!! iald k (!! iald h (!! iald y ,(exps 4
							`(sylc absurd (Lsyl ordZeroLeast ,(pth (sh 3 'anr) 'anl 'anr)) ,(sh 2 'anr))))))
							,(pth 'Lid 'anr 'anr 'anl 'anr))
						(mpbid (Lsyl abp_mvSlotsC (mEqTrd (opsSym (Dadd02 ,nJ)) ,eJ)) ,(pth 'Lid 'anr 'anr 'anr)))))))
		# After a push: still pushing, popping, or past the moves
		(theorem F abp_mvN1 ((E W K R A N Rb L Z J U P S M class) (bound k c j2 u2 c3 set))
			#"abp_mvS1 E W K R A N Rb L Z J U P S M -> abp_mvAr E W K R A N Rb L Z P S M \/ abp_mvS2 E W K R A N Rb L Z N mz P S M"
			(let* ((s12 '(Lsyl (!! abp_mvS12 j2 u2 c3) (mpbid (Lsyl abp_mvS1C (iand (La1i mEqId) anr)) anl)))
					(nN (pth s12 'anl 'anl 'anr 'anl)))
				`(Lmpd (Lsyl word_splitNat ,(pth 'Lid 'anl 'anl 'anr 'anl)) (eord
					(exp (Lmpd (Lsyl word_splitNat ,nN) (eord
						(exp (orrd (mpbid (Lsyl abp_mvS2C (iand (opsSym anr) anr)) ,(sh 1 s12))))
						(!! opsElim c (exp (orld ,(app '(!! abp_mvArI2 j2 u2) '(La1i pZeroNat) '(Lsyl indNatCv anrl)
							`(mpbid (Lsyl abp_mvS2C (iand (La1i mEqId) anrr)) ,(sh 1 s12)))))))))
					(!! opsElim k (exp (orld ,(app '(!! abp_mvArI1 j2 u2) (pth 'anl 'anl 'anl 'anl) '(Lsyl indNatCv anrl)
						'(mpbid (Lsyl abp_mvS1C (iand (La1i mEqId) anrr)) anl)))))))))
		(theorem F abp_mvN2 ((E W K R A N Rb L Z I C P S M class) (bound k j2 u2 set))
			#"abp_mvS2 E W K R A N Rb L Z I C P S M -> abp_mvAr E W K R A N Rb L Z P S M \/ abp_mvS2 E W K R A N Rb L Z N mz P S M"
			(let* ((nI (pth 'anl 'anl 'anl 'anl)))
				`(Lmpd (Lsyl word_splitNat ,(pth 'Lid 'anl 'anl 'anr 'anl)) (eord
					(exp (orrd (mpbid (Lsyl abp_mvS2C (iand (mEqTrd (opsSym (Dadd02 ,nI))
						(mEqTrd (Taddeq2d (opsSym anr)) ,(pth 'anl 'anl 'anl 'anr 'anr))) anr)) anl)))
					(!! opsElim k (exp (orld ,(app '(!! abp_mvArI2 j2 u2) nI '(Lsyl indNatCv anrl)
						'(mpbid (Lsyl abp_mvS2C (iand (La1i mEqId) anrr)) anl)))))))))
		# A state after a push or a pop is past Rb, and within 12 N of it
		(theorem F abp_mvPos1 ((E W K R A N Rb L Z J U P S M class))
			#"pNat Rb -> pNat J -> abp_mvS1 E W K R A N Rb L Z (ms J) U P S M -> pNat P /\ (paLT Rb P /\ (P = pAdd Rb (pMul (Tb0 (Tb0 (Tb1 u1))) N) \/ paLT P (pAdd Rb (pMul (Tb0 (Tb0 (Tb1 u1))) N))))"
			(let* ((s (hyp 3 2)) (env0 `((Rb ,(hyp 3 0)) (J ,(hyp 3 1)) (U ,(pth s 'anl 'anl 'anr 'anl))))
					(env1 (cons (by-def 'N '(pAdd (ms J) U) `(opsSym ,(pth s 'anl 'anl 'anr 'anr)) env0) env0))
					(env (cons (by-def 'P '(pAdd Rb (pMul (Tb0 (Tb1 u1)) (ms J))) (pth s 'anl 'anr 'anl) env1) env1)))
				(exps 2 `(iand ,(nat-of 'P env) (iand ,(lt 'Rb 'P env) ,(le 'P '(pAdd Rb (pMul (Tb0 (Tb0 (Tb1 u1))) N)) env))))))
		(theorem F abp_mvPos2 ((E W K R A N Rb L Z I C P S M class))
			#"pNat Rb -> pNat I -> abp_mvS2 E W K R A N Rb L Z (ms I) C P S M -> pNat P /\ (paLT Rb P /\ (P = pAdd Rb (pMul (Tb0 (Tb0 (Tb1 u1))) N) \/ paLT P (pAdd Rb (pMul (Tb0 (Tb0 (Tb1 u1))) N))))"
			(let* ((s (hyp 3 2)) (env0 `((Rb ,(hyp 3 0)) (I ,(hyp 3 1)) (C ,(pth s 'anl 'anl 'anr 'anl))))
					(env1 (cons (by-def 'N '(pAdd (ms I) C) `(opsSym ,(pth s 'anl 'anl 'anr 'anr)) env0) env0))
					(env (cons (by-def 'P '(pAdd Rb (pMul (Tb0 (Tb1 u1)) (pAdd N (ms I)))) (pth s 'anl 'anr 'anl) env1) env1)))
				(exps 2 `(iand ,(nat-of 'P env) (iand ,(lt 'Rb 'P env) ,(le 'P '(pAdd Rb (pMul (Tb0 (Tb0 (Tb1 u1))) N)) env))))))
		(define push-bv '(a1 x d1 t1 r1 y0 k h y d w1 e1 e2 e3 e4))
		(define pop-bv '(a1 x d1 t1 k h y d e1 e2 e3 e4))
		(define (twelve-n rb) `(pAdd ,rb (pMul (Tb0 (Tb0 (Tb1 u1))) N)))
		# A step of the moves: to the next push or pop, or past them, past Rb and within 12 N of it
		(theorem F abp_mvArStep ((E W K R A N Rb L F G Z P S M P2 S2 M2 class) (bound j u i c a1 x d1 t1 r1 y0 k h y d w1 e1 e2 e3 e4 set))
			#"abp_mvCtx W Rb A N L F G R -> abp_mvAr E W K R A N Rb L Z P S M -> cpu_ins W P S M P2 S2 M2 -> elf_image M2 E = W -> (abp_mvAr E W K R A N Rb L Z P2 S2 M2 \/ abp_mvS2 E W K R A N Rb L Z N mz P2 S2 M2) /\ (pNat P2 /\ (paLT Rb P2 /\ (P2 = pAdd Rb (pMul (Tb0 (Tb0 (Tb1 u1))) N) \/ paLT P2 (pAdd Rb (pMul (Tb0 (Tb0 (Tb1 u1))) N)))))"
			(let* ((c (hyp 4 0)) (nRb (pth c 'anl 'anl 'anl))
					(pushed (app `(!! abp_mvPushS ,@push-bv) (sh 1 c) 'anrr 'anrl (sh 1 (hyp 4 2)) (sh 1 (hyp 4 3))))
					(popped (app `(!! abp_mvPopS ,@pop-bv) (sh 1 c) 'anrr 'anrl (sh 1 (hyp 4 2)) (sh 1 (hyp 4 3)))))
				(exps 3 `(Lmpd ,(hyp 4 1) (eord
					(!! opsElim j (!! opsElim u (exp (iand ,(app '(!! abp_mvN1 e1 e2 e3 e4 w1) pushed)
						,(app 'abp_mvPos1 (sh 1 nRb) (pth 'anrr 'anl 'anl 'anl) pushed)))))
					(!! opsElim i (!! opsElim c (exp (iand ,(app '(!! abp_mvN2 e1 e2 e3) popped)
						,(app 'abp_mvPos2 (sh 1 nRb) (pth 'anrr 'anl 'anl 'anl) popped))))))))))
		(theorem F abp_mvArKeep ((E W K R A N Rb L Z P S M class) (bound j u i c set))
			#"abp_mvAr E W K R A N Rb L Z P S M -> abp_mvKeep E W K M"
			'(Lmpd Lid (eord (!! opsElim j (!! opsElim u (exp (Lsyl anl (Lsyl anr (Lsyl anr anr))))))
				(!! opsElim i (!! opsElim c (exp (Lsyl anl (Lsyl anr (Lsyl anr anr)))))))))
		# Each state of the moves is at a PUSH or a POP, no syscall
		(theorem F abp_mvArNe ((E W K R A N Rb L F G Z P S M class) (bound j u i c e1 e2 y0 set))
			#"abp_mvCtx W Rb A N L F G R -> abp_mvAr E W K R A N Rb L Z P S M -> ~ x_byte W P = x_escape \/ ~ a64_at W P u1 x_syscall"
			(let* ((c (sh 1 (hyp 2 0))) (nRb (pth c 'anl 'anl 'anl)) (kA (pth c 'anl 'anl 'anr)) (s 'anrr)
					(nj (pth s 'anl 'anl 'anl)) (eq (pth s 'anl 'anl 'anr 'anr)) (eP (pth s 'anl 'anr 'anl))
					(push-ne (uses (app '(!! abp_mvPushK e1 y0) kA nj 'anrl eq) '(y0)
						(app `(abp_byteNe ,(bkM-ne 255 15))
							`(mpbird (Lsyl bNatCong ,(sh 1 eP)) ,(nat-of '(pAdd Rb (pMul (Tb0 (Tb1 u1)) j)) `((Rb ,(sh 1 nRb)) (j ,(sh 1 nj)))))
							(pth `(mpbird (Lsyl abp_mvKPushC ,(sh 1 eP)) (Lsyl anr anr)) 'anl 'anl))))
					(nN (pth (app 'abp_mvArgsN kA) 'anl))
					(pop-ne (app `(abp_byteNe ,(bkM-ne 143 15))
						`(mpbird (Lsyl bNatCong ,eP) ,(nat-of '(pAdd Rb (pMul (Tb0 (Tb1 u1)) (pAdd N i))) `((Rb ,nRb) (i ,nj) (N ,nN))))
						(pth `(mpbird (Lsyl abp_mvKPopC2 (iand ,eP (La1i mEqId))) ,(app '(!! abp_mvPopK e1 e2) kA nj 'anrl eq)) 'anl 'anl))))
				(exps 1 `(Lmpd ,(hyp 2 1) (eord (!! opsElim j (!! opsElim u (exp ,push-ne))) (!! opsElim i (!! opsElim c (exp ,pop-ne))))))))
		(def F abp_mvEnd ((E W A R K S M class) (dummy j k y v set)) wff
			#"A. j x_reg S j = x_reg R j /\ (abp_mvKeep E W K M /\ A. k A. y A. v ((pNat k /\ pr (ms k) y e. A) -> (pNat y /\ paLT y u1000) -> mem_raw_loadRel K (abp_cell y) u8 v -> mem_raw_loadRel M (abp_cell (ms k)) u8 v))")
		(def F abp_mvGo ((E W Q D A R K P V class) (dummy p s m u p2 s2 m2 set)) wff
			#"E. p E. s E. m (V = pr (elf_state p s m) mz /\ (abp_mvKeep E W K m /\ A. u (pr (elf_state p s m) u e. elf_step E -> E. p2 E. s2 E. m2 (u = pr mz (elf_state p2 s2 m2) /\ ((paLT Q p2 /\ paLT p2 (pAdd Q D)) /\ abp_mvKeep E W K m2 \/ p2 = P /\ abp_mvEnd E W A R K s2 m2)))))")
		(theorem F abp_mvEndR ((R S class) (bound j set))
			#"abp_mvRegs R S -> x_reg S cpu_rsp = x_reg R cpu_rsp -> A. j x_reg S j = x_reg R j"
			'(exp @ !! iald j @ casesd
				(exp @ mEqTrd (Lsyl abp_mvRegC anr) @ mEqTrd (Lsyl anr anl) @ Lsyl abp_mvRegC @ opsSym anr)
				(exp @ Lmpd anr @ Lsyl (!! eal j) @ Lsyl anl anl)))
		(theorem F abp_mvLdU ((M A X Y class)) #"mem_raw_loadRel M A u8 X -> mem_raw_loadRel M A u8 Y -> X = Y"
			(exps 1 (app 'abpD_leInj (n 8) (pth 'anl 'anr 'anl) (pth 'anr 'anr 'anl) `(mEqTrd (opsSym ,(pth 'anl 'anr 'anr)) ,(pth 'anr 'anr 'anr)))))
		# Past the pops: each cell of a position holds the word of its name
		(theorem F abp_mvEndL ((W Rb A N K M class) (bound k y v i k2 d set))
			#"abp_kArgs W Rb A N -> abp_mvDst A N K M N -> A. k A. y A. v ((pNat k /\ pr (ms k) y e. A) -> (pNat y /\ paLT y u1000) -> mem_raw_loadRel K (abp_cell y) u8 v -> mem_raw_loadRel M (abp_cell (ms k)) u8 v)"
			(let* ((a1 (sh 2 'anr)) (a2 (sh 1 'anr)) (a3 'anr) (nk (pth a1 'anl)) (prk (pth a1 'anr))
					(pos (pth (sh 4 'anl) 'anr 'anl))
					(ex (mp (pth pos '(!! eal i) '(!! eal y)) `(mpbird (Lsyl abp_mvPrC anrr) ,(sh 1 prk))))
					(mskk2 `(mEqTrd (opsSym ,(sh 2 'anrr)) ,(sh 1 'anrl)))
					(eq2 `(mEqTrd (Lsyl Taddeq1 ,mskk2) anrr))
					(nd '(Lsyl indNatCv anrl)) (nk6 (sh 3 nk))
					(ltdN `(word_ltI ,nk6 (mEqTrd ,(eqn '(pAdd (ms d) k) '(pAdd (ms k) d) `((k ,nk6) (d ,nd))) ,eq2)))
					(sl (mp (pth (sh 6 'anr) '(!! eal k) '(!! eal d) '(!! eal y)) `(iand (iand ,nk6 ,nd) ,eq2) ltdN (sh 3 prk) (sh 3 a2))))
				(with-dummies (m1) (exps 1 `(!! iald k (!! iald y (!! iald v ,(exps 3
					`(!! opsUseNat i (Lsyl pSuccNat ,nk) (!! opsUse k2 ,ex (!! opsUse d (Lsyl anr anr) ,(app 'abp_mvLoadT sl (sh 3 a3)))))))))))))
		(theorem F abp_mvKPush32C ((W P P2 B class)) #"P = P2 -> (abp_kPush32 W P B <-> abp_kPush32 W P2 B)" (proof (by congr)))
		(theorem F abp_mvKRetC ((W P P2 class)) #"P = P2 -> (abp_kRet W P <-> abp_kRet W P2)" (proof (by congr)))
		(theorem F abp_mvKeepC ((E W K M M2 class)) #"M = M2 -> (abp_mvKeep E W K M <-> abp_mvKeep E W K M2)" (proof (by congr)))
		(theorem F abp_mvDstC ((A N K M M2 I class)) #"M = M2 -> (abp_mvDst A N K M I <-> abp_mvDst A N K M2 I)" (proof (by congr)))
		(theorem F abp_mvDstKeep ((A N K M M2 F X I class) (bound k h y e1 set))
			#"pNat F -> mem_raw_storeRel M (pAdd (pAdd u10000000 u8000) F) u8 X M2 -> paLT N u1000 -> abp_mvDst A N K M I -> abp_mvDst A N K M2 I"
			(let* ((a1 (sh 3 'anr)) (nk (pth a1 'anl 'anl)) (nh (pth a1 'anl 'anr)) (heq (pth a1 'anr))
					(nmk `(Lsyl pSuccNat ,nk))
					(old (mp (pth (sh 4 (hyp 4 3)) '(!! eal k) '(!! eal h) '(!! eal y)) a1 (sh 2 'anr) (sh 1 'anr) 'anr)))
				(exps 3 `(!! iald k (!! iald h (!! iald y ,(exps 4 `(mEqTrd
					,(app '(!! abp_mvCellKeep e1) (sh 4 (hyp 4 0)) (sh 4 (hyp 4 1)) `(iand ,nmk (abp_leLt ,nmk ,nh ,heq ,(sh 4 (hyp 4 2)))))
					,old))))))))
		# After the moves of a jump at Q: the push of the target, w
		(def F local abp_mvJD ((E W K R A N Q H w P S M class)) wff
			#"P = pAdd (pAdd Q (pMul (Tb0 (Tb0 (Tb1 u1))) N)) (Tb1 u2) /\ ((abp_mvRegs R S /\ x_reg S cpu_rsp = H) /\ (abp_mvKeep E W K M /\ (abp_mvDst A N K M N /\ mem_raw_loadRel M H u8 w)))")
		(theorem F abp_mvJC ((E W K R A N Q L F Z w D Fh H P S M P2 S2 M2 class) (bound x t r e1 e2 e3 e4 set))
			#"abp_mvCtx W Q A N L F mz R -> abp_kPush32 W (pAdd Q (pMul (Tb0 (Tb0 (Tb1 u1))) N)) w -> paLT w u80000000 -> D = pAdd (pMul (Tb0 (Tb0 (Tb1 u1))) N) (Tb0 (Tb1 u1)) -> (pNat Fh /\ (pAdd (pAdd u10000000 u8000) Fh = H /\ pAdd H u8 = pAdd u10000000 u10000)) -> abp_mvS2 E W K R A N Q L Z N mz P S M -> cpu_ins W P S M P2 S2 M2 -> elf_image M2 E = W -> abp_mvJD E W K R A N Q H w P2 S2 M2 /\ (paLT Q P2 /\ paLT P2 (pAdd Q D))"
			(let* ((H_ (λ (i) (hyp 8 i))) (c (H_ 0)) (s (H_ 5)) (hh (H_ 4))
					(nQ (pth c 'anl 'anl 'anl)) (kA (pth c 'anl 'anl 'anr)) (eG (pth c 'anr 'anr 'anr))
					(nN (pth (app 'abp_mvArgsN kA) 'anl)) (ltN (pth (app 'abp_mvArgsN kA) 'anr))
					(nFh (pth hh 'anl)) (eFh (pth hh 'anr 'anl)) (eHT (pth hh 'anr 'anr))
					(eP (pth s 'anl 'anr 'anl)) (rsp (pth s 'anl 'anr 'anr 'anr)) (regs (pth s 'anl 'anr 'anr 'anl))
					(keep (pth s 'anr 'anl)) (dst (pth s 'anr 'anr 'anl 'anl))
					(env0 `((Q ,nQ) (N ,nN) (Fh ,nFh)))
					(env1 (cons (by-def 'P '(pAdd Q (pMul (Tb0 (Tb1 u1)) (pAdd N N))) eP env0) env0))
					(env2 (cons (by-def 'H `(pAdd ,lo Fh) `(opsSym ,eFh) env1) env1))
					(env4a (cons `(F ,(pth c 'anr 'anl 'anl)) env0)) (env4 (cons (by-def 'L `(pAdd ,lo F) `(opsSym ,(pth c 'anr 'anl 'anr)) env4a) env4a))
					(natH (nat-of 'H env2))
					(stk (app 'abp_mvStk nFh eFh '(La1i pZeroNat) `(mEqTrd (Dadd02 ,(nat-of '(pAdd H u8) env2)) ,eHT)))
					(rspH `(mEqTrd ,rsp (mEqTrd (opsSym (Dadd02 ,(nat-of '(pAdd L (pMul u8 N)) env4))) (mEqTrd ,eG (opsSym ,eHT)))))
					(kp `(mpbird (Lsyl abp_mvKPush32C (mEqTrd ,eP ,(eqn '(pAdd Q (pMul (Tb0 (Tb1 u1)) (pAdd N N))) '(pAdd Q (pMul (Tb0 (Tb0 (Tb1 u1))) N)) env0))) ,(H_ 1)))
					(p32 (app '(!! abp_mvPush32I x t r) (H_ 6) kp (H_ 2) `(iand ,natH (iand ,rspH ,(pth stk 'anr 'anr)))))
					(st (pth p32 'anr))
					(P2eq `(mEqTrd ,(pth p32 'anl 'anl) ,(eqn '(pAdd (pAdd P u1) u4) '(pAdd (pAdd Q (pMul (Tb0 (Tb0 (Tb1 u1))) N)) (Tb1 u2)) env1)))
					(env3a (cons (by-def 'P2 '(pAdd (pAdd Q (pMul (Tb0 (Tb0 (Tb1 u1))) N)) (Tb1 u2)) P2eq env0) env0))
					(env3 (cons (by-def 'D '(pAdd (pMul (Tb0 (Tb0 (Tb1 u1))) N) (Tb0 (Tb1 u1))) (H_ 3) env3a) env3a)))
				(exps 7 `(iand (iand ,P2eq (iand ,(app '(!! abp_mvRegsT e1) regs (pth p32 'anl 'anr))
						(iand ,(app '(!! abp_mvKeepSt e1 e2 e3 e4) keep (H_ 7) natH (pth stk 'anl 'anr) (pth stk 'anr 'anl) st)
							(iand ,(app '(!! abp_mvDstKeep e1 e2 e3 e4) nFh `(mpbird (Lsyl abp_mvStC ,eFh) ,st) ltN dst)
								,(app 'mem_raw_storeLoad natH st)))))
					(iand ,(lt 'Q 'P2 env3) ,(lt 'P2 '(pAdd Q D) env3))))))
		# The RET of a jump to w
		(theorem F abp_mvJDS ((E W K R A N Q H w P S M P2 S2 M2 class) (bound x t e1 k y v i k2 d set))
			#"abp_kRet W (pAdd (pAdd Q (pMul (Tb0 (Tb0 (Tb1 u1))) N)) (Tb1 u2)) -> abp_kArgs W Q A N -> (x_reg R cpu_rsp = pAdd H u8 /\ (pNat H /\ paLT (pAdd H u8) word_mod64)) -> abp_mvJD E W K R A N Q H w P S M -> cpu_ins W P S M P2 S2 M2 -> P2 = w /\ abp_mvEnd E W A R K S2 M2"
			(let* ((H_ (λ (i) (hyp 5 i))) (hh (H_ 2)) (s (H_ 3)) (rspR (pth hh 'anl)) (nH (pth hh 'anr 'anl)) (ltH (pth hh 'anr 'anr))
					(eP (pth s 'anl)) (regs (pth s 'anr 'anl 'anl)) (rsp (pth s 'anr 'anl 'anr)) (keep (pth s 'anr 'anr 'anl))
					(dst (pth s 'anr 'anr 'anr 'anl)) (ldw (pth s 'anr 'anr 'anr 'anr))
					(ret (app '(!! abp_mvRetI x t) (H_ 4) `(mpbird (Lsyl abp_mvKRetC ,eP) ,(H_ 0))
						`(iand (mpbird (Lsyl bNatCong ,rsp) ,nH) (mpbird (Lsyl word_ltCongL (Lsyl Taddeq1 ,rsp)) ,ltH))))
					(P2x (pth 'anr 'anl 'anl)) (M2M (pth 'anr 'anl 'anr)) (ld (pth 'anr 'anr 'anl)) (mov (pth 'anr 'anr 'anr))
					(rt (app '(!! abp_mvRegsT e1) (sh 1 regs) mov)))
				(exps 4 (uses ret '(x)
					`(iand (mEqTrd ,P2x ,(app 'abp_mvLdU `(mpbid (Lsyl abp_mvLdC ,(sh 1 rsp)) ,ld) (sh 1 ldw)))
						(iand ,(app '(!! abp_mvEndR e1) (pth rt 'anl) `(mEqTrd ,(pth rt 'anr) (mEqTrd (Lsyl Taddeq1 ,(sh 1 rsp)) (opsSym ,(sh 1 rspR)))))
							(iand (mpbid (Lsyl abp_mvKeepC (opsSym ,M2M)) ,(sh 1 keep))
								,(app '(!! abp_mvEndL k y v i k2 d) (sh 1 (H_ 1)) `(mpbid (Lsyl abp_mvDstC (opsSym ,M2M)) ,(sh 1 dst))))))))))
		(define ar-bv '(j u i c a1 x d1 t1 r1 y0 k h y d w1 e1 e2 e3 e4))
		# A jump at Q: the moves, the push of w at H, rsp of R the top
		(def F local abp_mvGJ ((W Q A N L F R w D Fh H class)) wff
			#"abp_mvCtx W Q A N L F mz R /\ ((abp_kPush32 W (pAdd Q (pMul (Tb0 (Tb0 (Tb1 u1))) N)) w /\ abp_kRet W (pAdd (pAdd Q (pMul (Tb0 (Tb0 (Tb1 u1))) N)) (Tb1 u2))) /\ ((paLT w u80000000 /\ D = pAdd (pMul (Tb0 (Tb0 (Tb1 u1))) N) (Tb0 (Tb1 u1))) /\ ((pNat Fh /\ (pAdd (pAdd u10000000 u8000) Fh = H /\ pAdd H u8 = pAdd u10000000 u10000)) /\ x_reg R cpu_rsp = pAdd u10000000 u10000)))")
		(def F local abp_mvIJ ((E W K R A N Q L Z H w P S M class)) wff
			#"(abp_mvAr E W K R A N Q L Z P S M \/ abp_mvS2 E W K R A N Q L Z N mz P S M) \/ abp_mvJD E W K R A N Q H w P S M")
		(define (gj-parts g)
			(let* ((c (pth g 'anl)) (hh (pth g 'anr 'anr 'anr 'anl)))
				(list (cons 'c c) (cons 'kp32 (pth g 'anr 'anl 'anl)) (cons 'kret (pth g 'anr 'anl 'anr))
					(cons 'ltw (pth g 'anr 'anr 'anl 'anl)) (cons 'eD (pth g 'anr 'anr 'anl 'anr)) (cons 'hh hh)
					(cons 'rspR (pth g 'anr 'anr 'anr 'anr)) (cons 'nQ (pth c 'anl 'anl 'anl)) (cons 'kA (pth c 'anl 'anl 'anr))
					(cons 'nFh (pth hh 'anl)) (cons 'eFh (pth hh 'anr 'anl)) (cons 'eHT (pth hh 'anr 'anr)))))
		(define (part ps k d) (sh d (cdr (assq k ps))))
		(theorem F abp_mvIJStep ((E W K R A N Q L F Z w D Fh H P S M P2 S2 M2 class) (bound j u i c a1 x d1 t1 r1 y0 k h y d w1 e1 e2 e3 e4 t r v k2 set))
			#"abp_mvGJ W Q A N L F R w D Fh H -> abp_mvIJ E W K R A N Q L Z H w P S M -> cpu_ins W P S M P2 S2 M2 -> elf_image M2 E = W -> (abp_mvIJ E W K R A N Q L Z H w P2 S2 M2 /\ (paLT Q P2 /\ paLT P2 (pAdd Q D))) \/ (P2 = w /\ abp_mvEnd E W A R K S2 M2)"
			(let* ((ps (gj-parts (hyp 4 0))) (g (λ (k d) (part ps k d)))
					(nN (λ (d) (pth (app 'abp_mvArgsN (g 'kA d)) 'anl)))
					(env (λ (d) (let ((e0 `((Q ,(g 'nQ d)) (N ,(nN d))))) (cons (by-def 'D '(pAdd (pMul (Tb0 (Tb0 (Tb1 u1))) N) (Tb0 (Tb1 u1))) (g 'eD d) e0) e0))))
					(st (app `(!! abp_mvArStep ,@ar-bv) (g 'c 2) 'anr (sh 2 (hyp 4 2)) (sh 2 (hyp 4 3))))
					(ca `(orld (iand (orld ,(pth st 'anl)) (iand ,(pth st 'anr 'anr 'anl)
						,(app 'abp_mvLeLt (pth st 'anr 'anl) (pth st 'anr 'anr 'anr) (lt '(pAdd Q (pMul (Tb0 (Tb0 (Tb1 u1))) N)) '(pAdd Q D) (env 2)))))))
					(jc (app '(!! abp_mvJC x t r e1 e2 e3 e4) (g 'c 2) (g 'kp32 2) (g 'ltw 2) (g 'eD 2) (g 'hh 2) 'anr (sh 2 (hyp 4 2)) (sh 2 (hyp 4 3))))
					(cb `(orld (iand (orrd ,(pth jc 'anl)) ,(pth jc 'anr))))
					(envH (let ((e0 `((Fh ,(g 'nFh 1))))) (cons (by-def 'H `(pAdd ,lo Fh) `(opsSym ,(g 'eFh 1)) e0) e0)))
					(stk (app 'abp_mvStk (g 'nFh 1) (g 'eFh 1) '(La1i pZeroNat) `(mEqTrd (Dadd02 ,(nat-of '(pAdd H u8) envH)) ,(g 'eHT 1))))
					(cc `(orrd ,(app '(!! abp_mvJDS x t e1 k y v i k2 d) (g 'kret 1) (g 'kA 1)
						`(iand (mEqTrd ,(g 'rspR 1) (opsSym ,(g 'eHT 1))) (iand ,(pth stk 'anl 'anl) ,(pth stk 'anr 'anr))) 'anr (sh 1 (hyp 4 2))))))
				(exps 3 `(Lmpd ,(hyp 4 1) (eord (exp (Lmpd anr (eord (exp ,ca) (exp ,cb)))) (exp ,cc))))))
		(theorem F abp_mvIJKeep ((E W K R A N Q L Z H w P S M class) (bound j u i c set))
			#"abp_mvIJ E W K R A N Q L Z H w P S M -> abp_mvKeep E W K M"
			`(Lmpd Lid (eord (exp (Lmpd anr (eord (exp (Lsyl (!! abp_mvArKeep j u i c) anr)) (exp ,(pth 'anr 'anr 'anl)))))
				(exp ,(pth 'anr 'anr 'anr 'anl)))))
		(theorem F abp_mvIJNe ((E W K R A N Q L F Z w D Fh H P S M class) (bound j u i c e1 e2 y0 set))
			#"abp_mvGJ W Q A N L F R w D Fh H -> abp_mvIJ E W K R A N Q L Z H w P S M -> ~ x_byte W P = x_escape \/ ~ a64_at W P u1 x_syscall"
			(let* ((ps (gj-parts (hyp 2 0))) (g (λ (k d) (part ps k d)))
					(env (λ (d) `((Q ,(g 'nQ d)) (N ,(pth (app 'abp_mvArgsN (g 'kA d)) 'anl)))))
					(t12 '(pAdd Q (pMul (Tb0 (Tb0 (Tb1 u1))) N)))
					(eP2 (pth 'anr 'anl 'anr 'anl))
					(p12 `(mEqTrd ,eP2 ,(eqn '(pAdd Q (pMul (Tb0 (Tb1 u1)) (pAdd N N))) t12 (env 2))))
					(cb (app `(abp_byteNe ,(bkM-ne 104 15)) `(mpbird (Lsyl bNatCong ,p12) ,(nat-of t12 (env 2)))
						(pth `(mpbird (Lsyl abp_mvKPush32C ,p12) ,(g 'kp32 2)) 'anl)))
					(eP3 (pth 'anr 'anl)) (t5 `(pAdd ,t12 (Tb1 u2)))
					(cc (app `(abp_byteNe ,(bkM-ne 195 15)) `(mpbird (Lsyl bNatCong ,eP3) ,(nat-of t5 (env 1)))
						`(mpbird (Lsyl abp_mvKRetC ,eP3) ,(g 'kret 1)))))
				(exps 1 `(Lmpd ,(hyp 2 1) (eord (exp (Lmpd anr (eord (exp ,(app '(!! abp_mvArNe j u i c e1 e2 y0) (g 'c 2) 'anr)) (exp ,cb))))
					(exp ,cc))))))
		(theorem F abp_mvStateC ((P P2 S S2 M M2 class)) #"P = P2 /\ (S = S2 /\ M = M2) -> pr (elf_state P S M) mz = pr (elf_state P2 S2 M2) mz" (proof (by congr)))
		(theorem F abp_mvIJC ((E W K R A N Q L Z H w P P2 S S2 M M2 class))
			#"P = P2 /\ (S = S2 /\ M = M2) -> (abp_mvIJ E W K R A N Q L Z H w P S M <-> abp_mvIJ E W K R A N Q L Z H w P2 S2 M2)" (proof (by congr)))
		(theorem F abp_mvByteC ((V V2 P class)) #"V = V2 -> x_byte V P = x_byte V2 P" (proof (by congr)))
		(theorem F abp_mvAtC ((V V2 P I X class)) #"V = V2 -> (a64_at V P I X <-> a64_at V2 P I X)" (proof (by congr)))
		(theorem F abp_mvInsC ((V V2 P R K N S K2 class)) #"V = V2 -> (cpu_ins V P R K N S K2 <-> cpu_ins V2 P R K N S K2)" (proof (by congr)))
		# The state of a run, as one of the class of the run's states
		(theorem F abp_mvIJRen ((E W K R A N Q L Z H w class) (q s2 m2 x set) (bound p s m set))
			#"x = pr (elf_state q s2 m2) mz /\ abp_mvIJ E W K R A N Q L Z H w q s2 m2 -> E. p E. s E. m (x = pr (elf_state p s m) mz /\ abp_mvIJ E W K R A N Q L Z H w p s m)"
			(let* ((g (sh 3 'Lid)) (eq (λ (d) `(opsSym (Lsyl (bi2i mSetEq) ,(sh d 'anr)))))
					(c3 `(iand ,(eq 2) (iand ,(eq 1) ,(eq 0)))))
				`(Lmpd (La1i (!! ax_6 p)) (!! eximd p (exp (Lmpd (La1i (!! ax_6 s)) (!! eximd s (exp (Lmpd (La1i (!! ax_6 m)) (!! eximd m (exp
					(iand (mEqTrd ,(pth g 'anl) (Lsyl abp_mvStateC ,c3)) (mpbid (Lsyl abp_mvIJC ,c3) ,(pth g 'anr))))))))))))))
		# An ELF step from an instruction other than syscall
		(theorem F abp_mvElf ((E W class) (p s m u set) (bound q r2 k2 set))
			#"elf_image m E = W -> (~ x_byte W p = x_escape \/ ~ a64_at W p u1 x_syscall) -> pr (elf_state p s m) u e. elf_step E -> E. q E. r2 E. k2 (u = pr mz (elf_state q r2 k2) /\ (cpu_ins W p s m q r2 k2 /\ elf_image k2 E = W))"
			(let* ((img (sh 1 (hyp 3 0))) (st (sh 1 (hyp 3 2)))
					(ne1 `(mpbird (noteqd (Lsyl Teqeq1 (Lsyl abp_mvByteC ,img))) anr))
					(ne2 `(mpbird (noteqd (Lsyl abp_mvAtC ,img)) anr))
					(elf `(Lmpd ,(hyp 3 1) (eord (exp (sylc (!! abp_elfOne q r2 k2) ,ne1 ,st)) (exp (sylc (!! abp_elfIns q r2 k2) ,ne2 ,st)))))
					(img1 (sh 1 (hyp 3 0))))
				(exps 2 `(Lmpd ,elf (!! eximd q (!! eximd r2 (!! eximd k2 (exp (iand anrl
					(iand (mpbid (Lsyl abp_mvInsC ,img1) ,(pth 'anr 'anr 'anl)) (mEqTrd ,(pth 'anr 'anr 'anr) ,img1)))))))))))
		(define (pool k) (map (λ (i) (string->symbol (string-append "b" (number->string i 10)))) (iota 1 1 (+ k 1))))
		(define cong-st '(!! exeqd p (!! exeqd s (!! exeqd m (aneq1d (Lsyl Teqeq1 (bi2i mSetEq)))))))
		(define memb `(!! mBeta xc ,cong-st))
		# The run from z = pr (elf_state Q r k) mz to v by the class of states INV, its lemmas STEP KEEP NE and REN, all at
		# depth 1: GJ the context of the lemmas, IJ0 the start in INV, NQ pNat Q, ZEQ, H9 the run, IN-B the target outside
		(define (run-go gj ij0 nQ zeq h9 step keep ne ren in-b)
			(let* ((c3 '(iand (opsSym anrr) (iand (La1i mEqId) (La1i mEqId))))
					(zin `(Lsyl (bi2i ,memb) (!! opsUseNat pz ,nQ
						,(app ren `(iand (mEqTrd ,(sh 1 zeq) (Lsyl abp_mvStateC ,c3)) (mpbid (Lsyl abp_mvIJC ,c3) ,(sh 1 ij0)))))))
					# the step of xReach at CTX, v0 in, the edge: the state p s m of v0 at depth 3, q s2 m2 of goStep at 4, its case at 5
					(ij1 '(Lsyl anr anr))
					(gs (app '(!! abp_goStep q s2 m2 (xSetN pZeroNat)) (pth (app keep ij1) 'anl) (app ne (sh 3 gj) ij1)
						'(Lsyl anl anr) '(Lsyl anr anl)))
					(st2 (app step (sh 4 gj) (sh 1 ij1) (pth 'anr 'anr 'anl) (pth 'anr 'anr 'anr)))
					(inc (pth (sh 1 'anr) 'anl 'anr)) (pB (pth 'anr 'anl))
					(off `(sylc absurd ,(sh 5 in-b)
						(iand (mpbid (Lsyl ordLtCongR ,pB) ,(pth inc 'anl)) (mpbid (Lsyl word_ltCongL ,pB) ,(pth inc 'anr)))))
					(w-in (app ren `(iand ,(pth 'anr 'anl 'anl) (Lmpd ,st2 (eord (exp ,(pth 'anr 'anl)) (exp ,off))))))
					(xstep `(Lsyl (bi2i ,memb) (Lmpd (Lsyl (bi1i ,memb) (Lsyl anr anl))
						(!! opsElim p (!! opsElim s (!! opsElim m (exp ,(uses gs '(q s2 m2) w-in))))))))
					(reach `(Lsyl (!! xReach v0 w0 ,xstep) (iand (iand Lid ,zin) ,h9)))
					# the state p s m of v at depth 2, a step from it to u at 3, to q2 r2 k2 at 4, its case at 5
					(ij2 (pth (sh 1 'anr) 'anr)) (ij3 (pth (sh 2 'anr) 'anr))
					(el (app '(!! abp_mvElf q2 r2 k2) (pth (app keep ij2) 'anl) (app ne (sh 2 gj) ij2) 'anr))
					(st3 (app step (sh 3 gj) ij3 (pth 'anr 'anr 'anl) (pth 'anr 'anr 'anr)))
					(out `(iand ,(pth 'anr 'anl) (Lmpd ,st3 (eord (exp (orld (iand ,(pth 'anr 'anr) ,(app keep (pth 'anr 'anl))))) (exp (orrd anr))))))
					(go `(iand (Lsyl anl anr) (iand ,(app keep '(Lsyl anr anr))
						(!! iald u (exp (Lmpd ,el (!! eximd q2 (!! eximd r2 (!! eximd k2 (exp ,out)))))))))))
				`(Lmpd (Lsyl (bi1i ,memb) ,reach) (!! eximd p (!! eximd s (!! eximd m (exp ,go)))))))
	))
