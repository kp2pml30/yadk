# The octets of the instructions of each op form, branch and exit ahead of any others, and how many they are, as rules of
# the SX evaluator:
#   sxf_pOP   types -> ab_puts INSTRUCTIONS L W = their octets, then W
#   sxf_nOP   types -> sxf_len INSTRUCTIONS = N
(define-library (bootstrap sx-compiler fast ops)
	(import (owl toplevel)
		(core file)
		(mm0 env)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (backend amd64-bootstrap proof sx gind) refl h exps set-of no-t nat-len)
		(only (backend amd64-bootstrap proof sx lits) lit num suc)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(bootstrap sx-compiler fast names)
		(prefix (only (bootstrap sx-compiler fast code) F) bootstrap/sx-compiler/fast/code:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/fast/ops"))
		(import-unit F bootstrap/sx-compiler/fast/code:F)
		(define nil-t '(La1i sx_isList_Nil))
		(define nil-s '(La1i sx_Nil_set))
		(define (ne a b) `(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne a b))))
		(define (cons-t e l) `(sylc sx_isList_Cons ,e ,l))
		(define (nat-cons-t a l) (cons-t `(Lsyl sx_isNat_el ,a) l))

		# --The length of a list of octets by its first ones
		(define (len-cons ty)
			(tr `(Lsyl natvEq ,(tr (mp* 'abs_llStep `(Lsyl (ax_mp sxt_NatSized sx_isListSized) ,ty) (set-of ty)) `(Lsyl ws_ifF ,(ne 'Cons 'Nil))
					'(Lsyl nat_incEq (Lsyl list_lenEq (La1i sx_arg2Node)))))))
		(theorem F local sxf_lenCons ((A U class)) #"sx_isNat A -> sx_isList sxt_Nat U -> natv (list_len (sx_Cons A U)) = ms (natv (list_len U))"
			(exps 2 (tr (len-cons (nat-cons-t (h 1 2) (h 2 2))) `(Lsyl sxa_incV ,(nat-len (h 2 2))))))
		(theorem F local sxf_lenQuad ((Q U class)) #"sx_isQuad Q -> sx_isList sxt_Nat U -> natv (list_len (ab_quad_put Q U)) = ms (ms (ms (ms (natv (list_len U)))))"
			(lets ((inv '(Lsyl sx_isQuadInv anl)) (ands (λ (k) (let loop ((k k)) (if (= k 0) inv `(Lsyl anr ,(loop (- k 1)))))))
					(n (λ (k) (if (= k 4) (ands 4) `(Lsyl anl ,(ands k))))) (t (λ (k) (let loop ((j 4) (acc 'anr)) (if (< j k) acc (loop (- j 1) (nat-cons-t (n j) acc))))))
					(step (λ (k p) `(sylc sxf_lenCons ,(n k) ,(t (+ k 1))))) (s (λ (k p) (let loop ((k k)) (if (= k 0) p `(Lsyl Tsuceq ,(loop (- k 1))))))))
				(exps 2 (tr (step 1 #f) (s 1 (step 2 #f)) (s 2 (step 3 #f)) (s 3 (step 4 #f))))))

		# --The octets of a list of instructions, given as a term

		# types of terms from TY, an alist of variables and proofs of G -> their type
		(define (closed? e) (and (pair? e) (all closed? (cdr e))))
		(define (value e) (case (car e) ((sx_Z) 0) ((sx_B0) (* 2 (value (cadr e)))) (else (+ 1 (* 2 (value (cadr e)))))))
		(define (lit? e) (and (closed? e) (or (equal? e '(sx_Z)) (and (memq (car e) '(sx_B0 sx_B1)) (lit? (cadr e))))))
		(define (type e ty)
			(cond
				((symbol? e) (cdr (assq e ty)))
				((lit? e) `(La1i ,(sxb-isnat (value e))))
				((eq? (car e) 'sx_Nil) nil-t)
				((eq? (car e) 'sx_Cons)
					(if (and (pair? (cadr e)) (memq (car (cadr e)) '(sx_iRaw sx_iQuad sx_iLab)))
						(cons-t `(Lsyl sx_isIns_el (Lsyl ,(cdr (assq (car (cadr e)) '((sx_iRaw . sx_isIns_iRaw) (sx_iQuad . sx_isIns_iQuad) (sx_iLab . sx_isIns_iLab)))) ,(type (cadr (cadr e)) ty)))
							(type (caddr e) ty))
						(nat-cons-t (type (cadr e) ty) (type (caddr e) ty))))
				(else (apply mp* (cons (string->symbol (string-append (symbol->string (car e)) "Ty")) (map (λ (x) (type x ty)) (cdr e)))))))
		(define (ccons p) `(sylc sx_Cons_eq ,refl ,p))
		# octets A before the term U whose set-hood is S: (values TERM PROOF WRAP), WRAP a proof on U to one on the whole
		(define (octets a u s ty)
			(if (equal? a '(sx_Nil))
				(values u `(Lsyl abs_appNilT ,s) (λ (p) p))
				(lets ((t p w (octets (caddr a) u s ty)))
					(values (list 'sx_Cons (cadr a) t) (tr (mp* 'sxf_app (type (cadr a) ty) (type (caddr a) ty) s) (ccons p)) (λ (q) (ccons (w q)))))))
		# (values TERM PROOF), PROOF of G -> ab_puts E L W = TERM; L-T, W-S the type of L and set-hood of W
		(define (puts e l w l-t w-s ty)
			(cond
				((equal? e '(sx_Nil)) (values w (mp* 'sxf_pNil l-t w-s)))
				((symbol? e) (values (list 'ab_puts e l w) refl))
				((not (eq? (car e) 'sx_Cons)) (values (list 'ab_puts e l w) refl))
				(else
					(lets ((i (cadr e)) (x (cadr i)) (j (caddr e)) (t p (puts j l w l-t w-s ty)) (j-t (type j ty))
							(at (λ (n) (mp* n (type x ty) j-t l-t w-s))))
						(case (car i)
							((sx_iRaw)
								(lets ((u (list 'ab_puts j l w)) (t1 q wrap (octets x u (mp* 'sxf_putsSet j-t l-t w-s) ty)))
									(values (let in ((a t1)) (if (equal? a u) t (list 'sx_Cons (cadr a) (in (caddr a))))) (tr (at 'sxf_pRaw) q (wrap p)))))
							((sx_iQuad) (values (list 'ab_quad_put (list 'ab_quad x) t) (tr (at 'sxf_pQuad) `(sylc ab_quad_putEq ,refl ,p))))
							(else (values (list 'ab_quad_put (list 'ab_quad_at l x) t) (tr (at 'sxf_pLab) `(sylc ab_quad_putEq ,refl ,p)))))))))
		# k successors of what P proves to be n
		(define (up k n p) (if (= k 0) p (tr `(Lsyl Tsuceq ,(up (- k 1) n p)) `(La1i ,(suc (+ n k -1))))))
		# (values N PROOF TYPE), PROOF of G -> natv (list_len T) = N for octets T
		(define (size t ty)
			(cond
				((equal? t '(sx_Nil)) (values 0 (tr '(Lsyl natvEq (La1i abs_lenNil)) '(La1i natv_Z)) nil-t))
				((eq? (car t) 'sx_Cons)
					(lets ((n p u-t (size (caddr t) ty)) (a (type (cadr t) ty)))
						(values (+ n 1) (tr `(sylc sxf_lenCons ,a ,u-t) (up 1 n p)) (nat-cons-t a u-t))))
				(else
					(lets ((n p u-t (size (caddr t) ty))
							(q (cadr t)) (q-t (if (eq? (car q) 'ab_quad) `(Lsyl ab_quadTy ,(type (cadr q) ty)) `(sylc ab_quad_atTy ,no-t ,(type (caddr q) ty)))))
						(values (+ n 4) (tr `(sylc sxf_lenQuad ,q-t ,u-t) (up 4 n p)) `(sylc ab_quad_putTy ,q-t ,u-t))))))

		(define (vars-in e acc) (cond ((symbol? e) (if (memq e acc) acc (cons e acc))) (else (fold (λ (acc x) (vars-in x acc)) acc (cdr e)))))
		(define (of-type v) (case v ((E) '(sx_isList (sxt_Ins) E)) (else (list 'sx_isNat v))))
		(define (imps ps c) (fold (λ (c p) (list 'wi p c)) c (reverse ps)))
		(define (reg v) (list 'reg v 'class '()))
		# the 2 rules of INSTRUCTIONS E = LIST, by proof EQ of it under hypotheses HYPS; LEN? #false: only the first
		(define (rules op e l hyps eq len?)
			(lets ((vs (reverse (vars-in l '()))) (n (length vs)) (all (vars-in e '()))
					(ty (λ (m) (zip cons vs (map (λ (i) (h i m)) (iota 1 1 (+ n 1))))))
					(m (+ n 2)) (l-t (h (+ n 1) m)) (w-s (h m m))
					(t p (puts l 'L 'W l-t w-s (ty m)))
					(at (λ (l w) (list 'ab_puts e l w)))
					(use (λ (p) (tr `(sxn_syl3 ab_putsEq (La1i ,eq) ,refl ,refl) p)))
					(first (list 'local
							(list 'theorem (sxf-name "sxf_p" op) (map reg (append all '(L W))) hyps
								(imps (append (map of-type vs) '((sx_isLabels L) (ws_isSet W))) (list 'wceq (at 'L 'W) t)))
							(exps m (use p)))))
				(if (not len?) (list first)
					(lets ((k (max n 1)) (t p (puts l '(sx_noLabel) '(sx_Nil) no-t nil-s (ty k))) (n1 q q-t (size t (ty k)))
							(l-ty `(sxn_syl3 ab_putsTy (mpbird (La1i (ax_mp ,eq sxf_insCong)) ,(type l (ty k))) ,no-t ,nil-t))
							(proof (mp* 'natvInj (nat-len l-ty) `(La1i ,(sxb-isnat n1))
								(tr `(Lsyl natvEq (Lsyl list_lenEq ,(use p))) q (sym (sxb-natv n1)))))
							(c (list 'wceq (list 'sxf_len e) (lit n1))))
						(list first
							(list 'local (list 'theorem (sxf-name "sxf_n" op) (map reg all) hyps (imps (map of-type vs) c))
								(if (= n 0) (list 'ax_mp 'tru proof) (exps n proof))))))))
		(theorem F local sxf_insCong ((A B class)) #"A = B -> (sx_isList sxt_Ins A <-> sx_isList sxt_Ins B)" 'sx_indCong)
		(define (raw ns j) (list 'sx_Cons (list 'sx_iRaw (let loop ((ns ns)) (if (null? ns) '(sx_Nil) (list 'sx_Cons (lit (car ns)) (loop (cdr ns)))))) j))
		(define (cell ns y j) (raw ns (list 'sx_Cons (list 'sx_iQuad (list 'nat_8 y)) j)))
		(define ret (raw '(195) '(sx_Nil)))
		(generate F
			(λ (env mutation)
				(append
					(apply append
						(map
							(λ (op)
								(lets ((name (sxf-name "abs_sel" op)) (t (env-thm env name)) (c (list-ref t 4)) (hs (cadddr t)))
									(rules op (cadr c) (caddr c) hs (if (null? hs) name (cons name (map car hs))) #t)))
							sxf-ops))
					(rules 'Go '(sxf_go B) (raw '(104) (list 'sx_Cons '(sx_iLab B) ret)) '() 'mEqId #t)
					(rules 'Ret '(ab_ret (sx_Nil)) ret '() 'mEqId #t)
					(rules 'Pop '(ab_pop Y E) (cell '(143 131) 'Y 'E) '() 'mEqId #f)
					(rules 'PushE '(ab_push Y E) (cell '(255 179) 'Y 'E) '() 'mEqId #f)
					(cdr (rules 'Push '(ab_push Y (sx_Nil)) (cell '(255 179) 'Y '(sx_Nil)) '() 'mEqId #t))
					# a push of the first argument, the moves of the others, its pop before the pops E
					(lets ((ty (zip (λ (v i) (cons v (h i 6))) '(Y R I E) '(1 2 3 4))) (y (h 1 6)) (r (h 2 6)) (l-t (h 5 6)) (w-s (h 6 6))
							(t p (puts (cell '(255 179) 'Y '(ab_moves R (nat_inc I) (ab_pop I E))) 'L 'W l-t w-s ty))
							(eq (mp* 'abs_movesCons `(Lsyl (ax_mp sxt_NatSized sx_isListSized) ,(nat-cons-t y r)) (set-of y) (set-of r) (set-of (h 3 6)) (set-of (h 4 6)))))
						(list
							(list 'local
								(list 'theorem 'sxf_pMoves (map reg '(Y R I E L W)) '()
									(imps '((sx_isNat Y) (sx_isList (sxt_Nat) R) (sx_isNat I) (sx_isList (sxt_Ins) E) (sx_isLabels L) (ws_isSet W))
										(list 'wceq '(ab_puts (ab_moves (sx_Cons Y R) I E) L W) t)))
								(exps 6 (tr `(sxn_syl3 ab_putsEq ,eq ,refl ,refl) p))))))))
		(theorem F local sxf_pMovesNil ((I E L W class))
			#"sx_isNat I -> sx_isList sxt_Ins E -> sx_isLabels L -> ws_isSet W -> ab_puts (ab_moves sx_Nil I E) L W = ab_puts E L W"
			(exps 4 `(sxn_syl3 ab_putsEq (sylc abs_movesNil ,(set-of (h 1 4)) ,(set-of (h 2 4))) ,refl ,refl)))))
