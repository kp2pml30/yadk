# The code that a datum is pushed to, for each way to read it
(define-library (frontend lisp push eqs)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof eval)
		(prefix (only (frontend lisp push relate) F) frontend/lisp/push/relate:)
		(prefix (only (frontend lisp push export push) F) frontend/lisp/push/export/push:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/eqs"))
		(import-unit F frontend/lisp/push/relate:F)
		(import-unit F frontend/lisp/push/export/push:F)
		# the 2 that `equation` names
		(theorem F obq_neFT () #"~ sx_False = sx_True"
			`(ax_mp ,(sx-sym-ne 'False 'True) (ax_mp (Lsyl (bi1i (ax_mp tru (Teqeqd (La1i sx_headNode) (La1i sx_headNode)))) sx_headEq) con3)))
		(theorem F obq_norI ((a b wff)) #"~ a -> ~ b -> ~ (a \/ b)"
			'(exp @ mtd anr @ exp @ Lmpd anr @ eord (exp @ sylc absurd (Lsyl anl anll) anr) idd))
		(define (cat . xs) (string->symbol (string-concatenate xs)))
		(define (set x) (list 'ws_isSet x))
		# `lps_code` by a name that `equation` does not open, for the calls in its body
		(def F local lpqCode ((M D S G K F N class)) class #"lps_code M D S G K F N")
		(def F local lpqCode__rc_G () class #"lps_code__rc_G")
		(def F local lpqCode__rc ((X class)) class #"lps_code__rc X")
		(theorem F lpqCode__rc_app ((X class)) #"rec_app lpqCode__rc_G X = lpqCode__rc X" 'lps_code__rc_app)
		(theorem F lpqCode__rcEq ((X Y class)) #"X = Y -> lpqCode__rc X = lpqCode__rc Y" 'lps_code__rcEq)
		(theorem F lps_code__rc_stepEq ((R X class) (x set)) #"X = x -> lps_code__rc_step R X = lps_code__rc_step R x"
			'(Lmpd (La1i (!! ax_gen z (La1i mEqId))) (!! lps_code__rc_cong z)))
		(define (real t)
			(cond
				((pair? t) (cons (real (car t)) (real (cdr t)))) ((eq? t 'lpqCode) 'lps_code) ((eq? t 'lpqCode__rc_G) 'lps_code__rc_G) (else t)))
		(define (hyp k n) (cond ((= n 1) 'Lid) ((= k n) 'anr) (else `(Lsyl ,(hyp k (- n 1)) anl))))
		(define (exps n p) (if (<= n 1) p `(exp ,(exps (- n 1) p))))
		(define (imps n p) (if (<= n 1) p `(imp ,(imps (- n 1) p))))
		(define (mp* lemma ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,lemma) ps))
		# NAME: HYPS -> lps_code XS = R, from what `equation` makes of the body
		(define (rows env row)
			(let* ((name (car row)) (hyps (caddr row)) (n (length hyps)) (xs (cdr (cadddr row))) (inner (cat (symbol->string name) "In"))
					(e (equation env (list inner (cadr row) hyps `(lps_code__rc_step (lpqCode__rc_G) ,(foldr (λ (x r) (if r (list 'ws_pr x r) x)) #false xs)))))
					(known (zip cons hyps (iota 1 1 (+ n 1)))))
				(define (set-of x)
					(let ((h (assoc (set x) known)))
						(cond
							(h (hyp (cdr h) n))
							(else (mp* (cat (symbol->string (car x)) "_set") (map set-of (cdr x)))))))
				(define (last-eq t) (if (eq? (car t) 'wi) (last-eq (caddr t)) t))
				(let* ((thm (list-ref e 1)) (stmt (list-ref thm 4)) (rhs (real (caddr (last-eq stmt)))))
					(list e
						(list 'local
							(list 'theorem name (list-ref thm 2) '() (foldr (λ (h acc) (list 'wi h acc)) (list 'wceq (cadddr row) rhs) hyps))
							(exps n `(mEqTrd ,(mp* 'lps_code_eq (map set-of xs)) ,(imps n inner))))))))
		(define (is a b) (list 'wceq a b))
		(define (pair a r) (list 'sx_ldPair a r))
		(define (lst . xs) (foldr pair '(sx_ldNil) xs))
		(define (names d l) (is `(lps_names ,d (sx_Nil)) `(sx_Some ,l)))
		(define (simple a yes) (is `(lps_simple__p ,a) (if yes '(sx_True) '(sx_False))))
		# at the mode M and the datum D of VARS, with MORE known
		(define (row name vars m d more)
			(list name (append vars '(S G K F N)) (append (map set (append vars '(S G K F N))) (cons `(sx_sized ,d) more)) `(lps_code ,m ,d S G K F N)))
		# the first of D = (A . R) is read by M as WAY
		(define (way name vars m d w . more) (row name vars m d (cons (is `(lps_way ,m ,(cadr d)) w) more)))
		(define both '(("Op" . #true) ("Then" . #false)))
		(define goals
			(append
				(map (λ (b) (way (cat "lpq_operand" (car b)) '(M A R L) 'M (pair 'A 'R) '(sx_lyOperands L) (simple 'A (cdr b)))) both)
				(map (λ (b) (way (cat "lpq_if" (car b)) '(M A E B C) 'M (lst 'A 'E 'B 'C) '(sx_lyIf) (simple 'E (cdr b)))) both)
				(let ((form '(sx_ldPair A (sx_ldPair X (sx_ldPair E (sx_ldNil))))))
					(map (λ (b) (way (cat "lpq_define" (car b)) '(M A X E R L) 'M (pair form 'R) '(sx_lyDefine) (names (lst 'X) 'L) (simple 'E (cdr b)))) both))
				(map (λ (b) (way (cat "lpq_run" (car b)) '(M A R) 'M (pair 'A 'R) '(sx_lyRun) (simple 'A (cdr b)))) both)
				(list
					(way 'lpq_lambda '(M A P B L) 'M (lst 'A 'P 'B) '(sx_lyLambda) (names 'P 'L))
					(way 'lpq_letrec '(M A P B L) 'M (lst 'A 'P 'B) '(sx_lyLetrec) (names '(lps_firsts P) 'L))
					(way 'lpq_group '(M X H P B R L) 'M (pair (lst 'X (lst 'H 'P 'B)) 'R) '(sx_lyGroup) (is '(lps_word H) '(sx_lwLambda)) (names 'P 'L))
					(way 'lpq_named '(M A X H P B R L Q) 'M (pair (lst 'A 'X (lst 'H 'P 'B)) 'R) '(sx_lyNamed) (names (lst 'X) 'L) (names 'P 'Q))
					(way 'lpq_quote '(M A R) 'M (pair 'A 'R) '(sx_lyBad) (simple '(sx_ldPair A R) #true))
					(row 'lpq_atom '(D) '(sx_lmExpr) 'D '((wn (wceq (sx_head D) (sym_ldPair)))))
					(row 'lpq_restEnd '(L) '(sx_lmRest L) '(sx_ldNil) '())
					(row 'lpq_groupEnd '() '(sx_lmGroup) '(sx_ldNil) '())
					(row 'lpq_formsEnd '() '(sx_lmForms) '(sx_ldNil) '()))
				# what is asked of the rest R, or of the form A, of each way
				(map (λ (w) (way (cat "lpq_way" (car w)) '(M A R) 'M (pair 'A 'R) (cdr w)))
					'(("Bad" sx_lyBad) ("If" sx_lyIf) ("Lambda" sx_lyLambda) ("Letrec" sx_lyLetrec) ("Group" sx_lyGroup) ("Named" sx_lyNamed) ("Define" sx_lyDefine)))
				# an atom is no list
				(map (λ (m) (row (cat "lpq_no" (car m)) (append (cadr m) '(D)) (caddr m) 'D '((wn (wceq (sx_head D) (sym_ldPair))) (wn (wceq (sx_head D) (sym_ldNil))))))
					'(("Rest" (L) (sx_lmRest L)) ("Group" () (sx_lmGroup)) ("Forms" () (sx_lmForms))))))
		(generate F (λ (env mutation) (apply append (map (λ (r) (rows env r)) goals))))))
