# Terms for proofs in contexts G /\ P1 /\ ... /\ Pd
(define-library (model yair link tac)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core tactic) state-get state-put result-ok? result-value result-state ok)
		(only (core error) error-get)
		(only (core form) assert-text)
		(only (ya store) store-checkpoint store-rollback store-commit)
		(only (model amd64 mem sem) bkM-nat bkM-lt))
	(export up at fst snd pth same ex note uses uses2 split split-ex case-ex wits put-as cong2 to tr2 all-of eqs pS num ne dis el el-ex el-and el-and2 el-or leaf named own-congr)
	(begin
		# `congr-lemmas` of (logic nat peano logic cong) with names `ylc_f`, for definitions of other units, whose `congr_f` a unit that
		# imports this one may have too
		(define (own-congr u forms)
			(fold
				(λ (u form)
					(lets ((f (car form)) (n (cadr form)) (wff? (caddr form)) (is (iota 1 1 (+ n 1))) (var (λ (c i) (string-append c (number->string i))))
							(app (λ (c) (fold (λ (s i) (string-append s " " (var c i))) (symbol->string f) is)))
							(eqs (foldr (λ (i s) (let ((e (string-append (var "A" i) " = " (var "B" i)))) (if s (string-append e " /\\ (" s ")") e))) #f is))
							(binders (map (λ (v) (list (string->symbol v) 'class)) (append (map (λ (i) (var "A" i)) is) (map (λ (i) (var "B" i)) is))))
							(name (string->symbol (string-append "ylc_" (symbol->string f))))
							(stmt (string-append eqs " -> (" (app "A") (if wff? " <-> " " = ") (app "B") ")")))
						(put u 'decls
							(cons (list 'theorem name 'local (assert-text "theorem" name binders stmt) (cons '(:steps (by congr)) binders)) (get u 'decls '())))))
				u forms))
		# `(at d i)` proves Pi, `(up k)` drops the last k
		(define (up k) (cond ((= k 0) 'Lid) ((= k 1) 'anl) (else (list 'Lsyl (up (- k 1)) 'anl))))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst p) (list 'Lsyl 'anl p))
		(define (snd p) (list 'Lsyl 'anr p))
		# the part of P at a path of anl and anr, the outermost first
		(define (pth p . steps) (fold (λ (acc st) (list 'Lsyl st acc)) p steps))
		(define same '(La1i mEqId))
		(define (ex names p) (foldr (λ (x p) `(Lsyl (!! iex ,x) ,p)) p names))
		# BODY in the context with P added; `uses` takes the NAMES of its E. first
		(define (note p body) `(Lmpd ,p (exp ,body)))
		(define (el-ex names k) (foldr (λ (x k) (list '!! 'eex x k)) k names))
		(define (uses names p body) `(Lmpd ,p (Lcom12 ,(el-ex names `(Lcom12 (exp ,body))))))
		# for P of E. NAMES (A /\ E. MORE B): A, then B
		(define (uses2 names p more body)
			`(Lmpd ,p (Lcom12 ,(el-ex names (list 'xAnd (el-ex more `(Lcom12 (exp ,body))))))))
		(define (split p l r) `(Lmpd ,p (eord (exp ,l) (exp ,r))))
		# a case of a disjunction whose E. take NAMES, as a branch of `eord`
		(define (case-ex names body) `(Lcom12 ,(el-ex names `(Lcom12 (exp ,body)))))
		(define (split-ex p l names r) `(Lmpd ,p (eord (exp ,l) ,(case-ex names r))))
		# BODY with X = T for each (X SET), SET a proof that T is a set
		(define (wits xs body) (foldr (λ (x body) `(!! opsUse ,(car x) (La1i ,(cadr x)) ,body)) body xs))
		# the goal E. D P from P in the context with D = the set that SET proves to be one
		(define (put-as d set body) `(!! xPut ,d ,set ,body))
		(define (cong2 a b) `(sylc xPairEq ,a ,b))
		(define (to a b) `(mEqTrd ,a (opsSym ,b)))
		(define (tr2 a b) `(sylc Teqtr3 ,a ,b))
		# P of A. NAMES P, at the names
		(define (all-of names p) (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) p names))
		(define (pS . xs) (let ((r (reverse xs))) (fold (λ (t x) (list 'xSetP x t)) (car r) (cdr r))))
		(define (num k) (list 'xSetN (bkM-nat k)))
		(define (ne a b)
			(if (< a b) (list 'xLtNe (bkM-nat a) (bkM-lt a b)) (list 'mt 'Teqcom (list 'xLtNe (bkM-nat b) (bkM-lt b a)))))
		# the disjunct I of N, from 0 and left to right, of a left-nested disjunction
		(define (dis i n p) (cond ((= n 1) p) ((= i (- n 1)) `(orrd ,p)) (else `(orld ,(dis i (- n 1) p)))))
		# Eliminations prove X -> G -> Q, so that no context has X, whose bound names are then in use: `el` is for a proof of X in
		# G, `el-and` adds the 1st part of a conjunction to G, `el-and2` the 2nd, `leaf` adds X
		(define (el p k) (list 'Lmpd p (list 'Lcom12 k)))
		(define (el-and k) (list 'xAnd k))
		(define (el-and2 k) (list 'ylAnd2 k))
		(define (el-or . ks) (fold (λ (l r) (list 'eori l r)) (car ks) (cdr ks)))
		(define (leaf body) `(Lcom12 (exp ,body)))
		(define (names-of k) (map (λ (i) (string->symbol (string-append "q" (number->string i)))) (iota 1 1 (+ k 1))))
		# the number in the error of `with-dummies` with too few names, or #f for another error
		(define (left-of message)
			(let ((want (string->list "metavariables left are ")))
				(define (after cs xs) (cond ((null? xs) cs) ((null? cs) #f) ((eq? (car cs) (car xs)) (after (cdr cs) (cdr xs))) (else #f)))
				(define (digits cs n) (if (and (pair? cs) (<= 48 (car cs) 57)) (digits (cdr cs) (+ (* 10 n) (- (car cs) 48))) n))
				(let loop ((cs (string->list message)))
					(and (pair? cs) (let ((rest (after cs want))) (if rest (digits rest 0) (loop (cdr cs))))))))
		# PRE with the bound names of the definitions it unfolds, as many as it leaves
		(define (named pre)
			(λ (s)
				(lets ((S (state-get s 'S)) (mark st ((store-checkpoint S) (state-get s 'st)))
						(r ((with-dummies () pre) (state-put s 'st st))) (st (state-get (result-state r) 'st))
						(k (and (not (result-ok? r)) (left-of (error-get (result-value r) 'message)))))
					(cond
						((result-ok? r) (ok (result-value r) (state-put (result-state r) 'st ((store-commit S) st mark))))
						(k ((with-dummies ,(names-of k) pre) (state-put s 'st ((store-rollback S) st mark))))
						(else r)))))
		(define (eqs p) `(Lsyl (bi2i mSetEq) ,p))))
