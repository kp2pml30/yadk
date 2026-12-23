# Terms for proofs in contexts G /\ P1 /\ ... /\ Pd, on top of backend/object/proof/tac.scm
(define-library (frontend sx baseline proof tac)
	(import (owl toplevel) (only (logic nat peano logic cong) congr-name) (backend object proof tac))
	(export im-ex map-ex renamed sets-given with-sets up at fst snd pth ex dis same pS num ne names-of with-names put-names named note uses uses2 split split-ex case-ex wits put-as cong2 to tr2 all-of refl el2)
	(begin
		(define refl same)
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
		# E. NAMES B from P of E. NAMES A, by BODY in the context with A added
		(define (im-ex names body) (foldr (λ (x k) `(!! eximd ,x ,k)) `(exp ,body) names))
		(define (map-ex names p body) `(Lmpd ,p ,(im-ex names body)))
		(define (el2 p l r) `(Lmpd ,p (eord ,l ,r)))
		(define (split-ex p l names r) (el2 p `(exp ,l) (case-ex names r)))
		(define (wits xs body) (foldr (λ (x body) `(!! opsUse ,(car x) (La1i ,(cadr x)) ,body)) body xs))
		# the goal E. D P from P in the context with D = the set that SET proves to be one
		(define (put-as d set body) `(!! xPut ,d ,set ,body))
		(define (cong2 a b) `(sylc xPairEq ,a ,b))
		(define (to a b) `(mEqTrd ,a (opsSym ,b)))
		(define (tr2 a b) `(sylc Teqtr3 ,a ,b))
		# GIVEN is a list of (NAME . EQ), EQ a proof that the variable NAME is the term it stands for, all in 1 context. (K LF RL EQ)
		# gets: (LF T P) is T with the terms from P of T, (RL T P) the converse, and (EQ T) that T with the terms is T
		(define (renamed given k)
			(let* ((ands (λ (ps) (foldr (λ (p q) (if q `(iand ,p ,q) p)) #f ps)))
					(has? (λ (t) (let loop ((t t)) (if (pair? t) (any loop (cdr t)) (assq t given)))))
					(rw (λ (t cls)
						(let loop ((t t) (cls cls))
							(cond
								((not (has? t)) (if cls same '(La1i Lbiid)))
								((symbol? t) (cdr (assq t given)))
								((eq? (car t) '=) `(Teqeqd ,(loop (cadr t) #t) ,(loop (caddr t) #t)))
								((eq? (car t) 'not) `(noteqd ,(loop (cadr t) #f)))
								((eq? (car t) 'and) `(aneqd ,(loop (cadr t) #f) ,(loop (caddr t) #f)))
								((eq? (car t) 'or) `(oreqd ,(loop (cadr t) #f) ,(loop (caddr t) #f)))
								(else `(Lsyl ,(congr-name (car t)) ,(ands (map (λ (a) (loop a #t)) (cdr t))))))))))
				(k (λ (t p) `(mpbid ,(rw t #f) ,p)) (λ (t p) `(mpbird ,(rw t #f) ,p)) (λ (t) `(opsSym ,(rw t #t))))))
		# SPECS is a list of (NAME SET), SET a proof in the context before the names that the term is a set. (BODY D LF RL EQ) proves
		# the goal with D names more in the context
		(define (sets-given specs more)
			(let ((d (+ more (length specs)))) (zip (λ (s i) (cons (car s) (at d i))) specs (iota 1 1 (+ (length specs) 1)))))
		(define (with-sets specs body)
			(let loop ((ss specs) (i 0))
				(if (null? ss) (renamed (sets-given specs 0) (λ (lf rl eq) (body i lf rl eq)))
					`(!! opsUse ,(car (car ss)) (Lsyl ,(cadr (car ss)) ,(up i)) ,(loop (cdr ss) (+ i 1))))))
		# P of A. NAMES P, at the names
		(define (all-of names p) (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) p names))))
