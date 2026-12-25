# Terms for the proofs that a machine does a step: contexts, sets, and witnesses with their equalities
(define-library (backend object proof tac)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core tactic) tac-orelse)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-name))
	(export up at fst snd pth ex dis same pS num ne names-of names-by with-names of-names put-names get-names get-more named)
	(begin
		# A context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi in it, `(up k)` drops the last k
		(define (up k) (cond ((= k 0) 'Lid) ((= k 1) 'anl) (else (list 'Lsyl (up (- k 1)) 'anl))))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst p) (list 'Lsyl 'anl p))
		(define (snd p) (list 'Lsyl 'anr p))
		# the part of P at a path of anl and anr, the outermost first
		(define (pth p . steps) (fold (λ (acc st) (list 'Lsyl st acc)) p steps))
		(define (ex names p) (foldr (λ (x p) (list 'Lsyl (list '!! 'iex x) p)) p names))
		# the disjunct I of N, from 0 and left to right, of a left-nested disjunction
		(define (dis i n p) (cond ((= n 1) p) ((= i (- n 1)) `(orrd ,p)) (else `(orld ,(dis i (- n 1) p)))))
		(define same '(La1i mEqId))
		(define (pS . xs) (let ((r (reverse xs))) (fold (λ (t x) (list 'xSetP x t)) (car r) (cdr r))))
		(define (num k) (list 'xSetN (bkM-nat k)))
		(define (ne a b)
			(if (< a b) (list 'xLtNe (bkM-nat a) (bkM-lt a b)) (list 'mt 'Teqcom (list 'xLtNe (bkM-nat b) (bkM-lt b a)))))
		(define (names-of k) (map (λ (i) (string->symbol (string-append "q" (number->string i)))) (iota 1 1 (+ k 1))))
		# PRE with the bound names of the disjuncts not taken, as many as it leaves
		(define (named pre) (fold (λ (t k) (tac-orelse t (with-dummies ,(names-of k) pre))) (with-dummies ,(names-of 0) pre) (iota 1 1 20)))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		# the congruence of the term F: that of these by its own name, as the proofs of the other passes declare `congr_` ones
		(define (congr-of f)
			(let ((own (assq f '((natv . natvEq) (list_len . list_lenEq) (ms . Tsuceq) (sx_isNat . sx_indCong) (pNat . obl_natC) (sx_isBTerm . sx_indCong)))))
				(if own (cdr own) (congr-name f))))
		# SPECS is a list of (NAME SET): a fresh name and a proof that the term it stands for is a set. (BODY LF EQ) proves the
		# goal: (LF T P) proves T, from a proof P in the context without the names of T with the terms for them; (EQ X T) that
		# the name X is T, where its term is T with the terms, (EQ X #f) that X is its term and (EQ #f T) that T with the terms is T
		# Besides, GIVEN is a list of (NAME . EQ), EQ a proof that the variable NAME is the term it stands for
		(define (names-by bind given specs body)
			(let* ((d (length specs))
					(eqs
						(append (map (λ (g) (cons (car g) (list 'Lsyl (cdr g) (up d)))) given)
							(zip (λ (s i) (cons (car s) (at d i))) specs (iota 1 1 (+ d 1)))))
					(has? (λ (t) (let loop ((t t)) (if (pair? t) (any loop (cdr t)) (assq t eqs)))))
					(rw (λ (t cls)
						(let loop ((t t) (cls cls))
							(cond
								((not (has? t)) (if cls same '(La1i Lbiid)))
								((symbol? t) (cdr (assq t eqs)))
								((eq? (car t) '=) `(Teqeqd ,(loop (cadr t) #t) ,(loop (caddr t) #t)))
								((eq? (car t) 'not) `(noteqd ,(loop (cadr t) #f)))
								((eq? (car t) 'and) `(aneqd ,(loop (cadr t) #f) ,(loop (caddr t) #f)))
								((eq? (car t) 'or) `(oreqd ,(loop (cadr t) #f) ,(loop (caddr t) #f)))
								((eq? (car t) 'imp) `(imeqd ,(loop (cadr t) #f) ,(loop (caddr t) #f)))
								((eq? (car t) 'iff) `(bieqd ,(loop (cadr t) #f) ,(loop (caddr t) #f)))
								((eq? (car t) 'al) `(!! aleqd ,(cadr t) ,(loop (caddr t) #f)))
								((eq? (car t) 'ex) `(!! exeqd ,(cadr t) ,(loop (caddr t) #f)))
								(else `(Lsyl ,(congr-of (car t)) ,(ands (map (λ (a) (loop a #t)) (cdr t)))))))))
					(lf (λ (t p) `(mpbird ,(rw t #f) (Lsyl ,p ,(up d)))))
					(eq (λ (x t)
						(cond ((not x) `(opsSym ,(rw t #t))) (t `(mEqTrd ,(cdr (assq x eqs)) (opsSym ,(rw t #t)))) (else (cdr (assq x eqs)))))))
				(foldr bind (body lf eq (λ (t p) `(mpbid ,(rw t #f) ,p))) specs)))
		(define (use-name s p) `(!! opsUse ,(car s) (La1i ,(cadr s)) ,p))
		(define (with-names specs body) (names-by use-name '() specs (λ (lf eq back) (body lf eq))))
		# T with the terms for the names, from the theorem P, which is T: a theorem on set variables, for classes that are sets
		(define (of-names specs t p) `(ax_mp tru ,(names-by use-name '() specs (λ (lf eq back) (back t `(La1i ,p))))))
		# for a goal E. NAMES T, BODY proves T
		(define (put-names given specs body) (names-by (λ (s p) `(!! xPut ,(car s) ,(cadr s) ,p)) given specs (λ (lf eq back) (body lf eq))))
		# the same, where the terms are sets only in the context, by the proofs in SPECS
		(define (get-more given specs body)
			(names-by (λ (s p) `(Lmpd ,(cadr s) (!! eximd ,(car s) (exp ,p)))) given
				(zip (λ (s i) (list (car s) (list 'Lsyl (cadr s) (up i)))) specs (iota 0 1 (length specs)))
				(λ (lf eq back) (body lf eq))))
		(define (get-names specs body) (get-more '() specs body))))
