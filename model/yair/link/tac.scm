# Terms for proofs in contexts G /\ P1 /\ ... /\ Pd
(define-library (model yair link tac)
	(import (owl toplevel))
	(export up at fst snd pth same ex note uses uses2 split split-ex case-ex wits put-as cong2 to tr2 all-of eqs)
	(begin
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
		(define (eqs p) `(Lsyl (bi2i mSetEq) ,p))))
