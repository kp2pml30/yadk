# Terms for proofs in contexts G /\ P1 /\ ... /\ Pd, on top of backend/object/proof/tac.scm
(define-library (frontend sx baseline proof tac)
	(import (owl toplevel) (backend object proof tac))
	(export up at fst snd pth ex dis same pS num ne names-of with-names put-names named note uses uses2 split split-ex case-ex wits put-as cong2 to tr2 all-of refl el2)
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
		(define (el2 p l r) `(Lmpd ,p (eord ,l ,r)))
		(define (split-ex p l names r) (el2 p `(exp ,l) (case-ex names r)))
		(define (wits xs body) (foldr (λ (x body) `(!! opsUse ,(car x) (La1i ,(cadr x)) ,body)) body xs))
		# the goal E. D P from P in the context with D = the set that SET proves to be one
		(define (put-as d set body) `(!! xPut ,d ,set ,body))
		(define (cong2 a b) `(sylc xPairEq ,a ,b))
		(define (to a b) `(mEqTrd ,a (opsSym ,b)))
		(define (tr2 a b) `(sylc Teqtr3 ,a ,b))
		# P of A. NAMES P, at the names
		(define (all-of names p) (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) p names))))
