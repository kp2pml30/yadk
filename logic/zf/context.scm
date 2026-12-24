# Terms for proofs in contexts G /\ P1 /\ ... /\ Pd
(define-library (logic zf context)
	(import (owl toplevel)
		(core mm1)
		(only (core tactic) tac-orelse))
	(export up at fst snd note uses split by all named)
	(begin
		# In the context G /\ P1 /\ ... /\ Pd `(at d i)` proves Pi, `(up k)` drops the last k
		(define (up k) (cond ((= k 0) 'Lid) ((= k 1) 'anl) (else (list 'Lsyl (up (- k 1)) 'anl))))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (fst p) (list 'Lsyl 'anl p))
		(define (snd p) (list 'Lsyl 'anr p))
		# BODY with P added, and with NAMES P added from P of E. NAMES P
		(define (note p body) `(Lmpd ,p (exp ,body)))
		(define (uses names p body) `(Lmpd ,p (Lcom12 ,(foldr (λ (x k) (list '!! 'eex x k)) `(Lcom12 (exp ,body)) names))))
		(define (split p l r) `(Lmpd ,p (eord (exp ,l) (exp ,r))))
		# Q from the implication of P and Q, and P
		(define (by pq p) `(Lmpd ,p ,pq))
		(define (all x p) `(Lsyl (!! eal ,x) ,p))
		(define (names-of k) (map (λ (i) (string->symbol (string-append "q" (number->string i)))) (iota 1 1 (+ k 1))))
		(define (named pre) (fold (λ (t k) (tac-orelse t (with-dummies ,(names-of k) pre))) (with-dummies () pre) (iota 1 1 6)))))
