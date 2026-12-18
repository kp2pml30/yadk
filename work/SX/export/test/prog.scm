# Programs the export is tested on: every kind of shape and of body, without recursion
(define-library (SX export test prog)
	(import (owl toplevel) (SX lisp sx))
	(export sx-export-test half bool-not twice quarter or-else pick swap-pt from-left head-or opt-half)
	(begin
		(define-sx sx-export-test ()
			(define-type Bool (or 'True 'False))
			(define-type Nat (or 'Z ('B0 Nat) ('B1 Nat)))
			(define-type (Option t) (or ('Some t) 'None))
			(define-type (List t) (or ('Cons t (List t)) 'Nil))
			(define-type (Tree t) (or 'Leaf ('Node (Tree t) t (Tree t))))
			(define-type Pt (or ('pt Nat Bool)))
			(define-type (Either a b) (or ('Left a) ('Right b)))
			(define-fn (half (x Nat)) Nat (match x ('Z 'Z) ((or ('B0 n) ('B1 n)) n)))
			(define-fn (bool-not (b Bool)) Bool (if b 'False 'True))
			(define-fn (twice (f (-> Nat Nat)) (x Nat)) Nat (f (f x)))
			(define-fn (quarter (x Nat)) Nat (twice half x))
			(define-fn (or-else (o (Option t)) (d t)) t (match o (('Some v) v) ('None d)))
			(define-fn (pick (t (Tree Nat))) Nat
				(match t
					('Leaf 0)
					((or ('Node 'Leaf v _) ('Node ('Node _ v _) _ _)) v)))
			(define-fn (swap-pt (p Pt)) Pt
				(match p (('pt n b) (let ((c (bool-not b))) `(pt ,(half n) ,c)))))
			(define-fn (from-left (e (Either Nat Bool))) Nat (match e (('Left n) n) (('Right _) 0)))
			(define-fn (head-or (l (List Nat))) Nat (match l (('Cons x _) x) ('Nil 0)))
			(define-fn (opt-half (o (Option Nat))) Nat (match (or-else o 3) ('Z 1) (_ (half (or-else o 2))))))))
