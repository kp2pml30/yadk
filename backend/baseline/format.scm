# The records of README.md for a program of the bottom subset, as the proof states them. The numbers of the ops are those of arena.myair
(define-library (backend baseline format)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax))
	(export sx-bl-format bf-op bf-term)
	(begin
		(define-sx sx-bl-format (sx-yair-bottom)
			# the words op n a b c d v and the list, whose length is the word e
			(define-type Rec (or ('rec Nat Nat Nat Nat Nat Nat Nat (List Nat))))
			(define-fn (bf-plain (o Nat) (n Nat) (a Nat) (b Nat) (c Nat) (d Nat)) Rec `(rec ,o ,n ,a ,b ,c ,d 0 Nil))
			# `bLet x F`, or `bDo F` with x = 0
			(define-fn (bf-op (x Nat) (f BOp)) Rec
				(match f
					(('bConst n c) `(rec 1 ,n ,x 0 0 0 ,c Nil))
					(('bAddr l) (bf-plain 2 0 x l 0 0))
					(('bAdd n y z) (bf-plain 3 n x y z 0))
					(('bSub n y z) (bf-plain 4 n x y z 0))
					(('bEq y z) (bf-plain 5 0 x y z 0))
					(('bLtu y z) (bf-plain 6 0 x y z 0))
					(('bZext n y) (bf-plain 7 n x y 0 0))
					(('bTrunc n y) (bf-plain 8 n x y 0 0))
					(('bShl n k y) `(rec 9 ,n ,x ,y 0 0 ,k Nil))
					(('bLshr k y) `(rec 10 0 ,x ,y 0 0 ,k Nil))
					(('bWord y) (bf-plain 11 0 x y 0 0))
					(('bCode _ y) (bf-plain 12 0 x y 0 0))
					(('bLoad y k) (bf-plain 13 k x y 0 0))
					(('bStore y k z) (bf-plain 14 k 0 y z 0))
					(('bForget y k) (bf-plain 15 0 0 y k 0))
					(('bRead h p l) (bf-plain 16 0 x h p l))
					(('bWrite h p l) (bf-plain 17 0 x h p l))
					(('bMmap n) (bf-plain 18 0 x n 0 0))
					(('bMul n y z) (bf-plain 23 n x y z 0))
					(('bDivu y z) (bf-plain 24 0 x y z 0))
					(('bRemu y z) (bf-plain 25 0 x y z 0))
					# only `ya` has these
					((or ('bFdRead _ _ _) ('bFdWrite _ _ _)) (bf-plain 99 0 0 0 0 0))))
			# the records of a body
			(define-fn (bf-term (t BTerm)) (List Rec)
				(match t
					(('bLet x f k) `(Cons ,(bf-op x f) ,(bf-term k)))
					(('bDo f k) `(Cons ,(bf-op 0 f) ,(bf-term k)))
					(('bBranch c a b) `(Cons ,(bf-plain 19 0 0 c 0 0) ,(list-append (bf-term a) (bf-term b))))
					(('bJump l xs) `(Cons (rec 20 0 0 ,l 0 0 0 ,xs) Nil))
					(('bJumpInd v xs) `(Cons (rec 21 0 0 ,v 0 0 0 ,xs) Nil))
					(('bExit c) `(Cons ,(bf-plain 22 0 0 c 0 0) Nil))))
			# how many words they are
			(define-fn (bf-words (rs (List Rec))) Nat
				(match rs ('Nil 0) (('Cons r s) (match r (('rec _ _ _ _ _ _ _ l) (nat-add (nat-add 8 (list-len l)) (bf-words s))))))))))
