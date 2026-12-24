# A program without objects (model/yair/object/syntax.scm) as one of the bottom (model/yair/bottom/syntax.scm), its ops one by one.
# 'None if it has an `any`, or an op or an end of `ref`

(define-library (frontend yair text bottom)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(model yair object syntax))
	(export sx-yair-low yt-types yt-bottom)
	(begin
		(define-sx sx-yair-low (sx-yair-object)
			(define-fn (yt-type (t BTy) (r (Option (List BTy)))) (Option (List BTy))
				(match r (('Some l) `(Some (Cons ,t ,l))) ('None 'None)))
			(define-fn (yt-code (s (Option (List BTy))) (r (Option (List BTy)))) (Option (List BTy))
				(match s (('Some l) (yt-type `(bCodeOf ,l) r)) ('None 'None)))
			(define-fn (yt-types (ts (List OTy))) (Option (List BTy))
				(match ts
					('Nil '(Some Nil))
					(('Cons t r)
						(match t
							(('oBv n) (yt-type `(bBv ,n) (yt-types r)))
							(('oCodeOf s) (yt-code (yt-types s) (yt-types r)))
							('oAny 'None)))))
			(define-fn (yt-op (f OOp)) (Option BOp)
				(match f (('oB g) `(Some ,g)) (('oAddr l) `(Some (bAddr ,l))) (_ 'None)))
			(define-fn (yt-let (x Nat) (f (Option BOp)) (k (Option BTerm))) (Option BTerm)
				(match f (('Some g) (match k (('Some t) `(Some (bLet ,x ,g ,t))) ('None 'None))) ('None 'None)))
			(define-fn (yt-do (f (Option BOp)) (k (Option BTerm))) (Option BTerm)
				(match f (('Some g) (match k (('Some t) `(Some (bDo ,g ,t))) ('None 'None))) ('None 'None)))
			(define-fn (yt-branch (c Nat) (a (Option BTerm)) (b (Option BTerm))) (Option BTerm)
				(match a (('Some t) (match b (('Some u) `(Some (bBranch ,c ,t ,u))) ('None 'None))) ('None 'None)))
			(define-fn (yt-term (t OTerm)) (Option BTerm)
				(match t
					(('oLet x f k) (yt-let x (yt-op f) (yt-term k)))
					(('oDo g n) (yt-do (yt-op g) (yt-term n)))
					(('oBranch c u v) (yt-branch c (yt-term u) (yt-term v)))
					(('oJump l xs) `(Some (bJump ,l ,xs)))
					(('oJumpInd y ys) `(Some (bJumpInd ,y ,ys)))
					(('oExit z) `(Some (bExit ,z)))
					(('oNew _ _ _ _ _ _) 'None)))
			(define-fn (yt-block (ts (Option (List BTy))) (k (Option BTerm)) (r (Option (List BBlock)))) (Option (List BBlock))
				(match ts
					(('Some s)
						(match k
							(('Some t) (match r (('Some l) `(Some (Cons (bBlock ,s ,t) ,l))) ('None 'None)))
							('None 'None)))
					('None 'None)))
			(define-fn (yt-bottom (p (List OBlock))) (Option (List BBlock))
				(match p
					('Nil '(Some Nil))
					(('Cons ('oBlock ts t) r) (yt-block (yt-types ts) (yt-term t) (yt-bottom r))))))))
