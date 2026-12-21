# The SX frontend: functions to blocks over the objects of model/yair/refboot.scm. Function f is block f; its first
# parameter, 4, is the frame it returns to, its own parameters come after that. A frame holds the frame before it and then
# the values to go on with. Block 0 starts the run and block 1 ends it

(define-library (frontend sx refboot)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair refboot)
		(frontend sx core))
	(export sx-fs-refboot fb-prog)
	(begin
		(define-sx sx-fs-refboot (sx-fs-core sx-yair-refboot)
			(define-fn (fb-core (e Core)) RbTerm
				(match e
					(('cRet x) `(rbBack 4 (Cons 4 (Cons ,x Nil))))
					(('cTail f xs) `(rbJump ,f (Cons 4 ,xs)))
					(('cCall f xs g ys) `(rbSave 4 ,g (Cons 4 ,ys) (rbJump ,f (Cons 4 ,xs))))
					(('cCon x t xs k) `(rbNew ,x ,t ,xs ,(fb-core k)))
					(('cLit x j k) `(rbLit ,x ,j ,(fb-core k)))
					(('cGet x y i k) `(rbGet ,x ,y ,i ,(fb-core k)))
					(('cTag g y k) `(rbTag ,g ,y ,(fb-core k)))
					(('cIs g t a b) `(rbIs ,g ,t ,(fb-core a) ,(fb-core b)))))
			# n more values of the frame, from field i on, as the variables from i + 5 on, then the frame before it
			(define-fn (fb-slots (n Nat) (i Nat) (k RbTerm)) RbTerm
				(match n
					('Z `(rbGet 4 4 0 ,k))
					((or ('B0 _) ('B1 _)) `(rbGet ,(nat-add i 5) 4 ,i ,(fb-slots (nat-pred n) (nat-inc i) k)))))
			(define-fn (fb-funs (fs (List CFun))) (List RbBlock)
				(match fs
					('Nil 'Nil)
					(('Cons f r)
						`(Cons
							,(match f
								(('cFun n e) `(rbBlock ,(nat-inc n) ,(fb-core e)))
								(('cBack m b) `(rbBlock 2 ,(fb-slots m 1 (fb-core b)))))
							,(fb-funs r)))))
			(define-fn (fb-trees (ls (List CLit))) (List RbTree)
				(match ls ('Nil 'Nil) (('Cons ('cTree t js) r) `(Cons (rbTree ,t ,js) ,(fb-trees r)))))
			(define-fn (fb-prog (p CProg)) RbProg
				(match p
					(('cProg ls fs)
						`(rbProg ,(fb-trees ls)
							(Cons (rbBlock 1 (rbSave 5 1 Nil (rbJump 2 (Cons 5 (Cons 4 Nil)))))
								(Cons (rbBlock 2 (rbEnd 5)) ,(fb-funs fs))))))))))
