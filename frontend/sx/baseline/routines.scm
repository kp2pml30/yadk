# The first blocks of a program of threaded.scm: those of io.scm, but for the call of function 0 and the end of it, then the
# routines. E is the environment, a list of objects of 2 slots, the value and the rest; K the stack, of such objects for
# values and of objects of 3 slots for frames: the block to return to, its E and its K. A routine gets E, K, some words and the
# block N to go to with the new E and K

(define-library (frontend sx baseline routines)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(model yair object syntax) (frontend sx baseline io))
	(export sx-baseline-routines st-io)
	(begin
		(define-sx sx-baseline-routines (sx-baseline-io)
			(define-fn (st-first) Nat 35)
			(define-fn (io-get (x Nat) (y Nat) (i Nat) (k OTerm)) OTerm `(oLet ,x (oGet ,y ,i) ,k))
			(define-fn (io-set (x Nat) (i Nat) (y Nat) (k OTerm)) OTerm `(oDo (oSet ,x ,i ,y) ,k))
			(define-fn (io-anys (n Nat) (r (List OTy))) (List OTy) (list-append (list-rep n 'oAny) r))
			# E, K, n words, then N and what R has
			(define-fn (io-types (n Nat) (r (List OTy))) (List OTy)
				(io-anys 2 (list-append (io-words n) `(Cons (oCodeOf (Cons oAny (Cons oAny Nil))) ,r))))
			(define-fn (io-drop (l (List t)) (n Nat)) (List t) (match l ('Nil 'Nil) (('Cons _ r) (match n ('Z l) (_ (io-drop r (nat-pred n)))))))
			# a new object of a slots and b octets goes to block l with XS; y and z are used
			(define-fn (io-new (a Nat) (b Nat) (l Nat) (xs (List Nat)) (y Nat) (z Nat)) OTerm
				(io-w y a (io-w z b `(oNew ,y ,z ,l ,xs 1 Nil))))
			(define-fn (io-less (x Nat) (y Nat) (k OTerm)) OTerm (io-w y 1 (io-b x `(bSub 64 ,x ,y) k)))

			(define-fn (st-call) (List OBlock)
				# 9: the list 2; 14: the frame 1 for it; 15: to function 0; 16: no result
				`(Cons (oBlock ,(io-anys 2 'Nil) ,(io-new 3 0 14 '(Cons 2 Nil) 3 4))
				# 10: the result is on the stack
				(Cons (oBlock ,(io-anys 2 'Nil)
					,(io-w 3 0 (io-get 1 2 3
						`(oLet 4 (oLoad 8 1 3)
							,(io-is 4 1281 5 (io-get 1 1 3 (io-buffer 2 3 4 '(oJump 11 (Cons 1 (Cons 2 (Cons 2 Nil))))))
								(io-b 4 '(bLshr 8 4) (io-is 4 5 5 (io-fail) (io-exit 1))))))))
				Nil)))
			(define-fn (st-routines) (List OBlock)
				`(Cons (oBlock ,(io-anys 2 'Nil)
					(oLet 3 (oAddr 10) (oLet 3 (oToAny 3)
						,(io-w 4 0 (io-set 1 4 3 `(oLet 5 (oAddr 15) ,(io-new 2 0 17 '(Cons 2 (Cons 1 (Cons 1 (Cons 5 Nil)))) 6 7)))))))
				(Cons (oBlock ,(io-anys 2 'Nil) ,(io-w 3 1 `(oLet 4 (oAddr ,(st-first)) (oJump 20 (Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil))))))))
				(Cons (oBlock ,(io-anys 2 'Nil) ,(io-exit 2))
				# 17: 1 becomes the stack 4 with the value 2
				(Cons (oBlock ,(io-anys 2 (io-types 0 'Nil)) ,(io-w 6 0 (io-set 1 6 2 (io-w 6 1 (io-set 1 6 4 '(oJumpInd 5 (Cons 3 (Cons 1 Nil))))))))
				# 18: push the variable i; 19: which is number 4 in 3
				(Cons (oBlock ,(io-types 1 'Nil) (oJump 19 (Cons 1 (Cons 2 (Cons 1 (Cons 3 (Cons 4 Nil)))))))
				(Cons (oBlock ,(io-anys 1 (io-types 1 'Nil))
					,(io-w 6 0 (io-is 4 0 7 (io-get 3 3 6 (io-new 2 0 17 '(Cons 3 (Cons 1 (Cons 2 (Cons 5 Nil)))) 6 7))
						(io-less 4 6 (io-get 3 3 6 '(oJump 19 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 Nil)))))))))))
				# 20: push the object of the word w, its fields taken from the stack; 21; 22: 4 of them are left
				(Cons (oBlock ,(io-types 1 'Nil)
					,(io-b 5 '(bTrunc 8 3) (io-b 5 '(bZext 64 5) (io-w 6 8 '(oNew 5 6 21 (Cons 1 (Cons 2 (Cons 5 (Cons 4 (Cons 3 Nil))))) 1 Nil)))))
				(Cons (oBlock ,(io-anys 1 (io-types 1 (io-words 1)))
					,(io-w 7 0 '(oDo (oStore 8 1 7 6) (oJump 22 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 Nil)))))))))
				(Cons (oBlock ,(io-anys 1 (io-types 1 'Nil))
					,(io-w 6 0 (io-is 4 0 7 (io-new 2 0 17 '(Cons 1 (Cons 2 (Cons 3 (Cons 5 Nil)))) 6 7)
						(io-get 8 3 6 (io-less 4 6 (io-get 3 3 6 (io-set 1 4 8 '(oJump 22 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 Nil)))))))))))))
				# 23: push 'Z under the constructors of the word r, 'B0 for a bit 0 and 'B1 for 1, the innermost one lowest, up to the
				# highest 1; 24; 25
				(Cons (oBlock ,(io-types 1 'Nil) ,(io-new 0 8 24 '(Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil)))) 5 6))
				(Cons (oBlock ,(io-anys 1 (io-types 1 'Nil))
					,(io-is 4 1 6 (io-new 2 0 17 '(Cons 1 (Cons 2 (Cons 3 (Cons 5 Nil)))) 6 7)
						(io-b 6 '(bTrunc 1 4) (io-b 4 '(bLshr 1 4)
							(let ((new (io-new 1 8 25 '(Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 7 Nil)))))) 8 9)))
								`(oBranch 6 ,(io-w 7 513 new) ,(io-w 7 257 new)))))))
				(Cons (oBlock ,(io-anys 2 (io-types 1 (io-words 1)))
					,(io-w 8 0 (io-set 1 8 2 '(oDo (oStore 8 1 8 7) (oJump 24 (Cons 1 (Cons 3 (Cons 4 (Cons 5 (Cons 6 Nil))))))))))
				# 26: from the stack to the environment; 27: 1 becomes the environment 3 with the value 2
				(Cons (oBlock ,(io-types 0 'Nil)
					,(io-w 4 0 (io-get 5 2 4 (io-w 4 1 (io-get 2 2 4 (io-new 2 0 27 '(Cons 5 (Cons 1 (Cons 2 (Cons 3 Nil)))) 6 7))))))
				(Cons (oBlock ,(io-anys 2 (io-types 0 'Nil)) ,(io-w 6 0 (io-set 1 6 2 (io-w 6 1 (io-set 1 6 3 '(oJumpInd 5 (Cons 1 (Cons 4 Nil))))))))
				# 28: push a frame for the block 4; 29
				(Cons (oBlock ,(io-types 0 '(Cons (oCodeOf (Cons oAny (Cons oAny Nil))) Nil)) ,(io-new 3 0 29 '(Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil)))) 5 6))
				(Cons (oBlock ,(io-anys 1 (io-types 0 '(Cons (oCodeOf (Cons oAny (Cons oAny Nil))) Nil)))
					,(io-w 6 0 `(oLet 5 (oToAny 5)
						,(io-set 1 6 5 (io-w 6 1 (io-set 1 6 2 (io-w 6 2 (io-set 1 6 3 '(oJumpInd 4 (Cons 2 (Cons 1 Nil)))))))))))
				# 30: return: the value goes from above the frame to the stack in it
				(Cons (oBlock ,(io-anys 2 'Nil)
					,(io-w 3 0 (io-w 4 1 (io-w 5 2 (io-get 6 2 3 (io-get 2 2 4 (io-get 7 2 3
						`(oLet 7 (oCast (Cons oAny (Cons oAny Nil)) 7)
							,(io-get 1 2 4 (io-get 2 2 5 (io-new 2 0 17 '(Cons 6 (Cons 1 (Cons 2 (Cons 7 Nil)))) 8 9)))))))))))
				# 31: the field j of the variable i to the environment; 32: which is number 4 in 3
				(Cons (oBlock ,(io-types 2 'Nil) (oJump 32 (Cons 1 (Cons 2 (Cons 1 (Cons 3 (Cons 4 (Cons 5 Nil))))))))
				(Cons (oBlock ,(io-anys 1 (io-types 2 'Nil))
					,(io-w 7 0 (io-is 4 0 8 (io-get 3 3 7 (io-get 3 3 5 (io-new 2 0 27 '(Cons 3 (Cons 1 (Cons 2 (Cons 6 Nil)))) 7 8)))
						(io-less 4 7 (io-get 3 3 7 '(oJump 32 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 6 Nil))))))))))))
				# 33: to N if the first of the environment has the word w, else without its first d to the block 6; 34
				(Cons (oBlock ,(io-types 2 '(Cons (oCodeOf (Cons oAny (Cons oAny Nil))) Nil))
					,(io-w 7 0 (io-get 8 1 7
						`(oLet 7 (oLoad 8 8 7)
							,(io-b 7 '(bEq 7 3) '(oBranch 7 (oJumpInd 5 (Cons 1 (Cons 2 Nil))) (oJump 34 (Cons 1 (Cons 2 (Cons 4 (Cons 6 Nil)))))))))))
				(Cons (oBlock ,(io-types 1 'Nil)
					,(io-is 3 0 5 '(oJumpInd 4 (Cons 1 (Cons 2 Nil))) (io-less 3 5 (io-get 1 1 5 '(oJump 34 (Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil)))))))))
				Nil))))))))))))))))))))))
			(define-fn (st-io) (List OBlock)
				(let ((io (sb-io))) (list-append (list-take io 9) (list-append (st-call) (list-append (io-drop io 11) (st-routines)))))))))
