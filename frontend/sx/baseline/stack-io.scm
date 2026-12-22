# The first blocks of a program of stack.scm: those of io.scm, but for the call of function 0 and the end of it, then the
# routines. S is the stack, 1 object of 2^28 slots, and P the number of those in use: a routine gets S, P, some words and the
# block to go to with S and the new P. A frame is the block to return to, in a slot, and what is above it

(define-library (frontend sx baseline stack-io)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(model yair object syntax) (frontend sx baseline io))
	(export sx-baseline-stack-io sk-io)
	(begin
		(define-sx sx-baseline-stack-io (sx-baseline-io)
			(define-fn (sk-first) Nat 29)
			(define-fn (sk-slots) Nat #x10000000)
			(define-fn (sk-state) (List OTy) '(Cons oAny (Cons (oBv 64) Nil)))
			(define-fn (sk-code) OTy `(oCodeOf ,(sk-state)))
			# S, P, n words, a block and what R has
			(define-fn (sk-types (n Nat) (r (List OTy))) (List OTy) `(Cons oAny ,(list-append (io-words (nat-inc n)) `(Cons ,(sk-code) ,r))))
			(define-fn (sk-get (x Nat) (y Nat) (i Nat) (k OTerm)) OTerm `(oLet ,x (oGet ,y ,i) ,k))
			(define-fn (sk-set (x Nat) (i Nat) (y Nat) (k OTerm)) OTerm `(oDo (oSet ,x ,i ,y) ,k))
			(define-fn (sk-sub (x Nat) (y Nat) (z Nat) (k OTerm)) OTerm (io-b x `(bSub 64 ,y ,z) k))
			(define-fn (sk-add (x Nat) (y Nat) (z Nat) (k OTerm)) OTerm (io-b x `(bAdd 64 ,y ,z) k))
			# a new object of a slots and b octets goes to block l with XS; y and z are used
			(define-fn (sk-new (a Nat) (b Nat) (l Nat) (xs (List Nat)) (y Nat) (z Nat)) OTerm
				(io-w y a (io-w z b `(oNew ,y ,z ,l ,xs 1 Nil))))
			(define-fn (sk-drop (l (List t)) (n Nat)) (List t) (match l ('Nil 'Nil) (('Cons _ r) (match n ('Z l) (_ (sk-drop r (nat-pred n)))))))

			(define-fn (sk-main) (List OBlock)
				# 9: the list is 2
				`(Cons (oBlock ,(sb-back) ,(sk-new (sk-slots) 0 14 '(Cons 2 Nil) 3 4))
				# 10: the result is the only value on the stack
				(Cons (oBlock ,(sk-state)
					,(io-w 3 0 (sk-get 1 1 3
						`(oLet 4 (oLoad 8 1 3)
							,(io-is 4 1281 5 (sk-get 1 1 3 (io-buffer 2 3 4 '(oJump 11 (Cons 1 (Cons 2 (Cons 2 Nil))))))
								(io-b 4 '(bLshr 8 4) (io-is 4 5 5 (io-fail) (io-exit 1))))))))
				Nil)))
			(define-fn (sk-routines) (List OBlock)
				# 14: the frame of function 0 with the list 2; 15: no result
				`(Cons (oBlock ,(sb-back)
					(oLet 3 (oAddr 10) (oLet 3 (oToAny 3)
						,(io-w 4 0 (sk-set 1 4 3 (io-w 4 1 (sk-set 1 4 2 (io-w 4 2 `(oJump ,(sk-first) (Cons 1 (Cons 4 Nil)))))))))))
				(Cons (oBlock ,(sk-state) ,(io-exit 2))
				# 16: push 3
				(Cons (oBlock (Cons oAny (Cons (oBv 64) (Cons oAny (Cons ,(sk-code) Nil))))
					,(io-w 5 (sk-slots) (io-b 6 '(bLtu 2 5)
						`(oBranch 6 ,(sk-set 1 2 3 (io-w 6 1 (sk-add 2 2 6 '(oJumpInd 4 (Cons 1 (Cons 2 Nil)))))) ,(io-fail)))))
				# 17: push the value 3 below P
				(Cons (oBlock ,(sk-types 1 'Nil) ,(sk-sub 5 2 3 (sk-get 3 1 5 '(oJump 16 (Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil))))))))
				# 18: push the object of the word 3, its fields taken from the stack; 19; 20: 5 of them are left
				(Cons (oBlock ,(sk-types 1 'Nil)
					,(io-b 5 '(bTrunc 8 3) (io-b 5 '(bZext 64 5) (io-w 6 8 '(oNew 5 6 19 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 Nil))))) 1 Nil)))))
				(Cons (oBlock (Cons oAny ,(sk-types 1 (io-words 1)))
					,(io-w 7 0 '(oDo (oStore 8 1 7 4) (oJump 20 (Cons 1 (Cons 2 (Cons 3 (Cons 5 (Cons 6 Nil)))))))))
				(Cons (oBlock (Cons oAny ,(sk-types 0 (io-words 1)))
					,(io-is 5 0 6 '(oJump 16 (Cons 2 (Cons 3 (Cons 1 (Cons 4 Nil)))))
						(io-w 6 1 (sk-sub 3 3 6 (sk-sub 5 5 6 (sk-get 7 2 3 (sk-set 1 5 7 '(oJump 20 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 Nil)))))))))))))
				# 21: push 'Z under the constructors of the word 3, 'B0 for a bit 0 and 'B1 for 1, the innermost one lowest, up to the
				# highest 1; 22; 23
				(Cons (oBlock ,(sk-types 1 'Nil) ,(sk-new 0 8 22 '(Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil)))) 5 6))
				(Cons (oBlock (Cons oAny ,(sk-types 1 'Nil))
					,(io-is 4 1 6 '(oJump 16 (Cons 2 (Cons 3 (Cons 1 (Cons 5 Nil)))))
						(io-b 6 '(bTrunc 1 4) (io-b 4 '(bLshr 1 4)
							(let ((new (sk-new 1 8 23 '(Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 7 Nil)))))) 8 9)))
								`(oBranch 6 ,(io-w 7 513 new) ,(io-w 7 257 new)))))))
				(Cons (oBlock (Cons oAny (Cons oAny ,(sk-types 1 (io-words 1))))
					,(io-w 8 0 (sk-set 1 8 2 '(oDo (oStore 8 1 8 7) (oJump 22 (Cons 1 (Cons 3 (Cons 4 (Cons 5 (Cons 6 Nil))))))))))
				# 24: push the field 4 of the value 3 below P
				(Cons (oBlock ,(sk-types 2 'Nil)
					,(sk-sub 6 2 3 (sk-get 6 1 6 (sk-get 6 6 4 '(oJump 16 (Cons 1 (Cons 2 (Cons 6 (Cons 5 Nil)))))))))
				# 25: to 5 if the last value has the word 3, else to 6 without the last 4
				(Cons (oBlock ,(sk-types 2 `(Cons ,(sk-code) Nil))
					,(io-w 7 1 (sk-sub 7 2 7 (sk-get 7 1 7 (io-w 8 0
						`(oLet 8 (oLoad 8 7 8)
							,(io-b 8 '(bEq 8 3)
								`(oBranch 8 (oJumpInd 5 (Cons 1 (Cons 2 Nil))) ,(sk-sub 2 2 4 '(oJumpInd 6 (Cons 1 (Cons 2 Nil))))))))))))
				# 26: return the last value to the block 3 below P
				(Cons (oBlock (Cons oAny ,(io-words 2))
					,(io-w 4 1 (sk-sub 5 2 4 (sk-get 5 1 5 (sk-sub 2 2 3 (sk-get 6 1 2
						`(oLet 6 (oCast ,(sk-state) 6) ,(sk-set 1 2 5 (sk-add 2 2 4 '(oJumpInd 6 (Cons 1 (Cons 2 Nil))))))))))))
				# 27: the last 3 values go to where 4 below P is; 28: 4 are left, from 3 to 2
				(Cons (oBlock ,(sk-types 2 'Nil)
					,(sk-sub 6 2 3 (sk-sub 2 2 4 '(oJump 28 (Cons 1 (Cons 2 (Cons 6 (Cons 3 (Cons 5 Nil)))))))))
				(Cons (oBlock ,(sk-types 2 'Nil)
					,(io-is 4 0 6 '(oJumpInd 5 (Cons 1 (Cons 2 Nil)))
						(sk-get 7 1 3 (sk-set 1 2 7 (io-w 6 1 (sk-add 2 2 6 (sk-add 3 3 6 (sk-sub 4 4 6
							'(oJump 28 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 Nil))))))))))))))
				Nil))))))))))))))))
			(define-fn (sk-io) (List OBlock)
				(let ((io (sb-io))) (list-append (list-take io 9) (list-append (sk-main) (list-append (sk-drop io 11) (sk-routines)))))))))
