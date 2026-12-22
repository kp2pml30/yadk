# The first blocks of a compiled program: they read stdin to the end into a buffer of 2^32 octets, make the list of the
# octets, call function 0 on it, and put the numbers of its ('ok L), each modulo 256, into a second buffer. Nothing is
# written before all of L is seen to be a list of numbers. Exit 0; 1 for another constructor; 2 where the program has no
# result or a buffer or the memory is full; 3 when a system call fails

(define-library (frontend sx baseline io)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(model yair object syntax))
	(export sx-baseline-io sb-io)
	(begin
		(define-sx sx-baseline-io (sx-yair-object)
			# the steps of a block before its end; `sIf C T` goes on where C is 1, else it is T
			(define-type OStep (or ('sLet Nat OOp) ('sDo OOp) ('sIf Nat OTerm)))
			(define-fn (sb-close (os (List OStep)) (t OTerm)) OTerm
				(match os
					('Nil t)
					(('Cons ('sLet x f) r) (sb-close r `(oLet ,x ,f ,t)))
					(('Cons ('sDo g) r) (sb-close r `(oDo ,g ,t)))
					(('Cons ('sIf c e) r) (sb-close r `(oBranch ,c ,t ,e)))))

			# the block that exits with 2, that of function 0, and the types of a block to return to
			(define-fn (sb-failed) Nat 1)
			(define-fn (sb-first) Nat 14)
			(define-fn (sb-back) (List OTy) '(Cons oAny (Cons oAny Nil)))

			(define-fn (io-w (x Nat) (c Nat) (k OTerm)) OTerm `(oLet ,x (oB (bConst 64 ,c)) ,k))
			(define-fn (io-b (x Nat) (f BOp) (k OTerm)) OTerm `(oLet ,x (oB ,f) ,k))
			(define-fn (io-exit (c Nat)) OTerm (io-w 1 c '(oExit 1)))
			(define-fn (io-fail) OTerm '(oJump 1 Nil))
			(define-fn (io-error) OTerm '(oJump 2 Nil))
			# x is a new buffer, y and z are used
			(define-fn (io-buffer (x Nat) (y Nat) (z Nat) (k OTerm)) OTerm
				(io-w y #x100000000 (io-b x `(bMmap ,y) (io-w y #x800000000000 (io-b z `(bLtu ,x ,y) `(oBranch ,z ,k ,(io-error)))))))
			# if the word at x is c, by y
			(define-fn (io-is (x Nat) (c Nat) (y Nat) (a OTerm) (b OTerm)) OTerm
				(io-w y c (io-b y `(bEq ,x ,y) `(oBranch ,y ,a ,b))))
			(define-fn (io-words (n Nat)) (List OTy) (list-rep n '(oBv 64)))

			(define-fn (sb-io) (List OBlock)
				`(Cons (oBlock Nil ,(io-buffer 1 2 3 '(oJump 3 (Cons 1 (Cons 1 Nil)))))
				(Cons (oBlock Nil ,(io-exit 2))
				(Cons (oBlock Nil ,(io-exit 3))
				# 3: a buffer, 1, is full up to 2
				(Cons (oBlock ,(io-words 2)
					,(io-w 3 #x100000000 (io-b 3 '(bAdd 64 1 3) (io-b 3 '(bSub 64 3 2) (io-w 4 0
						(io-is 3 0 5 (io-fail)
							(io-b 6 '(bRead 4 2 3)
								(io-b 5 '(bLtu 3 6)
									`(oBranch 5 ,(io-error)
										,(io-is 6 0 5 (io-w 5 8 '(oNew 4 5 4 (Cons 1 (Cons 2 Nil)) 1 Nil))
											(io-b 2 '(bAdd 64 2 6) '(oJump 3 (Cons 1 (Cons 2 Nil))))))))))))))
				# 4: 1 becomes 'Nil
				(Cons (oBlock (Cons oAny ,(io-words 2)) ,(io-w 4 0 (io-w 5 768 '(oDo (oStore 8 1 4 5) (oJump 5 (Cons 1 (Cons 2 (Cons 3 Nil))))))))
				# 5: 1 is the list of the octets from 3 on in the buffer 2
				(Cons (oBlock (Cons oAny ,(io-words 2))
					,(io-w 4 0 (io-w 5 1 (io-w 6 8 (io-b 7 '(bEq 2 3)
						`(oBranch 7 (oNew 5 4 9 (Cons 1 Nil) 1 Nil)
							,(io-b 3 '(bSub 64 3 5) (io-b 8 '(bLoad 3 1)
								(io-b 9 '(bConst 1 0) '(oNew 4 6 6 (Cons 1 (Cons 2 (Cons 3 (Cons 8 (Cons 6 (Cons 9 Nil)))))) 1 Nil))))))))))
				# 6: 1 is the number before the last 6 bits of the octet, which are the high ones of 5, and 7 is 0 if it is 'Z
				(Cons (oBlock (Cons oAny (Cons oAny (Cons (oBv 64) (Cons (oBv 64) (Cons (oBv 8) (Cons (oBv 64) (Cons (oBv 1) Nil)))))))
					,(io-w 8 8
						(io-is 6 0 9 (io-w 9 2 '(oNew 9 8 8 (Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil)))) 1 Nil))
							(io-w 9 1 (io-b 6 '(bSub 64 6 9) (io-b 10 '(bLshr 7 5) (io-b 10 '(bTrunc 1 10) (io-b 5 '(bShl 8 1 5)
								(let ((new '(oNew 9 8 7 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 6 (Cons 11 Nil))))))) 1 Nil)))
									`(oBranch 10 ,(io-w 11 513 new)
										(oBranch 7 ,(io-w 11 257 new)
											(oJump 6 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 6 (Cons 7 Nil)))))))))))))))))))
				# 7: 1 becomes the number of the word 8 with the field 2
				(Cons (oBlock (Cons oAny (Cons oAny (Cons oAny (Cons (oBv 64) (Cons (oBv 64) (Cons (oBv 8) (Cons (oBv 64) (Cons (oBv 64) Nil))))))))
					,(io-w 9 0
						`(oDo (oSet 1 9 2) (oDo (oStore 8 1 9 8)
							,(io-b 9 '(bConst 1 1) '(oJump 6 (Cons 1 (Cons 3 (Cons 4 (Cons 5 (Cons 6 (Cons 7 (Cons 9 Nil)))))))))))))
				# 8: 1 becomes 'Cons of 2 and 3
				(Cons (oBlock (Cons oAny (Cons oAny (Cons oAny ,(io-words 2))))
					,(io-w 6 0 (io-w 7 1 (io-w 8 1026
						'(oDo (oSet 1 6 2) (oDo (oSet 1 7 3) (oDo (oStore 8 1 6 8) (oJump 5 (Cons 1 (Cons 4 (Cons 5 Nil)))))))))))
				# 9: 1 becomes the frame of function 0
				(Cons (oBlock ,(sb-back)
					(oLet 3 (oAddr 10) (oLet 3 (oToAny 3) ,(io-w 4 0 `(oDo (oSet 1 4 3) (oJump ,(sb-first) (Cons 1 (Cons 1 (Cons 2 Nil)))))))))
				# 10: the result is 1
				(Cons (oBlock ,(sb-back)
					,(io-w 3 0
						`(oLet 4 (oLoad 8 1 3)
							,(io-is 4 1281 5 `(oLet 1 (oGet 1 3) ,(io-buffer 2 3 4 '(oJump 11 (Cons 1 (Cons 2 (Cons 2 Nil))))))
								(io-b 4 '(bLshr 8 4) (io-is 4 5 5 (io-fail) (io-exit 1)))))))
				# 11: the list 1 goes to 3 on in the buffer 2
				(Cons (oBlock (Cons oAny ,(io-words 2))
					,(io-w 4 0
						`(oLet 5 (oLoad 8 1 4)
							,(io-is 5 1026 6
								(io-w 6 #x100000000 (io-b 6 '(bAdd 64 2 6) (io-b 6 '(bEq 3 6)
									`(oBranch 6 ,(io-fail)
										,(io-w 6 1
											`(oLet 7 (oGet 1 4) (oLet 8 (oGet 1 6)
												,(io-b 9 '(bConst 8 0) (io-b 10 '(bConst 8 1) (io-b 11 '(bConst 1 0)
													'(oJump 12 (Cons 7 (Cons 8 (Cons 2 (Cons 3 (Cons 9 (Cons 10 (Cons 11 Nil))))))))))))))))))
								(io-is 5 768 6 '(oJump 13 (Cons 2 (Cons 3 Nil))) (io-fail))))))
				# 12: the number 1 before the list 2; 5 has its bits seen, 6 is 2^them, 7 is 1 if the last one was 0
				(Cons (oBlock (Cons oAny (Cons oAny (Cons (oBv 64) (Cons (oBv 64) (Cons (oBv 8) (Cons (oBv 8) (Cons (oBv 1) Nil)))))))
					,(io-w 8 0
						`(oLet 9 (oLoad 8 1 8)
							,(io-is 9 0 10
								`(oBranch 7 ,(io-fail)
									(oDo (oB (bStore 4 1 5)) ,(io-w 10 1 (io-b 4 '(bAdd 64 4 10) '(oJump 11 (Cons 2 (Cons 3 (Cons 4 Nil))))))))
								(let ((next '(oLet 1 (oGet 1 8) (oJump 12 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 6 (Cons 7 Nil)))))))))))
									(io-is 9 257 10 (io-b 6 '(bShl 8 1 6) (io-b 7 '(bConst 1 1) next))
										(io-is 9 513 10 (io-b 5 '(bAdd 8 5 6) (io-b 6 '(bShl 8 1 6) (io-b 7 '(bConst 1 0) next))) (io-fail))))))))
				# 13: the octets from 1 to 2 are left to write
				(Cons (oBlock ,(io-words 2)
					,(io-b 3 '(bEq 1 2)
						`(oBranch 3 ,(io-exit 0)
							,(io-b 3 '(bSub 64 2 1) (io-w 4 1 (io-b 4 '(bWrite 4 1 3)
								(io-is 4 0 5 (io-error)
									(io-b 5 '(bLtu 3 4) `(oBranch 5 ,(io-error) ,(io-b 1 '(bAdd 64 1 4) '(oJump 13 (Cons 1 (Cons 2 Nil)))))))))))))
				Nil))))))))))))))))))
