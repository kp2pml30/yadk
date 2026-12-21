# The objects of model/yair/refboot.scm in raw memory, for programs that end before memory does: 1 arena from mmap that only
# grows. An object is a word, the tag of a tree or the code word of a frame, and then a word per field. Besides that, here
# are the blocks around the program: they read the input, 1 octet per system call, and write the result in the same way.
# Exit status: 0, the result is written; 1, it is 'err; 2, the arena is full; 3, a system call failed

(define-library (bootstrap arena refboot)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair refboot)
		(model yair bottom syntax))
	(export sx-ar-refboot lo-prog)
	(begin
		# Names: 0 for 1 value at a time, 1 the end of the used part of the arena, 2 its limit, 3 the constants, a word each
		(define-sx sx-ar-refboot (sx-yair-refboot sx-yair-bottom)
			(define-fn (lo-8 (n Nat)) Nat (match n ('Z 0) (_ `(B0 (B0 (B0 ,n))))))
			(define-fn (lo-sig (n Nat)) (List BTy) (match n ('Z 'Nil) ((or ('B0 _) ('B1 _)) `(Cons (bBv 64) ,(lo-sig (nat-pred n))))))

			# -- Words at offset d from p, before the code K

			(define-fn (lo-at (d Nat) (p Nat) (k BTerm)) BTerm `(bLet 0 (bConst 64 ,d) (bLet 0 (bAdd 64 ,p 0) ,k)))
			(define-fn (lo-load (x Nat) (p Nat) (d Nat) (k BTerm)) BTerm
				(match d
					('Z `(bLet 0 (bConst 64 0) (bLet ,x (bLoad ,p 8) ,k)))
					(_
						(lo-at d p
							(if (nat-eq x p) `(bLet 0 (bLoad 0 8) (bLet ,x (bZext 64 0) ,k)) `(bLet ,x (bLoad 0 8) ,k))))))
			(define-fn (lo-store (p Nat) (d Nat) (v Nat) (k BTerm)) BTerm (lo-at d p `(bDo (bStore 0 8 ,v) ,k)))

			# -- Objects

			# the fields XS of a new object x from offset d on, and its end
			(define-fn (lo-fields (xs (List Nat)) (d Nat) (x Nat) (k BTerm)) BTerm
				(match xs
					('Nil `(bLet ,x (bZext 64 1) (bLet 0 (bConst 64 ,d) (bLet 1 (bAdd 64 1 0) ,k))))
					(('Cons y r) (lo-store 1 d y (lo-fields r (nat-add 8 d) x k)))))
			(define-fn (lo-new (x Nat) (t Nat) (xs (List Nat)) (k BTerm)) BTerm
				`(bLet 0 (bConst 64 ,t) (bDo (bStore 1 8 0) ,(lo-fields xs 8 x k))))
			(define-fn (lo-is (g Nat) (t Nat) (a BTerm) (b BTerm)) BTerm
				`(bLet 0 (bConst 64 ,t) (bLet 0 (bEq ,g 0) (bBranch 0 ,a ,b))))
			# the arena has room for what any 1 block allocates
			(define-fn (lo-check (k BTerm)) BTerm `(bLet 0 (bLtu 2 1) (bBranch 0 (bJump 6 Nil) ,k)))
			(define-fn (lo-args (xs (List Nat))) (List Nat) `(Cons 1 (Cons 2 (Cons 3 ,xs))))
			(define-fn (lo-lab (l Nat)) Nat (nat-add 8 l))
			(define-fn (lo-term (t RbTerm)) BTerm
				(match t
					(('rbNew x g xs k) (lo-new x g xs (lo-term k)))
					(('rbSave x l xs k)
						`(bLet 0 (bAddr ,(lo-lab l)) (bLet 0 (bWord 0) (bDo (bStore 1 8 0) ,(lo-fields xs 8 x (lo-term k))))))
					(('rbLit x j k) (lo-load x 3 (lo-8 j) (lo-term k)))
					(('rbGet x y i k) (lo-load x y (lo-8 (nat-inc i)) (lo-term k)))
					(('rbTag x y k) (lo-load x y 0 (lo-term k)))
					(('rbIs g n a b) (lo-is g n (lo-term a) (lo-term b)))
					(('rbJump l xs) `(bJump ,(lo-lab l) ,(lo-args xs)))
					(('rbBack y xs)
						(let ((as (lo-args xs))) (lo-load 0 y 0 `(bLet 0 (bCode ,(lo-sig (list-len as)) 0) (bJumpInd 0 ,as)))))
					(('rbEnd x) `(bJump 3 ,(lo-args `(Cons ,x Nil))))))
			# at least the words that T allocates
			(define-fn (lo-room (t RbTerm)) Nat
				(match t
					((or ('rbNew _ _ xs k) ('rbSave _ _ xs k)) (nat-add (nat-inc (list-len xs)) (lo-room k)))
					(('rbLit _ _ m) (lo-room m))
					(('rbGet _ _ _ m) (lo-room m))
					(('rbTag _ _ m) (lo-room m))
					(('rbIs _ _ a b) (nat-add (lo-room a) (lo-room b)))
					(_ 0)))
			(define-fn (lo-rooms (bs (List RbBlock))) Nat
				(match bs ('Nil 0) (('Cons ('rbBlock _ t) r) (nat-add (lo-room t) (lo-rooms r)))))
			(define-fn (lo-blocks (bs (List RbBlock))) (List BBlock)
				(match bs
					('Nil 'Nil)
					(('Cons ('rbBlock n t) r)
						(let ((u (lo-term t)))
							`(Cons (bBlock ,(lo-sig (nat-add 3 n)) ,(match (lo-room t) ('Z u) (_ (lo-check u)))) ,(lo-blocks r))))))

			# -- Constants

			(define-fn (trees-room (ts (List RbTree))) Nat
				(match ts ('Nil 0) (('Cons ('rbTree _ js) r) (nat-add (nat-inc (list-len js)) (trees-room r)))))
			# the constants JS as the names from i on
			(define-fn (tree-loads (js (List Nat)) (i Nat) (k BTerm)) BTerm
				(match js ('Nil k) (('Cons j r) (lo-load i 3 (lo-8 j) (tree-loads r (nat-inc i) k)))))
			(define-fn (tree-names (js (List Nat)) (i Nat)) (List Nat)
				(match js ('Nil 'Nil) (('Cons _ r) `(Cons ,i ,(tree-names r (nat-inc i))))))
			(define-fn (lo-trees (ts (List RbTree)) (j Nat) (k BTerm)) BTerm
				(match ts
					('Nil k)
					(('Cons ('rbTree t js) r)
						(tree-loads js 5 (lo-new 4 t (tree-names js 5) (lo-store 3 (lo-8 j) 4 (lo-trees r (nat-inc j) k)))))))

			# -- Around the program, blocks 0 to 7

			(define-fn (rt-exit (c Nat)) BTerm `(bLet 1 (bConst 64 ,c) (bExit 1)))
			# word x of the constants
			(define-fn (rt-nat (x Nat) (k BTerm)) BTerm `(bLet ,x (bShl 64 3 ,x) (bLet ,x (bAdd 64 3 ,x) (bLet ,x (bLoad ,x 8) ,k))))
			# an arena of n octets, c of them for the constants' words, the last r not below the limit; then 'Z
			(define-fn (rt-start (n Nat) (c Nat) (r Nat)) BTerm
				# the arena at 0 is a failure too, so an object is never at 0
				`(bLet 4 (bConst 64 ,n) (bLet 1 (bMmap 4) (bLet 0 (bConst 64 0) (bLet 0 (bEq 1 0) (bBranch 0 (bJump 7 Nil) (bLet 2 (bAdd 64 1 4)
					# an error is above 2^64 - 4096, so the sum wraps
					(bLet 0 (bLtu 2 1) (bBranch 0 (bJump 7 Nil)
						(bLet 0 (bConst 64 ,r) (bLet 2 (bSub 64 2 0) (bLet 3 (bZext 64 1) (bLet 0 (bConst 64 ,c) (bLet 1 (bAdd 64 1 0)
							,(lo-check (lo-new 5 2 'Nil `(bDo (bStore 3 8 5) (bLet 4 (bConst 64 1) (bJump 1 (Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil)))))))))))))))))))))))
			# the Nat i, name 4, from that of i div 2; after 255 the constants TS and the first cell of a list, its last one
			(define-fn (rt-nats (ts (List RbTree))) BTerm
				(lo-check
					`(bLet 5 (bLshr 1 4) ,(rt-nat 5
						`(bLet 6 (bTrunc 1 4) (bLet 6 (bZext 64 6) (bLet 0 (bConst 64 3) (bLet 6 (bAdd 64 6 0) (bDo (bStore 1 8 6)
							,(lo-fields '(Cons 5 Nil) 8 5
								`(bLet 6 (bShl 64 3 4) (bLet 6 (bAdd 64 3 6) (bDo (bStore 6 8 5) (bLet 0 (bConst 64 1) (bLet 4 (bAdd 64 4 0)
									,(lo-is 4 256
										(lo-trees ts 256 (lo-new 4 6 '(Cons 3 (Cons 3 Nil)) '(bJump 2 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 4 Nil))))))))
										'(bJump 1 (Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil)))))))))))))))))))))
			# 1 more octet, after the cell 5 of the list whose first cell is 4
			(define-fn (rt-read) BTerm
				(lo-check
					`(bLet 6 (bConst 64 1) (bLet 7 (bConst 64 0) (bLet 7 (bRead 7 1 6) (bLet 0 (bLtu 6 7) (bBranch 0 (bJump 7 Nil)
						,(lo-is 7 0
							(lo-new 6 5 'Nil (lo-store 5 16 6 (lo-load 4 4 16 `(bJump ,(lo-lab 0) (Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil))))))))
							`(bLet 6 (bLoad 1 1) (bLet 6 (bZext 64 6)
								,(rt-nat 6 (lo-new 6 6 '(Cons 6 (Cons 6 Nil)) (lo-store 5 16 6 '(bJump 2 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 6 Nil)))))))))))))))))))
			(define-fn (rt-done) BTerm
				(lo-load 5 4 0 (lo-is 5 7 (lo-load 5 4 8 '(bJump 4 (Cons 1 (Cons 2 (Cons 3 (Cons 5 Nil)))))) (rt-exit 1))))
			# no room check: the octet goes to the 1 word at 1, below the 16 spare ones even after the last block
			(define-fn (rt-write) BTerm
				(lo-load 5 4 0
					(lo-is 5 5 (rt-exit 0)
						(lo-load 5 4 8 (lo-load 6 4 16
							'(bLet 7 (bConst 64 0) (bLet 8 (bConst 64 1)
								(bJump 5 (Cons 1 (Cons 2 (Cons 3 (Cons 6 (Cons 5 (Cons 7 (Cons 8 Nil)))))))))))))))
			# the octet is 6 + 7 * the Nat 5, mod 256; 4 the octets after it
			(define-fn (rt-octet) BTerm
				(let ((next '(bLet 7 (bAdd 64 7 7) (bJump 5 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 9 (Cons 6 (Cons 7 Nil)))))))))))
					(lo-load 8 5 0
						(lo-is 8 2
							`(bLet 6 (bTrunc 8 6) (bDo (bStore 1 1 6) (bLet 7 (bConst 64 1) (bLet 8 (bWrite 7 1 7)
								,(lo-is 8 1 '(bJump 4 (Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil))))) '(bJump 7 Nil))))))
							(lo-load 9 5 8 (lo-is 8 3 next `(bLet 6 (bAdd 64 6 7) ,next)))))))
			(define-fn (rt-block (n Nat) (t BTerm) (r (List BBlock))) (List BBlock) `(Cons (bBlock ,(lo-sig n) ,t) ,r))
			# with an arena of 2^k octets; 'None if that is too small for the constants and 1 block, or k is 47 or more
			(define-fn (lo-prog (p RbProg) (k Nat)) (Option (List BBlock))
				(match p
					(('rbProg ts bs)
						(let* ((n (nat-pow2 k)) (c (lo-8 (nat-add 256 (list-len ts))))
								(r (lo-8 (nat-add 16 (nat-add (trees-room ts) (lo-rooms bs))))))
							(if (nat-lt k 47)
								(if (nat-lt (nat-add c r) n)
									`(Some
										,(rt-block 0 (rt-start n c r)
											(rt-block 4 (rt-nats ts)
												(rt-block 5 (rt-read)
													(rt-block 4 (rt-done)
														(rt-block 4 (rt-write)
															(rt-block 7 (rt-octet) (rt-block 0 (rt-exit 2) (rt-block 0 (rt-exit 3) (lo-blocks bs))))))))))
									'None)
								'None))))))))
