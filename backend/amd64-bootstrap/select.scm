# Instruction selection of the bootstrap backend, 1 op at a time. Every name lives in its cell; besides that, 2 things are
# known at a place in a block: rax holds the value of the name a (0: of none), and the value of name 0 may be pending, not
# yet in its cell, as `St` says. So a constant, an address and a comparison by way of name 0 cost no store

(define-library (backend amd64-bootstrap select)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(backend amd64-bootstrap ins))
	(export sx-ab-select ab-op ab-test ab-end)
	(begin
		(define-sx sx-ab-select (sx-ab-ins)
			# the value of name 0: that of its cell; C; that of name p plus C, C below 2^31 and p not 0; 1 if a jump with the
			# opcode J is not taken now, else 0
			(define-type St (or 'sCell ('sConst Nat) ('sAddr Nat Nat) ('sFlag Nat)))
			# instructions and what is known after them
			(define-type Sel (or ('sel (List Ins) St Nat)))
			# a branch: the instructions before the jump over the first arm, its opcode, what is known in the first and the
			# second arm
			(define-type Test (or ('test (List Ins) Nat St St Nat)))

			(define-fn (nat-0 (x Nat)) Bool (match x ('Z 'True) (_ 'False)))
			(define-fn (ab-small (c Nat)) Bool (nat-lt c #x80000000))
			(define-fn (ab-get (a Nat) (x Nat) (is (List Ins))) (List Ins)
				(let ((js `(Cons (iCell2 #x48 #x8B #x43 ,x) ,is)))
					(match x ('Z js) (_ (if (nat-eq a x) is js)))))
			(define-fn (ab-push (x Nat) (is (List Ins))) (List Ins) `(Cons (iCell #xFF #x73 ,x) ,is))
			(define-fn (ab-pop (x Nat) (is (List Ins))) (List Ins) `(Cons (iCell #x8F #x43 ,x) ,is))
			(define-fn (ab-raw (l (List Nat)) (is (List Ins))) (List Ins) `(Cons (iRaw ,l) ,is))

			# -- What is known after x is bound, its value in its cell

			(define-fn (ab-st (x Nat) (s St)) St (match x ('Z 'sCell) (_ s)))
			(define-fn (ab-keep (a Nat) (x Nat)) Nat (if (nat-eq a x) 0 a))
			(define-fn (ab-bound (is (List Ins)) (x Nat) (s St) (a Nat)) Sel `(sel ,is ,(ab-st x s) ,(ab-keep a x)))
			# rax to x
			(define-fn (ab-put (is (List Ins)) (x Nat) (s St)) Sel
				`(sel ,(list-append is `(Cons (iCell2 #x48 #x89 #x43 ,x) Nil)) ,(ab-st x s) ,x))

			# -- Any op, name 0 being in its cell if it is read

			(define-fn (ab-shift (m Nat) (k Nat) (is (List Ins))) (List Ins) (ab-raw `(Cons #x48 (Cons #xC1 (Cons ,m (Cons ,k Nil)))) is))
			# rax mod 2^n
			(define-fn (ab-mask (n Nat)) (List Ins)
				(let ((m (nat-sub 64 n))) (match m ('Z 'Nil) (_ (ab-shift #xE0 m (ab-shift #xE8 m 'Nil))))))
			(define-fn (ab-alu (o Nat) (n Nat) (y Nat) (z Nat) (x Nat) (s St) (a Nat)) Sel
				(ab-put (ab-get a y `(Cons (iCell2 #x48 ,o #x43 ,z) ,(ab-mask n))) x s))
			(define-fn (ab-cmp (j Nat) (y Nat) (z Nat) (x Nat) (s St) (a Nat)) Sel
				(let ((is (ab-get a y `(Cons (iCell2 #x48 #x3B #x43 ,z) Nil))))
					(match x
						('Z `(sel ,is (sFlag ,j) ,y))
						(_ (ab-put (list-append is (ab-flag j 'Nil)) x s)))))
			# the bit of J to rax
			(define-fn (ab-flag (j Nat) (is (List Ins))) (List Ins)
				(ab-raw `(Cons #x0F (Cons ,(nat-add j 15) (Cons #xC0 (Cons #x0F (Cons #xB6 (Cons #xC0 Nil)))))) is))
			(define-fn (ab-copy (y Nat) (x Nat) (s St) (a Nat)) Sel
				(if (nat-eq x y) `(sel Nil ,s ,a) (ab-bound (ab-push y (ab-pop x 'Nil)) x s a)))
			# a shift by 64 or more gives 0
			(define-fn (ab-shl (m Nat) (k Nat) (y Nat) (n Nat) (x Nat) (s St) (a Nat)) Sel
				(if (nat-lt k 64) (ab-put (ab-get a y (ab-shift m k (ab-mask n))) x s) (ab-bound `(Cons (iPush 0) ,(ab-pop x 'Nil)) x s a)))
			# system call C on names, by rdi, rsi and rdx
			(define-fn (ab-sys (c Nat) (f Nat) (p Nat) (n Nat) (x Nat) (s St)) Sel
				(ab-put
					(ab-push f (ab-raw '(Cons #x5F Nil) (ab-push p (ab-raw '(Cons #x5E Nil) (ab-push n
						(ab-raw `(Cons #x5A (Cons #x6A (Cons ,c (Cons #x58 (Cons #x0F (Cons #x05 Nil)))))) 'Nil))))))
					x s))
			(define-fn (ab-gen (x Nat) (f BOp) (s St) (a Nat)) Sel
				(match f
					(('bConst _ c)
						(if (ab-small c) (ab-bound `(Cons (iPush ,c) ,(ab-pop x 'Nil)) x s a) (ab-put `(Cons (iMov ,c) Nil) x s)))
					(('bAddr l) (ab-bound `(Cons (iPushLab ,l) ,(ab-pop x 'Nil)) x s a))
					(('bAdd n y z) (ab-alu #x03 n y z x s a))
					(('bSub n y z) (ab-alu #x2B n y z x s a))
					(('bEq y z) (ab-cmp #x85 y z x s a))
					(('bLtu y z) (ab-cmp #x83 y z x s a))
					((or ('bZext _ y) ('bWord y) ('bCode _ y)) (ab-copy y x s a))
					(('bTrunc n y) (ab-put (ab-get a y (ab-mask n)) x s))
					(('bShl n k y) (ab-shl #xE0 k y n x s a))
					(('bLshr k y) (ab-shl #xE8 k y 64 x s a))
					(('bLoad y k)
						(match k
							((or 'Z ('B1 _)) (ab-put (ab-get a y (ab-raw '(Cons #x0F (Cons #xB6 (Cons #x00 Nil))) 'Nil)) x s))
							(_ (ab-bound (ab-get a y `(Cons (iAt #xFF #x70 0) ,(ab-pop x 'Nil))) x s y))))
					(('bStore y k v)
						(match k
							((or 'Z ('B1 _))
								`(sel ,(ab-get a y `(Cons (iCell #x8A #x4B ,v) ,(ab-raw '(Cons #x88 (Cons #x08 Nil)) 'Nil))) ,s ,y))
							(_ `(sel ,(ab-get a y (ab-push v '(Cons (iAt #x8F #x40 0) Nil))) ,s ,y))))
					(('bForget _ _) `(sel Nil ,s ,a))
					(('bRead fd p n) (ab-sys 0 fd p n x s))
					(('bWrite fd p n) (ab-sys 1 fd p n x s))
					# PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE
					(('bMmap n)
						(ab-put
							(ab-push n
								(ab-raw '(Cons #x5E (Cons #x31 (Cons #xFF (Cons #x6A (Cons 3 (Cons #x5A (Cons #x41 (Cons #xBA (Cons #x22 (Cons #x40
									(Cons 0 (Cons 0 (Cons #x6A (Cons #xFF (Cons #x41 (Cons #x58 (Cons #x45 (Cons #x31 (Cons #xC9 (Cons #x6A (Cons 9
									(Cons #x58 (Cons #x0F (Cons #x05 Nil)))))))))))))))))))))))) 'Nil))
							x s))))

			# -- Name 0 pending

			# name 0 to its cell
			(define-fn (ab-settle (s St) (a Nat)) Sel
				(match s
					('sCell `(sel Nil sCell ,a))
					(('sConst c) `(sel (Cons (iPush ,c) ,(ab-pop 0 'Nil)) sCell ,a))
					(('sAddr p c) `(sel ,(ab-push p (ab-pop 0 `(Cons (iImm #x43 0 ,c) Nil))) sCell ,a))
					(('sFlag j) `(sel ,(ab-flag j '(Cons (iCell2 #x48 #x89 #x43 0) Nil)) sCell 0))))
			(define-fn (ab-reads-0 (f BOp)) Bool
				(match f
					((or ('bConst _ _) ('bAddr _) ('bForget _ _)) 'False)
					((or ('bAdd _ y z) ('bSub _ y z) ('bEq y z) ('bLtu y z) ('bStore y _ z)) (if (nat-0 y) 'True (nat-0 z)))
					((or ('bZext _ y) ('bWord y) ('bCode _ y) ('bTrunc _ y) ('bShl _ _ y) ('bLshr _ y) ('bLoad y _) ('bMmap y)) (nat-0 y))
					((or ('bRead u v w) ('bWrite u v w)) (if (nat-0 u) 'True (if (nat-0 v) 'True (nat-0 w))))))
			# whether F, binding x, cannot leave name 0 pending as it is
			(define-fn (ab-ends (x Nat) (f BOp) (s St)) Bool
				(match s
					('sCell 'False)
					(('sConst _) (ab-reads-0 f))
					(('sAddr p _) (if (nat-eq p x) 'True (ab-reads-0 f)))
					(('sFlag _) 'True)))
			(define-fn (ab-slow (x Nat) (f BOp) (s St) (a Nat)) Sel
				(if (ab-ends x f s)
					(match (ab-settle s a)
						(('sel is s1 a1) (match (ab-gen x f s1 a1) (('sel js s2 a2) `(sel ,(list-append is js) ,s2 ,a2)))))
					(ab-gen x f s a)))
			# the code of `bLet x F`; of `bDo F` with x = 0
			(define-fn (ab-op (x Nat) (f BOp) (s St) (a Nat)) Sel
				(match f
					(('bConst _ c)
						(match x ('Z (if (ab-small c) `(sel Nil (sConst ,c) ,a) (ab-gen x f 'sCell a))) (_ (ab-slow x f s a))))
					(('bAdd 64 y 'Z)
						(match s
							(('sConst c)
								(match y
									('Z (ab-slow x f s a))
									(_
										(match x
											('Z `(sel Nil (sAddr ,y ,c) ,a))
											(_ (if (nat-eq x y) `(sel (Cons (iImm #x43 ,x ,c) Nil) ,s ,(ab-keep a x)) (ab-slow x f s a)))))))
							(_ (ab-slow x f s a))))
					(('bLoad 'Z 8)
						(match s
							(('sAddr p c)
								(if (nat-eq p x)
									(ab-slow x f s a)
									`(sel ,(ab-get a p `(Cons (iAt #xFF #x70 ,c) ,(ab-pop x 'Nil))) ,(ab-st x s) ,p)))
							(_ (ab-slow x f s a))))
					(('bStore y 8 v)
						(match s
							(('sAddr p c)
								(if (bool-and (nat-0 y) (bool-not (nat-0 v)))
									`(sel ,(ab-get a p (ab-push v `(Cons (iAt #x8F #x40 ,c) Nil))) ,s ,p)
									(ab-slow x f s a)))
							(('sConst w)
								(if (bool-and (nat-0 v) (bool-not (nat-0 y)))
									`(sel ,(ab-get a y `(Cons (iPush ,w) (Cons (iAt #x8F #x40 0) Nil))) ,s ,y)
									(ab-slow x f s a)))
							(_ (ab-slow x f s a))))
					(('bEq y 'Z)
						(match s
							(('sConst b)
								(match x
									('Z (match y ('Z (ab-slow x f s a)) (_ `(sel (Cons (iImm #x7B ,y ,b) Nil) (sFlag #x85) ,a))))
									(_ (ab-slow x f s a))))
							(_ (ab-slow x f s a))))
					(_ (ab-slow x f s a))))

			# -- Ends of bodies

			(define-fn (ab-test (c Nat) (s St) (a Nat)) Test
				(match c
					('Z
						(match s
							(('sFlag j) `(test Nil ,j (sConst 1) (sConst 0) ,a))
							(_ (match (ab-settle s a) (('sel is _ a1) `(test ,(list-append is '(Cons (iImm #x7B 0 0) Nil)) #x84 (sConst 1) (sConst 0) ,a1))))))
					(_
						(match s
							(('sFlag _) (match (ab-settle s a) (('sel js _ a2) `(test ,(list-append js `(Cons (iImm #x7B ,c 0) Nil)) #x84 sCell sCell ,a2))))
							(_ `(test (Cons (iImm #x7B ,c 0) Nil) #x84 ,s ,s ,a))))))
			(define-fn (ab-has-0 (xs (List Nat))) Bool (match xs ('Nil 'False) (('Cons x r) (if (nat-0 x) 'True (ab-has-0 r)))))
			# the names XS to the cells from i on, all at once by way of the stack, then the code END
			(define-fn (ab-moves (xs (List Nat)) (i Nat) (end (List Ins))) (List Ins)
				(match xs
					('Nil end)
					(('Cons x r) (if (nat-eq x i) (ab-moves r (nat-inc i) end) (ab-push x (ab-moves r (nat-inc i) (ab-pop i end)))))))
			# the code before END, for which name 0 is in its cell if B
			(define-fn (ab-settled (b Bool) (s St) (is (List Ins))) (List Ins)
				(if b (match (ab-settle s 0) (('sel js _ _) (list-append js is))) is))
			# a body's end but `bBranch`; the target of a jump is below the arguments on the stack, for RET to take
			(define-fn (ab-end (t BTerm) (s St)) (List Ins)
				(match t
					(('bJump l xs) (ab-settled (ab-has-0 xs) s (ab-moves xs 1 `(Cons (iPushLab ,l) ,(ab-raw '(Cons #xC3 Nil) 'Nil)))))
					(('bJumpInd v ys)
						(ab-settled (if (nat-0 v) 'True (ab-has-0 ys)) s (ab-push v (ab-moves ys 1 (ab-raw '(Cons #xC3 Nil) 'Nil)))))
					(('bExit c)
						(ab-settled (nat-0 c) s
							(ab-push c (ab-raw '(Cons #x5F (Cons #x6A (Cons #x3C (Cons #x58 (Cons #x0F (Cons #x05 Nil)))))) 'Nil))))
					(_ 'Nil))))))
