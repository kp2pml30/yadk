# The blocks of the dialect (../push/datum.scm) to YAIR with objects, behind the blocks of runtime.yair, which says what a value is.
# A block is straight code, cut at each op that makes an object: `ref_new` ends a block, and the next one gets the object at
# position 1, `rt` at 2 and all names so far. The name X of the dialect is at X + 3
#
# Refused: an integer of 2^27 digits or more, a number above 255 among octets, a block that is not there, a `let` whose name is not the
# next one, and 2^27 or more octets, constants, parameters, arguments, names of a frame or lambdas of a group. Names and types are not
# looked at: a program where they are wrong has no meaning

(define-library (frontend lisp lower lower)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(model yair object syntax) (frontend lisp push datum))
	(export lisp-lower lz-lower lz-small lz-no-memory lz-enter lz-apply lz-return lz-intern)
	(begin
		(define-sx lisp-lower (sx-yair-object lisp-datum)
			# the blocks of runtime.yair that are jumped to
			(define-fn (lz-no-memory) Nat 1)
			(define-fn (lz-enter) Nat 2)
			(define-fn (lz-apply) Nat 6)
			(define-fn (lz-return) Nat 26)
			(define-fn (lz-intern) Nat 27)

			(define-fn (lz-any) OTy 'oAny)
			(define-fn (lz-code) (List OTy) '(Cons oAny (Cons oAny (Cons oAny Nil))))
			# a size that the pass takes
			(define-fn (lz-small (n Nat)) Bool (nat-lt n (nat-pow2 27)))
			(define-fn (lz-index (x t) (l (List t)) (i Nat)) (Option Nat)
				(match l ('Nil 'None) (('Cons y r) (if (sx-equal? x y) `(Some ,i) (lz-index x r (nat-inc i))))))
			(define-fn (lz-in (x t) (l (List t))) Bool (match (lz-index x l 0) ('None 'False) (('Some _) 'True)))
			(define-fn (lz-add (x t) (l (List t))) (List t) (if (lz-in x l) l (list-append l `(Cons ,x Nil))))

			# -- Constants: slot I of `rt`, from 1 on, has number I of the list CS, in which the parts of a value are before it
			(define-fn (lz-slot (c LConst) (cs (List LConst))) (Option Nat) (lz-index c cs 1))

			# a symbol, and before it its name
			(define-fn (lz-symbol (w (List Nat))) (List LConst) `(Cons (lvDatum (ldBytes ,w)) (Cons (lvDatum (ldSym ,w)) Nil)))
			# all of L in their order, each once
			(define-fn (lz-adds (l (List t)) (cs (List t))) (List t) (match l ('Nil cs) (('Cons c r) (lz-adds r (lz-add c cs)))))
			(define-fn (lz-datum (d LDatum)) (List LConst)
				(match d
					(('ldPair a r) (list-append (lz-datum a) (list-append (lz-datum r) `(Cons (lvDatum ,d) Nil))))
					(('ldTyped w x) (list-append (lz-symbol w) (list-append (lz-datum x) `(Cons (lvDatum ,d) Nil))))
					(('ldSym v) (lz-symbol v))
					(_ `(Cons (lvDatum ,d) Nil))))
			(define-fn (lz-of-op (o LOp)) (List LConst)
				(match o (('loConst c) (match c (('lvDatum d) (lz-datum d)) (('lvPrim _) `(Cons ,c Nil)))) (_ 'Nil)))
			(define-fn (lz-consts (t LTerm)) (List LConst)
				(match t
					(('ltLet _ o k) (list-append (lz-of-op o) (lz-consts k)))
					(('ltBranch _ u v) (list-append (lz-consts u) (lz-consts v)))
					(_ 'Nil)))
			(define-fn (lz-all-consts (bs (List LBlock))) (List LConst)
				(match bs
					('Nil 'Nil)
					(('Cons ('lbBody _ t) r) (list-append (lz-consts t) (lz-all-consts r)))
					(('Cons ('lbRest _ _ u) s) (list-append (lz-consts u) (lz-all-consts s)))))
			# the symbols that runtime.yair knows by their slots, all but Ok, Err and io: utf8, pure, bind, op, write, read, fail, put, exit,
			# get, open, seek, close; none, exists, denied, kind, full, closed, memory; sync
			(define-fn (lz-names) (List (List Nat))
				'(Cons (Cons 117 (Cons 116 (Cons 102 (Cons 56 Nil)))) (Cons (Cons 112 (Cons 117 (Cons 114 (Cons 101 Nil))))
					(Cons (Cons 98 (Cons 105 (Cons 110 (Cons 100 Nil)))) (Cons (Cons 111 (Cons 112 Nil))
					(Cons (Cons 119 (Cons 114 (Cons 105 (Cons 116 (Cons 101 Nil))))) (Cons (Cons 114 (Cons 101 (Cons 97 (Cons 100 Nil))))
					(Cons (Cons 102 (Cons 97 (Cons 105 (Cons 108 Nil)))) (Cons (Cons 112 (Cons 117 (Cons 116 Nil)))
					(Cons (Cons 101 (Cons 120 (Cons 105 (Cons 116 Nil)))) (Cons (Cons 103 (Cons 101 (Cons 116 Nil)))
					(Cons (Cons 111 (Cons 112 (Cons 101 (Cons 110 Nil)))) (Cons (Cons 115 (Cons 101 (Cons 101 (Cons 107 Nil))))
					(Cons (Cons 99 (Cons 108 (Cons 111 (Cons 115 (Cons 101 Nil))))) (Cons (Cons 110 (Cons 111 (Cons 110 (Cons 101 Nil))))
					(Cons (Cons 101 (Cons 120 (Cons 105 (Cons 115 (Cons 116 (Cons 115 Nil)))))) (Cons (Cons 100 (Cons 101 (Cons 110 (Cons 105 (Cons 101 (Cons 100 Nil))))))
					(Cons (Cons 107 (Cons 105 (Cons 110 (Cons 100 Nil)))) (Cons (Cons 102 (Cons 117 (Cons 108 (Cons 108 Nil))))
					(Cons (Cons 99 (Cons 108 (Cons 111 (Cons 115 (Cons 101 (Cons 100 Nil)))))) (Cons (Cons 109 (Cons 101 (Cons 109 (Cons 111 (Cons 114 (Cons 121 Nil))))))
					(Cons (Cons 115 (Cons 121 (Cons 110 (Cons 99 Nil)))) Nil))))))))))))))))))))))
			(define-fn (lz-all-symbols (ns (List (List Nat)))) (List LConst)
				(match ns ('Nil 'Nil) (('Cons w r) (list-append (lz-symbol w) (lz-all-symbols r)))))
			(define-fn (lz-two (a LDatum) (b LDatum)) LDatum `(ldPair ,a (ldPair ,b ldNil)))
			# the constants that runtime.yair knows by their slots, with their parts: `(Ok ())`, `(Err io)`, `#t`, `#f` and the symbols
			(define-fn (lz-known) (List LConst)
				(list-append (lz-datum (lz-two '(ldSym (Cons 79 (Cons 107 Nil))) 'ldNil))
					(list-append (lz-datum (lz-two '(ldSym (Cons 69 (Cons 114 (Cons 114 Nil)))) '(ldSym (Cons 105 (Cons 111 Nil)))))
						(list-append (lz-datum 'ldTrue) (list-append (lz-datum 'ldFalse) (lz-all-symbols (lz-names)))))))

			# the word of a small value
			(define-fn (lz-below (n Nat) (k Nat) (w Nat)) (Option Nat) (if (nat-lt n (nat-pow2 k)) `(Some ,w) 'None))
			(define-fn (lz-word (c LConst)) (Option Nat)
				(match c
					(('lvPrim p) (lz-below p 28 (nat-add 3 (nat-mul 8 p))))
					(('lvDatum d)
						(match d
							('ldNil '(Some 5))
							('ldFalse '(Some 13))
							('ldTrue '(Some 21))
							(('ldInt n) (lz-below n 29 (nat-dbl n)))
							# 2 (2^30 - 1 - N)
							(('ldNeg m) (lz-below m 29 (nat-dbl (nat-sub #x3fffffff m))))
							(_ 'None)))))

			# -- Terms. The name N + 3 and those above it are free, but not kept behind a cut

			(define-fn (lz-num (x Nat) (c Nat) (k OTerm)) OTerm `(oLet ,x (oB (bConst 64 ,c)) ,k))
			(define-fn (lz-to (x Nat)) Nat (nat-add 3 x))
			(define-fn (lz-seq (n Nat) (i Nat)) (List Nat) (match n ('Z 'Nil) (_ `(Cons ,i ,(lz-seq (nat-pred n) (nat-inc i))))))
			# the word W at the start of the object O, with the names X and Y
			(define-fn (lz-tag (o Nat) (w Nat) (x Nat) (y Nat) (k OTerm)) OTerm
				(lz-num x 0 (lz-num y w `(oDo (oStore 8 ,o ,x ,y) ,k))))
			# Y in the slot I of the object O; X is free
			(define-fn (lz-set (o Nat) (i Nat) (y Nat) (x Nat) (k OTerm)) OTerm (lz-num x i `(oDo (oSet ,o ,x ,y) ,k)))
			(define-fn (lz-get (z Nat) (o Nat) (i Nat) (x Nat) (k OTerm)) OTerm (lz-num x i `(oLet ,z (oGet ,o ,x) ,k)))
			# the address of the block P in slot 0
			(define-fn (lz-set-code (o Nat) (p Nat) (x Nat) (k OTerm)) OTerm
				(let ((y (nat-inc x)))
					`(oLet ,x (oAddr ,p) (oLet ,y (oToAny ,x) ,(lz-set o 0 y x k)))))
			# the names L in the slots of the new object from I on
			(define-fn (lz-fill (l (List Nat)) (i Nat) (x Nat) (k OTerm)) OTerm
				(match l ('Nil k) (('Cons y r) (lz-set 1 i (lz-to y) x (lz-fill r (nat-inc i) x k)))))
			# an object of R slots and B octets goes to the block L with the N names
			(define-fn (lz-new (r Nat) (b Nat) (l Nat) (n Nat)) OTerm
				(let* ((x (lz-to n)) (y (nat-inc x)))
					(lz-num x r (lz-num y b `(oNew ,x ,y ,l ,(lz-seq (nat-inc n) 2) ,(lz-no-memory) Nil)))))
			# the environment I frames around the one named O, then its variable J, named Z
			(define-fn (lz-var (i Nat) (o Nat) (j Nat) (z Nat) (x Nat) (k OTerm)) OTerm
				(match i
					('Z (lz-get z o (nat-inc j) x k))
					(_ (lz-get z o 0 x (lz-var (nat-pred i) z j z x k)))))

			# the number of cuts
			(define-fn (lz-op-cuts (o LOp)) Nat
				(match o
					(('loClosure _ _ _) 1)
					(('loRec ls _) (nat-inc (list-len ls)))
					(('loFrame _ _) 1)
					(_ 0)))
			(define-fn (lz-cuts (t LTerm)) Nat
				(match t
					(('ltLet _ o k) (nat-add (lz-op-cuts o) (lz-cuts k)))
					(('ltBranch _ u v) (nat-add (lz-cuts u) (lz-cuts v)))
					(('ltReturn _ _) 0)
					(('ltApply _ _ _) 1)))

			# a body, and the blocks behind its cuts in their order
			(define-type LzCode (or 'zNone ('zCode OTerm (List OBlock))))
			(define-fn (lz-if-small (n Nat) (c LzCode)) LzCode (if (lz-small n) c 'zNone))
			# C goes on in a block of its own with the names of the types TS behind the new object and `rt`, after T
			(define-fn (lz-cut (t OTerm) (ts (List OTy)) (c LzCode)) LzCode
				(match c (('zCode u bs) `(zCode ,t (Cons (oBlock (Cons oAny (Cons oAny ,ts)) ,u) ,bs))) (_ 'zNone)))
			# P is where the numbers of the dialect's blocks are
			(define-type LzPlace (or ('zPlace Nat Nat)))
			(define-fn (lz-place (b Nat) (ps (List LzPlace))) (Option Nat)
				(match ps ('Nil 'None) (('Cons ('zPlace c p) r) (if (nat-eq b c) `(Some ,p) (lz-place b r)))))
			# the number B in the rising list L, if it is a new one
			(define-fn (lz-insert (b Nat) (l (List Nat))) (Option (List Nat))
				(match l
					('Nil `(Some (Cons ,b Nil)))
					(('Cons c r)
						(if (nat-lt b c) `(Some (Cons ,b ,l))
							(if (nat-eq b c) 'None (match (lz-insert b r) (('Some s) `(Some (Cons ,c ,s))) ('None 'None)))))))
			# the numbers of the blocks, rising, if each block has its own
			(define-fn (lz-numbers (ps (List LzPlace))) (Option (List Nat))
				(match ps
					('Nil '(Some Nil))
					(('Cons ('zPlace b _) r) (match (lz-numbers r) (('Some l) (lz-insert b l)) ('None 'None)))))
			(define-fn (lz-types (ts (List OTy)) (t OTy)) (List OTy) (list-append ts `(Cons ,t Nil)))
			(define-fn (lz-heap (kind Nat) (n Nat)) Nat (nat-add #x80000000 (nat-add kind (nat-mul 16 n))))

			# what the word of a closure counts
			(define-fn (lz-takes (c LCount)) Nat (match c (('lCount r n) (if r (nat-inc (nat-dbl n)) (nat-dbl n)))))
			(define-fn (lz-params (c LCount)) Nat (match c (('lCount _ n) n)))

			# the T of `lz-term` around the code C, where the op is not a cut: with an op F for the name X; with T' for T
			(define-fn (lz-with-let (x Nat) (f OOp) (c LzCode)) LzCode
				(match c (('zCode t bs) `(zCode (oLet ,x ,f ,t) ,bs)) (_ 'zNone)))
			(define-fn (lz-with-num (x Nat) (v Nat) (c LzCode)) LzCode
				(match c (('zCode t bs) `(zCode ,(lz-num x v t) ,bs)) (_ 'zNone)))
			(define-fn (lz-with-var (i Nat) (o Nat) (j Nat) (z Nat) (x Nat) (c LzCode)) LzCode
				(match c (('zCode t bs) `(zCode ,(lz-var i o j z x t) ,bs)) (_ 'zNone)))
			# the new object gets the word W, the code of the block B in slot 0, the names L behind it, and is the name N
			(define-fn (lz-made (w Nat) (b (Option Nat)) (l (List Nat)) (n Nat) (c LzCode)) LzCode
				(match b
					(('Some p)
						(match c
							(('zCode t bs)
								(let* ((x (lz-to n)) (y (nat-inc x)))
									`(zCode ,(lz-tag 1 w x y (lz-set-code 1 p x (lz-fill l 1 x `(oLet ,x (oToAny 1) ,t)))) ,bs)))
							(_ 'zNone)))
					('None 'zNone)))
			# the frame of a group, the name N, gets the environment G
			(define-fn (lz-frame (g Nat) (n Nat) (c LzCode)) LzCode
				(match c
					(('zCode t bs)
						(let* ((x (lz-to n)) (y (nat-inc x)))
							`(zCode ,(lz-tag 1 (lz-heap 11 0) x y (lz-set 1 0 (lz-to g) x `(oLet ,x (oToAny 1) ,t))) ,bs)))
					(_ 'zNone)))
			# the closures of LS in the slots from I on of the frame, whose name is N - 1; the 1st cut is at L, and C is behind the last
			(define-fn (lz-group (ls (List LLam)) (i Nat) (n Nat) (l Nat) (ts (List OTy)) (ps (List LzPlace)) (c LzCode)) LzCode
				(match ls
					('Nil c)
					(('Cons ('lLam a b) r)
						(match (lz-place b ps)
							(('Some q)
								(match (lz-group r (nat-inc i) n (nat-inc l) ts ps c)
									(('zCode t bs)
										(let* ((x (lz-to n)) (y (nat-inc x)) (f (nat-pred x)))
											(lz-if-small (lz-params a)
												(lz-cut (lz-new 2 8 l n) ts
													`(zCode ,(lz-tag 1 (lz-heap 3 (lz-takes a)) x y (lz-set-code 1 q x (lz-set 1 1 f x (lz-set f i 1 x t)))) ,bs)))))
									(_ 'zNone)))
							('None 'zNone)))))
			(define-fn (lz-branch (c Nat) (yes LzCode) (no LzCode)) LzCode
				(match yes
					(('zCode t bs) (match no (('zCode u ds) `(zCode (oBranch ,c ,t ,u) ,(list-append bs ds))) (_ 'zNone)))
					(_ 'zNone)))

			# T with the N names of the types TS; its first cut is the block L
			(define-fn (lz-term (t LTerm) (n Nat) (ts (List OTy)) (l Nat) (ps (List LzPlace)) (cs (List LConst))) LzCode
				(let* ((x (lz-to n)) (y (nat-inc x)))
					(match t
						(('ltLet z o k)
							(if (nat-eq z n)
								(let ((c (lz-term k (nat-inc n) (lz-types ts (match o (('loIsFalse _) '(oBv 1)) (_ 'oAny))) (nat-add l (lz-op-cuts o)) ps cs)))
									(match o
										(('loConst v)
											(match (lz-slot v cs) (('Some i) (lz-with-num y i (lz-with-let x `(oGet 2 ,y) c))) ('None 'zNone)))
										(('loVar g i j) (lz-if-small j (lz-with-var i (lz-to g) j x y c)))
										(('loClosure a b g)
											(lz-if-small (lz-params a)
												(lz-cut (lz-new 2 8 l n) ts (lz-made (lz-heap 3 (lz-takes a)) (lz-place b ps) `(Cons ,g Nil) n c))))
										(('loRec ls g)
											(lz-if-small (list-len ls)
												(lz-cut (lz-new (nat-inc (list-len ls)) 8 l n) ts
													(lz-frame g n (lz-group ls 1 (nat-inc n) (nat-inc l) (lz-types ts 'oAny) ps c)))))
										(('loFrame b as)
											(lz-if-small (list-len as)
												(lz-cut (lz-new (nat-inc (list-len as)) 8 l n) ts (lz-made (lz-heap 13 0) (lz-place b ps) as n c))))
										(('loIsFalse v)
											(let ((w (nat-inc y)))
												(lz-with-num y 0 (lz-with-let w `(oLoad 8 ,(lz-to v) ,y) (lz-with-num y 13 (lz-with-let x `(oB (bEq ,w ,y)) c))))))))
								'zNone))
						(('ltBranch c u v) (lz-branch (lz-to c) (lz-term u n ts l ps cs) (lz-term v n ts (nat-add l (lz-cuts u)) ps cs)))
						(('ltReturn k v) `(zCode (oJump ,(lz-return) (Cons ,(lz-to v) (Cons ,(lz-to k) (Cons 2 Nil)))) Nil))
						(('ltApply f as k)
							(lz-if-small (list-len as)
								(lz-cut (lz-new (nat-add 2 (list-len as)) 8 l n) ts
									`(zCode
										,(lz-tag 1 (lz-heap 9 (list-len as)) x y
											(lz-fill as 1 x `(oJump ,(lz-apply) (Cons ,(lz-to f) (Cons 1 (Cons ,(lz-to k) (Cons 2 Nil)))))))
										Nil)))))))

			# -- Blocks

			(define-fn (lz-anys (n Nat)) (List OTy) (match n ('Z 'Nil) (_ `(Cons oAny ,(lz-anys (nat-pred n))))))
			# the slots 1 to N of the frame at 1 are the names 1 to N; X is free
			(define-fn (lz-load (n Nat) (i Nat) (x Nat) (k OTerm)) OTerm
				(match n ('Z k) (_ (lz-get (lz-to i) 1 i x (lz-load (nat-pred n) (nat-inc i) x k)))))
			(define-type LzEntry (or ('zEntry Nat LTerm Nat)))
			# the number of a block, its body and how many names this has
			(define-fn (lz-entry (b LBlock)) LzEntry
				(match b (('lbBody i t) `(zEntry ,i ,t 2)) (('lbRest j l u) `(zEntry ,j ,u ,(nat-add 3 (list-len l))))))
			(define-fn (lz-places (bs (List LBlock)) (p Nat)) (List LzPlace)
				(match bs
					('Nil 'Nil)
					(('Cons b r)
						(match (lz-entry b) (('zEntry i t _) `(Cons (zPlace ,i ,p) ,(lz-places r (nat-inc (nat-add p (lz-cuts t))))))))))
			(define-fn (lz-block (b LBlock) (n Nat) (c LzCode)) LzCode
				(match c
					(('zCode t bs)
						`(zCode ,(match b (('lbBody _ _) `(oLet 4 (oToAny 1) ,t)) (('lbRest _ _ _) (lz-load (nat-pred n) 1 (lz-to n) t))) ,bs))
					(_ 'zNone)))
			(define-fn (lz-blocks (bs (List LBlock)) (p Nat) (ps (List LzPlace)) (cs (List LConst))) (Option (List OBlock))
				(match bs
					('Nil '(Some Nil))
					(('Cons b r)
						(match (lz-entry b)
							(('zEntry _ t n)
								(match (lz-if-small n (lz-block b n (lz-term t n (lz-anys n) (nat-inc p) ps cs)))
									(('zCode u ds)
										(match (lz-blocks r (nat-inc (nat-add p (lz-cuts t))) ps cs)
											(('Some os) `(Some (Cons (oBlock ,(lz-code) ,u) ,(list-append ds os))))
											('None 'None)))
									(_ 'None)))))))

			# -- The start: a block per constant, with the one before at 1 and `rt` at 2

			(define-fn (lz-are-octets (l (List Nat))) Bool (match l ('Nil 'True) (('Cons c r) (if (nat-lt c 256) (lz-are-octets r) 'False))))
			# the octets L from octet I of the object at 1 on, 8 at a time; W has those before L in their word, 2^S is the unit of the next
			(define-fn (lz-octets (l (List Nat)) (i Nat) (s Nat) (w Nat) (k OTerm)) OTerm
				(match l
					('Nil (lz-num 3 i (lz-num 4 w `(oDo (oStore 8 1 3 4) ,k))))
					(('Cons c r)
						(let ((v (nat-add w (nat-shl c s))))
							(if (nat-eq s 56)
								(lz-num 3 i (lz-num 4 v `(oDo (oStore 8 1 3 4) ,(lz-octets r (nat-add 8 i) 0 0 k))))
								(lz-octets r i (nat-add 8 s) v k))))))
			# what makes a constant: the slots and octets of its object, and its body before K; or it is the symbol whose name is in
			# that slot of `rt`
			(define-type LzMade (or 'zBad ('zMade Nat Nat OTerm) ('zNamed Nat)))
			# of the kind H, with the constants A and B in its slots
			(define-fn (lz-of-two (h Nat) (a LDatum) (b LDatum) (cs (List LConst)) (k OTerm)) LzMade
				(match (lz-slot `(lvDatum ,a) cs)
					(('Some i)
						(match (lz-slot `(lvDatum ,b) cs)
							(('Some j) `(zMade 2 8 ,(lz-tag 1 (lz-heap h 0) 3 4 (lz-get 4 2 i 3 (lz-set 1 0 4 3 (lz-get 4 2 j 3 (lz-set 1 1 4 3 k)))))))
							('None 'zBad)))
					('None 'zBad)))
			# the digits of 32 bits of W + U N, the lowest one first; U is the unit of the next bit of N, W has the bits before it
			(define-fn (lz-digits (n Nat) (u Nat) (w Nat)) (List Nat)
				(match n
					('Z (if (nat-eq w 0) 'Nil `(Cons ,w Nil)))
					(('B0 r) (if (nat-eq u #x80000000) `(Cons ,w ,(lz-digits r 1 0)) (lz-digits r (nat-dbl u) w)))
					(('B1 r)
						(let ((v (nat-add w u))) (if (nat-eq u #x80000000) `(Cons ,v ,(lz-digits r 1 0)) (lz-digits r (nat-dbl u) v))))))
			# the digits L from octet I of the object at 1 on
			(define-fn (lz-put-digits (l (List Nat)) (i Nat) (k OTerm)) OTerm
				(match l
					('Nil k)
					(('Cons d r) (lz-num 3 i (lz-num 4 d `(oDo (oStore 8 1 3 4) ,(lz-put-digits r (nat-add 8 i) k)))))))
			# an integer that isn't small: N or -1 - N
			(define-fn (lz-big (kind Nat) (n Nat) (k OTerm)) LzMade
				(let* ((l (lz-digits n 1 0)) (c (list-len l)))
					(if (lz-small c) `(zMade 0 ,(nat-shl (nat-inc c) 3) ,(lz-tag 1 (lz-heap kind c) 3 4 (lz-put-digits l 8 k))) 'zBad)))
			(define-fn (lz-const (c LConst) (cs (List LConst)) (k OTerm)) LzMade
				(match c
					(('lvDatum ('ldPair a r)) (lz-of-two 1 a r cs k))
					(('lvDatum ('ldTyped w x)) (lz-of-two 7 `(ldSym ,w) x cs k))
					(('lvDatum ('ldBytes l))
						(let ((n (list-len l)))
							(if (lz-are-octets l)
								(if (lz-small n) `(zMade 0 ,(nat-add 16 (nat-shl (nat-shr n 3) 3)) ,(lz-tag 1 (lz-heap 5 n) 3 4 (lz-octets l 8 0 0 k))) 'zBad)
								'zBad)))
					(('lvDatum ('ldSym v)) (match (lz-slot `(lvDatum (ldBytes ,v)) cs) (('Some i) `(zNamed ,i)) ('None 'zBad)))
					(_ (match (lz-word c) (('Some w) `(zMade 0 8 ,(lz-tag 1 w 3 4 k)))
							('None (match c (('lvDatum ('ldInt n)) (lz-big 2 n k)) (('lvDatum ('ldNeg m)) (lz-big 10 m k)) (_ 'zBad)))))))
			(define-type LzStart (or 'zStop ('zStart OTerm (List OBlock))))
			# the constants TODO go to the slots from I on, the first one comes to the block L; then the program is entered at P
			(define-fn (lz-start (todo (List LConst)) (i Nat) (l Nat) (p Nat) (cs (List LConst))) LzStart
				(match todo
					('Nil `(zStart (oLet 3 (oAddr ,p) (oJump ,(lz-enter) (Cons 2 (Cons 3 Nil)))) Nil))
					(('Cons c r)
						(match (lz-start r (nat-inc i) (nat-inc l) p cs)
							(('zStart k bs)
								(let ((kept (lz-set 2 i 1 3 k)))
									(match (lz-const c cs kept)
										(('zMade s b t)
											`(zStart ,(lz-num 3 s (lz-num 4 b `(oNew 3 4 ,l (Cons 2 Nil) ,(lz-no-memory) Nil)))
												(Cons (oBlock (Cons oAny (Cons oAny Nil)) ,t) ,bs)))
										# `rt` stands for what the runtime hands on
										(('zNamed j)
											`(zStart ,(lz-get 4 2 j 3 `(oLet 3 (oAddr ,l) (oJump ,(lz-intern) (Cons 4 (Cons 3 (Cons 2 (Cons 2 Nil)))))))
												(Cons (oBlock ,(lz-code) ,kept) ,bs)))
										('zBad 'zStop))))
							(_ 'zStop)))))
			(define-fn (lz-but-last (l (List t))) (List t)
				(match l ('Nil 'Nil) (('Cons x r) (match r ('Nil 'Nil) (_ `(Cons ,x ,(lz-but-last r)))))))
			# RUN are the blocks of runtime.yair. The block that takes the place of the last one makes `rt`, with the buffer's address and
			# 1 slot more than there are constants: slot 0 is for the runtime's table of symbols
			(define-fn (lz-lower (run (List OBlock)) (q (List LBlock))) (Option (List OBlock))
				(let* ((kept (lz-but-last run)) (l (list-len kept)) (cs (lz-adds (list-append (lz-known) (lz-all-consts q)) 'Nil)) (n (list-len cs))
						(p (nat-add l (nat-add 2 n))) (ps (lz-places q p)))
					(match (if (lz-small n) (match (lz-numbers ps) (('Some _) (lz-place 0 ps)) ('None 'None)) 'None)
						(('Some e)
							(match (lz-start cs 1 (nat-add 2 l) e cs)
								(('zStart t bs)
									(match (lz-blocks q p ps cs)
										(('Some os)
											`(Some ,(list-append kept
												`(Cons (oBlock (Cons (oBv 64) Nil) ,(lz-num 2 (nat-inc n) (lz-num 3 8 `(oNew 2 3 ,(nat-inc l) (Cons 1 Nil) ,(lz-no-memory) Nil))))
													(Cons (oBlock (Cons oAny (Cons (oBv 64) Nil))
															(oLet 3 (oB (bConst 64 0)) (oDo (oStore 8 1 3 2) (oLet 2 (oToAny 1) ,t))))
														,(list-append bs os))))))
										('None 'None)))
								('zStop 'None)))
						('None 'None)))))))
