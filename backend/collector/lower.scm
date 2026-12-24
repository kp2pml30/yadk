# YAIR with objects to its bottom subset as in ../object/lower.scm, but a `ref_new` without room first copies what is in use to
# another area. An object lies as there, with its counts in the word below octet 0: 2^63 + r 2^32 + b. While a copy is made, the word
# of an object that has one is the address of that. A word in a slot is an object if it is not below C, as those of blocks are
#
# The memory, all in words: 1. the start of the half in use, 2. what the collector is asked for (`cg-save`), 3. the roots, an object
# without an address: `any`s, a word, all else; then the 2 halves. The part of a half that is not in use is 0, but for the word at the
# end of the free part, which has the address of the memory
# Blocks: the start, B as B + 1, for each a block that loads its parameters from the roots, the collector
# The names from 4082 on are for the code of `ref_new`

(define-library (backend collector lower)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(model yair object syntax) (backend object lower))
	(export sx-collector-lower cg-program)
	(begin
		(define-sx sx-collector-lower (sx-object-lower)
			# the words of blocks are below C; the octets of a half; after a collection the free part is G octets and 2^-K of those in use
			(define-type Room (or ('room Nat Nat Nat Nat)))

			(define-fn (cg-num (x Nat) (c Nat) (k BTerm)) BTerm `(bLet ,x (bConst 64 ,c) ,k))
			(define-fn (cg-add (x Nat) (y Nat) (z Nat) (k BTerm)) BTerm `(bLet ,x (bAdd 64 ,y ,z) ,k))
			(define-fn (cg-sub (x Nat) (y Nat) (z Nat) (k BTerm)) BTerm `(bLet ,x (bSub 64 ,y ,z) ,k))
			(define-fn (cg-shl (x Nat) (n Nat) (y Nat) (k BTerm)) BTerm `(bLet ,x (bShl 64 ,n ,y) ,k))
			(define-fn (cg-shr (x Nat) (n Nat) (y Nat) (k BTerm)) BTerm `(bLet ,x (bLshr ,n ,y) ,k))
			(define-fn (cg-load (x Nat) (y Nat) (k BTerm)) BTerm `(bLet ,x (bLoad ,y 8) ,k))
			(define-fn (cg-store (x Nat) (y Nat) (k BTerm)) BTerm `(bDo (bStore ,x 8 ,y) ,k))
			# X := Y + C, where X is not Y
			(define-fn (cg-plus (x Nat) (y Nat) (c Nat) (k BTerm)) BTerm (cg-num x c (cg-add x y x k)))
			(define-fn (cg-if-lt (x Nat) (y Nat) (a BTerm) (b BTerm)) BTerm `(bLet 0 (bLtu ,x ,y) (bBranch 0 ,a ,b)))
			(define-fn (cg-if-eq (x Nat) (y Nat) (a BTerm) (b BTerm)) BTerm `(bLet 0 (bEq ,x ,y) (bBranch 0 ,a ,b)))
			(define-fn (cg-words (n Nat)) (List BTy) (match n ('Z 'Nil) (_ `(Cons (bBv 64) ,(cg-words (nat-pred n))))))

			# where the roots start; the first of them is the new object
			(define-fn (cg-roots) Nat 72)
			(define-fn (cg-halves) Nat #x10000)

			# -- ref_new. 4082 is where the next word goes, 4083 is 8

			(define-fn (cg-put (y Nat) (k BTerm)) BTerm (cg-store 4082 y (cg-add 4082 4082 4083 k)))
			(define-fn (cg-put-num (c Nat) (k BTerm)) BTerm (cg-num 4084 c (cg-put 4084 k)))
			(define-fn (cg-put-block (l Nat) (k BTerm)) BTerm `(bLet 4084 (bAddr ,l) (bLet 4084 (bWord 4084) ,(cg-put 4084 k))))
			(define-fn (cg-anys (ts (List OTy)) (xs (List Nat)) (k BTerm)) BTerm
				(match ts
					('Nil k)
					(('Cons t r)
						(match xs ('Nil k) (('Cons x s) (match t ('oAny (cg-put (ol-x x) (cg-anys r s k))) (_ (cg-anys r s k))))))))
			(define-fn (cg-others (ts (List OTy)) (xs (List Nat)) (k BTerm)) BTerm
				(match ts
					('Nil k)
					(('Cons t r)
						(match xs
							('Nil k)
							(('Cons x s)
								(match t
									('oAny (cg-others r s k))
									(('oBv _) `(bLet 4084 (bZext 64 ,(ol-x x)) ,(cg-put 4084 (cg-others r s k))))
									(('oCodeOf _) `(bLet 4084 (bWord ,(ol-x x)) ,(cg-put 4084 (cg-others r s k))))))))))
			(define-fn (cg-count (any Bool) (ts (List OTy))) Nat
				(match ts
					('Nil 0)
					(('Cons t r)
						(let ((n (cg-count any r))) (match t ('oAny (if any (nat-inc n) n)) (_ (if any n (nat-inc n))))))))
			# the parameter types of the blocks, by the bits of their numbers, the lowest first
			(define-type Sigs (or 'sNone ('sNode (List OTy) Sigs Sigs)))
			(define-fn (cg-types (m Sigs) (i Nat)) (List OTy)
				(match m
					('sNone 'Nil)
					(('sNode ts a b) (match i ('Z ts) (('B0 x) (cg-types a x)) (('B1 y) (cg-types b y))))))
			(define-fn (cg-put-types (m Sigs) (i Nat) (ts (List OTy))) Sigs
				(match i
					('Z (match m ('sNone `(sNode ,ts sNone sNone)) (('sNode _ a b) `(sNode ,ts ,a ,b))))
					(('B0 x) (match m ('sNone `(sNode Nil ,(cg-put-types 'sNone x ts) sNone)) (('sNode u c d) `(sNode ,u ,(cg-put-types c x ts) ,d))))
					(('B1 y) (match m ('sNone `(sNode Nil sNone ,(cg-put-types 'sNone y ts))) (('sNode v e f) `(sNode ,v ,e ,(cg-put-types f y ts)))))))
			(define-fn (cg-sigs (bs (List OBlock)) (i Nat) (m Sigs)) Sigs
				(match bs ('Nil m) (('Cons ('oBlock ts _) r) (cg-sigs r (nat-inc i) (cg-put-types m i ts)))))
			(define-fn (cg-rest (ts (List OTy))) (List OTy) (match ts ('Nil 'Nil) (('Cons _ r) r)))
			# what the collector is asked for: the counts r and b, the octets of the `any`s, then for each target the block that loads
			# its parameters and where its `any`s and all else are. N is the count of blocks
			(define-fn (cg-save (n Nat) (bs Sigs) (r Nat) (b Nat) (l Nat) (xs (List Nat)) (m Nat) (ys (List Nat))) BTerm
				(let* ((ts (cg-rest (cg-types bs l))) (us (cg-types bs m)) (i (nat-inc (cg-count 'True ts))) (j (nat-add i (cg-count 'True us))))
					(cg-load 4082 2 (cg-num 4083 8 (cg-add 4082 4082 4083
						(cg-put r (cg-put b (cg-put-num (ol-8 j)
							(cg-put-block (nat-add (nat-inc n) l) (cg-put-num (ol-8 (nat-inc j))
								(cg-put-block (nat-add (nat-inc n) m) (cg-put-num (ol-8 i) (cg-put-num (ol-8 (nat-inc (nat-add j (cg-count 'False ts))))
									(cg-put-num 0 (cg-anys ts xs (cg-anys us ys (cg-put-num 0 (cg-others ts xs (cg-others us ys
										`(bJump ,(nat-inc (nat-dbl n)) (Cons 1 (Cons 2 Nil))))))))))))))))))))))
			# without memory the end of the free part is 0
			(define-fn (cg-full (n Nat) (bs Sigs) (r Nat) (b Nat) (l Nat) (xs (List Nat)) (m Nat) (ys (List Nat))) BTerm
				(cg-num 0 0 (cg-if-eq 2 0 (ol-fail m ys) (cg-save n bs r b l xs m ys))))
			# 4085 is the end of the object, 4086 its counts, 4087 the octets of its slots
			(define-fn (cg-made (l Nat) (xs (List Nat))) BTerm
				(cg-add 4087 1 4087 (cg-store 4087 4086 (cg-plus 4088 4087 8 (ol-made l 4085 4088 xs)))))
			(define-fn (cg-new-of (i Nat) (j Nat) (l Nat) (xs (List Nat)) (full BTerm)) BTerm
				(cg-plus 4085 1 (ol-8 (nat-add i (nat-shr (nat-add j 15) 3))) (cg-if-lt 2 4085 full
					(cg-num 4086 (nat-add (nat-shl (nat-add #x80000000 i) 32) j) (cg-num 4087 (ol-8 i) (cg-made l xs))))))
			(define-fn (cg-new (r Nat) (b Nat) (l Nat) (xs (List Nat)) (m Nat) (ys (List Nat)) (full BTerm)) BTerm
				(cg-shr 4085 31 r (cg-shr 4086 32 b (cg-add 4085 4085 4086 (cg-num 4086 0 (cg-if-eq 4085 4086
					(cg-add 4085 r b (cg-if-eq 4085 4086 (ol-made l 1 4086 xs)
						(cg-shl 4087 3 r (cg-plus 4085 b 15 (cg-shr 4085 3 4085 (cg-shl 4085 3 4085 (cg-add 4085 4085 4087 (cg-add 4085 1 4085
							(cg-if-lt 2 4085 full (cg-plus 4086 r #x80000000 (cg-shl 4086 32 4086 (cg-add 4086 4086 b (cg-made l xs)))))))))))))
					(ol-fail m ys)))))))
			(define-fn (cg-sized (r Nat) (b Nat)) Bool (if (nat-lt r #x80000000) (ol-sized r b) 'False))
			(define-fn (cg-term (n Nat) (bs Sigs) (t OTerm) (e (List OBind))) BTerm
				(match t
					(('oLet x f k) (ol-let (ol-x x) f e (cg-term n bs k `(Cons (kBind ,x ,(ol-result f)) ,e))))
					(('oDo g u) (ol-do g e (cg-term n bs u e)))
					(('oBranch c u v) `(bBranch ,(ol-x c) ,(cg-term n bs u e) ,(cg-term n bs v e)))
					(('oNew r b l xs m ys)
						(let* ((y (ol-x r)) (z (ol-x b)) (full (cg-full n bs y z l xs m ys)))
							(match (ol-known r e)
								(('kNum i)
									(match (ol-known b e)
										(('kNum j) (if (cg-sized i j) (cg-new-of i j l xs full) (cg-new y z l xs m ys full)))
										(_ (cg-new y z l xs m ys full))))
								(_ (cg-new y z l xs m ys full)))))
					(_ (ol-term t e))))
			(define-fn (cg-blocks (n Nat) (all Sigs) (bs (List OBlock))) (List BBlock)
				(match bs
					('Nil 'Nil)
					(('Cons ('oBlock ts t) r)
						`(Cons (bBlock (Cons (bBv 64) (Cons (bBv 64) ,(ol-types ts))) ,(cg-term n all t (ol-params ts 1))) ,(cg-blocks n all r)))))

			# -- The block that loads the parameters TS of block L: `any`s from 3 on, all else from 4 on. The name of the next one is I

			(define-fn (cg-seq (ts (List t)) (i Nat)) (List Nat) (match ts ('Nil 'Nil) (('Cons _ r) `(Cons ,i ,(cg-seq r (nat-inc i))))))
			(define-fn (cg-loads (ts (List OTy)) (i Nat) (k BTerm)) BTerm
				(match ts
					('Nil k)
					(('Cons t r)
						(let ((next (cg-loads r (nat-inc i) k)))
							(match t
								('oAny (cg-load i 3 (cg-add 3 3 0 next)))
								(('oBv n) (cg-load i 4 (cg-add 4 4 0 `(bLet ,i (bTrunc ,n ,i) ,next))))
								(('oCodeOf s) (cg-load i 4 (cg-add 4 4 0 `(bLet ,i (bCode (Cons (bBv 64) (Cons (bBv 64) ,(ol-types s))) ,i) ,next)))))))))
			(define-fn (cg-reloads (bs (List OBlock)) (l Nat)) (List BBlock)
				(match bs
					('Nil 'Nil)
					(('Cons ('oBlock ts _) r)
						`(Cons (bBlock ,(cg-words 4) ,(cg-num 0 8 (cg-loads ts 5 `(bJump ,(nat-inc l) (Cons 1 (Cons 2 ,(cg-seq ts 5)))))))
							,(cg-reloads r (nat-inc l))))))

			# -- The collector

			# A := 8 r, M := b up to a multiple of 8, from the counts H
			(define-fn (cg-counts (a Nat) (m Nat) (h Nat) (k BTerm)) BTerm
				(cg-shl a 1 h (cg-shr a 33 a (cg-shl a 3 a
					(cg-shl 0 32 h (cg-shr 0 32 0 (cg-plus m 0 7 (cg-shr m 3 m (cg-shl m 3 m k)))))))))
			# X := the half that is not Y, B the memory
			(define-fn (cg-other (s Nat) (x Nat) (b Nat) (y Nat) (k BTerm)) BTerm
				(cg-num x (nat-add (nat-dbl (cg-halves)) s) (cg-add x x b (cg-add x x b (cg-sub x x y k)))))
			# the free part is from 1 to 2: the roots are copied to where they are
			(define-fn (cg-begin (s Nat) (g Nat)) BBlock
				`(bBlock ,(cg-words 2)
					,(cg-load 3 2 (cg-load 4 3 (cg-other s 5 3 4 (cg-plus 6 3 24 (cg-load 6 6 (cg-plus 7 3 (cg-roots) (cg-add 8 7 6 (cg-num 9 0
						`(bJump ,(nat-add g 1) (Cons 1 (Cons 2 (Cons 5 (Cons 5 (Cons 7 (Cons 7 (Cons 8 (Cons 9 (Cons 9 Nil))))))))))))))))))))
			# the slots from 5 to 7 go to 6, with copies of what they hold; then the counts 8 and 9 octets. Copies go to 4, and 3 is the
			# next object to be copied: its old address, its counts
			(define-fn (cg-slot (g Nat) (v Nat) (f Nat)) BTerm
				(cg-store 6 v (cg-num 0 8 (cg-add 5 5 0 (cg-add 6 6 0
					`(bJump ,(nat-add g 1) (Cons 1 (Cons 2 (Cons 3 (Cons ,f (Cons 5 (Cons 6 (Cons 7 (Cons 8 (Cons 9 Nil)))))))))))))))
			(define-fn (cg-slots (c Nat) (g Nat)) BBlock
				`(bBlock ,(cg-words 9)
					,(cg-if-eq 5 7
						(cg-store 6 8 (cg-num 0 8 (cg-add 5 5 0 (cg-add 6 6 0 (cg-add 7 5 9
							`(bJump ,(nat-add g 2) (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 6 (Cons 7 Nil)))))))))))))
						(cg-load 10 5 (cg-num 11 c (cg-if-lt 10 11 (cg-slot g 10 4)
							(cg-num 12 8 (cg-sub 13 10 12 (cg-load 14 13 (cg-num 11 #x8000000000000000 (cg-if-lt 14 11 (cg-slot g 14 4)
								(cg-store 4 10 (cg-add 15 4 12 (cg-store 15 14 (cg-counts 16 17 14 (cg-add 15 15 16 (cg-store 13 15 (cg-add 16 15 17
									(cg-slot g 15 16)))))))))))))))))))
			(define-fn (cg-octets (g Nat)) BBlock
				`(bBlock ,(cg-words 7)
					,(cg-if-eq 5 7 `(bJump ,(nat-add g 3) (Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil)))))
						(cg-load 8 5 (cg-store 6 8 (cg-num 0 8 (cg-add 5 5 0 (cg-add 6 6 0
							`(bJump ,(nat-add g 2) (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 6 (Cons 7 Nil))))))))))))))))
			(define-fn (cg-scan (g Nat)) BBlock
				`(bBlock ,(cg-words 4)
					,(cg-if-eq 3 4
						(cg-load 5 2 (cg-load 6 5 (cg-num 0 0 (cg-store 2 0 `(bJump ,(nat-add g 4) (Cons 1 (Cons 5 (Cons 4 (Cons 6 Nil)))))))))
						(cg-load 5 3 (cg-num 6 8 (cg-add 7 3 6 (cg-load 8 7 (cg-counts 9 10 8 (cg-sub 11 5 6 (cg-sub 12 11 9
							(cg-add 13 7 9 (cg-add 13 13 10
								`(bJump ,(nat-add g 1) (Cons 1 (Cons 2 (Cons 13 (Cons 4 (Cons 12 (Cons 3 (Cons 11 (Cons 8 (Cons 10 Nil))))))))))))))))))))))
			# the old half from 4 to 1 becomes 0; 2 is the memory, 3 the end of the copies
			(define-fn (cg-clear (g Nat)) BBlock
				`(bBlock ,(cg-words 4)
					,(cg-if-eq 4 1 `(bJump ,(nat-add g 5) (Cons 2 (Cons 3 Nil)))
						(cg-num 0 0 (cg-store 4 0 (cg-num 0 8 (cg-add 4 4 0 `(bJump ,(nat-add g 4) (Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil))))))))))))
			# 9 is where the free part ends at most, 8 the end of the new object
			(define-fn (cg-end (s Nat) (grow Nat) (shift Nat) (g Nat)) BBlock
				`(bBlock ,(cg-words 2)
					,(cg-load 3 1 (cg-other s 4 1 3 (cg-store 1 4
						(cg-plus 5 1 8 (cg-load 5 5 (cg-plus 6 1 16 (cg-load 6 6
							(cg-plus 7 6 15 (cg-shr 7 3 7 (cg-add 6 7 5(cg-shl 6 3 6 (cg-add 8 2 6 (cg-plus 9 4 (nat-sub s 8)
								(cg-if-lt 9 8
									(cg-store 9 1 (cg-plus 10 1 (cg-roots) (cg-plus 11 1 48 (cg-load 11 11 (cg-plus 12 1 56 (cg-load 12 12 (cg-plus 13 1 64 (cg-load 13 13
										(cg-add 12 12 10 (cg-add 13 13 10
											`(bLet 11 (bCode ,(cg-words 4) 11) (bJumpInd 11 (Cons 2 (Cons 9 (Cons 12 (Cons 13 Nil))))))))))))))))
									(cg-sub 10 2 4 (cg-shr 10 shift 10 (cg-add 10 10 8 (cg-plus 11 10 grow
										(cg-if-lt 9 11 `(bJump ,(nat-add g 6) (Cons 1 (Cons 2 (Cons 8 (Cons 9 Nil)))))
											`(bJump ,(nat-add g 6) (Cons 1 (Cons 2 (Cons 8 (Cons 11 Nil))))))))))))))))))))))))))
			# the object from 2 to 3, the first root; the free part goes on to 4
			(define-fn (cg-make) BBlock
				`(bBlock ,(cg-words 4)
					,(cg-store 4 1 (cg-plus 5 1 8 (cg-load 5 5 (cg-plus 6 1 16 (cg-load 6 6
						(cg-plus 7 5 #x80000000 (cg-shl 7 32 7 (cg-add 7 7 6 (cg-shl 5 3 5 (cg-add 5 2 5 (cg-store 5 7 (cg-plus 11 5 8
							(cg-plus 8 1 (cg-roots) (cg-store 8 11 (cg-plus 9 1 32 (cg-load 9 9 (cg-plus 10 1 40 (cg-load 10 10 (cg-add 10 10 8
								`(bLet 9 (bCode ,(cg-words 4) 9) (bJumpInd 9 (Cons 3 (Cons 4 (Cons 8 (Cons 10 Nil)))))))))))))))))))))))))))
			(define-fn (cg-collector (r Room) (g Nat)) (List BBlock)
				(match r
					(('room c s grow shift)
						`(Cons ,(cg-begin s g) (Cons ,(cg-slots c g) (Cons ,(cg-octets g) (Cons ,(cg-scan g) (Cons ,(cg-clear g)
							(Cons ,(cg-end s grow shift g) (Cons ,(cg-make) Nil))))))))))
			# takes the memory; there is none if it is refused or below C
			(define-fn (cg-start (r Room)) BBlock
				(match r
					(('room c s grow _)
						(let ((none (cg-num 1 0 '(bJump 1 (Cons 1 (Cons 1 Nil))))))
							`(bBlock Nil
								,(cg-num 2 (nat-add (cg-halves) (nat-dbl s))
									`(bLet 1 (bMmap 2)
										,(cg-add 2 1 2 (cg-if-lt 2 1 none (cg-num 2 c (cg-if-lt 1 2 none
											(cg-plus 3 1 (cg-halves) (cg-store 1 3 (cg-plus 4 3 (if (nat-lt grow s) grow (nat-sub s 8)) (cg-store 4 1
												'(bJump 1 (Cons 3 (Cons 4 Nil))))))))))))))))))

			# -- What it takes: as ../object/lower.scm, with names below 4080 at a `ref_new` and roots that have room

			(define-fn (cg-below (xs (List Nat))) Bool (match xs ('Nil 'True) (('Cons x r) (if (nat-lt x 4080) (cg-below r) 'False))))
			(define-fn (cg-fits (bs Sigs) (t OTerm)) Bool
				(match t
					(('oLet _ _ k) (cg-fits bs k))
					(('oDo _ n) (cg-fits bs n))
					(('oBranch _ u v) (if (cg-fits bs u) (cg-fits bs v) 'False))
					(('oNew r b l xs m ys)
						(bool-and (bool-and (cg-below `(Cons ,r (Cons ,b ,xs))) (cg-below ys))
							(nat-lt (nat-add (list-len (cg-types bs l)) (list-len (cg-types bs m))) 8000)))
					(_ 'True)))
			(define-fn (cg-fits-all (all Sigs) (bs (List OBlock))) Bool
				(match bs ('Nil 'True) (('Cons ('oBlock _ t) r) (if (cg-fits all t) (cg-fits-all all r) 'False))))
			(define-fn (cg-program (r Room) (bs (List OBlock))) (Option (List BBlock))
				(let ((n (list-len bs)) (ss (cg-sigs bs 0 'sNone)))
					(if (bool-and (bool-and (ol-starts bs) (ol-fits-all bs)) (cg-fits-all ss bs))
						`(Some (Cons ,(cg-start r) ,(list-append (cg-blocks n ss bs) (list-append (cg-reloads bs 0) (cg-collector r (nat-inc (nat-dbl n)))))))
						'None))))))
