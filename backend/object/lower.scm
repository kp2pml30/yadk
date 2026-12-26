# YAIR with objects (model/yair/object) to its bottom subset, 1 pass over the blocks. An `any` is a word: the address of the
# object's octet 0, or the code word. Objects lie in 1 arena, all 0 at the start, that only grows. One of r slots and b octets
# takes 8 (r + 1) octets, slot 0 the last of them but for a word that keeps apart the addresses of 2 objects, then the b
# octets up to a multiple of 8. A `ref_new` that the arena has no room for takes its second target
# Block B becomes B + 1. Every block has 2 parameters more in front, the free part of the arena: its start 1 and its end 2, so
# the name X becomes X + 2. The names 0 and 4095 are for 1 value at a time

(define-library (backend object lower)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(model yair object syntax))
	(export sx-object-lower ol-program ol-program-in ol-block)
	(begin
		(define-sx sx-object-lower (sx-yair-object)
			(define-fn (ol-x (x Nat)) Nat (match x ('Z 2) (('B0 n) `(B0 ,(nat-inc n))) (('B1 n) `(B1 ,(nat-inc n)))))
			(define-fn (ol-xs (xs (List Nat))) (List Nat) (match xs ('Nil 'Nil) (('Cons x r) `(Cons ,(ol-x x) ,(ol-xs r)))))
			(define-fn (ol-args (xs (List Nat))) (List Nat) `(Cons 1 (Cons 2 ,(ol-xs xs))))
			(define-fn (ol-8 (n Nat)) Nat (nat-dbl (nat-dbl (nat-dbl n))))
			(define-fn (ol-types (ts (List OTy))) (List BTy)
				(match ts
					('Nil 'Nil)
					(('Cons t r)
						(match t
							(('oBv n) `(Cons (bBv ,n) ,(ol-types r)))
							('oAny `(Cons (bBv 64) ,(ol-types r)))
							(('oCodeOf s) `(Cons (bCodeOf (Cons (bBv 64) (Cons (bBv 64) ,(ol-types s)))) ,(ol-types r)))))))

			# -- What is known of a name: it is an `any`, it is the number c

			(define-type OKnown (or 'kAny ('kNum Nat) 'kOther))
			(define-type OBind (or ('kBind Nat OKnown)))
			(define-fn (ol-known (y Nat) (e (List OBind))) OKnown
				(match e ('Nil 'kOther) (('Cons ('kBind x k) r) (if (nat-eq x y) k (ol-known y r)))))
			(define-fn (ol-result (f OOp)) OKnown
				(match f
					(('oB g) (match g (('bConst _ c) `(kNum ,c)) (_ 'kOther)))
					((or ('oToAny _) ('oGet _ _) 'oEmpty) 'kAny)
					(_ 'kOther)))
			(define-fn (ol-params (ts (List OTy)) (i Nat)) (List OBind)
				(match ts
					('Nil 'Nil)
					(('Cons t r) `(Cons (kBind ,i ,(match t ('oAny 'kAny) (_ 'kOther))) ,(ol-params r (nat-inc i))))))

			# -- Ops, K the code after them

			# an op of `code_ptr` is none of the source
			(define-fn (ol-bottom (f BOp)) BOp
				(match f
					(('bConst n c) `(bConst ,n ,c))
					(('bAddr l) `(bAddr ,(nat-inc l)))
					(('bAdd n y z) `(bAdd ,n ,(ol-x y) ,(ol-x z)))
					(('bSub n y z) `(bSub ,n ,(ol-x y) ,(ol-x z)))
					(('bEq y z) `(bEq ,(ol-x y) ,(ol-x z)))
					(('bLtu y z) `(bLtu ,(ol-x y) ,(ol-x z)))
					(('bZext n y) `(bZext ,n ,(ol-x y)))
					(('bTrunc n y) `(bTrunc ,n ,(ol-x y)))
					(('bShl n k y) `(bShl ,n ,k ,(ol-x y)))
					(('bLshr k y) `(bLshr ,k ,(ol-x y)))
					(('bMul n y z) `(bMul ,n ,(ol-x y) ,(ol-x z)))
					(('bDivu y z) `(bDivu ,(ol-x y) ,(ol-x z)))
					(('bRemu y z) `(bRemu ,(ol-x y) ,(ol-x z)))
					(('bAnd y z) `(bAnd ,(ol-x y) ,(ol-x z)))
					(('bOr y z) `(bOr ,(ol-x y) ,(ol-x z)))
					(('bXor y z) `(bXor ,(ol-x y) ,(ol-x z)))
					(('bShlBy w y z) `(bShlBy ,w ,(ol-x y) ,(ol-x z)))
					(('bLshrBy w y z) `(bLshrBy ,w ,(ol-x y) ,(ol-x z)))
					(('bAshrBy w y z) `(bAshrBy ,w ,(ol-x y) ,(ol-x z)))
					(('bAshr w k y) `(bAshr ,w ,k ,(ol-x y)))
					(('bLts w y z) `(bLts ,w ,(ol-x y) ,(ol-x z)))
					(('bSext n y) `(bSext ,n ,(ol-x y)))
					(('bDivs w y z) `(bDivs ,w ,(ol-x y) ,(ol-x z)))
					(('bRems w y z) `(bRems ,w ,(ol-x y) ,(ol-x z)))
					((or ('bWord y) ('bCode _ y)) `(bWord ,(ol-x y)))
					(('bLoad y k) `(bLoad ,(ol-x y) ,k))
					(('bStore y k z) `(bStore ,(ol-x y) ,k ,(ol-x z)))
					(('bForget y z) `(bForget ,(ol-x y) ,(ol-x z)))
					(('bRead y z w) `(bRead ,(ol-x y) ,(ol-x z) ,(ol-x w)))
					(('bWrite y z w) `(bWrite ,(ol-x y) ,(ol-x z) ,(ol-x w)))
					(('bMmap y) `(bMmap ,(ol-x y)))
					(('bFdRead y z w) `(bFdRead ,(ol-x y) ,(ol-x z) ,(ol-x w)))
					(('bFdWrite y z w) `(bFdWrite ,(ol-x y) ,(ol-x z) ,(ol-x w)))
					(('bAsk c x y z w) `(bAsk ,c ,(ol-x x) ,(ol-x y) ,(ol-x z) ,(ol-x w)))
					(('bList y z w) `(bList ,(ol-x y) ,(ol-x z) ,(ol-x w)))))
			# 0 := the address of slot i of y, 8 (i + 2) below its octets
			(define-fn (ol-slot (y Nat) (i Nat) (e (List OBind)) (k BTerm)) BTerm
				(let ((s `(bLet 0 (bSub 64 ,(ol-x y) 0) ,k)))
					(match (ol-known i e)
						(('kNum c) `(bLet 0 (bConst 64 ,(ol-8 (ol-x c))) ,s))
						(_ `(bLet 0 (bConst 64 2) (bLet 0 (bAdd 64 ,(ol-x i) 0) (bLet 0 (bShl 64 3 0) ,s)))))))
			(define-fn (ol-octet (y Nat) (i Nat) (k BTerm)) BTerm `(bLet 0 (bAdd 64 ,(ol-x y) ,(ol-x i)) ,k))
			(define-fn (ol-let (x Nat) (f OOp) (e (List OBind)) (k BTerm)) BTerm
				(match f
					(('oB g) `(bLet ,x ,(ol-bottom g) ,k))
					(('oAddr l) `(bLet ,x (bAddr ,(nat-inc l)) ,k))
					(('oToAny y) `(bLet ,x ,(match (ol-known y e) ('kAny `(bZext 64 ,(ol-x y))) (_ `(bWord ,(ol-x y)))) ,k))
					(('oCast s y) `(bLet ,x (bCode (Cons (bBv 64) (Cons (bBv 64) ,(ol-types s))) ,(ol-x y)) ,k))
					(('oSame y z) `(bLet ,x (bEq ,(ol-x y) ,(ol-x z)) ,k))
					(('oGet y i) (ol-slot y i e `(bLet ,x (bLoad 0 8) ,k)))
					(('oLoad n y i)
						(match (ol-known i e) (('kNum 'Z) `(bLet ,x (bLoad ,(ol-x y) ,n) ,k)) (_ (ol-octet y i `(bLet ,x (bLoad 0 ,n) ,k)))))
					('oEmpty `(bLet ,x (bConst 64 0) ,k))
					# refused, as those that `ol-do` leaves out
					(_ k)))
			(define-fn (ol-do (f OOp) (e (List OBind)) (k BTerm)) BTerm
				(match f
					(('oB g) `(bDo ,(ol-bottom g) ,k))
					(('oSet y i z) (ol-slot y i e `(bDo (bStore 0 8 ,(ol-x z)) ,k)))
					(('oStore n y i z)
						(match (ol-known i e) (('kNum 'Z) `(bDo (bStore ,(ol-x y) ,n ,(ol-x z)) ,k)) (_ (ol-octet y i `(bDo (bStore 0 ,n ,(ol-x z)) ,k)))))
					(_ k)))

			# -- ref_new of r slots and b octets, to block l with the object and XS, or to m with YS

			(define-fn (ol-fail (m Nat) (ys (List Nat))) BTerm `(bJump ,(nat-inc m) ,(ol-args ys)))
			(define-fn (ol-made (l Nat) (p Nat) (o Nat) (xs (List Nat))) BTerm
				`(bJump ,(nat-inc l) (Cons ,p (Cons 2 (Cons ,o ,(ol-xs xs))))))
			# 0 is the size: 0 := the end; AT, which sets 4095 to the octets before the object's octet 0, if there is room
			(define-fn (ol-room (at BTerm) (m Nat) (ys (List Nat))) BTerm
				`(bLet 0 (bAdd 64 1 0) (bLet 4095 (bLtu 2 0) (bBranch 4095 ,(ol-fail m ys) ,at))))
			(define-fn (ol-place (l Nat) (xs (List Nat))) BTerm `(bLet 4095 (bAdd 64 1 4095) ,(ol-made l 0 4095 xs)))
			# r and b known, not both 0
			(define-fn (ol-new-of (r Nat) (b Nat) (l Nat) (xs (List Nat)) (m Nat) (ys (List Nat))) BTerm
				`(bLet 0 (bConst 64 ,(ol-8 (nat-add r (nat-shr (nat-add b 15) 3))))
					,(ol-room `(bLet 4095 (bConst 64 ,(ol-8 (nat-inc r))) ,(ol-place l xs)) m ys)))
			(define-fn (ol-new (r Nat) (b Nat) (l Nat) (xs (List Nat)) (m Nat) (ys (List Nat))) BTerm
				`(bLet 4095 (bLshr 32 ,r) (bLet 0 (bLshr 32 ,b) (bLet 4095 (bAdd 64 4095 0) (bLet 0 (bConst 64 0) (bLet 4095 (bEq 4095 0)
					(bBranch 4095
						(bLet 4095 (bAdd 64 ,r ,b) (bLet 4095 (bEq 4095 0)
							(bBranch 4095 ,(ol-made l 1 0 xs)
								(bLet 0 (bConst 64 15) (bLet 0 (bAdd 64 ,b 0) (bLet 0 (bLshr 3 0) (bLet 0 (bAdd 64 ,r 0) (bLet 0 (bShl 64 3 0)
									,(ol-room
										`(bLet 4095 (bConst 64 1) (bLet 4095 (bAdd 64 ,r 4095) (bLet 4095 (bShl 64 3 4095) ,(ol-place l xs))))
										m ys)))))))))
						,(ol-fail m ys))))))))
			# r and b are known, below 2^32 and not both 0
			(define-fn (ol-sized (r Nat) (b Nat)) Bool
				(bool-and (bool-and (nat-lt r #x100000000) (nat-lt b #x100000000)) (match r ('Z (match b ('Z 'False) (_ 'True))) (_ 'True))))
			(define-fn (ol-term (t OTerm) (e (List OBind))) BTerm
				(match t
					(('oLet x f k) (ol-let (ol-x x) f e (ol-term k `(Cons (kBind ,x ,(ol-result f)) ,e))))
					(('oDo g n) (ol-do g e (ol-term n e)))
					(('oBranch c u v) `(bBranch ,(ol-x c) ,(ol-term u e) ,(ol-term v e)))
					(('oJump l xs) `(bJump ,(nat-inc l) ,(ol-args xs)))
					(('oJumpInd y ys) `(bJumpInd ,(ol-x y) ,(ol-args ys)))
					(('oExit z) `(bExit ,(ol-x z)))
					(('oNew r b h as m bs)
						(match (ol-known r e)
							(('kNum i)
								(match (ol-known b e)
									(('kNum j) (if (ol-sized i j) (ol-new-of i j h as m bs) (ol-new (ol-x r) (ol-x b) h as m bs)))
									(_ (ol-new (ol-x r) (ol-x b) h as m bs))))
							(_ (ol-new (ol-x r) (ol-x b) h as m bs))))))
			(define-fn (ol-block (b OBlock)) BBlock
				(match b (('oBlock ts t) `(bBlock (Cons (bBv 64) (Cons (bBv 64) ,(ol-types ts))) ,(ol-term t (ol-params ts 1))))))
			(define-fn (ol-blocks (bs (List OBlock))) (List BBlock) (match bs ('Nil 'Nil) (('Cons b r) `(Cons ,(ol-block b) ,(ol-blocks r)))))
			# takes the arena, A octets of which only those used take memory; an empty one if there is none
			(define-fn (ol-start (a Nat)) BBlock
				`(bBlock Nil
					(bLet 0 (bConst 64 ,a) (bLet 1 (bMmap 0) (bLet 2 (bAdd 64 1 0) (bLet 0 (bLtu 2 1)
						(bBranch 0 (bLet 1 (bConst 64 0) (bJump 1 (Cons 1 (Cons 1 Nil)))) (bJump 1 (Cons 1 (Cons 2 Nil))))))))))

			# -- What it takes: no name 0 is set, no name that ref_new uses becomes 4095, nothing asks for a kind or a count, an op
			# with a value is in a let and one without in a do, and an access has 1 or 8 octets

			(define-fn (ol-octets (k Nat)) Bool (if (nat-eq k 1) 'True (nat-eq k 8)))
			(define-fn (ol-fits-let (f OOp)) Bool
				(match f
					(('oB g)
						(match g
							((or ('bWord _) ('bCode _ _) ('bStore _ _ _) ('bForget _ _)) 'False)
							(('bLoad _ k) (ol-octets k))
							(_ 'True)))
					((or ('oKind _) ('oSlots _) ('oOctets _) ('oSet _ _ _) ('oStore _ _ _ _)) 'False)
					(('oLoad k _ _) (ol-octets k))
					(_ 'True)))
			(define-fn (ol-fits-do (f OOp)) Bool
				(match f
					(('oB g) (match g (('bStore _ k _) (ol-octets k)) (('bForget _ _) 'True) (_ 'False)))
					(('oSet _ _ _) 'True)
					(('oStore k _ _ _) (ol-octets k))
					(_ 'False)))
			(define-fn (ol-below (xs (List Nat))) Bool (match xs ('Nil 'True) (('Cons x r) (if (nat-lt x 4093) (ol-below r) 'False))))
			(define-fn (ol-fits (t OTerm)) Bool
				(match t
					(('oLet x f k) (match x ('Z 'False) (_ (if (ol-fits-let f) (ol-fits k) 'False))))
					(('oDo g n) (if (ol-fits-do g) (ol-fits n) 'False))
					(('oBranch _ u v) (if (ol-fits u) (ol-fits v) 'False))
					((or ('oJump _ _) ('oJumpInd _ _) ('oExit _)) 'True)
					(('oNew r b _ xs _ ys) (bool-and (ol-below `(Cons ,r (Cons ,b ,xs))) (ol-below ys)))))
			(define-fn (ol-fits-all (bs (List OBlock))) Bool
				(match bs ('Nil 'True) (('Cons ('oBlock _ t) r) (if (ol-fits t) (ol-fits-all r) 'False))))
			# the program starts at block 0, which has no parameters; every block needs a word
			(define-fn (ol-starts (bs (List OBlock))) Bool
				(match bs
					('Nil 'False)
					(('Cons ('oBlock ts _) _) (match ts ('Nil (nat-lt (list-len bs) #xFFFFFFFFFFFFFFFF)) (('Cons _ _) 'False)))))
			(define-fn (ol-program-in (a Nat) (bs (List OBlock))) (Option (List BBlock))
				(if (bool-and (ol-starts bs) (ol-fits-all bs)) `(Some (Cons ,(ol-start a) ,(ol-blocks bs))) 'None))
			# for Linux, an arena of 2^40 octets
			(define-fn (ol-program (bs (List OBlock))) (Option (List BBlock)) (ol-program-in #x10000000000 bs)))))
