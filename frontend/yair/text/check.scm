# The types of a program (docs/spec/yair/core.yamd, Y1.5). It only refuses, and what it refuses has a place where the machine has
# no step (means.mm0) or that the lowering or the backend does not take. No theorem says that; yc_correct
# (bootstrap/yair-compiler/correct.mm0) says that what was compiled is what this takes

(define-library (frontend yair text check)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(model yair object syntax) (frontend yair text bottom) (frontend yair text program))
	(export sx-yair-check yk-program)
	(begin
		(define-sx sx-yair-check (sx-yair-program)
			# the first block has parameters or is not there; more than 4095 names, or 4092 next to objects; a width that is not 1 to
			# 64, an access that is not of 1 or 8 octets, a constant that does not fit its width; a zext to fewer bits, a trunc to
			# more or a sext to other than 64; an operand of another type; arguments that are not those of the block; a `let` of an op without a value, an op alone
			# that has one; an op of `code_ptr` next to objects; an op that is not there yet; a constant above 2^61 - 3 as the index of
			# a slot
			(define-type YkWhy
				(or 'ykStart 'ykNames 'ykWidth 'ykOctets 'ykConst 'ykResize 'ykType 'ykArgs 'ykNoValue 'ykUnused 'ykCodePtr 'ykLater
					'ykIndex))
			# the place is a block, an item in it, then for a `branch` an arm and an item in that, and so on, each counted from 0. A block
			# alone is its parameters, no place the whole program
			(define-type YkRes (or 'ykOk ('ykNo YkWhy (List Nat))))
			(define-fn (yk-here (w YkWhy)) YkRes `(ykNo ,w (Cons 0 Nil)))
			# R of the item, or block, behind this one
			(define-fn (yk-next (r YkRes)) YkRes (match r (('ykNo w ('Cons n p)) `(ykNo ,w (Cons ,(nat-inc n) ,p))) (_ r)))

			# the bits of a word: an address, a count, an index
			(define-fn (yk-word) Nat 64)
			(define-fn (yk-wide (n Nat)) Bool (bool-and (nat-lt 0 n) (nat-lt n 65)))
			(define-fn (yk-types (ts (List OTy))) Bool
				(match ts
					('Nil 'True)
					(('Cons t r)
						(match t
							(('oBv n) (if (yk-wide n) (yk-types r) 'False))
							(('oCodeOf s) (if (yk-types s) (yk-types r) 'False))
							('oAny (yk-types r))))))
			(define-fn (yk-same (ts (List OTy)) (us (List OTy))) Bool
				(match ts
					('Nil (match us ('Nil 'True) (_ 'False)))
					(('Cons t r)
						(match t
							(('oBv n) (match us (('Cons ('oBv m) v) (if (nat-eq n m) (yk-same r v) 'False)) (_ 'False)))
							(('oCodeOf s) (match us (('Cons ('oCodeOf u) w) (if (yk-same s u) (yk-same r w) 'False)) (_ 'False)))
							('oAny (match us (('Cons 'oAny q) (yk-same r q)) (_ 'False)))))))
			(define-fn (yk-high (ts (List BTy))) (List OTy)
				(match ts
					('Nil 'Nil)
					(('Cons t r)
						(match t
							(('bBv n) `(Cons (oBv ,n) ,(yk-high r)))
							(('bCodeOf s) `(Cons (oCodeOf ,(yk-high s)) ,(yk-high r)))))))

			# the width of X, 0 for a `code` value and an `any`
			(define-fn (yk-width (x Nat) (e (YMap OTy))) Nat (match (yr-at e x) (('Some ('oBv n)) n) (_ 0)))
			(define-fn (yk-is (n Nat) (x Nat) (e (YMap OTy))) Bool (nat-eq (yk-width x e) n))
			(define-fn (yk-words (xs (List Nat)) (e (YMap OTy))) Bool
				(match xs ('Nil 'True) (('Cons x r) (if (yk-is (yk-word) x e) (yk-words r e) 'False))))
			(define-fn (yk-any (x Nat) (e (YMap OTy))) Bool (match (yr-at e x) (('Some 'oAny) 'True) (_ 'False)))
			(define-fn (yk-pair (x Nat) (y Nat) (e (YMap OTy))) Bool
				(let ((n (yk-width x e))) (bool-and (nat-lt 0 n) (yk-is n y e))))
			# X is a word of 32 or 64 bits
			(define-fn (yk-full (x Nat) (e (YMap OTy))) Bool (if (yk-is 32 x e) 'True (yk-is 64 x e)))
			# XS as arguments for the types TS
			(define-fn (yk-args (xs (List Nat)) (ts (List OTy)) (e (YMap OTy))) Bool
				(match xs
					('Nil (match ts ('Nil 'True) (_ 'False)))
					(('Cons x r)
						(match ts
							(('Cons t u) (match (yr-at e x) (('Some v) (if (yk-same `(Cons ,v Nil) `(Cons ,t Nil)) (yk-args r u e) 'False)) ('None 'False)))
							('Nil 'False)))))

			# an op gives a value of a type, gives none, or is refused
			(define-type YkOp (or ('ykIs OTy) 'ykNone ('ykBad YkWhy)))
			(define-fn (yk-gives (b Bool) (t OTy)) YkOp (if b `(ykIs ,t) '(ykBad ykType)))
			(define-fn (yk-does (b Bool)) YkOp (if b 'ykNone '(ykBad ykType)))
			(define-fn (yk-resize (n Nat) (b Bool)) YkOp
				(if (yk-wide n) (if b `(ykIs (oBv ,n)) '(ykBad ykResize)) '(ykBad ykWidth)))
			(define-fn (yk-octets (k Nat) (o YkOp)) YkOp (if (nat-eq k 1) o (if (nat-eq k 8) o '(ykBad ykOctets))))
			# O: the program has objects
			(define-fn (yk-bottom (f BOp) (e (YMap OTy)) (o Bool)) YkOp
				(match f
					(('bConst n c)
						(if (yk-wide n) (if (nat-lt c (nat-pow2 n)) `(ykIs (oBv ,n)) '(ykBad ykConst)) '(ykBad ykWidth)))
					# the reader gives oAddr
					(('bAddr _) '(ykBad ykType))
					((or ('bAdd _ y z) ('bSub _ y z) ('bMul _ y z) ('bDivu y z) ('bRemu y z)) (yk-gives (yk-pair y z e) `(oBv ,(yk-width y e))))
					((or ('bEq y z) ('bLtu y z)) (yk-gives (yk-pair y z e) '(oBv 1)))
					(('bZext n y) (let ((v (yk-width y e))) (if (nat-eq v 0) '(ykBad ykType) (yk-resize n (nat-le v n)))))
					(('bTrunc n y) (let ((w (yk-width y e))) (if (nat-eq w 0) '(ykBad ykType) (yk-resize n (nat-le n w)))))
					((or ('bShl _ _ y) ('bLshr _ y)) (let ((u (yk-width y e))) (yk-gives (nat-lt 0 u) `(oBv ,u))))
					((or ('bAnd y z) ('bOr y z) ('bXor y z) ('bShlBy _ y z) ('bLshrBy _ y z) ('bAshrBy _ y z) ('bDivs _ y z) ('bRems _ y z))
						(yk-gives (bool-and (yk-full y e) (yk-pair y z e)) `(oBv ,(yk-width y e))))
					(('bLts _ y z) (yk-gives (bool-and (yk-full y e) (yk-pair y z e)) '(oBv 1)))
					(('bAshr _ _ y) (yk-gives (yk-full y e) `(oBv ,(yk-width y e))))
					(('bSext n y) (if (nat-eq n 64) (yk-gives (yk-is 32 y e) '(oBv 64)) '(ykBad ykResize)))
					(('bWord y)
						(if o '(ykBad ykCodePtr) (match (yr-at e y) (('Some ('oCodeOf _)) `(ykIs (oBv ,(yk-word)))) (_ '(ykBad ykType)))))
					(('bCode s y)
						(let ((t (yk-high s)))
							(if o '(ykBad ykCodePtr) (if (yk-types t) (yk-gives (yk-is (yk-word) y e) `(oCodeOf ,t)) '(ykBad ykWidth)))))
					(('bLoad y k) (yk-octets k (yk-gives (yk-is (yk-word) y e) `(oBv ,(nat-mul 8 k)))))
					(('bStore y k z) (yk-octets k (yk-does (bool-and (yk-is (yk-word) y e) (yk-is (nat-mul 8 k) z e)))))
					(('bForget y z) (yk-does (yk-words `(Cons ,y (Cons ,z Nil)) e)))
					((or ('bRead x y z) ('bWrite x y z) ('bList x y z) ('bFdRead x y z) ('bFdWrite x y z))
						(yk-gives (yk-words `(Cons ,x (Cons ,y (Cons ,z Nil))) e) `(oBv ,(yk-word))))
					(('bAsk _ x y z w) (yk-gives (yk-words `(Cons ,x (Cons ,y (Cons ,z (Cons ,w Nil)))) e) `(oBv ,(yk-word))))
					(('bMmap y) (yk-gives (yk-is (yk-word) y e) `(oBv ,(yk-word))))))
			# FS has the names of the constants of which the lowering makes no offset of a slot: 8 (c + 2) is no word
			(define-fn (yk-far (x Nat) (f OOp) (fs (YMap Bool))) (YMap Bool)
				(match f
					(('oB g) (match g (('bConst _ c) (if (nat-lt c #x1ffffffffffffffe) fs (yr-put fs x 'True))) (_ fs)))
					(_ fs)))
			(define-fn (yk-slot (i Nat) (fs (YMap Bool)) (o YkOp)) YkOp (match (yr-at fs i) (('Some _) '(ykBad ykIndex)) ('None o)))
			(define-fn (yk-op (f OOp) (e (YMap OTy)) (fs (YMap Bool)) (bs (YMap (List OTy))) (o Bool)) YkOp
				(match f
					(('oB g) (yk-bottom g e o))
					(('oAddr l) (match (yr-at bs l) (('Some s) `(ykIs (oCodeOf ,s))) ('None '(ykBad ykType))))
					(('oToAny y) (match (yr-at e y) (('Some t) (match t (('oBv _) '(ykBad ykType)) (_ '(ykIs oAny)))) ('None '(ykBad ykType))))
					(('oCast s y) (if (yk-types s) (yk-gives (yk-any y e) `(oCodeOf ,s)) '(ykBad ykWidth)))
					(('oSame y z) (yk-gives (bool-and (yk-any y e) (yk-any z e)) '(oBv 1)))
					(('oGet y i) (yk-slot i fs (yk-gives (bool-and (yk-any y e) (yk-is (yk-word) i e)) 'oAny)))
					(('oSet y i z) (yk-slot i fs (yk-does (bool-and (yk-any y e) (bool-and (yk-is (yk-word) i e) (yk-any z e))))))
					(('oLoad k y i) (yk-octets k (yk-gives (bool-and (yk-any y e) (yk-is (yk-word) i e)) `(oBv ,(nat-mul 8 k)))))
					(('oStore k y i z)
						(yk-octets k (yk-does (bool-and (yk-any y e) (bool-and (yk-is (yk-word) i e) (yk-is (nat-mul 8 k) z e))))))
					('oEmpty '(ykIs oAny))
					((or ('oKind _) ('oSlots _) ('oOctets _)) '(ykBad ykLater))))

			# the arms of a `branch`
			(define-fn (yk-arms (a YkRes) (b YkRes)) YkRes
				(match a
					('ykOk (match b ('ykOk 'ykOk) (('ykNo w p) `(ykNo ,w (Cons 0 (Cons 1 ,p))))))
					(('ykNo v q) `(ykNo ,v (Cons 0 (Cons 0 ,q))))))
			# the names that a block can have
			(define-fn (yk-room (n Nat) (o Bool)) Bool (nat-lt n (if o 4093 4096)))
			# a jump to L with a value of each type of MORE, then XS
			(define-fn (yk-jump (l Nat) (more (List OTy)) (xs (List Nat)) (e (YMap OTy)) (bs (YMap (List OTy)))) YkRes
				(match (yr-at bs l)
					(('Some ts)
						(match more
							('Nil (if (yk-args xs ts e) 'ykOk (yk-here 'ykArgs)))
							(('Cons t _)
								(match ts
									(('Cons u r)
										(if (bool-and (yk-same `(Cons ,t Nil) `(Cons ,u Nil)) (yk-args xs r e)) 'ykOk (yk-here 'ykArgs)))
									('Nil (yk-here 'ykArgs))))))
					('None (yk-here 'ykType))))
			(define-fn (yk-body (t OTerm) (e (YMap OTy)) (fs (YMap Bool)) (bs (YMap (List OTy))) (o Bool)) YkRes
				(match t
					(('oLet x f k)
						(match (yk-op f e fs bs o)
							(('ykIs s) (if (yk-room x o) (yk-next (yk-body k (yr-put e x s) (yk-far x f fs) bs o)) (yk-here 'ykNames)))
							('ykNone (yk-here 'ykNoValue))
							(('ykBad w) (yk-here w))))
					(('oDo g m)
						(match (yk-op g e fs bs o)
							('ykNone (yk-next (yk-body m e fs bs o)))
							(('ykIs _) (yk-here 'ykUnused))
							(('ykBad v) (yk-here v))))
					(('oBranch c u v) (if (yk-is 1 c e) (yk-arms (yk-body u e fs bs o) (yk-body v e fs bs o)) (yk-here 'ykType)))
					(('oJump l xs) (yk-jump l 'Nil xs e bs))
					(('oJumpInd y ys)
						(match (yr-at e y) (('Some ('oCodeOf us)) (if (yk-args ys us e) 'ykOk (yk-here 'ykArgs))) (_ (yk-here 'ykType))))
					(('oExit z) (if (yk-is (yk-word) z e) 'ykOk (yk-here 'ykType)))
					(('oNew r b h as i cs)
						(if (yk-words `(Cons ,r (Cons ,b Nil)) e)
							(match (yk-jump h '(Cons oAny Nil) as e bs) ('ykOk (yk-jump i 'Nil cs e bs)) (('ykNo n p) `(ykNo ,n ,p)))
							(yk-here 'ykType)))))

			(define-fn (yk-scope (ts (List OTy)) (i Nat) (e (YMap OTy))) (YMap OTy)
				(match ts ('Nil e) (('Cons t r) (yk-scope r (nat-inc i) (yr-put e i t)))))
			(define-fn (yk-heads (p (List OBlock)) (l Nat) (bs (YMap (List OTy)))) (YMap (List OTy))
				(match p ('Nil bs) (('Cons ('oBlock ts _) r) (yk-heads r (nat-inc l) (yr-put bs l ts)))))
			(define-fn (yk-block (ts (List OTy)) (t OTerm) (bs (YMap (List OTy))) (o Bool)) YkRes
				(if (yk-types ts)
					(if (yk-room (list-len ts) o)
						(match (yk-body t (yk-scope ts 1 'yLeaf) 'yLeaf bs o) ('ykOk 'ykOk) (('ykNo w p) `(ykNo ,w (Cons 0 ,p))))
						(yk-here 'ykNames))
					(yk-here 'ykWidth)))
			(define-fn (yk-blocks (p (List OBlock)) (bs (YMap (List OTy))) (o Bool)) YkRes
				(match p
					('Nil 'ykOk)
					(('Cons ('oBlock ts t) r) (match (yk-block ts t bs o) ('ykOk (yk-next (yk-blocks r bs o))) (('ykNo w q) `(ykNo ,w ,q))))))
			(define-fn (yk-program (p (List OBlock))) YkRes
				(match p
					('Nil '(ykNo ykStart Nil))
					(('Cons ('oBlock ('Cons _ _) _) _) (yk-here 'ykStart))
					(_ (yk-blocks p (yk-heads p 0 'yLeaf) (match (yt-bottom p) (('Some _) 'False) ('None 'True)))))))))
