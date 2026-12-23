# The types of a program (docs/spec/yair/core.yamd, Y1.5). It only refuses, and what it refuses has a place where the machine has
# no step (model/yair/bottom/machine.mm0) or that the backend does not take. No theorem says that; yc_correct
# (bootstrap/yair-compiler/correct.mm0) says that what was compiled is what this takes

(define-library (frontend yair text check)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(frontend yair text program))
	(export sx-yair-check yk-program)
	(begin
		(define-sx sx-yair-check (sx-yair-program)
			# the first block has parameters or is not there; more than 4095 names; a width that is not 1 to 64, an access that is not
			# of 1 or 8 octets, a constant that does not fit its width; a zext to fewer bits or a trunc to more; an operand of another
			# type; arguments that are not those of the block; a `let` of an op without a value, an op alone that has one
			(define-type YkWhy
				(or 'ykStart 'ykNames 'ykWidth 'ykOctets 'ykConst 'ykResize 'ykType 'ykArgs 'ykNoValue 'ykUnused))
			# the place is a block, an item in it, then for a `branch` an arm and an item in that, and so on, each counted from 0. A block
			# alone is its parameters, no place the whole program
			(define-type YkRes (or 'ykOk ('ykNo YkWhy (List Nat))))
			(define-fn (yk-here (w YkWhy)) YkRes `(ykNo ,w (Cons 0 Nil)))
			# R of the item, or block, behind this one
			(define-fn (yk-next (r YkRes)) YkRes (match r (('ykNo w ('Cons n p)) `(ykNo ,w (Cons ,(nat-inc n) ,p))) (_ r)))

			(define-fn (yk-wide (n Nat)) Bool (bool-and (nat-lt 0 n) (nat-lt n 65)))
			(define-fn (yk-types (ts (List BTy))) Bool
				(match ts
					('Nil 'True)
					(('Cons t r)
						(match t (('bBv n) (if (yk-wide n) (yk-types r) 'False)) (('bCodeOf s) (if (yk-types s) (yk-types r) 'False))))))
			(define-fn (yk-same (ts (List BTy)) (us (List BTy))) Bool
				(match ts
					('Nil (match us ('Nil 'True) (_ 'False)))
					(('Cons t r)
						(match t
							(('bBv n) (match us (('Cons ('bBv m) v) (if (nat-eq n m) (yk-same r v) 'False)) (_ 'False)))
							(('bCodeOf s) (match us (('Cons ('bCodeOf u) w) (if (yk-same s u) (yk-same r w) 'False)) (_ 'False)))))))

			# the width of X, 0 for a code value
			(define-fn (yk-width (x Nat) (e (YMap BTy))) Nat (match (yr-at e x) (('Some ('bBv n)) n) (_ 0)))
			(define-fn (yk-is (n Nat) (x Nat) (e (YMap BTy))) Bool (nat-eq (yk-width x e) n))
			(define-fn (yk-pair (x Nat) (y Nat) (e (YMap BTy))) Bool
				(let ((n (yk-width x e))) (bool-and (nat-lt 0 n) (yk-is n y e))))
			# XS as arguments for the types TS
			(define-fn (yk-args (xs (List Nat)) (ts (List BTy)) (e (YMap BTy))) Bool
				(match xs
					('Nil (match ts ('Nil 'True) (_ 'False)))
					(('Cons x r)
						(match ts
							(('Cons t u) (match (yr-at e x) (('Some v) (if (yk-same `(Cons ,v Nil) `(Cons ,t Nil)) (yk-args r u e) 'False)) ('None 'False)))
							('Nil 'False)))))

			# an op gives a value of a type, gives none, or is refused
			(define-type YkOp (or ('ykIs BTy) 'ykNone ('ykBad YkWhy)))
			(define-fn (yk-gives (b Bool) (t BTy)) YkOp (if b `(ykIs ,t) '(ykBad ykType)))
			(define-fn (yk-resize (n Nat) (b Bool)) YkOp
				(if (yk-wide n) (if b `(ykIs (bBv ,n)) '(ykBad ykResize)) '(ykBad ykWidth)))
			(define-fn (yk-octets (k Nat) (o YkOp)) YkOp (if (nat-eq k 1) o (if (nat-eq k 8) o '(ykBad ykOctets))))
			(define-fn (yk-op (f BOp) (e (YMap BTy)) (bs (YMap (List BTy)))) YkOp
				(match f
					(('bConst n c)
						(if (yk-wide n) (if (nat-lt c (nat-pow2 n)) `(ykIs (bBv ,n)) '(ykBad ykConst)) '(ykBad ykWidth)))
					(('bAddr l) (match (yr-at bs l) (('Some s) `(ykIs (bCodeOf ,s))) ('None '(ykBad ykType))))
					((or ('bAdd _ y z) ('bSub _ y z)) (yk-gives (yk-pair y z e) `(bBv ,(yk-width y e))))
					((or ('bEq y z) ('bLtu y z)) (yk-gives (yk-pair y z e) '(bBv 1)))
					(('bZext n y) (let ((v (yk-width y e))) (if (nat-eq v 0) '(ykBad ykType) (yk-resize n (nat-le v n)))))
					(('bTrunc n y) (let ((w (yk-width y e))) (if (nat-eq w 0) '(ykBad ykType) (yk-resize n (nat-le n w)))))
					((or ('bShl _ _ y) ('bLshr _ y)) (let ((u (yk-width y e))) (yk-gives (nat-lt 0 u) `(bBv ,u))))
					(('bWord y) (match (yr-at e y) (('Some ('bCodeOf _)) '(ykIs (bBv 64))) (_ '(ykBad ykType))))
					(('bCode s y) (if (yk-types s) (yk-gives (yk-is 64 y e) `(bCodeOf ,s)) '(ykBad ykWidth)))
					(('bLoad y k) (yk-octets k (yk-gives (yk-is 64 y e) `(bBv ,(nat-mul 8 k)))))
					(('bStore y k z)
						(yk-octets k (if (bool-and (yk-is 64 y e) (yk-is (nat-mul 8 k) z e)) 'ykNone '(ykBad ykType))))
					(('bForget y z) (if (bool-and (yk-is 64 y e) (yk-is 64 z e)) 'ykNone '(ykBad ykType)))
					((or ('bRead x y z) ('bWrite x y z))
						(yk-gives (bool-and (yk-is 64 x e) (bool-and (yk-is 64 y e) (yk-is 64 z e))) '(bBv 64)))
					(('bMmap y) (yk-gives (yk-is 64 y e) '(bBv 64)))))

			# the arms of a `branch`
			(define-fn (yk-arms (a YkRes) (b YkRes)) YkRes
				(match a
					('ykOk (match b ('ykOk 'ykOk) (('ykNo w p) `(ykNo ,w (Cons 0 (Cons 1 ,p))))))
					(('ykNo v q) `(ykNo ,v (Cons 0 (Cons 0 ,q))))))
			(define-fn (yk-body (t BTerm) (e (YMap BTy)) (bs (YMap (List BTy)))) YkRes
				(match t
					(('bLet x f k)
						(match (yk-op f e bs)
							(('ykIs s) (if (nat-lt x 4096) (yk-next (yk-body k (yr-put e x s) bs)) (yk-here 'ykNames)))
							('ykNone (yk-here 'ykNoValue))
							(('ykBad w) (yk-here w))))
					(('bDo g m)
						(match (yk-op g e bs)
							('ykNone (yk-next (yk-body m e bs)))
							(('ykIs _) (yk-here 'ykUnused))
							(('ykBad v) (yk-here v))))
					(('bBranch c u v) (if (yk-is 1 c e) (yk-arms (yk-body u e bs) (yk-body v e bs)) (yk-here 'ykType)))
					(('bJump l xs)
						(match (yr-at bs l) (('Some ts) (if (yk-args xs ts e) 'ykOk (yk-here 'ykArgs))) ('None (yk-here 'ykType))))
					(('bJumpInd y ys)
						(match (yr-at e y) (('Some ('bCodeOf us)) (if (yk-args ys us e) 'ykOk (yk-here 'ykArgs))) (_ (yk-here 'ykType))))
					(('bExit z) (if (yk-is 64 z e) 'ykOk (yk-here 'ykType)))))

			(define-fn (yk-scope (ts (List BTy)) (i Nat) (e (YMap BTy))) (YMap BTy)
				(match ts ('Nil e) (('Cons t r) (yk-scope r (nat-inc i) (yr-put e i t)))))
			(define-fn (yk-heads (p (List BBlock)) (l Nat) (bs (YMap (List BTy)))) (YMap (List BTy))
				(match p ('Nil bs) (('Cons ('bBlock ts _) r) (yk-heads r (nat-inc l) (yr-put bs l ts)))))
			(define-fn (yk-block (ts (List BTy)) (t BTerm) (bs (YMap (List BTy)))) YkRes
				(if (yk-types ts)
					(if (nat-lt (list-len ts) 4096)
						(match (yk-body t (yk-scope ts 1 'yLeaf) bs) ('ykOk 'ykOk) (('ykNo w p) `(ykNo ,w (Cons 0 ,p))))
						(yk-here 'ykNames))
					(yk-here 'ykWidth)))
			(define-fn (yk-blocks (p (List BBlock)) (bs (YMap (List BTy)))) YkRes
				(match p
					('Nil 'ykOk)
					(('Cons ('bBlock ts t) r) (match (yk-block ts t bs) ('ykOk (yk-next (yk-blocks r bs))) (('ykNo w q) `(ykNo ,w ,q))))))
			(define-fn (yk-program (p (List BBlock))) YkRes
				(match p
					('Nil '(ykNo ykStart Nil))
					(('Cons ('bBlock ('Cons _ _) _) _) (yk-here 'ykStart))
					(_ (yk-blocks p (yk-heads p 0 'yLeaf))))))))
