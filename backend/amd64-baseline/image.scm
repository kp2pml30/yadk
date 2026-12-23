# A program of the bottom subset to the octets of an ELF, with the head, the segments and the checks of
# `amd64-bootstrap`. Its stack is here the second bank of cells

(define-library (backend amd64-baseline image)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(backend amd64-bootstrap ins) (backend amd64-bootstrap image) (backend amd64-baseline select))
	(export sx-bl-image bl-image)
	(begin
		(define-sx sx-bl-image (sx-ab-image sx-bl-select)
			# the comparison F of `bLet x F` and a branch on x right after it; the condition that skips the first arm
			(define-type Fused (or ('fused Nat BTerm BTerm) 'apart))
			(define-fn (bl-fuse (x Nat) (f BOp) (k BTerm)) Fused
				(match k
					(('bBranch c u v)
						(if (nat-eq c x) (match f (('bEq _ _) `(fused #x85 ,u ,v)) (('bLtu _ _) `(fused #x83 ,u ,v)) (_ 'apart)) 'apart))
					(_ 'apart)))
			# the test IS, a jump on condition J over the first arm CU, both arms
			(define-fn (bl-fork (is (List Ins)) (ls Labels) (j Nat) (cu (List Nat)) (cv (List Nat))) (List Nat)
				(ab-puts is ls (ab-puts `(Cons (iRaw (Cons #x0F (Cons ,j Nil))) (Cons (iQuad ,(list-len cu)) Nil)) ls (list-append cu cv))))
			# the code of T, which ends at the address P; its length depends on neither P nor the labels
			(define-fn (bl-code (t BTerm) (s Regs) (ls Labels) (p Nat)) (List Nat)
				(match t
					(('bLet x f k)
						(match (bl-fuse x f k)
							(('fused j u v)
								(let* ((cv (bl-code v (bl-set s x '(pConst 0)) ls p)) (cu (bl-code u (bl-set s x '(pConst 1)) ls (nat-sub p (list-len cv)))))
									(bl-fork (bl-test s f) ls j cu cv)))
							('apart (ab-puts (bl-op s f) ls (bl-code k (bl-after s x f) ls p)))))
					(('bDo g m) (ab-puts (bl-op s g) ls (bl-code m s ls p)))
					(('bBranch c a b)
						(let* ((cb (bl-code b s ls p)) (ca (bl-code a s ls (nat-sub p (list-len cb))))) (bl-fork (bl-test s `(bWord ,c)) ls #x84 ca cb)))
					(_ (ab-puts (bl-end s t ls p) ls 'Nil))))
			# the blocks BS from number l on, and the addresses of all blocks and of their end
			(define-fn (bl-blocks (bs (List BBlock)) (l Nat) (ls Labels)) (List Nat)
				(match bs
					('Nil 'Nil)
					(('Cons ('bBlock ts t) r)
						(let ((m (nat-inc l))) (list-append (bl-code t (bl-enter ts) ls (bl-address (ab-quad-at ls m))) (bl-blocks r m ls))))))
			(define-fn (bl-lay (bs (List BBlock)) (l Nat) (p Nat) (ls Labels)) Laid
				(let ((here (ab-label ls l (ab-quad p))))
					(match bs
						('Nil `(laid ,p ,here))
						(('Cons ('bBlock ts t) r) (bl-lay r (nat-inc l) (nat-add p (list-len (bl-code t (bl-enter ts) 'noLabel p))) here)))))
			# `None` as `ab-image`
			(define-fn (bl-image (bs (List BBlock))) (Option (List Nat))
				(match (bool-and (ab-start bs) (ab-fits-all bs (list-len bs)))
					('False 'None)
					('True
						(match (bl-lay bs 0 #x4000BA 'noLabel)
							(('laid p ls)
								(if (nat-lt p #x10000000) `(Some ,(ab-head (ab-quad (nat-subb p #x400000 'False)) (bl-blocks bs 0 ls))) 'None)))))))))
