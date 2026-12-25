# A program of the bottom subset to the octets of an ELF, with the head, the segments and the checks of
# `amd64-bootstrap`. Its stack is here the second bank of cells

(define-library (backend amd64-baseline image)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(backend amd64-bootstrap ins) (backend amd64-bootstrap image) (backend amd64-baseline select))
	(export sx-bl-image bl-image)
	(begin
		(define-sx sx-bl-image (sx-ab-image sx-bl-select)
			# the condition that skips the first arm of K, if it is a branch on x and F compares; else 0
			(define-fn (bl-fuse (x Nat) (f BOp) (k BTerm)) Nat
				(match k (('bBranch c _ _) (if (nat-eq c x) (match f (('bEq _ _) #x85) (('bLtu _ _) #x83) (_ 0)) 0)) (_ 0)))

			# -- The lengths of the code of a body, which the addresses do not change: in all, then of each arm of its branch

			(define-type Sizes (or ('whole Nat) ('fork Nat Sizes Sizes)))
			(define-fn (bl-total (z Sizes)) Nat (match z ((or ('whole n) ('fork n _ _)) n)))
			(define-fn (bl-len (is (List Ins))) Nat (list-len (ab-puts is 'noLabel 'Nil)))
			(define-fn (bl-more (is (List Ins)) (z Sizes)) Sizes
				(let ((m (bl-len is))) (match z (('whole n) `(whole ,(nat-add m n))) (('fork n a b) `(fork ,(nat-add m n) ,a ,b)))))
			# after the test IS, 6 octets for the jump
			(define-fn (bl-both (is (List Ins)) (a Sizes) (b Sizes)) Sizes
				`(fork ,(nat-add (bl-len is) (nat-add 6 (nat-add (bl-total a) (bl-total b)))) ,a ,b))
			(define-fn (bl-sizes (t BTerm) (s Regs)) Sizes
				(match t
					(('bLet x f k)
						(match (bl-fuse x f k)
							('Z (bl-more (bl-op s f) (bl-sizes k (bl-after s x f))))
							(_
								(match k
									(('bBranch _ u v) (bl-both (bl-test s f) (bl-sizes u (bl-set s x '(pConst 1))) (bl-sizes v (bl-set s x '(pConst 0)))))
									(_ '(whole 0))))))
					(('bDo g m) (bl-more (bl-op s g) (bl-sizes m s)))
					(('bBranch c a b) (bl-both (bl-test s `(bWord ,c)) (bl-sizes a s) (bl-sizes b s)))
					(_ `(whole ,(bl-len (bl-end s t 'noLabel 0))))))

			# -- The code

			# the test IS, a jump on condition J over the N octets of the first arm CU, both arms
			(define-fn (bl-fork (is (List Ins)) (ls Labels) (j Nat) (n Nat) (cu (List Nat)) (cv (List Nat))) (List Nat)
				(ab-puts is ls (ab-puts `(Cons (iRaw (Cons #x0F (Cons ,j Nil))) (Cons (iQuad ,n) Nil)) ls (list-append cu cv))))
			# the code of T, which ends at the address P; Z are its sizes, those of the arms at least
			(define-fn (bl-code (t BTerm) (s Regs) (z Sizes) (ls Labels) (p Nat)) (List Nat)
				(match t
					(('bLet x f k)
						(match (bl-fuse x f k)
							('Z (ab-puts (bl-op s f) ls (bl-code k (bl-after s x f) z ls p)))
							(j
								(match k
									(('bBranch _ u v)
										(match z
											(('fork _ y w)
												(bl-fork (bl-test s f) ls j (bl-total y) (bl-code u (bl-set s x '(pConst 1)) y ls (nat-sub p (bl-total w)))
													(bl-code v (bl-set s x '(pConst 0)) w ls p)))
											(_ 'Nil)))
									(_ 'Nil)))))
					(('bDo g m) (ab-puts (bl-op s g) ls (bl-code m s z ls p)))
					(('bBranch c a b)
						(match z
							(('fork _ y w)
								(bl-fork (bl-test s `(bWord ,c)) ls #x84 (bl-total y) (bl-code a s y ls (nat-sub p (bl-total w))) (bl-code b s w ls p)))
							(_ 'Nil)))
					(_ (ab-puts (bl-end s t ls p) ls 'Nil))))

			# -- The program

			(define-fn (bl-all-sizes (bs (List BBlock))) (List Sizes)
				(match bs ('Nil 'Nil) (('Cons ('bBlock ts t) r) `(Cons ,(bl-sizes t (bl-enter ts)) ,(bl-all-sizes r)))))
			# the addresses of blocks of the sizes ZS from number l on, the first at P, and of their end
			(define-fn (bl-lay (zs (List Sizes)) (l Nat) (p Nat) (ls Labels)) Laid
				(match zs
					('Nil `(laid ,p ,ls))
					(('Cons z r) (bl-lay r (nat-inc l) (nat-add p (bl-total z)) (ab-label ls l (ab-quad p))))))
			(define-fn (bl-blocks (bs (List BBlock)) (zs (List Sizes)) (ls Labels) (p Nat)) (List Nat)
				(match bs
					('Nil 'Nil)
					(('Cons ('bBlock ts t) r)
						(match zs
							('Nil 'Nil)
							(('Cons z y) (let ((q (nat-add p (bl-total z)))) (list-append (bl-code t (bl-enter ts) z ls q) (bl-blocks r y ls q))))))))
			# `None` as `ab-image`
			(define-fn (bl-image (bs (List BBlock))) (Option (List Nat))
				(match (bool-and (ab-start bs) (ab-fits-all bs (list-len bs)))
					('False 'None)
					('True
						(let ((zs (bl-all-sizes bs)))
							(match (bl-lay zs 0 #x4000BA 'noLabel)
								(('laid p ls)
									(if (nat-lt p (ab-code-end))
										`(Some ,(ab-head (ab-quad (nat-subb p #x400000 'False)) (bl-blocks bs zs ls #x4000BA)))
										'None))))))))))
