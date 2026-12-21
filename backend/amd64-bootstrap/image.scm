# A program of the bottom subset to the octets of an ELF. The blocks lie in their order from 0x4000BA on, after 10 octets
# that set rbx and rsp; 1 pass gives the address of every block, a second one the code. A second segment, all 0 at the
# start, holds 4096 cells and above them a stack of 4096 words, so names are below 4096

(define-library (backend amd64-bootstrap image)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(backend amd64-bootstrap ins) (backend amd64-bootstrap select))
	(export sx-ab-image ab-image)
	(begin
		(define-sx sx-ab-image (sx-ab-select)
			(define-type Out (or ('ok (List Nat)) 'err))
			# the address after the blocks and those of the blocks
			(define-type Laid (or ('laid Nat Labels)))
			# bodies to come after this one, with what is known there
			(define-type Todo (or 'todoNil ('todo BTerm St Nat Todo)))

			(define-fn (ab-size (t BTerm) (s St) (a Nat)) Nat
				(match t
					(('bLet x f k) (match (ab-op x f s a) (('sel is s1 a1) (nat-add (ab-len is) (ab-size k s1 a1)))))
					(('bDo g m) (match (ab-op 0 g s a) (('sel js s2 a2) (nat-add (ab-len js) (ab-size m s2 a2)))))
					(('bBranch c u v)
						(match (ab-test c s a)
							(('test ts _ su sv b) (nat-add (nat-add (ab-len ts) 6) (nat-add (ab-size u su b) (ab-size v sv b))))))
					(_ (ab-len (ab-end t s)))))
			(define-fn (ab-count (t BTerm)) Nat
				(match t
					(('bLet _ _ k) (nat-inc (ab-count k)))
					(('bDo _ m) (nat-inc (ab-count m)))
					(('bBranch _ u v) (nat-inc (nat-add (ab-count u) (ab-count v))))
					(_ 1)))
			(define-fn (ab-label (ls Labels) (l Nat) (q Quad)) Labels
				(match l
					('Z (match ls ('noLabel `(label ,q noLabel noLabel)) (('label _ a b) `(label ,q ,a ,b))))
					(('B0 m)
						(match ls
							('noLabel `(label (quad 0 0 0 0) ,(ab-label 'noLabel m q) noLabel))
							(('label u c d) `(label ,u ,(ab-label c m q) ,d))))
					(('B1 n)
						(match ls
							('noLabel `(label (quad 0 0 0 0) noLabel ,(ab-label 'noLabel n q)))
							(('label v e f) `(label ,v ,e ,(ab-label f n q)))))))
			# the blocks BS from number l and address p on
			(define-fn (ab-lay (bs (List BBlock)) (l Nat) (p Nat) (ls Labels)) Laid
				(match bs
					('Nil `(laid ,p ,ls))
					(('Cons ('bBlock _ t) r) (ab-lay r (nat-inc l) (nat-add p (ab-size t 'sCell 0)) (ab-label ls l (ab-quad p))))))
			# the code of T and then of TODO, n the number of their nodes, then END
			(define-fn (ab-code (n Nat) (t BTerm) (s St) (a Nat) (todo Todo) (ls Labels) (end (List Nat))) (List Nat)
				(match n
					('Z end)
					((or ('B0 _) ('B1 _))
						(match t
							(('bLet x f k) (match (ab-op x f s a) (('sel is s1 a1) (ab-puts is ls (ab-code (nat-pred n) k s1 a1 todo ls end)))))
							(('bDo g m) (match (ab-op 0 g s a) (('sel js s2 a2) (ab-puts js ls (ab-code (nat-pred n) m s2 a2 todo ls end)))))
							(('bBranch c u v)
								(match (ab-test c s a)
									(('test ts j su sv b)
										(ab-puts ts ls
											(ab-enc `(iJcc ,j ,(ab-size u su b)) ls (ab-code (nat-pred n) u su b `(todo ,v ,sv ,b ,todo) ls end))))))
							(_
								(match todo
									('todoNil (ab-puts (ab-end t s) ls end))
									(('todo w sw aw q) (ab-puts (ab-end t s) ls (ab-code (nat-pred n) w sw aw q ls end)))))))))
			(define-fn (ab-blocks (bs (List BBlock)) (ls Labels)) (List Nat)
				(match bs ('Nil 'Nil) (('Cons ('bBlock _ t) r) (ab-code (ab-count t) t 'sCell 0 'todoNil ls (ab-blocks r ls)))))

			# x in 4 octets and in 8, x below 256; Q in 8
			(define-fn (ab-4 (x Nat) (r (List Nat))) (List Nat) `(Cons ,x (Cons 0 (Cons 0 (Cons 0 ,r)))))
			(define-fn (ab-8 (x Nat) (r (List Nat))) (List Nat) (ab-4 x (ab-4 0 r)))
			(define-fn (ab-q8 (q Quad) (r (List Nat))) (List Nat) (ab-quad-put q (ab-4 0 r)))
			# a segment: flags, address, octets in the file, octets in memory
			(define-fn (ab-segment (g Nat) (p Quad) (f Quad) (m Quad) (r (List Nat))) (List Nat)
				(ab-4 1 (ab-4 g (ab-8 0 (ab-q8 p (ab-q8 p (ab-q8 f (ab-q8 m (ab-q8 '(quad 0 16 0 0) r)))))))))
			# the file up to the blocks, N octets in all
			(define-fn (ab-head (n Quad) (r (List Nat))) (List Nat)
				`(Cons #x7F (Cons #x45 (Cons #x4C (Cons #x46 (Cons 2 (Cons 1 (Cons 1 (Cons 0 ,(ab-8 0
					`(Cons 2 (Cons 0 (Cons 62 (Cons 0 ,(ab-4 1 (ab-q8 '(quad #xB0 0 64 0) (ab-8 64 (ab-8 0 (ab-4 0
					`(Cons 64 (Cons 0 (Cons 56 (Cons 0 (Cons 2 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0 (Cons 0
					,(ab-segment 5 '(quad 0 0 64 0) n n
					(ab-segment 6 '(quad 0 0 0 16) '(quad 0 0 0 0) '(quad 0 0 1 0)
					# MOV ebx, 0x10000080; MOV esp, 0x10010000
					`(Cons #xBB (Cons #x80 (Cons 0 (Cons 0 (Cons 16 (Cons #xBC (Cons 0 (Cons 0 (Cons 1 (Cons 16 ,r)))))))))))))))))))))))))))))))))))))))))))
			# `err`: the code would reach the second segment
			(define-fn (ab-image (bs (List BBlock))) Out
				(match (ab-lay bs 0 #x4000BA 'noLabel)
					(('laid p ls)
						(if (nat-lt p #x10000000) `(ok ,(ab-head (ab-quad (nat-subb p #x400000 'False)) (ab-blocks bs ls))) 'err)))))))
