# A program of the bottom subset to the octets of an ELF. The blocks lie in their order from 0x4000BA on, after 10 octets
# that set rbx and rsp; 1 pass gives the address of every block, a second one the code. The segment of the cells, all 0 at
# the start and below the code, holds 4096 cells and above them a stack of 4096 words, so names are below 4096

(define-library (backend amd64-bootstrap image)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(backend amd64-bootstrap ins) (backend amd64-bootstrap select))
	(export sx-ab-image ab-image)
	(begin
		(define-sx sx-ab-image (sx-ab-select)
			# the address after the blocks and those of the blocks
			(define-type Laid (or ('laid Nat Labels)))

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
			# the code of T, whose length the labels do not change
			(define-fn (ab-code (t BTerm) (ls Labels)) (List Nat)
				(match t
					(('bLet x f k) (ab-puts (ab-op x f) ls (ab-code k ls)))
					(('bDo g m) (ab-puts (ab-op 0 g) ls (ab-code m ls)))
					(('bBranch c u v) (let ((cu (ab-code u ls))) (ab-puts (ab-branch c (list-len cu)) ls (list-append cu (ab-code v ls)))))
					(_ (ab-puts (ab-end t) ls 'Nil))))
			(define-fn (ab-blocks (bs (List BBlock)) (ls Labels)) (List Nat)
				(match bs ('Nil 'Nil) (('Cons ('bBlock _ t) r) (list-append (ab-code t ls) (ab-blocks r ls)))))
			# the blocks BS from number l and address p on, each as long as its code without labels
			(define-fn (ab-lay (bs (List BBlock)) (l Nat) (p Nat) (ls Labels)) Laid
				(match bs
					('Nil `(laid ,p ,ls))
					(('Cons ('bBlock _ t) r)
						(ab-lay r (nat-inc l) (nat-add p (list-len (ab-code t 'noLabel))) (ab-label ls l (ab-quad p))))))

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
					,(ab-segment 6 (ab-quad (ab-cells)) '(quad 0 0 0 0) '(quad 0 0 1 0)
					(ab-segment 5 '(quad 0 0 64 0) n n
					# MOV ebx, the cells; MOV esp, their end
					`(Cons #xBB ,(ab-quad-put (ab-quad (ab-cells)) `(Cons #xBC ,(ab-quad-put (ab-quad (nat-add (ab-cells) #x10000)) r)))))))))))))))))))))))))))))))))))))
			# -- What the layout needs: every name below 4096, the positions of arguments too, so the cells take at most 4096 words
			# of their segment. An op has at most 1 word on the stack; a jump pushes its arguments, then its target once
			# they are popped, an indirect one its target below them, so at most 4096 words. A block is 1 of the N, a constant
			# fits 64 bits. A width is 1 to 64 and that of the model: of the operands for the ops that name it, which a block knows
			# from its parameters at 1, 2, .. and its lets; a load or a store is of 1 or 8 octets

			(define-fn (ab-name (x Nat)) Bool (nat-lt x 4096))
			(define-fn (ab-names (xs (List Nat))) Bool (match xs ('Nil 'True) (('Cons x r) (if (ab-name x) (ab-names r) 'False))))
			(define-fn (ab-args (xs (List Nat))) Bool (bool-and (ab-names xs) (nat-lt (list-len xs) 4096)))
			# the width of each name in scope, the latest first; 0 for a code value
			(define-type Bind (or ('bind Nat Nat)))
			(define-fn (ab-width (e (List Bind)) (y Nat)) Nat
				(match e ('Nil 0) (('Cons ('bind x w) r) (if (nat-eq x y) w (ab-width r y)))))
			(define-fn (ab-params (ts (List BTy)) (i Nat)) (List Bind)
				(match ts
					('Nil 'Nil)
					(('Cons t r) `(Cons (bind ,i ,(match t (('bBv w) w) (('bCodeOf _) 0))) ,(ab-params r (nat-inc i))))))
			(define-fn (ab-ty (f BOp) (e (List Bind))) Nat
				(match f
					((or ('bConst n _) ('bAdd n _ _) ('bSub n _ _) ('bZext n _) ('bTrunc n _) ('bShl n _ _) ('bMul n _ _)
						('bShlBy n _ _) ('bLshrBy n _ _) ('bAshrBy n _ _) ('bAshr n _ _) ('bSext n _) ('bDivs n _ _) ('bRems n _ _)) n)
					((or ('bEq _ _) ('bLtu _ _) ('bLts _ _ _)) 1)
					((or ('bLshr _ y) ('bDivu y _) ('bRemu y _) ('bAnd y _) ('bOr y _) ('bXor y _)) (ab-width e y))
					(('bLoad _ k) (nat-mul 8 k))
					((or ('bWord _) ('bRead _ _ _) ('bWrite _ _ _) ('bMmap _) ('bFdRead _ _ _) ('bFdWrite _ _ _) ('bAsk _ _ _ _ _) ('bList _ _ _)) 64)
					((or ('bAddr _) ('bCode _ _) ('bStore _ _ _) ('bForget _ _)) 0)))
			(define-fn (ab-wide (n Nat)) Bool (bool-and (nat-lt 0 n) (nat-lt n 65)))
			(define-fn (ab-as (n Nat) (e (List Bind)) (y Nat)) Bool (bool-and (ab-wide n) (nat-eq n (ab-width e y))))
			(define-fn (ab-octets (k Nat)) Bool (if (nat-eq k 1) 'True (nat-eq k 8)))
			(define-fn (ab-fits-op (f BOp) (n Nat) (e (List Bind))) Bool
				(match f
					(('bConst w c) (bool-and (ab-wide w) (nat-lt c (nat-pow2 64))))
					(('bAddr l) (nat-lt l n))
					((or ('bAdd w y z) ('bSub w y z) ('bMul w y z)) (bool-and (ab-as w e y) (bool-and (ab-name y) (ab-name z))))
					((or ('bShlBy w y z) ('bLshrBy w y z) ('bAshrBy w y z) ('bLts w y z) ('bDivs w y z) ('bRems w y z))
						(bool-and (ab-as w e y) (bool-and (ab-name y) (ab-name z))))
					((or ('bEq y z) ('bLtu y z) ('bDivu y z) ('bRemu y z) ('bAnd y z) ('bOr y z) ('bXor y z)) (bool-and (ab-name y) (ab-name z)))
					(('bStore y k z) (bool-and (ab-octets k) (bool-and (ab-name y) (ab-name z))))
					((or ('bShl w _ y) ('bAshr w _ y)) (bool-and (ab-as w e y) (ab-name y)))
					((or ('bZext w y) ('bTrunc w y) ('bSext w y)) (bool-and (ab-wide w) (ab-name y)))
					(('bLoad y k) (bool-and (ab-octets k) (ab-name y)))
					((or ('bLshr _ y) ('bWord y) ('bCode _ y) ('bMmap y)) (ab-name y))
					((or ('bRead y z w) ('bWrite y z w) ('bList y z w)) (bool-and (ab-name y) (bool-and (ab-name z) (ab-name w))))
					# PUSH takes a constant below 2^31 as it is
					(('bAsk c x y z w)
						(bool-and (nat-lt c #x80000000) (bool-and (ab-name x) (bool-and (ab-name y) (bool-and (ab-name z) (ab-name w))))))
					(('bForget _ _) 'True)
					# those of WASIp1
					((or ('bFdRead _ _ _) ('bFdWrite _ _ _)) 'False)))
			(define-fn (ab-fits (t BTerm) (n Nat) (e (List Bind))) Bool
				(match t
					(('bLet x f k) (if (bool-and (ab-name x) (ab-fits-op f n e)) (ab-fits k n `(Cons (bind ,x ,(ab-ty f e)) ,e)) 'False))
					(('bDo g m) (if (ab-fits-op g n e) (ab-fits m n e) 'False))
					(('bBranch c u v) (if (ab-name c) (if (ab-fits u n e) (ab-fits v n e) 'False) 'False))
					(('bJump l xs) (bool-and (nat-lt l n) (ab-args xs)))
					(('bJumpInd v ys) (bool-and (ab-name v) (ab-args ys)))
					(('bExit c) (ab-name c))))
			(define-fn (ab-fits-all (bs (List BBlock)) (n Nat)) Bool
				(match bs ('Nil 'True) (('Cons ('bBlock y t) r) (if (ab-fits t n (ab-params y 1)) (ab-fits-all r n) 'False))))
			# the program starts at block 0, which has no parameters
			(define-fn (ab-start (bs (List BBlock))) Bool
				(match bs ('Nil 'False) (('Cons ('bBlock y _) _) (match y ('Nil 'True) (('Cons _ _) 'False)))))
			# `None`: a program with no start, that does not fit the layout, or whose code would reach `ab-code-end`
			(define-fn (ab-image (bs (List BBlock))) (Option (List Nat))
				(match (bool-and (ab-start bs) (ab-fits-all bs (list-len bs)))
					('False 'None)
					('True
						(match (ab-lay bs 0 #x4000BA 'noLabel)
							(('laid p ls)
								(if (nat-lt p (ab-code-end)) `(Some ,(ab-head (ab-quad (nat-subb p #x400000 'False)) (ab-blocks bs ls))) 'None)))))))))
