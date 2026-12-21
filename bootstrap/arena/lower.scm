# YAIR with the dialect `sx` to plain YAIR 0, for programs that end before memory does: trees go to an arena that only
# grows. A reference is the number of a cell, which holds the tag; the fields are in the cells after it. A tree without
# fields is its tag: cell t holds t for every tag. Closed trees are laid out before the run. Every block but `lAbort` has 2
# parameters more, first the end of the arena hp, then the top of the stack sp, which grows down towards it. The backend's limits are
# met here: a block of too many values is cut in 2, and so is one that goes on branching after a branch is taken

(define-library (bootstrap arena lower)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (model yair sx)
		(bootstrap arena mem))
	(export sx-ar-lower ar-lower)
	(begin
		(define-sx sx-ar-lower (sx-ar-mem)
			# the value of an index: its level and type in the lowered block
			(define-type Slot (or ('slot Nat DTy)))
			# a place in a lowered block: the number of values, the levels of hp and sp, and the source's values, latest first
			(define-type Frame (or ('frame Nat Nat Nat (List Slot))))
			# instructions and the place after them
			(define-type Low (or ('low (List Ins) Frame)))
			# code and the blocks cut off it
			(define-type Code2 (or ('code2 (Term Lab) (List (Block Lab)))))
			# what all blocks share: the number of tags, the closed trees laid out, the return points
			(define-type Pool (or ('pool Nat (List Tree) (List Lab))))
			# where the code goes on: here, or in the block `L` that the jump `T` enters
			(define-type Cut (or ('here Lab Frame) ('cut Lab Frame (Term Lab) (IrList Ty))))
			(define-type Lowered (or ('lowered (IrList (Block Lab)) (Data Lab)) 'tooSmall 'tooWide))

			# -- Closed trees

			(define-fn (tree-has (l (List Tree)) (t Tree)) Bool
				(match l ('Nil 'False) (('Cons u r) (if (sx-equal? t u) 'True (tree-has r t)))))
			(define-fn (tree-add (ts (List Tree)) (l (List Tree))) (List Tree)
				(match ts ('Nil l) (('Cons t r) (tree-add r (if (tree-has l t) l (list-append l `(Cons ,t Nil)))))))
			# the subtrees of T with fields, T last
			(define-fn (tree-parts (t Tree)) (List Tree)
				(match t
					('tNil 'Nil)
					(('tArg a r) (list-append (tree-parts a) (tree-parts r)))
					(('tNode _ a) (match a (('tArg _ _) (list-append (tree-parts a) `(Cons ,t Nil))) (_ 'Nil)))))
			(define-fn (tree-size (t Tree)) Nat (match t ('tNil 0) (('tArg _ r) (nat-inc (tree-size r))) (('tNode _ a) (nat-inc (tree-size a)))))
			# the cell of T, a being that of the first of L
			(define-fn (tree-cell (l (List Tree)) (t Tree) (a Nat)) Nat
				(match l
					('Nil 0)
					(('Cons u r) (if (sx-equal? t u) a (tree-cell r t (nat-add a (tree-size u)))))))
			(define-fn (tree-ref (p Pool) (t Tree)) Nat
				(match t
					(('tNode g 'tNil) g)
					(_ (match p (('pool n l _) (tree-cell l t n))))))
			(define-fn (tree-refs (t Tree) (p Pool)) (List Nat)
				(match t (('tArg a r) `(Cons ,(tree-ref p a) ,(tree-refs r p))) (_ 'Nil)))
			(define-fn (trees-words (l (List Tree)) (p Pool)) (List Nat)
				(match l
					('Nil 'Nil)
					(('Cons t r)
						(match t (('tNode g a) (list-append `(Cons ,g ,(tree-refs a p)) (trees-words r p))) (_ (trees-words r p))))))
			(define-fn (lab-number (l (List Lab)) (v Lab)) Nat
				(match l ('Nil 0) (('Cons u r) (if (sx-equal? u v) 0 (nat-inc (lab-number r v))))))

			# -- Places

			(define-fn (slot-at (l (List Slot)) (i Idx)) Slot
				(match l ('Nil '(slot 0 dtSx)) (('Cons x r) (match i ('cz x) (('s j) (slot-at r j))))))
			(define-fn (ar-level (e Frame) (i Idx)) Nat
				(match e (('frame _ _ _ l) (match (slot-at l i) (('slot v _) v)))))
			(define-fn (ar-levels (a (IrList Idx)) (e Frame)) (List Nat)
				(match a ('nil 'Nil) (('pair i r) `(Cons ,(ar-level e i) ,(ar-levels r e)))))
			(define-fn (dtys-low (s (IrList DTy)) (end (IrList Ty))) (IrList Ty)
				(match s
					('nil end)
					(('pair t r) `(pair ,(match t (('dtWord w) `(tWord ,w)) ('dtSx (ar-word)) (('dtCode q) (dty-code q))) ,(dtys-low r end)))))
			# a code value taking code values is not lowered: the dialect's code takes references
			(define-fn (dty-code (s (IrList DTy))) Ty `(tCode ,(dtys-refs s)))
			(define-fn (dtys-refs (s (IrList DTy))) (IrList Ty)
				(match s ('nil '(pair (tWord w64) (pair (tWord w64) nil))) (('pair _ r) `(pair ,(ar-word) ,(dtys-refs r)))))
			(define-fn (dtys-sig (s (IrList DTy))) (IrList Ty) (dtys-low s '(pair (tWord w64) (pair (tWord w64) nil))))

			# -- Operations

			(define-fn (ar-1 (e Frame) (f (Op Lab)) (a (IrList Idx)) (t DTy)) Low
				(match e
					(('frame n hp sp l) `(low (Cons (iOp ,f ,a) Nil) (frame ,(nat-inc n) ,hp ,sp (Cons (slot ,n ,t) ,l))))))
			# cell a + i, a word of type t
			(define-fn (ar-load (e Frame) (a Nat) (i Nat) (t DTy)) Low
				(match e
					(('frame n hp sp l)
						(let ((m (nat-add n (ar-reads i)))) `(low ,(ar-read n a i) (frame ,m ,hp ,sp (Cons (slot ,(nat-pred m) ,t) ,l)))))))
			(define-fn (ar-cell (e Frame) (t Nat) (vs (List Nat))) Low
				(match e
					(('frame n hp sp l)
						(let* ((k (list-len vs)) (n3 (nat-add n 3)))
							`(low
								,(list-append (ar-room n hp sp (nat-inc k)) `(Cons (iOp (fConst64 ,t) nil) ,(ar-write (nat-inc n3) hp n3 vs)))
								(frame ,(nat-add n3 (nat-add 3 k)) ,(nat-inc n) ,sp (Cons (slot ,hp dtSx) ,l)))))))
			(define-fn (ar-kont (e Frame)) Low
				(match e
					(('frame n hp sp l)
						(let ((m (nat-add n (ar-reads 0))))
							`(low ,(list-append (ar-read n sp 0) (ar-back m (nat-pred m)))
								(frame ,(nat-add m 2) ,hp ,sp (Cons (slot ,(nat-inc m) (dtCode (pair dtSx nil))) ,l)))))))
			(define-fn (ar-op (f (SxOp Lab)) (a (IrList Idx)) (p Pool) (e Frame)) Low
				(let ((vs (ar-levels a e)))
					(match f
						(('dBit b) (ar-1 e `(fConst1 ,b) 'nil '(dtWord w1)))
						(('dWord w) (ar-1 e `(fConst64 ,w) 'nil '(dtWord w64)))
						('dEq
							(match vs
								(('Cons u ('Cons v _)) (match e (('frame n _ _ _) (ar-1 e 'fEq64 (ar-ix2 n u v) '(dtWord w1)))))
								(_ (ar-1 e '(fConst1 0) 'nil '(dtWord w1)))))
						(('dAddr m s) (ar-1 e `(fAddr ,m ,(dtys-sig s)) 'nil `(dtCode ,s)))
						(('dLit t) (ar-1 e `(fConst64 ,(tree-ref p t)) 'nil 'dtSx))
						(('dCell g) (match vs ('Nil (ar-1 e `(fConst64 ,g) 'nil 'dtSx)) (_ (ar-cell e g vs))))
						('dTag (ar-load e (list-nth-or vs 0 0) 0 '(dtWord w64)))
						(('dField i) (ar-load e (list-nth-or vs 0 0) (nat-inc i) 'dtSx))
						(('dSlot i) (match e (('frame _ _ sp _) (ar-load e sp (nat-inc i) 'dtSx))))
						('dKont (ar-kont e)))))
			(define-fn (ar-eff (f (SxEff Lab)) (a (IrList Idx)) (p Pool) (e Frame)) Low
				(match e
					(('frame n hp sp l)
						(match f
							(('dPush m)
								(let* ((vs (ar-levels a e)) (n3 (nat-add n 3)) (n4 (nat-add n 4))
										(back (match p (('pool _ _ ls) (lab-number ls m)))))
									`(low
										,(list-append (ar-room n hp sp (nat-inc (list-len vs)))
											`(Cons (iOp fSub64 ,(ar-ix2 n3 sp n)) (Cons (iOp (fConst64 ,back) nil) ,(ar-write (nat-inc n4) n3 n4 vs))))
										(frame ,(nat-add n4 (nat-add 3 (list-len vs))) ,hp ,n3 ,l))))
							(('dDrop i)
								`(low (Cons (iOp (fConst64 ,(nat-inc i)) nil) (Cons (iOp fAdd64 ,(ar-ix2 (nat-inc n) sp n)) Nil))
									(frame ,(nat-add n 2) ,hp ,(nat-inc n) ,l)))))))
			# the most values an operation or effect of arguments A adds: ar-eff's 7 and 1 for each
			(define-fn (ar-most (a (IrList Idx))) Nat (nat-add 7 (irl-len a)))

			# -- Cutting

			(define-fn (uses-cup (a (List Bool)) (b (List Bool))) (List Bool)
				(match a ('Nil b) (('Cons x r) (match b ('Nil a) (('Cons y q) `(Cons ,(bool-or x y) ,(uses-cup r q)))))))
			(define-fn (uses-idx (i Idx)) (List Bool) (match i ('cz '(Cons True Nil)) (('s j) `(Cons False ,(uses-idx j)))))
			(define-fn (uses-args (a (IrList Idx))) (List Bool)
				(match a ('nil 'Nil) (('pair i r) (uses-cup (uses-idx i) (uses-args r)))))
			(define-fn (uses-tail (a (List Bool))) (List Bool) (match a ('Nil 'Nil) (('Cons _ r) r)))
			# per index whether T uses it
			(define-fn (ar-uses (t (DTerm (SxOp Lab) (SxEff Lab)))) (List Bool)
				(match t
					(('dOp _ a k) (uses-cup (uses-args a) (uses-tail (ar-uses k))))
					(('dEff _ a k) (uses-cup (uses-args a) (ar-uses k)))
					(('dBr i a b) (uses-cup (uses-idx i) (uses-cup (ar-uses a) (ar-uses b))))
					(('dJmp i a) (uses-cup (uses-idx i) (uses-args a)))
					(('dExit i) (uses-idx i))))
			(define-fn (slots-used (l (List Slot)) (us (List Bool))) (List Slot)
				(match us
					('Nil 'Nil)
					(('Cons u q) (match l ('Nil 'Nil) (('Cons x r) (if u `(Cons ,x ,(slots-used r q)) (slots-used r q)))))))
			# the slots L in a block taking those that US keeps, the first of them of level v; the others are never read
			(define-fn (slots-moved (l (List Slot)) (us (List Bool)) (v Nat)) (List Slot)
				(match us
					('Nil 'Nil)
					(('Cons u q)
						(match l
							('Nil 'Nil)
							(('Cons ('slot _ t) r) (if u `(Cons (slot ,v ,t) ,(slots-moved r q (nat-pred v))) `(Cons (slot 0 ,t) ,(slots-moved r q v))))))))
			(define-fn (slots-types (l (List Slot))) (IrList DTy)
				(match l ('Nil 'nil) (('Cons ('slot _ t) r) `(pair ,t ,(slots-types r)))))
			# the arguments of a jump at n values, in the order of the parameters, before the arguments END
			(define-fn (slots-args (l (List Slot)) (n Nat) (end (IrList Idx))) (IrList Idx)
				(match l ('Nil end) (('Cons ('slot v _) r) (slots-args r n `(pair ,(ar-ix n v) ,end)))))
			(define-fn (ar-cut (l Lab) (e Frame) (us (List Bool))) Cut
				(match e
					(('frame n hp sp sl)
						(let* ((kept (slots-used sl us)) (k (list-len kept)) (sig (dtys-sig (slots-types kept))) (n1 (nat-inc n)))
							`(cut (lSub 6 ,l) (frame ,(nat-add 2 k) 0 1 ,(slots-moved sl us (nat-inc k)))
								(op (fAddr (lSub 6 ,l) ,sig) nil
									(jmp cz (pair ,(ar-ix n1 hp) (pair ,(ar-ix n1 sp) ,(slots-args kept n1 'nil)))))
								,sig)))))
			# T, whose first step adds m values, here or in a block of its own: a jump out of the place after that step takes
			# its values, the target, hp, sp and at most 1 live value more than are live before
			(define-fn (ar-fit (t (DTerm (SxOp Lab) (SxEff Lab))) (m Nat) (l Lab) (e Frame)) Cut
				(match e
					(('frame n _ _ sl)
						(let ((n4 (nat-add (nat-add n m) 4)))
							(if (nat-lt n4 34)
								`(here ,l ,e)
								(let ((us (ar-uses t)))
									(if (nat-lt 64 (nat-add n4 (list-len (slots-used sl us)))) (ar-cut l e us) `(here ,l ,e))))))))
			(define-fn (cut-lab (c Cut)) Lab (match c ((or ('here l _) ('cut l _ _ _)) l)))
			(define-fn (cut-frame (c Cut)) Frame (match c ((or ('here _ e) ('cut _ e _ _)) e)))
			(define-fn (cut-code (c Cut) (t (Term Lab)) (bs (List (Block Lab)))) Code2
				(match c
					(('here _ _) `(code2 ,t ,bs))
					(('cut l _ go sig) `(code2 ,go (Cons (block ,l ,sig ,t) ,bs)))))
			# whether the lowered T has no branch: no new tree and no push, which test for room
			(define-fn (ar-flat (t (DTerm (SxOp Lab) (SxEff Lab)))) Bool
				(match t
					(('dOp f a k) (match f (('dCell _) (match a ('nil (ar-flat k)) (_ 'False))) (_ (ar-flat k))))
					(('dEff f _ k) (match f (('dPush _) 'False) (('dDrop _) (ar-flat k))))
					(('dBr _ _ _) 'False)
					((or ('dJmp _ _) ('dExit _)) 'True)))

			# -- Blocks

			(define-fn (low-frame (r Low)) Frame (match r (('low _ e) e)))
			(define-fn (low-code (r Low) (c Cut) (g Code2)) Code2
				(match r (('low is _) (match g (('code2 u bs) (cut-code c (ar-wrap is u) bs))))))
			(define-fn (ar-term (t (DTerm (SxOp Lab) (SxEff Lab))) (l Lab) (p Pool) (e Frame)) Code2
				(match t
					(('dOp f a k)
						(let* ((c (ar-fit t (ar-most a) l e)) (r (ar-op f a p (cut-frame c))))
							(low-code r c (ar-term k (cut-lab c) p (low-frame r)))))
					(('dEff f a k)
						(let* ((d (ar-fit t (ar-most a) l e)) (q (ar-eff f a p (cut-frame d))))
							(low-code q d (ar-term k (cut-lab d) p (low-frame q)))))
					(('dBr i a b)
						(let* ((x (if (ar-flat a) `(here (lSub 7 ,l) ,e) (ar-cut `(lSub 7 ,l) e (ar-uses a))))
								(g1 (ar-term a (cut-lab x) p (cut-frame x)))
								(g2 (ar-term b `(lSub 8 ,l) p e)))
							(match g1
								(('code2 u1 b1)
									(match (cut-code x u1 b1)
										(('code2 yes bs)
											(match g2
												(('code2 no cs)
													(match e
														(('frame n _ _ _)
															`(code2 (br ,(ar-ix n (ar-level e i)) ,yes ,no) ,(list-append bs cs))))))))))))
					(('dJmp i a)
						(let ((w (ar-fit t (nat-add 2 (irl-len a)) l e)))
							(match (cut-frame w)
								(('frame n hp sp sl)
									(cut-code w `(jmp ,(ar-ix n (ar-level (cut-frame w) i))
											(pair ,(ar-ix n hp) (pair ,(ar-ix n sp) ,(ar-args a n (cut-frame w))))) 'Nil)))))
					(('dExit i) (match e (('frame n _ _ _) `(code2 (exit ,(ar-ix n (ar-level e i))) Nil))))))
			(define-fn (ar-args (a (IrList Idx)) (n Nat) (e Frame)) (IrList Idx)
				(match a ('nil 'nil) (('pair i r) `(pair ,(ar-ix n (ar-level e i)) ,(ar-args r n e)))))
			# the parameters of types S, the first of S of level v
			(define-fn (sig-slots (s (IrList DTy)) (v Nat)) (List Slot)
				(match s ('nil 'Nil) (('pair t r) `(Cons (slot ,v ,t) ,(sig-slots r (nat-pred v))))))
			(define-fn (ar-block (b (DBlock Lab DTy (DTerm (SxOp Lab) (SxEff Lab)))) (p Pool)) (List (Block Lab))
				(match b
					(('dBlock l s t)
						(let ((k (irl-len s)))
							(match (ar-term t l p `(frame ,(nat-add 2 k) 0 1 ,(sig-slots s (nat-inc k))))
								(('code2 u bs) `(Cons (block ,l ,(dtys-sig s) ,u) ,bs)))))))
			(define-fn (irl-after (a (List t)) (b (IrList t))) (IrList t)
				(match a ('Nil b) (('Cons x r) `(pair ,x ,(irl-after r b)))))
			(define-fn (ar-blocks (bs (IrList (DBlock Lab DTy (DTerm (SxOp Lab) (SxEff Lab))))) (p Pool)) (IrList (Block Lab))
				(match bs
					('nil `(pair (block lAbort nil ,(ar-abort)) nil))
					(('pair b r) (irl-after (ar-block b p) (ar-blocks r p)))))

			# -- Programs

			(define-fn (term-backs (t (DTerm (SxOp Lab) (SxEff Lab)))) (List Lab)
				(match t
					(('dOp _ _ k) (term-backs k))
					(('dEff f _ k) (match f (('dPush l) `(Cons ,l ,(term-backs k))) (('dDrop _) (term-backs k))))
					(('dBr _ a b) (list-append (term-backs a) (term-backs b)))
					((or ('dJmp _ _) ('dExit _)) 'Nil)))
			(define-fn (term-trees (t (DTerm (SxOp Lab) (SxEff Lab)))) (List Tree)
				(match t
					(('dOp f _ k) (match f (('dLit u) (list-append (tree-parts u) (term-trees k))) (_ (term-trees k))))
					(('dEff _ _ k) (term-trees k))
					(('dBr _ a b) (list-append (term-trees a) (term-trees b)))
					((or ('dJmp _ _) ('dExit _)) 'Nil)))
			(define-fn (blocks-backs (bs (IrList (DBlock Lab DTy (DTerm (SxOp Lab) (SxEff Lab)))))) (List Lab)
				(match bs ('nil 'Nil) (('pair ('dBlock _ _ t) r) (list-append (term-backs t) (blocks-backs r)))))
			(define-fn (blocks-trees (bs (IrList (DBlock Lab DTy (DTerm (SxOp Lab) (SxEff Lab)))))) (List Tree)
				(match bs ('nil 'Nil) (('pair ('dBlock _ _ t) r) (list-append (term-trees t) (blocks-trees r)))))
			# T fits the backend's frame of 64 cells when n are taken
			(define-fn (term-fits (t (Term Lab)) (n Nat)) Bool
				(match t
					(('op _ _ k) (if (nat-lt n 64) (term-fits k (nat-inc n)) 'False))
					(('eff _ _ k) (term-fits k n))
					(('br _ a b) (bool-and (term-fits a n) (term-fits b n)))
					(('jmp _ a) (nat-le (nat-add n (irl-len a)) 64))
					(('exit _) (nat-le n 64))))
			(define-fn (blocks-fit (bs (IrList (Block Lab)))) Bool
				(match bs ('nil 'True) (('pair ('block _ s t) r) (if (term-fits t (irl-len s)) (blocks-fit r) 'False))))
			(define-fn (ar-pool (n Nat) (bs (IrList (DBlock Lab DTy (DTerm (SxOp Lab) (SxEff Lab)))))) Pool
				`(pool ,n ,(tree-add (blocks-trees bs) 'Nil) ,(blocks-backs bs)))
			# tables of 2^k cells for blocks BS with tags below n. `tooSmall`: the closed trees or the return points do not
			# fit; `tooWide`: a block needs more than 64 values at once
			(define-fn (ar-lower (bs (IrList (DBlock Lab DTy (DTerm (SxOp Lab) (SxEff Lab))))) (n Nat) (k Nat)) Lowered
				(let ((p (ar-pool n bs)))
					(match p
						(('pool _ ts ls)
							(let ((ns (list-append (nat-range n) (trees-words ts p))) (out (ar-blocks bs p)))
								(if (bool-and (nat-le (list-len ns) (nat-pow2 k)) (nat-le (list-len ls) (nat-pow2 k)))
									(if (blocks-fit out) `(lowered ,out ,(ar-tables k ns ls)) 'tooWide)
									'tooSmall)))))))))
