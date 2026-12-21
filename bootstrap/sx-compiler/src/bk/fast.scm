# `c-p4c-compile` (`image.scm`) for big programs, equal to it at the code values' equality by `bridge/fast`: the first slot of
# every block is computed once, where the old functions sum the blocks before it at every code value and branch. Still
# quadratic: the search for a label, by blocks, and the slots before a branch and the groups, in a long block

(define-library (bootstrap sx-compiler src bk fast)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (bootstrap sx-compiler src x86)
		(bootstrap sx-compiler src bk emit) (bootstrap sx-compiler src bk layout) (bootstrap sx-compiler src bk image))
	(export sx-cc-bk-fast
		c-p4f-starts c-p4f-bs c-p4f-cv c-p4f-gn c-p4f-node-slots c-p4f-group c-p4f-E-spine c-p4f-E-blocks c-p4f-E
		c-p4f-enc c-p4f-again c-p4f-hd c-p4f-cells c-p4f-tabs c-p4f-DV c-p4f-image c-p4f-compile)
	(begin
		(define-sx sx-cc-bk-fast (sx-cc-bk-image)
			# `c-p4c-bs L j` for the blocks j of L in order, q the first slot of the first
			(define-fn (c-p4f-starts (l (IrList (Block c))) (q Nat)) (List Nat)
				(match l ('nil 'Nil) (('pair b r) `(Cons ,q ,(c-p4f-starts r (nat-add q (c-p4c-bsz b)))))))
			# `c-p4c-bs L j` from cs, the starts of L, and tot, its slots
			(define-fn (c-p4f-bs (tot Nat) (cs (List Nat)) (j Nat)) Nat (list-nth-or cs j tot))
			(define-fn (c-p4f-cv (eqv (-> c c Bool)) (l (IrList (Block c))) (tot Nat) (cs (List Nat)) (v c)) Nat
				(c-bk-addr (c-p4f-bs tot cs (c-bk-blk eqv l v))))
			# the slots before node (m, t) in its block, o the block's body
			(define-fn (c-p4f-gn (o (Option (Term c))) (m Nat) (t Nat)) Nat
				(match o
					('None 0)
					(('Some b)
						(nat-add (c-p4c-gs b m)
							(match (list-nth-or (c-bk-opt-list (c-bk-spine b)) m 'None)
								('None 0)
								(('Some s) (c-p4c-ns s t)))))))
			# `c-p4c-node-slots`, q the first slot of the block and o its body; block 0, as the old one reads the index at a branch only
			(define-fn (c-p4f-node-slots (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (cs (List Nat)) (q Nat)
					(o (Option (Term c))) (m Nat) (n Nat) (env (List (Option (Term c)))) (x (Term c))) (List (List Nat))
				(match x
					(('op ('fAddr v _) _ _)
						(list-take-pad `(Cons ,(c-bk-eMovI (c-x-rax) (c-p4f-cv eqv l tot cs v)) (Cons ,(c-bk-eSt (c-x-rax) (c-p4c-ca tot n)) Nil))
							(c-p4c-size x) 'Nil))
					(('br u _ _)
						(list-take-pad
							`(Cons ,(c-bk-eLd (c-x-rcx) (c-p4c-xa tot n u)) (Cons ,(c-bk-eJrcxz 28)
								(Cons ,(c-bk-eMovI (c-x-rcx) (c-bk-addr (nat-add q (nat-add (c-p4f-gn o m 1) 0)))) (Cons ,(c-bk-eJmp)
								(Cons ,(c-bk-eMovI (c-x-rcx) (c-bk-addr (nat-add q (nat-add (c-p4f-gn o (nat-inc m) 0) 0)))) (Cons ,(c-bk-eJmp) Nil))))))
							(c-p4c-size x) 'Nil))
					(_ (c-p4c-node-slots eqv l d tot 0 m n env x))))
			(define-fn (c-p4f-group (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (cs (List Nat)) (q Nat)
					(o (Option (Term c))) (m Nat) (n Nat) (env (List (Option (Term c)))) (g (List (Term c)))) (List (List Nat))
				(match g
					('Nil 'Nil)
					(('Cons x r)
						(list-append (c-p4f-node-slots eqv l d tot cs q o m n env x)
							(match x
								(('op _ _ _) (c-p4f-group eqv l d tot cs q o m (nat-inc n) `(Cons (Some ,x) ,env) r))
								(_ (c-p4f-group eqv l d tot cs q o m n env r)))))))
			(define-fn (c-p4f-E-spine (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (cs (List Nat)) (q Nat)
					(o (Option (Term c))) (m Nat) (n Nat) (env (List (Option (Term c)))) (sp (List (Term c)))) (List (List Nat))
				(match sp
					('Nil 'Nil)
					(('Cons s r)
						(list-append (c-p4f-group eqv l d tot cs q o m n env (c-bk-group s))
							(match s
								(('op _ _ _) (c-p4f-E-spine eqv l d tot cs q o (nat-inc m) (nat-inc n) `(Cons (Some ,s) ,env) r))
								(_ (c-p4f-E-spine eqv l d tot cs q o (nat-inc m) n env r)))))))
			# q the first slot of the first of bs
			(define-fn (c-p4f-E-blocks (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (cs (List Nat)) (q Nat)
					(bs (IrList (Block c)))) (List (List Nat))
				(match bs
					('nil 'Nil)
					(('pair b r)
						(match b
							(('block _ s t)
								(let ((k (irl-len s)))
									(list-append
										(c-p4f-E-spine eqv l d tot cs q `(Some ,t) 0 k (list-rep k 'None) (c-bk-spine t))
										(c-p4f-E-blocks eqv l d tot cs (nat-add q (c-p4c-bsz b)) r))))))))
			(define-fn (c-p4f-E (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (cs (List Nat))) (List (List Nat))
				(list-append (c-p4-st tot d) (c-p4f-E-blocks eqv l d tot cs (c-p4-k0) l)))
			(define-fn (c-p4f-enc (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (cs (List Nat)) (y Ty) (x (Val c))) Nat
				(match y
					(('tCode _) (match x (('codeV v) (c-p4f-cv eqv l tot cs v)) (_ 0)))
					(_ (c-p4c-enc eqv l d tot y x))))
			# v and the first of vs are the same code value, so of 1 address: eqv has to be an equivalence
			(define-fn (c-p4f-again (eqv (-> c c Bool)) (v (Val c)) (vs (List (Val c)))) Bool
				(match vs
					(('Cons ('codeV b) _) (match v (('codeV a) (eqv a b)) (_ 'False)))
					(_ 'False)))
			(define-fn (c-p4f-hd (l (List Nat))) Nat (match l ('Nil 0) (('Cons x _) x)))
			# code tables are mostly 1 repeated value: its address is looked up once
			(define-fn (c-p4f-cells (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (cs (List Nat)) (y Ty)
					(vs (List (Val c)))) (List Nat)
				(match vs
					('Nil 'Nil)
					(('Cons v r)
						(let ((es (c-p4f-cells eqv l d tot cs y r)))
							`(Cons ,(if (c-p4f-again eqv v r) (c-p4f-hd es) (c-p4f-enc eqv l d tot cs y v)) ,es)))))
			(define-fn (c-p4f-tabs (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (cs (List Nat))
					(ts (IrList (Tab c)))) (List Nat)
				(match ts
					('nil 'Nil)
					(('pair t r)
						(match t
							(('tab _ y vs)
								(list-append
									(c-p4f-cells eqv l d tot cs y (list-take-pad (c-irl-list vs) (c-bk-ncell (c-p4-old d)) '(wordV 0)))
									(c-p4f-tabs eqv l d tot cs r)))))))
			# the frame has at most `c-bk-fs` code values, so its cells are the old function's
			(define-fn (c-p4f-DV (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (cs (List Nat))) (List Nat)
				(list-append (c-p4c-frame eqv l d tot (nat-range (c-bk-fs))) (c-p4f-tabs eqv l d tot cs (c-bk-dt (c-p4-old d)))))
			(define-fn (c-p4f-image (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (cs (List Nat))) (List Nat)
				(c-p4-image (c-p4f-E eqv l d tot cs) tot (c-p4f-DV eqv l d tot cs) d))
			# `c-p4c-compile L D`
			(define-fn (c-p4f-compile (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c))) Out
				(if (c-p4c-ok l d) `(ok ,(c-p4f-image eqv l d (c-p4c-total l) (c-p4f-starts l (c-p4-k0)))) 'err)))))
