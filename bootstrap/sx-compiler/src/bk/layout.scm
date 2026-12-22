# The backend's access to blocks and data, slot counts, prefix sums and addresses
# (`backend/amd64/block/defs`, and `layout`, `packed` and `packedWriter` of `backend/amd64/layout`) in SX.
# Index lookups past the end give an arbitrary default; the old `pThe` gives 0 where it is not unique

(define-library (bootstrap sx-compiler src bk layout)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (bootstrap sx-compiler src x86) (bootstrap sx-compiler src wr)
		(bootstrap sx-compiler src bk emit))
	(export sx-cc-bk-layout
		c-idx-eq c-ir-l2? c-bk-isOp c-bk-isBr c-bk-isEnd c-bk-op1 c-bk-nb c-bk-at c-bk-sig c-bk-body c-bk-bv c-bk-k
		c-bk-spine c-bk-tx c-bk-node c-bk-n c-bk-glen c-bk-gl c-bk-group c-bk-en c-bk-en-spine c-bk-op1-sum
		c-bk-size c-p4c-unary? c-p4c-size c-p4c-size-sum c-p4c-ns c-p4c-gsz c-p4c-gs-spine c-p4c-gs c-p4c-bsz
		c-p4c-bs-blocks c-p4-k0 c-p4c-bs c-p4c-total c-p4c-idx c-bk-blk c-bk-blk-go
		c-p4-old c-p4-heaps c-p4-nh c-p4-heap c-p4-handle c-p4-hlen c-p4-hmax c-p4-hbytes c-p4-prefix c-p4-prefix-heaps
		c-p4-blobLen-heaps c-p4-blobLen c-p4-maxSum-heaps c-p4-maxSum
		c-bk-dk c-bk-dp c-bk-dt c-bk-nt c-bk-tab c-bk-th c-bk-te c-bk-tc c-bk-ncell c-bk-ncells c-bk-tix c-bk-tix-go
		c-p4c-hix c-p4c-hix-go c-bk-slotOf c-bk-T0 c-bk-Z0 c-bk-base c-bk-addr c-p4c-ca c-p4c-xa c-p4c-ta c-p4c-cv
		c-p4-slotsLen c-p4-cellsLen c-p4-oldLen c-p4-entryEnd c-p4-hstart c-p4-extent c-p4-bodyLen c-p4-fileEnd c-p4-ma
		c-p4-rend c-p4-resOk c-p4c-ha)
	(begin
		(define-sx sx-cc-bk-layout (sx-cc-bk-emit sx-cc-yair)
			(define-fn (c-idx-eq (a Idx) (b Idx)) Bool (sx-equal? a b))
			# `a = ir_l2 x y`
			(define-fn (c-ir-l2? (a (IrList Idx))) Bool
				(match a (('pair _ ('pair _ 'nil)) 'True) (_ 'False)))
			(define-fn (c-bk-isOp (t (Term c))) Bool (match t (('op _ _ _) 'True) (_ 'False)))
			(define-fn (c-bk-isBr (t (Term c))) Bool (match t (('br _ _ _) 'True) (_ 'False)))
			(define-fn (c-bk-isEnd (t (Term c))) Bool (match t ((or ('jmp _ _) ('exit _)) 'True) (_ 'False)))
			# `wr_ite (bk_isOp T) u1 mz`
			(define-fn (c-bk-op1 (t (Term c))) Nat (if (c-bk-isOp t) 1 0))
			(define-fn (c-bk-nb (l (IrList (Block c)))) Nat (irl-len l))
			(define-fn (c-bk-at (l (IrList (Block c))) (j Nat)) (Option (Block c))
				(irl-nth-or (c-bk-opt-blocks l) j 'None))
			(define-fn (c-bk-opt-blocks (l (IrList (Block c)))) (IrList (Option (Block c)))
				(match l ('nil 'nil) (('pair b r) `(pair (Some ,b) ,(c-bk-opt-blocks r)))))
			(define-fn (c-bk-sig (l (IrList (Block c))) (j Nat)) (IrList Ty)
				(match (c-bk-at l j) (('Some ('block _ s _)) s) ('None 'nil)))
			(define-fn (c-bk-body (l (IrList (Block c))) (j Nat)) (Option (Term c))
				(match (c-bk-at l j) (('Some ('block _ _ b)) `(Some ,b)) ('None 'None)))
			(define-fn (c-bk-bv (b (Block c))) c (match b (('block v _ _) v)))
			(define-fn (c-bk-k (l (IrList (Block c))) (j Nat)) Nat (irl-len (c-bk-sig l j)))
			# the spine nodes, `foldVal bk_sx` from the body
			(define-fn (c-bk-spine (b (Term c))) (List (Term c))
				(match b
					((or ('op _ _ k) ('eff _ _ k)) `(Cons ,b ,(c-bk-spine k)))
					(('br _ _ e) `(Cons ,b ,(c-bk-spine e)))
					((or ('jmp _ _) ('exit _)) `(Cons ,b Nil))))
			# the nodes `foldVal bk_tx` reaches from s, s first
			(define-fn (c-bk-tx (s (Term c))) (List (Term c))
				(match s
					((or ('op _ _ k) ('eff _ _ k)) `(Cons ,s ,(c-bk-tx k)))
					(('br _ b _) `(Cons ,s ,(c-bk-tx b)))
					((or ('jmp _ _) ('exit _)) `(Cons ,s Nil))))
			# DESC: `c_bk_node` is `Some (to node)` iff `bk_node L J M T` is that node, `None` iff it is empty
			(define-fn (c-bk-node (l (IrList (Block c))) (j Nat) (m Nat) (t Nat)) (Option (Term c))
				(match (c-bk-body l j)
					('None 'None)
					(('Some b)
						(match (list-nth-or (c-bk-opt-list (c-bk-spine b)) m 'None)
							('None 'None)
							(('Some s) (list-nth-or (c-bk-opt-list (c-bk-tx s)) t 'None))))))
			(define-fn (c-bk-opt-list (l (List (Term c)))) (List (Option (Term c)))
				(match l ('Nil 'Nil) (('Cons x r) `(Cons (Some ,x) ,(c-bk-opt-list r)))))
			# DESC `pThe` of `bk_chain`: the spine of a finite body ends in its terminator
			(define-fn (c-bk-n (l (IrList (Block c))) (j Nat)) Nat
				(match (c-bk-body l j) ('None 0) (('Some b) (nat-pred (list-len (c-bk-spine b))))))
			# group length below the then-arm's first node l: the terminator's position plus 1, 0 past a branch
			(define-fn (c-bk-glen (l (List (Term c))) (g Nat)) Nat
				(match l
					('Nil 0)
					(('Cons x r)
						(match x
							((or ('op _ _ _) ('eff _ _ _)) (c-bk-glen r (nat-inc g)))
							((or ('jmp _ _) ('exit _)) (nat-inc g))
							(('br _ _ _) 0)))))
			# DESC `pThe` of `bk_glen` at spine node s: 1, or a branch and its then-arm up to the terminator
			(define-fn (c-bk-gl (s (Term c))) Nat
				(match s
					(('br _ b _) (c-bk-glen (c-bk-tx b) 1))
					((or ('op _ _ _) ('eff _ _ _) ('jmp _ _) ('exit _)) 1)))
			# the first `bk_gl` nodes of group s
			(define-fn (c-bk-group (s (Term c))) (List (Term c)) (list-take (c-bk-tx s) (c-bk-gl s)))
			(define-fn (c-bk-op1-sum (l (List (Term c)))) Nat
				(match l ('Nil 0) (('Cons x r) (nat-add (c-bk-op1 x) (c-bk-op1-sum r)))))
			# `bk_en` with the spine nodes before M given
			(define-fn (c-bk-en-spine (k Nat) (sp (List (Term c))) (m Nat) (t Nat)) Nat
				(let ((g (match (list-nth-or (c-bk-opt-list sp) m 'None) ('None 'Nil) (('Some s) (c-bk-tx s)))))
					(nat-add (nat-add k (c-bk-op1-sum (list-take sp m))) (c-bk-op1-sum (list-take g t)))))
			# CODE over the DESC sums `bk_sum (bk_sopG ..)`, `bk_sum (bk_topG ..)`
			(define-fn (c-bk-en (l (IrList (Block c))) (j Nat) (m Nat) (t Nat)) Nat
				(match (c-bk-body l j)
					('None (c-bk-k l j))
					(('Some b) (c-bk-en-spine (c-bk-k l j) (c-bk-spine b) m t))))
			# DESC `pThe` of the slot count; 0 where none is given
			(define-fn (c-bk-size (x (Term c))) Nat
				(match x
					(('op f _ _)
						(match f
							((or ('fConst1 _) ('fConst64 _) ('fAddr _ _) ('fTable _ _)) 2)
							((or 'fAdd64 'fSub64) 4)
							('fEq64 7)
							(('fGet _) 9)
							('fLtU64 (c-bk-ltN))
							((or ('fMem _) 'fZext8 'fLoad8 'fTrunc8 'fShr32 'fShl32 'fLoad64) 0)))
					(('eff _ _ _) 9)
					(('exit _) 3)
					(('jmp _ a) (nat-add (nat-mul 4 (irl-len a)) 2))
					(('br _ _ _) 6)))
			(define-fn (c-p4c-unary? (f (Op c))) Bool
				(match f ((or 'fShr32 'fShl32 'fZext8 'fTrunc8) 'True) (_ 'False)))
			(define-fn (c-p4c-size (x (Term c))) Nat
				(match x
					((or ('op 'fLoad8 _ _) ('op 'fLoad64 _ _) ('eff 'eStore8 _ _) ('eff 'eStore64 _ _)) 18)
					(('op f a _)
						(if (c-p4c-unary? f) 3
							(match f
								(('fMem _) (match a ('nil 2) (('pair _ _) (c-bk-size x))))
								(_ (c-bk-size x)))))
					(_ (c-bk-size x))))
			(define-fn (c-p4c-size-sum (l (List (Term c)))) Nat
				(match l ('Nil 0) (('Cons x r) (nat-add (c-p4c-size x) (c-p4c-size-sum r)))))
			# DESC `bk_sum (p4c_szG ..) T` at spine node s: the slots of the first T nodes
			(define-fn (c-p4c-ns (s (Term c)) (t Nat)) Nat (c-p4c-size-sum (list-take (c-bk-tx s) t)))
			(define-fn (c-p4c-gsz (s (Term c))) Nat (c-p4c-ns s (c-bk-gl s)))
			(define-fn (c-p4c-gs-spine (sp (List (Term c)))) Nat
				(match sp ('Nil 0) (('Cons s r) (nat-add (c-p4c-gsz s) (c-p4c-gs-spine r)))))
			# DESC `bk_sum (p4c_gszG L J) M`
			(define-fn (c-p4c-gs (b (Term c)) (m Nat)) Nat (c-p4c-gs-spine (list-take (c-bk-spine b) m)))
			# groups up to the terminator, `ms (bk_n L J)` of them
			(define-fn (c-p4c-bsz (b (Block c))) Nat
				(match b (('block _ _ t) (c-p4c-gs-spine (c-bk-spine t)))))
			(define-fn (c-p4c-bs-blocks (l (IrList (Block c))) (j Nat)) Nat
				(match l
					('nil 0)
					(('pair b r) (match j ('Z 0) (_ (nat-add (c-p4c-bsz b) (c-p4c-bs-blocks r (nat-pred j))))))))
			# `Tb1 (Tb0 (Tb1 u2))`, the startup's slots
			(define-fn (c-p4-k0) Nat 21)
			# DESC `pAdd p4_k0 (bk_sum (p4c_bszG L) J)`
			(define-fn (c-p4c-bs (l (IrList (Block c))) (j Nat)) Nat (nat-add (c-p4-k0) (c-p4c-bs-blocks l j)))
			(define-fn (c-p4c-total (l (IrList (Block c)))) Nat (c-p4c-bs l (c-bk-nb l)))
			(define-fn (c-p4c-idx (l (IrList (Block c))) (j Nat) (m Nat) (t Nat) (q Nat)) Nat
				(let ((gn (match (c-bk-body l j)
							('None 0)
							(('Some b)
								(nat-add (c-p4c-gs b m)
									(match (list-nth-or (c-bk-opt-list (c-bk-spine b)) m 'None)
										('None 0)
										(('Some s) (c-p4c-ns s t))))))))
					(nat-add (c-p4c-bs l j) (nat-add gn q))))
			(define-fn (c-bk-blk-go (eqv (-> c c Bool)) (l (IrList (Block c))) (v c) (j Nat) (found (Option Nat))) (Option Nat)
				(match l
					('nil found)
					(('pair b r)
						(if (eqv (c-bk-bv b) v)
							(match found ('None (c-bk-blk-go eqv r v (nat-inc j) `(Some ,j))) (('Some _) 'None))
							(c-bk-blk-go eqv r v (nat-inc j) found)))))
			# DESC `pThe` of the block index of code value V; 0 where not unique
			(define-fn (c-bk-blk (eqv (-> c c Bool)) (l (IrList (Block c))) (v c)) Nat
				(match (c-bk-blk-go eqv l v 0 'None) (('Some j) j) ('None 0)))
			(define-fn (c-p4-old (d (Data c))) (Old c) (match d (('data o _) o)))
			(define-fn (c-p4-heaps (d (Data c))) (IrList Heap) (match d (('data _ h) h)))
			(define-fn (c-p4-nh (d (Data c))) Nat (irl-len (c-p4-heaps d)))
			(define-fn (c-p4-heap (d (Data c)) (r Nat)) Heap (irl-nth-or (c-p4-heaps d) r '(heap cz 0 0 Nil)))
			(define-fn (c-p4-handle (d (Data c)) (r Nat)) Idx (match (c-p4-heap d r) (('heap h _ _ _) h)))
			(define-fn (c-p4-hlen (d (Data c)) (r Nat)) Nat (match (c-p4-heap d r) (('heap _ n _ _) n)))
			(define-fn (c-p4-hmax (d (Data c)) (r Nat)) Nat (match (c-p4-heap d r) (('heap _ _ x _) x)))
			(define-fn (c-p4-hbytes (d (Data c)) (r Nat)) (List Nat) (match (c-p4-heap d r) (('heap _ _ _ b) b)))
			(define-fn (c-p4-prefix-heaps (hs (IrList Heap)) (r Nat)) Nat
				(match hs
					('nil 0)
					(('pair h rest) (match r ('Z 0) (_ (match h (('heap _ n _ _) (nat-add n (c-p4-prefix-heaps rest (nat-pred r))))))))))
			# DESC `bk_sum (p4_lengths D) R`
			(define-fn (c-p4-prefix (d (Data c)) (r Nat)) Nat (c-p4-prefix-heaps (c-p4-heaps d) r))
			(define-fn (c-p4-blobLen-heaps (hs (IrList Heap))) Nat
				(match hs ('nil 0) (('pair h rest) (match h (('heap _ _ _ b) (nat-add (list-len b) (c-p4-blobLen-heaps rest)))))))
			# DESC `bk_sum (p4_dlens D) (p4_nh D)`
			(define-fn (c-p4-blobLen (d (Data c))) Nat (c-p4-blobLen-heaps (c-p4-heaps d)))
			(define-fn (c-p4-maxSum-heaps (hs (IrList Heap))) Nat
				(match hs ('nil 0) (('pair h rest) (match h (('heap _ _ x _) (nat-add x (c-p4-maxSum-heaps rest)))))))
			# DESC `bk_sum (p4_hmaxs D) (p4_nh D)`
			(define-fn (c-p4-maxSum (d (Data c))) Nat (c-p4-maxSum-heaps (c-p4-heaps d)))
			(define-fn (c-bk-dk (o (Old c))) Nat (match o (('old k _ _) k)))
			(define-fn (c-bk-dp (o (Old c))) (IrList (Val c)) (match o (('old _ p _) p)))
			(define-fn (c-bk-dt (o (Old c))) (IrList (Tab c)) (match o (('old _ _ t) t)))
			(define-fn (c-bk-nt (o (Old c))) Nat (irl-len (c-bk-dt o)))
			(define-fn (c-bk-tab (o (Old c)) (r Nat)) (Tab c) (irl-nth-or (c-bk-dt o) r '(tab cz (tWord w1) nil)))
			(define-fn (c-bk-th (o (Old c)) (r Nat)) Idx (match (c-bk-tab o r) (('tab h _ _) h)))
			(define-fn (c-bk-te (o (Old c)) (r Nat)) Ty (match (c-bk-tab o r) (('tab _ e _) e)))
			(define-fn (c-bk-tc (o (Old c)) (r Nat)) (IrList (Val c)) (match (c-bk-tab o r) (('tab _ _ v) v)))
			(define-fn (c-bk-ncell (o (Old c))) Nat (c-a64-pow2 (c-bk-dk o)))
			(define-fn (c-bk-ncells (o (Old c))) Nat (nat-add (c-bk-fs) (nat-mul (c-bk-nt o) (c-bk-ncell o))))
			(define-fn (c-bk-tix-go (ts (IrList (Tab c))) (h Idx) (r Nat) (found (Option Nat))) (Option Nat)
				(match ts
					('nil found)
					(('pair t rest)
						(match t
							(('tab g _ _)
								(if (c-idx-eq g h)
									(match found ('None (c-bk-tix-go rest h (nat-inc r) `(Some ,r))) (('Some _) 'None))
									(c-bk-tix-go rest h (nat-inc r) found)))))))
			# DESC `pThe` of the table index of handle H; 0 where not unique
			(define-fn (c-bk-tix (o (Old c)) (h Idx)) Nat
				(match (c-bk-tix-go (c-bk-dt o) h 0 'None) (('Some r) r) ('None 0)))
			(define-fn (c-p4c-hix-go (hs (IrList Heap)) (h Idx) (r Nat) (found (Option Nat))) (Option Nat)
				(match hs
					('nil found)
					(('pair x rest)
						(match x
							(('heap g _ _ _)
								(if (c-idx-eq g h)
									(match found ('None (c-p4c-hix-go rest h (nat-inc r) `(Some ,r))) (('Some _) 'None))
									(c-p4c-hix-go rest h (nat-inc r) found)))))))
			# DESC `pThe` of the heap index of handle H; 0 where not unique
			(define-fn (c-p4c-hix (d (Data c)) (h Idx)) Nat
				(match (c-p4c-hix-go (c-p4-heaps d) h 0 'None) (('Some r) r) ('None 0)))
			# DESC `pThe` of `S + X + 1 = N`: N - 1 - X, 0 where X >= N
			(define-fn (c-bk-slotOf (n Nat) (x Nat)) Nat (if (nat-lt x n) (nat-pred (nat-sub n x)) 0))
			# DESC 1-entry tables `{0: x_movRax}` and `{0: 0}`
			(define-fn (c-bk-T0) (List Nat) `(Cons ,(c-x-movRax) Nil))
			(define-fn (c-bk-Z0) (List Nat) '(Cons 0 Nil))
			(define-fn (c-bk-base) Nat (c-wr-rip (c-bk-T0) 1))
			(define-fn (c-bk-addr (k Nat)) Nat (nat-add (c-bk-base) (nat-mul (c-bk-ten) k)))
			# `p4c_ca L C` with `p4c_total L` given as tot
			(define-fn (c-p4c-ca (tot Nat) (k Nat)) Nat (nat-add (c-bk-addr tot) (nat-mul 8 k)))
			(define-fn (c-p4c-xa (tot Nat) (n Nat) (x Idx)) Nat (c-p4c-ca tot (c-bk-slotOf n (idx-nat x))))
			(define-fn (c-p4c-ta (tot Nat) (d (Data c)) (r Nat)) Nat
				(c-p4c-ca tot (nat-add (c-bk-fs) (nat-mul r (c-bk-ncell (c-p4-old d))))))
			(define-fn (c-p4c-cv (eqv (-> c c Bool)) (l (IrList (Block c))) (v c)) Nat
				(c-bk-addr (c-p4c-bs l (c-bk-blk eqv l v))))
			(define-fn (c-p4-slotsLen (t Nat)) Nat (nat-mul (c-bk-ten) t))
			(define-fn (c-p4-cellsLen (d (Data c))) Nat (nat-mul 8 (c-bk-ncells (c-p4-old d))))
			(define-fn (c-p4-oldLen (t Nat) (d (Data c))) Nat (nat-add (c-p4-slotsLen t) (c-p4-cellsLen d)))
			(define-fn (c-p4-entryEnd) Nat (nat-add (c-x-elf78) (c-x-lenMov)))
			(define-fn (c-p4-hstart (t Nat) (d (Data c)) (r Nat)) Nat
				(nat-add (c-p4-entryEnd) (nat-add (c-p4-oldLen t d) (c-p4-prefix d r))))
			(define-fn (c-p4-extent (t Nat) (d (Data c))) Nat (c-p4-hstart t d (c-p4-nh d)))
			(define-fn (c-p4-bodyLen (t Nat) (d (Data c))) Nat (nat-add (c-p4-oldLen t d) (c-p4-blobLen d)))
			(define-fn (c-p4-fileEnd (t Nat) (d (Data c))) Nat (nat-add (c-p4-entryEnd) (c-p4-bodyLen t d)))
			(define-fn (c-p4-ma (t Nat) (d (Data c))) Nat (c-x-addr (c-x-pageUp (c-p4-fileEnd t d))))
			(define-fn (c-p4-rend (t Nat) (d (Data c))) Nat (nat-add (c-p4-hstart t d 0) (c-p4-maxSum d)))
			# `p4_resOk`, `x_word` as below 2^64
			(define-fn (c-p4-resOk (t Nat) (d (Data c))) Bool
				(bool-and (nat-lt (c-p4-rend t d) 18446744073709551616) (bool-not (nat-lt (c-p4-rend t d) (c-p4-extent t d)))))
			(define-fn (c-p4c-ha (tot Nat) (d (Data c)) (r Nat)) Nat (c-x-addr (c-p4-hstart tot d r))))))
