# The source fragment R3.1.3 `p4c_src` but `ir_valid` decided in SX, by the backend's index accessors: `True`
# only on blocks and data whose decoding satisfies it. Stricter where the decoder merges kinds: a word type takes a
# `wordV`, a code type a `codeV` of a listed block

(define-library (bootstrap sx-compiler src bk src)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (bootstrap sx-compiler src bk emit) (bootstrap sx-compiler src bk layout)
		(bootstrap sx-compiler src bk cv))
	(export sx-cc-bk-src c-p4c-src? p4c-src-cv)
	(begin
		(define-sx sx-cc-bk-src (sx-cc-bk-cv)
			(define-fn (c-src-tyEq (a Ty) (b Ty)) Bool (sx-equal? a b))
			# `bk_valTy`
			(define-fn (c-src-valTy (t Ty)) Bool
				(match t (('tWord 'w1) 'True) (('tWord 'w64) 'True) (('tCode _) 'True) (_ 'False)))
			(define-fn (c-src-sigOk (is (List Nat)) (s (IrList Ty))) Bool
				(match is
					('Nil 'True)
					(('Cons i r) (if (c-src-valTy (irl-nth-or s i '(tWord w1))) (c-src-sigOk r s) 'False))))
			# `p4c_resTy`: `bk_resTy` or `p4c_extraTy` of an operation
			(define-fn (c-src-resTy (o (Term c))) (Option Ty)
				(match o
					(('op f _ _)
						(match f
							(('fConst1 _) '(Some (tWord w1)))
							(('fConst64 _) '(Some (tWord w64)))
							((or 'fEq64 'fLtU64) '(Some (tWord w1)))
							((or 'fAdd64 'fSub64 'fZext8 'fShr32 'fShl32 'fLoad64) '(Some (tWord w64)))
							(('fAddr _ s) `(Some (tCode ,s)))
							(('fTable _ e) `(Some (tTable w64 ,e)))
							(('fGet e) `(Some ,e))
							((or 'fLoad8 'fTrunc8) '(Some (tWord w8)))
							(('fMem _) '(Some (tMem w64)))))
					(_ 'None)))
			# the operation of block j at position p, among the spine nodes before m and the group nodes before t
			(define-fn (c-src-atSpine (ms (List Nat)) (l (IrList (Block c))) (j Nat) (p Nat)) (Option (Term c))
				(match ms
					('Nil 'None)
					(('Cons m r)
						(match (c-bk-node l j m 0)
							(('Some o) (if (bool-and (c-bk-isOp o) (nat-eq (c-bk-en l j m 0) p)) `(Some ,o) (c-src-atSpine r l j p)))
							('None (c-src-atSpine r l j p))))))
			(define-fn (c-src-atGroup (ts (List Nat)) (l (IrList (Block c))) (j Nat) (m Nat) (p Nat)) (Option (Term c))
				(match ts
					('Nil 'None)
					(('Cons t r)
						(match (c-bk-node l j m t)
							(('Some o) (if (bool-and (c-bk-isOp o) (nat-eq (c-bk-en l j m t) p)) `(Some ,o) (c-src-atGroup r l j m p)))
							('None (c-src-atGroup r l j m p))))))
			# `p4c_defAt`: the operation defining index x at node (m, t); `None` also for a parameter
			(define-fn (c-src-def (l (IrList (Block c))) (j Nat) (m Nat) (t Nat) (x Idx)) (Option (Term c))
				(let ((n (idx-nat x)) (e (c-bk-en l j m t)))
					(if (nat-lt n e)
						(let ((p (nat-pred (nat-sub e n))))
							(if (nat-lt p (c-bk-k l j)) 'None
								(match (c-src-atSpine (nat-range m) l j p)
									(('Some o) `(Some ,o))
									('None (c-src-atGroup (nat-range t) l j m p)))))
						'None)))
			# the static type of index x at node (m, t): `p4c_arg`'s `bk_ty` or `p4c_extraTy`
			(define-fn (c-src-tyOf (l (IrList (Block c))) (j Nat) (m Nat) (t Nat) (x Idx)) (Option Ty)
				(let ((n (idx-nat x)) (e (c-bk-en l j m t)) (k (c-bk-k l j)))
					(if (nat-lt n e)
						(let ((p (nat-pred (nat-sub e n))))
							(if (nat-lt p k) `(Some ,(irl-nth-or (c-bk-sig l j) (nat-pred (nat-sub k p)) '(tWord w1)))
								(match (c-src-def l j m t x) (('Some o) (c-src-resTy o)) ('None 'None))))
						'None)))
			(define-fn (c-src-arg (l (IrList (Block c))) (j Nat) (m Nat) (t Nat) (x Idx) (y Ty)) Bool
				(match (c-src-tyOf l j m t x) (('Some u) (c-src-tyEq u y)) ('None 'False)))
			# a declared heap of handle h
			(define-fn (c-src-heapAt (hs (IrList Heap)) (h Idx)) Bool
				(match hs ('nil 'False) (('pair ('heap g _ _ _) r) (if (c-idx-eq g h) 'True (c-src-heapAt r h)))))
			# `p4c_direct`: x is defined by an `fMem` of a declared heap, without arguments
			(define-fn (c-src-direct (l (IrList (Block c))) (d (Data c)) (j Nat) (m Nat) (t Nat) (x Idx)) Bool
				(match (c-src-def l j m t x)
					(('Some ('op ('fMem h) 'nil _)) (c-src-heapAt (c-p4-heaps d) h))
					(_ 'False)))
			# `fAddr v s`: a listed block of code value v and signature s
			(define-fn (c-src-blockAt (eqv (-> c c Bool)) (l (IrList (Block c))) (v c) (s (IrList Ty))) Bool
				(match l
					('nil 'False)
					(('pair ('block w u _) r)
						(if (bool-and (eqv w v) (sx-equal? u s)) 'True (c-src-blockAt eqv r v s)))))
			# `fTable h e`: a declared table of handle h and element type e
			(define-fn (c-src-tableAt (ts (IrList (Tab c))) (h Idx) (e Ty)) Bool
				(match ts
					('nil 'False)
					(('pair ('tab g u _) r) (if (bool-and (c-idx-eq g h) (c-src-tyEq u e)) 'True (c-src-tableAt r h e)))))
			(define-fn (c-src-w64 (l (IrList (Block c))) (j Nat) (m Nat) (t Nat) (x Idx)) Bool
				(c-src-arg l j m t x '(tWord w64)))
			# `p4c_midOk` at node (m, t): `p4c_op0`, `p4c_eff0`, `p4c_op1`, `p4c_eff1`
			(define-fn (c-src-mid (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (j Nat) (m Nat) (t Nat)) Bool
				(match (c-bk-node l j m t)
					(('Some ('op f a _))
						(bool-and (nat-lt (c-bk-en l j m t) (c-bk-fs))
							(match f
								(('fConst1 n) (bool-and (sx-equal? a 'nil) (nat-lt n 2)))
								(('fConst64 n) (bool-and (sx-equal? a 'nil) (nat-lt n (nat-pow2 64))))
								((or 'fEq64 'fAdd64 'fSub64 'fLtU64)
									(match a
										(('pair x ('pair y 'nil)) (bool-and (c-src-w64 l j m t x) (c-src-w64 l j m t y)))
										(_ 'False)))
								(('fAddr v s) (bool-and (sx-equal? a 'nil) (c-src-blockAt eqv l v s)))
								(('fTable h e) (bool-and (sx-equal? a 'nil) (c-src-tableAt (c-bk-dt (c-p4-old d)) h e)))
								(('fGet e)
									(match a
										(('pair x ('pair y 'nil))
											(bool-and (c-src-arg l j m t x `(tTable w64 ,e)) (c-src-w64 l j m t y)))
										(_ 'False)))
								(('fMem h) (bool-and (sx-equal? a 'nil) (c-src-heapAt (c-p4-heaps d) h)))
								((or 'fShr32 'fShl32 'fTrunc8)
									(match a (('pair x 'nil) (c-src-w64 l j m t x)) (_ 'False)))
								('fZext8 (match a (('pair x 'nil) (c-src-arg l j m t x '(tWord w8))) (_ 'False)))
								((or 'fLoad8 'fLoad64)
									(match a
										(('pair x ('pair y 'nil)) (bool-and (c-src-direct l d j m t x) (c-src-w64 l j m t y)))
										(_ 'False))))))
					(('Some ('eff f a _))
						(match a
							(('pair x ('pair y ('pair z 'nil)))
								(match f
									(('eSet e)
										(bool-and (c-src-arg l j m t x `(tTable w64 ,e))
											(bool-and (c-src-w64 l j m t y) (c-src-arg l j m t z e))))
									('eStore8
										(bool-and (c-src-direct l d j m t x)
											(bool-and (c-src-w64 l j m t y) (c-src-arg l j m t z '(tWord w8)))))
									('eStore64
										(bool-and (c-src-direct l d j m t x)
											(bool-and (c-src-w64 l j m t y) (c-src-w64 l j m t z))))))
							(_ 'False)))
					(_ 'False)))
			# a jump's arguments a against its target's signature s: `a`'s i-th has `s`'s i-th from the end
			(define-fn (c-src-jargs (is (List Nat)) (l (IrList (Block c))) (j Nat) (m Nat) (t Nat) (a (IrList Idx)) (s (IrList Ty))) Bool
				(match is
					('Nil 'True)
					(('Cons i r)
						(if (c-src-arg l j m t (irl-nth-or a i 'cz) (irl-nth-or s (nat-pred (nat-sub (irl-len s) i)) '(tWord w1)))
							(c-src-jargs r l j m t a s) 'False))))
			# a jump of arguments a to a target of signature s, the frame at e
			(define-fn (c-src-jmp (l (IrList (Block c))) (j Nat) (m Nat) (t Nat) (e Nat) (a (IrList Idx)) (s (IrList Ty))) Bool
				(bool-and (bool-and (nat-eq (irl-len a) (irl-len s)) (c-src-jargs (nat-range (irl-len s)) l j m t a s))
					(nat-le (nat-add e (irl-len s)) (c-bk-fs))))
			# `p4c_endOk` at node (m, t)
			(define-fn (c-src-end (l (IrList (Block c))) (j Nat) (m Nat) (t Nat)) Bool
				(let ((e (c-bk-en l j m t)))
					(match (c-bk-node l j m t)
						(('Some ('exit x)) (bool-and (c-src-arg l j m t x '(tWord w1)) (nat-le e (c-bk-fs))))
						(('Some ('jmp x a))
							(match (c-src-tyOf l j m t x)
								(('Some ('tCode s)) (c-src-jmp l j m t e a s))
								(_ 'False)))
						(_ 'False))))
			# the then-arm of a branch group, nodes 1 .. g - 1
			(define-fn (c-src-arm (eqv (-> c c Bool)) (ts (List Nat)) (l (IrList (Block c))) (d (Data c)) (j Nat) (m Nat) (g Nat)) Bool
				(match ts
					('Nil 'True)
					(('Cons t r)
						(if (match t
								('Z 'True)
								(_ (if (nat-eq (nat-inc t) g) (c-src-end l j m t) (c-src-mid eqv l d j m t))))
							(c-src-arm eqv r l d j m g) 'False))))
			# `p4c_grpOk` of group m
			(define-fn (c-src-grp (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (j Nat) (m Nat)) Bool
				(match (c-bk-node l j m 0)
					(('Some ('br x _ _))
						(let ((g (match (c-bk-body l j)
									(('Some b) (match (list-nth-or (c-bk-opt-list (c-bk-spine b)) m 'None) (('Some s) (c-bk-gl s)) ('None 0)))
									('None 0))))
							(bool-and (bool-and (c-src-arg l j m 0 x '(tWord w1)) (nat-le (c-bk-en l j m 0) (c-bk-fs)))
								(bool-and (nat-lt 1 g) (c-src-arm eqv (nat-range g) l d j m g)))))
					(_ (c-src-mid eqv l d j m 0))))
			(define-fn (c-src-grps (eqv (-> c c Bool)) (ms (List Nat)) (l (IrList (Block c))) (d (Data c)) (j Nat)) Bool
				(match ms ('Nil 'True) (('Cons m r) (if (c-src-grp eqv l d j m) (c-src-grps eqv r l d j) 'False))))
			# `p4c_blockOk` of block j
			(define-fn (c-src-block (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (j Nat)) Bool
				(let ((n (c-bk-n l j)))
					(bool-and (c-src-sigOk (nat-range (c-bk-k l j)) (c-bk-sig l j))
						(bool-and (c-src-end l j n 0) (c-src-grps eqv (nat-range n) l d j)))))
			(define-fn (c-src-blocks (eqv (-> c c Bool)) (js (List Nat)) (l (IrList (Block c))) (d (Data c))) Bool
				(match js ('Nil 'True) (('Cons j r) (if (c-src-block eqv l d j) (c-src-blocks eqv r l d) 'False))))
			# distinct code values: no later block has the code value of an earlier one
			(define-fn (c-src-bvNot (eqv (-> c c Bool)) (l (IrList (Block c))) (v c)) Bool
				(match l ('nil 'True) (('pair b r) (if (eqv (c-bk-bv b) v) 'False (c-src-bvNot eqv r v)))))
			(define-fn (c-src-bvs (eqv (-> c c Bool)) (l (IrList (Block c)))) Bool
				(match l ('nil 'True) (('pair b r) (if (c-src-bvNot eqv r (c-bk-bv b)) (c-src-bvs eqv r) 'False))))
			# `ir_val` of value v at type u, for a word type only a `wordV`
			(define-fn (c-src-val (eqv (-> c c Bool)) (l (IrList (Block c))) (u Ty) (v (Val c))) Bool
				(match u
					(('tWord w)
						(match v
							(('wordV n) (nat-lt n (nat-pow2 (match w ('w1 1) ('w8 8) ('w64 64)))))
							(_ 'False)))
					(('tCode s) (match v (('codeV c) (c-src-blockAt eqv l c s)) (_ 'False)))
					(_ 'True)))
			# block 0's entry values against its signature
			(define-fn (c-src-entry (eqv (-> c c Bool)) (s (IrList Ty)) (p (IrList (Val c))) (l (IrList (Block c)))) Bool
				(match s
					('nil 'True)
					(('pair u r)
						(match p
							(('pair v q) (if (c-src-val eqv l u v) (c-src-entry eqv r q l) 'False))
							(_ 'False)))))
			(define-fn (c-src-cells (eqv (-> c c Bool)) (vs (IrList (Val c))) (l (IrList (Block c))) (u Ty)) Bool
				(match vs ('nil 'True) (('pair v r) (if (c-src-val eqv l u v) (c-src-cells eqv r l u) 'False))))
			(define-fn (c-src-thNot (ts (IrList (Tab c))) (h Idx)) Bool
				(match ts ('nil 'True) (('pair ('tab g _ _) r) (if (c-idx-eq g h) 'False (c-src-thNot r h)))))
			# each table: a value type, `2^K` typed cells, a handle no later table has
			(define-fn (c-src-tabs (eqv (-> c c Bool)) (ts (IrList (Tab c))) (l (IrList (Block c))) (n Nat)) Bool
				(match ts
					('nil 'True)
					(('pair ('tab h u vs) r)
						(if (bool-and (bool-and (c-src-valTy u) (nat-eq (irl-len vs) n))
								(bool-and (c-src-cells eqv vs l u) (c-src-thNot r h)))
							(c-src-tabs eqv r l n) 'False))))
			# `bk_dataOk`
			(define-fn (c-src-data (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c))) Bool
				(let ((o (c-p4-old d)))
					(bool-and (nat-lt (c-bk-dk o) 32)
						(bool-and (bool-and (nat-le (c-bk-k l 0) (c-bk-fs)) (bool-and (nat-eq (irl-len (c-bk-dp o)) (c-bk-k l 0))
							(c-src-entry eqv (c-bk-sig l 0) (c-bk-dp o) l)))
							(c-src-tabs eqv (c-bk-dt o) l (c-bk-ncell o))))))
			(define-fn (c-src-bytes (bs (List Nat))) Bool
				(match bs ('Nil 'True) (('Cons b r) (if (nat-lt b 256) (c-src-bytes r) 'False))))
			# `p4c_heapsOk`: every heap has handle `fe_hM` (`cz`), so there is at most 1, with octets no more than its
			# declared length
			(define-fn (c-src-heaps (hs (IrList Heap))) Bool
				(match hs
					('nil 'True)
					(('pair ('heap h n _ bs) r)
						(bool-and (bool-and (c-idx-eq h 'cz) (nat-le (list-len bs) n))
							(bool-and (c-src-bytes bs) (match r ('nil 'True) (_ 'False)))))))
			# `p4c_src` but `ir_valid (bk_prog L)`
			(define-fn (c-p4c-src? (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c))) Bool
				(bool-and (nat-lt 0 (c-bk-nb l))
					(bool-and (bool-and (c-src-blocks eqv (nat-range (c-bk-nb l)) l d) (c-src-bvs eqv l))
						(bool-and (c-src-data eqv l d) (c-src-heaps (c-p4-heaps d))))))
			(define-fn (p4c-src-cv (l (IrList (Block CodeVal))) (d (Data CodeVal))) Bool (c-p4c-src? cv-eq l d)))))
