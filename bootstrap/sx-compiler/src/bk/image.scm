# The slot table, the data cells and the image of the backend (`backend/amd64/step/defs`, `packed` and
# `packedWriter` of `backend/amd64/layout`, `backend/amd64/block/folds`) in SX. The old relations by index (slot `Q` of
# node `(J, M, T)`, cell `C`, octet `i`) become emission in order; each such def notes its bridge

(define-library (bootstrap sx-compiler src bk image)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (bootstrap sx-compiler src x86) (bootstrap sx-compiler src wr)
		(bootstrap sx-compiler src bk emit) (bootstrap sx-compiler src bk layout))
	(export sx-cc-bk-image
		c-bk-ltCode c-p4c-mcode c-p4c-jcode c-p4c-jcode-in c-p4c-jcode-out c-p4c-ureg c-p4c-uop c-p4c-ucode c-p4c-gcode
		c-p4c-lim64 c-p4c-direct c-p4c-ins c-p4c-node-slots c-p4c-group c-p4c-E-spine c-p4c-E-blocks c-p4-eUd2 c-p4-st c-p4c-E c-p4c-enc
		c-p4c-frame c-p4c-cells c-p4c-tabs c-p4c-DV c-bk-slot c-xg-pre c-xg-dpre c-p4-blob c-p4-oldBody c-p4-body
		c-bk-patch c-p4-image c-p4c-image c-p4c-ok c-p4c-compile)
	(begin
		(define-sx sx-cc-bk-image (sx-cc-bk-layout)
			# DESC slot graph `Q = k /\ E = ..`, k = 0 .. 13: `nth Q (c_bk_ltCode X Y Z) = E <-> bk_ltCode X Y Z Q E`
			(define-fn (c-bk-ltCode (x Nat) (y Nat) (z Nat)) (List (List Nat))
				`(Cons ,(c-bk-eLd (c-x-rcx) x) (Cons ,(c-bk-eLd (c-x-rax) y) (Cons ,(c-bk-eSub (c-x-rax) (c-x-rcx))
					(Cons ,(c-bk-eShr (c-bk-sh63)) (Cons ,(c-bk-eMovR (c-x-rcx) (c-x-rdx)) (Cons ,(c-bk-eMovR (c-x-rax) (c-x-rcx))
					(Cons ,(c-bk-eShr (c-bk-sh63)) (Cons ,(c-bk-eMovR (c-x-rcx) (c-x-rax)) (Cons ,(c-bk-eLd (c-x-rcx) x)
					(Cons ,(c-bk-eShr (c-bk-sh63)) (Cons ,(c-bk-eSub (c-x-rax) (c-x-rcx)) (Cons ,(c-bk-eJrcxz 18)
					(Cons ,(c-bk-eMovR (c-x-rax) (c-x-rdx)) (Cons ,(c-bk-eSt (c-x-rdx) z) Nil)))))))))))))))
			# DESC slot graph, Q = 0 .. 6, with `p4c_total L` given as tot
			(define-fn (c-p4c-mcode (tot Nat) (d (Data c)) (n Nat) (x Idx) (y Idx)) (List (List Nat))
				`(Cons ,(c-bk-eLd (c-x-rcx) (c-p4c-xa tot n y)) (Cons ,(c-bk-eShr (c-bk-dk (c-p4-old d)))
					(Cons ,(c-bk-eJrcxz 28) (Cons ,(c-bk-eMovI (c-x-rcx) 0) (Cons ,(c-bk-eJmp)
					(Cons ,(c-bk-eLd (c-x-rcx) (c-p4c-xa tot n y)) (Cons ,(c-bk-eLd (c-x-rdx) (c-p4c-xa tot n x)) Nil))))))))
			# Q = 2 t + 1, 2 t + 2: argument t to frame cell N + t
			(define-fn (c-p4c-jcode-in (tot Nat) (n Nat) (a (IrList Idx)) (t Nat)) (List (List Nat))
				(match a
					('nil 'Nil)
					(('pair y r)
						`(Cons ,(c-bk-eLd (c-x-rax) (c-p4c-xa tot n y))
							(Cons ,(c-bk-eSt (c-x-rax) (c-p4c-ca tot (nat-add n t))) ,(c-p4c-jcode-in tot n r (nat-inc t)))))))
			# Q = 2 (len + t) + 1, 2 (len + t) + 2: frame cell N + t to frame cell t
			(define-fn (c-p4c-jcode-out (tot Nat) (n Nat) (ts (List Nat))) (List (List Nat))
				(match ts
					('Nil 'Nil)
					(('Cons t r)
						`(Cons ,(c-bk-eLd (c-x-rax) (c-p4c-ca tot (nat-add n t)))
							(Cons ,(c-bk-eSt (c-x-rax) (c-p4c-ca tot t)) ,(c-p4c-jcode-out tot n r))))))
			# DESC slot graph with `E. t`, Q = 1 .. 4 len A: `nth (Q - 1) (c_p4c_jcode ..) = E <-> p4c_jcode .. Q E`
			(define-fn (c-p4c-jcode (tot Nat) (n Nat) (a (IrList Idx))) (List (List Nat))
				(list-append (c-p4c-jcode-in tot n a 0) (c-p4c-jcode-out tot n (nat-range (irl-len a)))))
			(define-fn (c-p4c-ureg (f (Op c))) Nat (match f ((or 'fShr32 'fShl32) (c-x-rcx)) (_ (c-x-rax))))
			(define-fn (c-p4c-uop (f (Op c))) (List Nat)
				(match f ('fShr32 (c-bk-eShr 32)) ('fShl32 (c-p4-eShl32)) (_ (c-p4-eZx8))))
			# DESC slot graph, Q = 0 .. 2
			(define-fn (c-p4c-ucode (f (Op c)) (x Nat) (z Nat)) (List (List Nat))
				`(Cons ,(c-bk-eLd (c-p4c-ureg f) x) (Cons ,(c-p4c-uop f) (Cons ,(c-bk-eSt (c-p4c-ureg f) z) Nil))))
			# DESC slot graph, Q = 0 .. 15
			(define-fn (c-p4c-gcode (x Nat) (y Nat) (z Nat)) (List (List Nat))
				`(Cons ,(c-bk-eLd (c-x-rcx) y) (Cons ,(c-bk-eShr (c-bk-sh63)) (Cons ,(c-bk-eJrcxz 28)
					(Cons ,(c-bk-eMovI (c-x-rcx) 0) (Cons ,(c-bk-eJmp) (Cons ,(c-bk-eLd (c-x-rcx) y)
					(Cons ,(c-bk-eMovI (c-x-rax) z) (Cons ,(c-bk-eSub (c-x-rax) (c-x-rcx)) (Cons ,(c-bk-eShr (c-bk-sh63))
					(Cons ,(c-bk-eMovI (c-x-rax) 1) (Cons ,(c-bk-eSub (c-x-rax) (c-x-rcx)) (Cons ,(c-bk-eJrcxz 28)
					(Cons ,(c-bk-eMovI (c-x-rcx) 0) (Cons ,(c-bk-eJmp) (Cons ,(c-bk-eLd (c-x-rdx) x)
					(Cons ,(c-bk-eLd (c-x-rcx) y) Nil)))))))))))))))))
			# `p4c_lim64 Z`: the octet addresses below it are those of 8 octets within the length Z
			(define-fn (c-p4c-lim64 (z Nat)) Nat (nat-sub z 7))
			# DESC `E. r p4c_direct L D J M T X r`: the heap of the handle of the `mem` result that index x names in
			# env (the defining operation of each environment cell, newest first); 0 where there is none
			(define-fn (c-p4c-direct (d (Data c)) (env (List (Option (Term c)))) (x Idx)) Nat
				(match (list-nth-or env (idx-nat x) 'None)
					(('Some ('op ('fMem h) 'nil _)) (c-p4c-hix d h))
					(_ 0)))
			# DESC `p4c_ins L D J M T Q E` for node x at environment size n: its slots in phase order, fewer where the
			# old relation gives none
			(define-fn (c-p4c-ins (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (j Nat) (m Nat)
					(n Nat) (env (List (Option (Term c)))) (x (Term c))) (List (List Nat))
				(let ((z (c-p4c-ca tot n)))
					(match x
						(('op f a _)
							(match f
								((or ('fConst1 v) ('fConst64 v))
									`(Cons ,(c-bk-eMovI (c-x-rax) v) (Cons ,(c-bk-eSt (c-x-rax) z) Nil)))
								(('fAddr v _)
									`(Cons ,(c-bk-eMovI (c-x-rax) (c-p4c-cv eqv l v)) (Cons ,(c-bk-eSt (c-x-rax) z) Nil)))
								(('fTable h _)
									`(Cons ,(c-bk-eMovI (c-x-rax) (c-p4c-ta tot d (c-bk-tix (c-p4-old d) h)))
										(Cons ,(c-bk-eSt (c-x-rax) z) Nil)))
								(('fMem h)
									`(Cons ,(c-bk-eMovI (c-x-rax) (c-p4c-ha tot d (c-p4c-hix d h))) (Cons ,(c-bk-eSt (c-x-rax) z) Nil)))
								((or 'fAdd64 'fSub64 'fEq64 ('fGet _) 'fLtU64 'fLoad8 'fLoad64)
									(match a
										(('pair u ('pair w 'nil))
											(let ((xu (c-p4c-xa tot n u)) (xw (c-p4c-xa tot n w)))
												(match f
													('fAdd64
														`(Cons ,(c-bk-eLd (c-x-rax) xu) (Cons ,(c-bk-eLd (c-x-rcx) xw)
															(Cons ,(c-bk-eAdd (c-x-rcx) (c-x-rax)) (Cons ,(c-bk-eSt (c-x-rax) z) Nil)))))
													('fSub64
														`(Cons ,(c-bk-eLd (c-x-rax) xu) (Cons ,(c-bk-eLd (c-x-rcx) xw)
															(Cons ,(c-bk-eSub (c-x-rcx) (c-x-rax)) (Cons ,(c-bk-eSt (c-x-rax) z) Nil)))))
													('fEq64
														`(Cons ,(c-bk-eLd (c-x-rax) xu) (Cons ,(c-bk-eLd (c-x-rcx) xw)
															(Cons ,(c-bk-eSub (c-x-rax) (c-x-rcx)) (Cons ,(c-bk-eMovI (c-x-rax) 1)
															(Cons ,(c-bk-eJrcxz 18) (Cons ,(c-bk-eMovI (c-x-rax) 0) (Cons ,(c-bk-eSt (c-x-rax) z) Nil))))))))
													(('fGet _)
														(list-append (c-p4c-mcode tot d n u w)
															`(Cons ,(c-bk-eLdx) (Cons ,(c-bk-eSt (c-x-rax) z) Nil))))
													('fLtU64 (c-bk-ltCode xu xw z))
													('fLoad64
														(list-append (c-p4c-gcode xu xw (c-p4c-lim64 (c-p4-hlen d (c-p4c-direct d env u))))
															`(Cons ,(c-p4-eLoad64) (Cons ,(c-bk-eSt (c-x-rax) z) Nil))))
													(_
														(list-append (c-p4c-gcode xu xw (c-p4-hlen d (c-p4c-direct d env u)))
															`(Cons ,(c-p4-eLoad8) (Cons ,(c-bk-eSt (c-x-rax) z) Nil)))))))
										(_ 'Nil)))
								((or 'fZext8 'fTrunc8 'fShr32 'fShl32)
									(match a
										(('pair u 'nil) (c-p4c-ucode f (c-p4c-xa tot n u) z))
										(_ 'Nil)))))
						(('eff e a _)
							(match a
								(('pair u ('pair w ('pair v 'nil)))
									(match e
										(('eSet _)
											(list-append (c-p4c-mcode tot d n u w)
												`(Cons ,(c-bk-eLd (c-x-rax) (c-p4c-xa tot n v)) (Cons ,(c-bk-eStx) Nil))))
										('eStore8
											(list-append
												(c-p4c-gcode (c-p4c-xa tot n u) (c-p4c-xa tot n w) (c-p4-hlen d (c-p4c-direct d env u)))
												`(Cons ,(c-bk-eLd (c-x-rax) (c-p4c-xa tot n v)) (Cons ,(c-p4-eStore8) Nil))))
										('eStore64
											(list-append
												(c-p4c-gcode (c-p4c-xa tot n u) (c-p4c-xa tot n w) (c-p4c-lim64 (c-p4-hlen d (c-p4c-direct d env u))))
												`(Cons ,(c-bk-eLd (c-x-rax) (c-p4c-xa tot n v)) (Cons ,(c-p4-eStore64) Nil))))))
								(_ 'Nil)))
						(('exit u)
							`(Cons ,(c-bk-eLd (c-x-rdi) (c-p4c-xa tot n u)) (Cons ,(c-bk-eMovI (c-x-rax) (c-x-exitNr))
								(Cons ,(c-bk-eSys) Nil))))
						(('jmp u a)
							`(Cons ,(c-bk-eLd (c-x-rcx) (c-p4c-xa tot n u)) ,(list-append (c-p4c-jcode tot n a) `(Cons ,(c-bk-eJmp) Nil))))
						(('br u _ _)
							`(Cons ,(c-bk-eLd (c-x-rcx) (c-p4c-xa tot n u)) (Cons ,(c-bk-eJrcxz 28)
								(Cons ,(c-bk-eMovI (c-x-rcx) (c-bk-addr (c-p4c-idx l j m 1 0))) (Cons ,(c-bk-eJmp)
								(Cons ,(c-bk-eMovI (c-x-rcx) (c-bk-addr (c-p4c-idx l j (nat-inc m) 0 0))) (Cons ,(c-bk-eJmp) Nil))))))))))
			# the `p4c_size` slots of a node, 'Nil (zero octets) where the relation gives none
			(define-fn (c-p4c-node-slots (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (j Nat) (m Nat)
					(n Nat) (env (List (Option (Term c)))) (x (Term c))) (List (List Nat))
				(list-take-pad (c-p4c-ins eqv l d tot j m n env x) (c-p4c-size x) 'Nil))
			# the nodes of a group in order, each operation adding its result to the environment
			(define-fn (c-p4c-group (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (j Nat) (m Nat)
					(n Nat) (env (List (Option (Term c)))) (g (List (Term c)))) (List (List Nat))
				(match g
					('Nil 'Nil)
					(('Cons x r)
						(list-append (c-p4c-node-slots eqv l d tot j m n env x)
							(match x
								(('op _ _ _) (c-p4c-group eqv l d tot j m (nat-inc n) `(Cons (Some ,x) ,env) r))
								(_ (c-p4c-group eqv l d tot j m n env r)))))))
			(define-fn (c-p4c-E-spine (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (j Nat) (m Nat)
					(n Nat) (env (List (Option (Term c)))) (sp (List (Term c)))) (List (List Nat))
				(match sp
					('Nil 'Nil)
					(('Cons s r)
						(list-append (c-p4c-group eqv l d tot j m n env (c-bk-group s))
							(match s
								(('op _ _ _) (c-p4c-E-spine eqv l d tot j (nat-inc m) (nat-inc n) `(Cons (Some ,s) ,env) r))
								(_ (c-p4c-E-spine eqv l d tot j (nat-inc m) n env r)))))))
			(define-fn (c-p4c-E-blocks (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (j Nat)
					(bs (IrList (Block c)))) (List (List Nat))
				(match bs
					('nil 'Nil)
					(('pair b r)
						(match b
							(('block _ s t)
								(let ((k (irl-len s)))
									(list-append (c-p4c-E-spine eqv l d tot j 0 k (list-rep k 'None) (c-bk-spine t))
										(c-p4c-E-blocks eqv l d tot (nat-inc j) r))))))))
			(define-fn (c-p4-eUd2) (List Nat) (c-bk-e2 (c-x-escape) (c-x-ud2b)))
			# DESC slot graph, Q = 0 .. 20: `nth Q (c_p4_st T D) = E <-> p4_st T D Q E`
			(define-fn (c-p4-st (t Nat) (d (Data c))) (List (List Nat))
				`(Cons ,(c-bk-eMovI (c-x-rax) (c-x-mmapNr)) (Cons ,(c-bk-eMovI (c-x-rdi) (c-p4-ma t d))
					(Cons ,(c-bk-eMovI (c-x-rsi) (c-p4-rend t d)) (Cons ,(c-bk-eMovI (c-x-rdx) 0)
					(Cons ,(c-bk-eMovI (c-x-r10) (c-x-mapReserve)) (Cons ,(c-bk-eMovI (c-x-r9) 0) (Cons ,(c-bk-eSys)
					(Cons ,(c-bk-eMovI (c-x-rcx) (c-p4-ma t d)) (Cons ,(c-bk-eSub (c-x-rax) (c-x-rcx)) (Cons ,(c-bk-eJrcxz 18)
					(Cons ,(c-p4-eUd2) (Cons ,(c-bk-eMovI (c-x-rax) (c-x-mmapNr)) (Cons ,(c-bk-eMovI (c-x-rsi) (c-p4-extent t d))
					(Cons ,(c-bk-eMovI (c-x-rdx) (c-x-protRW)) (Cons ,(c-bk-eMovI (c-x-r10) (c-x-mapCommit)) (Cons ,(c-bk-eSys)
					(Cons ,(c-bk-eMovI (c-x-r11) 0) (Cons ,(c-bk-eMovI (c-x-rcx) (c-p4-ma t d)) (Cons ,(c-bk-eSub (c-x-rax) (c-x-rcx))
					(Cons ,(c-bk-eJrcxz 18) (Cons ,(c-p4-eUd2) Nil))))))))))))))))))))))
			# DESC index graph: the startup's `p4_k0` slots, then 4 nested `E.` (block, group, node, phase), in their
			# order: `p4c_E (to L) (to D) = graph (c_p4c_E L D)`, slot `p4c_idx L j m t q` the q-th of node (j, m, t)
			(define-fn (c-p4c-E (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c))) (List (List Nat))
				(list-append (c-p4-st (c-p4c-total l) d) (c-p4c-E-blocks eqv l d (c-p4c-total l) 0 l)))
			(define-fn (c-p4c-enc (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (y Ty) (x (Val c))) Nat
				(match y
					(('tCode _) (match x (('codeV v) (c-p4c-cv eqv l v)) (_ 0)))
					(('tTable _ _) (match x (('handleV h) (c-p4c-ta tot d (c-bk-tix (c-p4-old d) h))) (_ 0)))
					(('tMem _) (match x (('handleV h) (c-p4c-ha tot d (c-p4c-hix d h))) (_ 0)))
					(('tWord _) (match x (('wordV w) w) (_ 0)))))
			# frame cells cs: cell C below `bk_k L mz` holds entry value `K - 1 - C`, the others 0
			(define-fn (c-p4c-frame (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (cs (List Nat))) (List Nat)
				(match cs
					('Nil 'Nil)
					(('Cons cell r)
						(let ((k (c-bk-k l 0)))
							`(Cons ,(if (nat-lt cell k)
									(let ((i (nat-pred (nat-sub k cell))))
										(c-p4c-enc eqv l d tot (irl-nth-or (c-bk-sig l 0) i '(tWord w1))
											(irl-nth-or (c-bk-dp (c-p4-old d)) i '(wordV 0))))
									0)
								,(c-p4c-frame eqv l d tot r))))))
			(define-fn (c-p4c-cells (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (y Ty) (vs (List (Val c))))
					(List Nat)
				(match vs
					('Nil 'Nil)
					(('Cons v r) `(Cons ,(c-p4c-enc eqv l d tot y v) ,(c-p4c-cells eqv l d tot y r)))))
			(define-fn (c-irl-list (l (IrList t))) (List t)
				(match l ('nil 'Nil) (('pair x r) `(Cons ,x ,(c-irl-list r)))))
			(define-fn (c-p4c-tabs (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c)) (tot Nat) (ts (IrList (Tab c))))
					(List Nat)
				(match ts
					('nil 'Nil)
					(('pair t r)
						(match t
							(('tab _ y vs)
								(list-append
									(c-p4c-cells eqv l d tot y (list-take-pad (c-irl-list vs) (c-bk-ncell (c-p4-old d)) '(wordV 0)))
									(c-p4c-tabs eqv l d tot r)))))))
			# DESC graph of `p4c_dcell`: `p4c_DV (to L) (to D) = graph (c_p4c_DV L D)` below `bk_ncells`
			(define-fn (c-p4c-DV (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c))) (List Nat)
				(let ((tot (c-p4c-total l)))
					(list-append (c-p4c-frame eqv l d tot (nat-range (c-bk-fs))) (c-p4c-tabs eqv l d tot (c-bk-dt (c-p4-old d))))))
			(define-fn (c-bk-slot (s (List Nat))) (List Nat) (list-take-pad s (c-bk-ten) 0))
			(define-fn (c-xg-pre-slots (e (List (List Nat)))) (List Nat)
				(match e ('Nil 'Nil) (('Cons s r) (list-append (c-bk-slot s) (c-xg-pre-slots r)))))
			# DESC index graph `10 k + j`: `to_bytes (c_xg_pre E N) = xg_pre (graph E) (natv N)`
			(define-fn (c-xg-pre (e (List (List Nat))) (n Nat)) (List Nat) (c-xg-pre-slots (list-take-pad e n 'Nil)))
			(define-fn (c-xg-dpre-cells (v (List Nat))) (List Nat)
				(match v ('Nil 'Nil) (('Cons x r) (list-append (c-wr-le64 x) (c-xg-dpre-cells r)))))
			# DESC index graph `8 c + j`: `to_bytes (c_xg_dpre V N) = xg_dpre (graph V) (natv N)`
			(define-fn (c-xg-dpre (v (List Nat)) (n Nat)) (List Nat) (c-xg-dpre-cells (list-take-pad v n 0)))
			(define-fn (c-p4-blob-heaps (hs (IrList Heap)) (r Nat)) (List Nat)
				(match hs
					('nil 'Nil)
					(('pair h rest)
						(match r
							('Z 'Nil)
							(_ (match h (('heap _ _ _ b) (list-append b (c-p4-blob-heaps rest (nat-pred r))))))))))
			# DESC index graph with `E. k j`: `to_bytes (c_p4_blob D R) = p4_blob (to D) (natv R)` where every heap
			# keeps at most its length of octets, all of them but the last exactly that
			(define-fn (c-p4-blob (d (Data c)) (r Nat)) (List Nat) (c-p4-blob-heaps (c-p4-heaps d) r))
			(define-fn (c-p4-oldBody (e (List (List Nat))) (t Nat) (v (List Nat)) (d (Data c))) (List Nat)
				(list-append (c-xg-pre e t) (c-xg-dpre v (c-bk-ncells (c-p4-old d)))))
			(define-fn (c-p4-body (e (List (List Nat))) (t Nat) (v (List Nat)) (d (Data c))) (List Nat)
				(list-append (c-p4-oldBody e t v d) (c-p4-blob d (c-p4-nh d))))
			(define-fn (c-bk-patch-at (m (List Nat)) (i Nat)) (List Nat)
				(match m
					('Nil (list-append (list-rep i 0) '(Cons 7 Nil)))
					(('Cons b r) (match i ('Z `(Cons 7 ,r)) (_ `(Cons ,b ,(c-bk-patch-at r (nat-pred i))))))))
			# DESC index graph, octet `0x44` set to 7: `to_bytes (c_bk_patch M) = bk_patch (to_bytes M)` for M of at
			# least `0x44` octets
			(define-fn (c-bk-patch (m (List Nat))) (List Nat) (c-bk-patch-at m #x44))
			(define-fn (c-p4-image (e (List (List Nat))) (t Nat) (v (List Nat)) (d (Data c))) (List Nat)
				(c-bk-patch (c-wr-image (c-bk-T0) (c-bk-Z0) (c-bk-Z0) 1 (c-p4-body e t v d))))
			(define-fn (c-p4c-image (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c))) (List Nat)
				(c-p4-image (c-p4c-E eqv l d) (c-p4c-total l) (c-p4c-DV eqv l d) d))
			# the decidable part of `p4c_ok`; `p4c_src` is the bridge's hypothesis
			(define-fn (c-p4c-ok (l (IrList (Block c))) (d (Data c))) Bool
				(bool-and (nat-lt (c-x-addr (c-p4-extent (c-p4c-total l) d)) #x80000000) (c-p4-resOk (c-p4c-total l) d)))
			# `p4c_src (to L) (to D) -> to_Out (c_p4c_compile L D) = p4c_compile (to L) (to D)`
			(define-fn (c-p4c-compile (eqv (-> c c Bool)) (l (IrList (Block c))) (d (Data c))) Out
				(if (c-p4c-ok l d) `(ok ,(c-p4c-image eqv l d)) 'err)))))
