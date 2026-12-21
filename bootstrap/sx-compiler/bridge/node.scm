# Walks of R3.1.3's node description `bk_node`: past a node with no edge there is no node
(define-library (bootstrap sx-compiler bridge node)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model yair irData) ir_numSet ir_numNe)
		(prefix (only (backend amd64 block xiLib) F) backend/amd64/block/xiLib:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/node"))
		(import-unit F backend/amd64/block/xiLib:F)
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (L . l) (Ll l))
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		# conjunct K (0 the newest) of a context built by K + 1 additions, its base when K is past them
		(define (ctx k) (if (= k 0) 'anr (Ll (append (list 'anr) (rep 'anl k)))))
		(define (base k) (Ll (rep 'anl k)))
		# `G -> C` from a closed `P1 -> .. -> C` and proofs of `G -> Pi`
		(define (app thm . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,thm) ps))
		# `G -> ~ iterEdge x k R` for `G -> x = ir_pair TAG Y`, TAG the numeral `tag` (not 0, 1, 2), `sy` proving
		# `G -> ir_isSet Y`; R is bk_sx (`sx` true) or bk_tx
		(define (no-edge sx tag eq sy)
			(lets ((tagset (ir_numSet tag))
					(ne (λ (t ps) `(mtd ,(app 'ir_pairNe1 `(La1i ,tagset) sy `(La1i ,(ir_numSet t)) `(La1i ,ps) `(La1i ,(ir_numNe tag t)))
						(exp (mEqTrd (opsSym (Lsyl ,eq anl)) anr)))))
					(s3 '(ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))))
				(if sx
					`(mtbird (La1i (!! xi_sxAt f a i b)) @ Lsyl (bi2i notor) @
						iand (!! nexd f @ !! nexd a @ Lsyl (bi2i notor) (iand ,(ne 0 s3) ,(ne 1 s3))) (!! nexd i @ !! nexd b ,(ne 2 s3)))
					`(mtbird (La1i (!! xi_txAt f a i c)) @ Lsyl (bi2i notor) @
						iand (!! nexd f @ !! nexd a @ Lsyl (bi2i notor) (iand ,(ne 0 s3) ,(ne 1 s3))) (!! nexd i @ !! nexd c ,(ne 2 s3))))))
		(theorem F pub sxbn_jmpS ((X A class) (x k set)) #"ir_isSet X -> ir_isSet A -> x = ir_jmp X A -> ~ iterEdge x k bk_sx"
			`(exp @ exp ,(no-edge #t 3 'anr (app 'ir_pairIsSet '(Lsyl anl anl) '(Lsyl anr anl)))))
		(theorem F pub sxbn_jmpT ((X A class) (x k set)) #"ir_isSet X -> ir_isSet A -> x = ir_jmp X A -> ~ iterEdge x k bk_tx"
			`(exp @ exp ,(no-edge #f 3 'anr (app 'ir_pairIsSet '(Lsyl anl anl) '(Lsyl anr anl)))))
		(theorem F pub sxbn_exitS ((X class) (x k set)) #"ir_isSet X -> x = ir_exit X -> ~ iterEdge x k bk_sx"
			`(exp ,(no-edge #t 4 'anr 'anl)))
		(theorem F pub sxbn_exitT ((X class) (x k set)) #"ir_isSet X -> x = ir_exit X -> ~ iterEdge x k bk_tx"
			`(exp ,(no-edge #f 4 'anr 'anl)))
		# the spine: no edge out of node (M, 0), then no node (M + 1, 0)
		(theorem F pub sxbn_sNo ((G wff) (L J M class) (x set) (bound k set) (hn #"G -> ~ iterEdge x k bk_sx"))
			#"G -> pNat M -> bk_node L J M mz = x -> bk_node L J (ms M) mz = mz"
			(lets ((c5 (base 5)) (phi `(Lsyl anr ,c5)) (g `(Lsyl anl ,c5))
					(zs (ctx 3)) (n (ctx 4)) (p (ctx 1)) (ze (ctx 2)) (w (ctx 0))
					# in the context before v: y = ms M, m = ms M, the node before k
					(phi3 `(Lsyl anr ,(base 3))) (zs3 (ctx 1))
					(ys `(opsSucTag ,zs3 (Lsyl anr ,(ctx 2))))
					(my `(mEqTrd ,(L 'anr 'anl phi3) (opsSym ,ys)))
					(fy `(mpbid (Lsyl foldL (Lsyl (bi1i mSetEq) ,my)) ,(L 'anl 'anl 'anr phi3)))
					(ev `(sylc xi_foldSuccE ,zs3 ,fy))
					(zm `(Lsyl mZeroBridge ,ze))
					(fz `(mpbid (Lsyl foldR (Lsyl eqcom ,w)) (Lsyl foldZero ,ze)))
					(nv `(Lsyl xi_nodeVal (iand (iand ,(L 'anl 'anl phi) (Lsyl anr ,n))
						(iand (iand (Lsyl anl ,p) ,zm) ,fz))))
					(xw `(mEqTrd (opsSym (Lsyl anr ,g)) ,nv))
					(vx `(sylc eqtr (Lsyl eqcom ,w) (Lsyl eqcom (Lsyl (bi1i mSetEq) ,xw))))
					(edge `(mpbid (Lsyl edgeL ,vx) (Lsyl anr ,p))))
				`(exp @ exp @ Lsyl xi_nodeNone @ !! nexd b @ !! nexd m @ !! nexd k @ !! nexd t @ !! nexd u @
					mtd (Lsyl hn (Lsyl anl anl)) @ exp @ !! opsUseNat n ,(L 'anr 'anl 'anl) @ !! opsUseSucc y @ !! opsUseZero e @
					!! opsUse v ,ev @ !! opsUse w (La1i (! xi_cp v w)) ,edge)))
		# a then-arm: no edge out of node (M, T), then no node (M, T + 1)
		(theorem F pub sxbn_tNo ((G wff) (L J M T class) (x set) (bound k set) (hn #"G -> ~ iterEdge x k bk_tx"))
			#"G -> pNat T -> bk_node L J M T = x -> bk_node L J M (ms T) = mz"
			(lets ((c3 (base 3)) (phi `(Lsyl anr ,c3)) (g `(Lsyl anl ,c3)) (zs (ctx 1)) (n (ctx 2)) (p (ctx 0))
					# in the context before v: y = ms T, t = ms T, the node before k
					(phi2 `(Lsyl anr ,(base 2)))
					(ys `(opsSucTag ,(ctx 0) (Lsyl anr ,(ctx 1))))
					(ty `(mEqTrd ,(L 'anr 'anl 'anr phi2) (opsSym ,ys)))
					(fy `(mpbid (Lsyl foldL (Lsyl (bi1i mSetEq) ,ty)) ,(L 'anr 'anr phi2)))
					(ev `(sylc xi_foldSuccE ,(ctx 0) ,fy))
					(nv `(Lsyl xi_nodeVal (iand ,(L 'anl phi)
						(iand (iand ,(L 'anl 'anl 'anr phi) (Lsyl anr ,n)) (Lsyl anl ,p)))))
					(xv `(mEqTrd (opsSym (Lsyl anr ,g)) ,nv))
					(edge `(mpbird (Lsyl edgeL (Lsyl (bi1i mSetEq) ,xv)) (Lsyl anr ,p))))
				`(exp @ exp @ Lsyl xi_nodeNone @ !! nexd b @ !! nexd m @ !! nexd s @ !! nexd t @ !! nexd k @
					mtd (Lsyl hn (Lsyl anl anl)) @ exp @ !! opsUseNat n ,(L 'anr 'anl 'anl) @ !! opsUseSucc y @ !! opsUse v ,ev ,edge)))
		(theorem F sxbn_cgS ((L J M A class) (x set))
			#"x = A -> (bk_node L J (pAdd M x) mz = mz <-> bk_node L J (pAdd M A) mz = mz)"
			'(Lsyl Teqeq1 @ Lsyl xi_k_bk_node_2 @ sylc pAddEq (La1i mEqId) Lid))
		(theorem F sxbn_cgT ((L J M T A class) (x set))
			#"x = A -> (bk_node L J M (pAdd T x) = mz <-> bk_node L J M (pAdd T A) = mz)"
			'(Lsyl Teqeq1 @ Lsyl xi_k_bk_node_3 @ sylc pAddEq (La1i mEqId) Lid))
		# empty from (M, 0) or (M, T) on: by induction, each step by sxbn_sNo, sxbn_tNo at the empty node
		(define (zero cg kn no ne)
			(lets ((ez '(Lsyl mZeroBridge anr)) (pm (L 'anl 'anl 'anl 'anl)) (py (L 'anr 'anl 'anl))
					(pv (L 'anr 'anl)))
				`(exp @ !! interpIndD x y ,cg ,cg ,cg ,cg (mEqTrd (Lsyl ,kn (Lsyl pAdd0 anl)) anr) @
					exp @ !! opsUseZero e @
					mEqTrd (Lsyl ,kn (sylc pAddS ,pm ,py)) @
					Lmpd (mEqTrd ,pv (opsSym ,ez)) @ Lmpd (sylc pAddNat ,pm ,py) @
					!! ,no k (Lsyl (ax_mp ,ne Lcon2) ,ez))))
		(theorem F pub sxbn_sZero ((L J M K class))
			#"pNat M -> bk_node L J M mz = mz -> pNat K -> bk_node L J (pAdd M K) mz = mz"
			(zero 'sxbn_cgS 'xi_k_bk_node_2 'sxbn_sNo 'xi_sxNe))
		(theorem F pub sxbn_tZero ((L J M T K class))
			#"pNat T -> bk_node L J M T = mz -> pNat K -> bk_node L J M (pAdd T K) = mz"
			(zero 'sxbn_cgT 'xi_k_bk_node_3 'sxbn_tNo 'xi_txNe))))
