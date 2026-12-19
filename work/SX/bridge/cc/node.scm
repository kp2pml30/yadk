# Walks of R3.1.3's node description `bk_node`: past a node with no edge there is no node
(define-library (SX bridge cc node)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 stagebe R3.2.3 x xiLib) F) R3.1.3/stagebe/R3.2.3/x/xiLib:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/node"))
		(import-unit F R3.1.3/stagebe/R3.2.3/x/xiLib:F)
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (L . l) (Ll l))
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		# conjunct K (0 the newest) of a context built by K + 1 additions, its base when K is past them
		(define (ctx k) (if (= k 0) 'anr (Ll (append (list 'anr) (rep 'anl k)))))
		(define (base k) (Ll (rep 'anl k)))
		# the spine: no edge out of node (M, 0), then no node (M + 1, 0)
		(theorem F pub sxbn_sNo ((L J M class) (x set) (bound k set) (hn #"~ iterEdge x k bk_sx"))
			#"pNat M -> bk_node L J M mz = x -> bk_node L J (ms M) mz = mz"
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
				`(exp @ Lsyl xi_nodeNone @ !! nexd b @ !! nexd m @ !! nexd k @ !! nexd t @ !! nexd u @
					mtd (La1i hn) @ exp @ !! opsUseNat n (Lsyl anl anl) @ !! opsUseSucc y @ !! opsUseZero e @
					!! opsUse v ,ev @ !! opsUse w (La1i (! xi_cp v w)) ,edge)))))
