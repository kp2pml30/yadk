# A code value's address: the SX `c_p4c_cv__at_cv_eq` against R3.1.3's `p4c_cv`, given sx-bridge's block sizes
(define-library (SX bridge cc cv)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(SX bridge nat tac)
		(prefix (only (SX bridge cc find) F) SX/bridge/cc/find:)
		(prefix (only (SX bridge nat p4c) F) SX/bridge/nat/p4c:)
		(prefix (only (SX bridge cc arith) F) SX/bridge/cc/arith:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/cv"))
		(import-unit F SX/bridge/cc/find:F)
		(import-unit F SX/bridge/nat/p4c:F)
		(import-unit F SX/bridge/cc/arith:F)
		(define (proj k n) (if (= n 1) 'Lid (apply an (if (= k (- n 1)) '(r) (append (map (λ (_) 'l) (iota 0 1 (- n 1 k))) (if (= k 0) '() '(r)))))))
		(define (curried n f) (fold (λ (p _) `(exp ,p)) (f (λ (k) (proj k n))) (iota 1 1 n)))
		(theorem F sxr_addrEq ((A B class)) #"A = B -> bk_addr A = bk_addr B" '(:steps (by cong)))
		(theorem F sxr_bsEq ((L A B class)) #"A = B -> p4c_bs L A = p4c_bs L B" '(:steps (by cong)))
		(theorem F pub sxr_p4c_cv ((X H class) (bound k j set))
			#"sx_isc_IrList (sxt_c_Block sxt_c_CodeVal) X -> sx_isc_CodeVal H -> sx_isc_IrList sxa_p4cBsT X ->
				A. k (sx_isNat k -> paLT (natv k) (natv (c_irl_len X)) -> p4c_gs (sxb_gl (sxb_blkG sxb_codeG) X) (natv k) (ms (bk_n (sxb_gl (sxb_blkG sxb_codeG) X) (natv k))) = natv (c_p4c_bsz (c_irl_nth_or X k sx_Z))) ->
				natv (c_p4c_cv__at_cv_eq X H) = p4c_cv (sxb_gl (sxb_blkG sxb_codeG) X) (sxb_ap (sxb_cvG sxb_codeG) H)"
			(curried 4 (λ (h)
				(lets ((nb `(sylc c_bk_blk__at_cv_eqTy ,(h 0) ,(h 1)))
						(bs (mp* '(!! sxa_p4cBs k) nb (h 2) (h 3) (mp* '(!! sxf_blkLt j) (h 0) (h 1))))
						(ad `(Lsyl sxc_bk_addr ,(mp* 'sxa_bsTy (h 2) nb)))
						(blk (mp* '(!! sxf_bk_blk j) (h 0) (h 1))))
					(tr `(Lsyl anr ,ad) `(Lsyl sxr_addrEq ,(tr bs `(Lsyl sxr_bsEq ,blk))))))))))
