# Bridges of the packed writer's body: `c_p4_oldBody` (slots and cells, over `sxbx_preT`, `sxbx_dpreT`) and `c_p4_body`
(define-library (bootstrap sx-compiler bridge p4body)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(only (bootstrap sx-compiler decode bytes) sxb-proj sxb-exps)
		(prefix (only (bootstrap sx-compiler bridge xg) F) bootstrap/sx-compiler/bridge/xg:)
		(prefix (only (bootstrap sx-compiler bridge arith) F) bootstrap/sx-compiler/bridge/arith:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/p4body"))
		(import-unit F bootstrap/sx-compiler/bridge/xg:F)
		(import-unit F bootstrap/sx-compiler/bridge/arith:F)
		(define refl '(La1i mEqId))
		(define (appl th ps) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'sylc th (car ps) (cadr ps)) (cddr ps)))
		(define hyps
			(string-append "sxc_hyp G T -> sx_isList (sxt_List sxt_Nat) X1 -> sx_isNat X2 -> sx_isList sxt_Nat X3 -> sx_isc_Data T X4 -> sxx_allSized T -> "
				"A. k (sx_isNat k -> paLT (natv k) (natv (list_len X1)) -> x_at E (natv k) = sxb_bytes (c_bk_slot (list_nth_or X1 k sx_Nil))) -> "
				"paLT (natv X2) (ms (natv (list_len X1))) -> "
				"A. k (sx_isNat k -> paLT (natv k) (natv (list_len X3)) -> x_at V (natv k) = natv (list_nth_or X3 k sx_Z)) -> "
				"paLT (natv (c_bk_ncells (c_p4_old X4))) (ms (natv (list_len X3))) -> "))
		# from the premises P: the slot and cell folds' claims, the cell count and the folds' bytes as a `bytes_cat`
		(define (parts p)
			(lets ((preR (mp* 'sxbx_preT (p 3) (p 2) (p 7) (p 8)))
					(nc (mp* 'sxc_bk_ncells (p 1) `(Lsyl c_p4_oldTy ,(p 5))))
					(ncN `(Lsyl anl ,nc))
					(dpreR (mp* 'sxbx_dpreT ncN (p 4) (p 9) (p 10)))
					(ncEq (tr `(Lsyl anr ,nc) `(Lsyl sxc_bk_ncellsEq (Lsyl sxc_p4_old ,(p 5)))))
					(cat (tr `(sylc sxc_bytesAppend (sylc c_xg_preTy ,(p 2) ,(p 3)) (sylc c_xg_dpreTy ,(p 4) ,ncN))
						`(sxn_syl3 ws_catEq ,refl (Lsyl ws_lenOf (Lsyl anr ,preR)) ,refl))))
				(list preR dpreR ncEq cat)))
		(define (old-body p)
			(lets ((ps (parts p)) (preR (car ps)) (dpreR (cadr ps)) (ncEq (caddr ps)) (cat (cadddr ps)))
				(tr cat `(sxn_syl3 ws_catEq (Lsyl anl ,preR) ,refl ,(tr `(Lsyl anl ,dpreR) `(Lsyl xg_dpreCong ,ncEq))))))
		(define (old-len p)
			(lets ((ps (parts p)) (preR (car ps)) (dpreR (cadr ps)) (ncEq (caddr ps)) (cat (cadddr ps)))
				(tr `(Lsyl ws_lenEq ,cat) `(Lsyl ws_lenOf (sylc seq_catSeq (Lsyl anr ,preR) (Lsyl anr ,dpreR)))
					`(sylc pAddEq ,refl (sylc pMulEq ,refl ,ncEq)))))
		(theorem F pub sxc_p4_oldBody ((G T E V X1 X2 X3 X4 class) (bound k set))
			(string-append hyps "sxb_bytes (c_p4_oldBody X1 X2 X3 X4) = p4_oldBody E (natv X2) V (sxb_data G X4)")
			(sxb-exps 9 (old-body (λ (k) (sxb-proj k 10)))))
		(theorem F pub sxc_p4_oldBodyLen ((G T E V X1 X2 X3 X4 class) (bound k set))
			(string-append hyps "ws_len (sxb_bytes (c_p4_oldBody X1 X2 X3 X4)) = p4_oldLen (natv X2) (sxb_data G X4)")
			(sxb-exps 9 (old-len (λ (k) (sxb-proj k 10)))))
		# the blob's bridge, not written yet, is the last premise
		(theorem F pub sxc_p4_body ((G T E V X1 X2 X3 X4 class) (bound k set))
			(string-append hyps "sxb_bytes (c_p4_blob X4 (c_p4_nh X4)) = p4_blob (sxb_data G X4) (p4_nh (sxb_data G X4)) -> "
				"sxb_bytes (c_p4_body X1 X2 X3 X4) = p4_body E (natv X2) V (sxb_data G X4)")
			(lets ((p (λ (k) (sxb-proj k 11)))
					(obT (appl 'c_p4_oldBodyTy (list (p 2) (p 3) (p 4) (p 5) (p 6))))
					(bT `(sylc c_p4_blobTy ,(p 5) (sylc c_p4_nhTy ,(p 5) ,(p 6)))))
				(sxb-exps 10 (tr `(sylc sxc_bytesAppend ,obT ,bT) `(sxn_syl3 ws_catEq ,(old-body p) ,(old-len p) ,(p 11))))))))
