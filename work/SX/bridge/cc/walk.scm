# Bridges of the frontend walk's state: `Block c`, the traversal state `r34_st`, the start state `r34_z0`
(define-library (SX bridge cc walk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (SX bridge cc ty) sxc-arg)
		(only (SX bridge cc term) sxc-memT)
		(prefix (only (SX bridge cc data) F) SX/bridge/cc/data:)
		(prefix (only (SX bridge cc tmpl) F) SX/bridge/cc/tmpl:)
		(prefix (only (SX cc export fe walk) F) SX/cc/export/fe/walk:)
		(prefix (only (R3.1.3 top defs) F) R3.1.3/top/defs:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/walk"))
		(import-unit F SX/bridge/cc/data:F)
		(import-unit F SX/bridge/cc/tmpl:F)
		(import-unit F SX/cc/export/fe/walk:F)
		(import-unit F R3.1.3/top/defs:F)
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(define (p a b) `(sylc ir_pairEq ,a ,b))
		(define (ps a b) `(sylc ir_pairIsSet ,a ,b))
		(define (aq j h)
			(case j
				((1) `(Lsyl ws_fstEq (Lsyl sx_argsEq ,h)))
				((2) `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,h))))
				(else `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,h)))))))
		# `Block c`, `K` the decoding graph of wasm code
		(def F sxb_blk ((K X class)) class
			#"ir_block (sxb_ap (sxb_cvG K) (sx_arg1 X)) (sxb_ty (sx_arg2 X)) (sxb_tm (sxb_cvG K) (sx_arg3 X))")
		(def F sxb_blkG ((K class) (dummy x set)) class #"sxb_fn x (sxb_blk K x)")
		(theorem F sxb_blkCg ((K X Y class)) #"X = Y -> sxb_blk K X = sxb_blk K Y"
			(p `(sylc sxb_apEq ,refl ,(aq 1 'Lid)) (p `(Lsyl sxb_trEq ,(aq 2 'Lid)) `(Lsyl sxb_trEq ,(aq 3 'Lid)))))
		(theorem F pub sxb_blkBlock ((K V S B class))
			#"sxb_blk K (sx_block V S B) = ir_block (sxb_ap (sxb_cvG K) V) (sxb_ty S) (sxb_tm (sxb_cvG K) B)"
			`(ax_mp ir_czIsSet ,(p `(sylc sxb_apEq ,refl ,(sxc-arg 1 refl)) (p `(Lsyl sxb_trEq ,(sxc-arg 2 refl)) `(Lsyl sxb_trEq ,(sxc-arg 3 refl))))))
		(theorem F pub sxb_blkGAt ((K X class)) #"ws_isSet X -> ws_isSet (sxb_blk K X) -> sxb_ap (sxb_blkG K) X = sxb_blk K X"
			(with-dummies (x) '(sxb_apFn sxb_blkCg)))
		(theorem F pub sxc_blkT ((T X class)) #"sx_isc_Block T X -> X e. sxt_c_Block T" (sxc-memT (λ (h) `(Lsyl sx_indCong ,h)) 'sx_indSet))
		(theorem F pub sxc_codeT ((X class)) #"sx_isc_Code X -> X e. sxt_c_Code"
			(sxc-memT (λ (h) (let ((e `(Lsyl Teqeq1 (Lsyl sx_headEq ,h)))) `(aneqd (Lsyl sx_indCong ,h) (oreqd ,e ,e))))
				'(Lsyl sx_indSet anl)))
		# the traversal state: blocks, worklist of code, next function index
		(def F sxb_st ((K X class)) class #"r34_st (sxb_gl (sxb_blkG K) (sx_arg1 X)) (sxb_gl K (sx_arg2 X)) (natv (sx_arg3 X))")
		# a list's (typing equation) from its elements' (membership sethood equation), in the context `ir_isSet cz`
		(define (gl items)
			(if (null? items)
				'((La1i sx_isc_IrList_nil) (La1i sxb_glNil))
				(lets ((it (car items)) (r (gl (cdr items))))
					(list `(sylc sx_isc_IrList_pair ,(car it) ,(car r))
						`(mEqTrd (sxn_syl3 sxb_glCons ,(car it) ,(car r) ,(cadr it)) ,(p (caddr it) (cadr r)))))))
		(define (item m e rs) (list m `(sylc sxb_setEq ,(sym e) ,rs) e))
		# the block `(block a s t)` of the constants' bridges and typings, at `K = sxb_codeG`
		(define (blk a s t)
			(lets ((th (λ (n sfx) `(La1i ,(string->symbol (string-append "sxc_fe_" n sfx)))))
					(ty `(sxn_syl3 sx_isc_Block_block ,(th a "T") ,(th s "T") ,(th t "T")))
					(eb `(mEqTrd (La1i sxb_blkBlock) ,(p (th a "") (p (th s "") (th t "")))))
					(rs (ps (th a "S") (ps (th s "S") `(sylc sxb_setEq (La1i (! ,(string->symbol (string-append "sxc_fe_" t)) sxb_codeG)) (Lsyl sxb_tmSet ,(th t "T")))))))
				(item `(Lsyl sxc_blkT ,ty) `(mEqTrd (sylc sxb_blkGAt (Lsyl sx_indSet ,ty) (sylc sxb_setEq ,(sym eb) ,rs)) ,eb) rs)))
		(define (code t e rs) (item `(La1i (ax_mp ,t sxc_codeT)) `(mEqTrd (La1i (ax_mp ,t sxb_codeGAt)) (La1i ,e)) `(La1i ,rs)))
		(define blocks (gl (list (blk "aZf" "sZf" "tZf") (blk "aCp" "sCp" "tCp") (blk "aRet" "S0" "tHRet"))))
		(define codes
			(gl (list (code 'sxc_cInvokeT 'sxc_fe_cInvoke 'sxc_cInvokeS) (code 'sx_isc_Code_CNil 'sxb_codeNil '(ax_mp pZeroNat ws_natSet))
				(code 'sxc_cRetT 'sxc_fe_cRet 'sxc_cRetS))))
		(theorem F pub sxc_r34_z0 () #"sxb_st sxb_codeG c_r34_z0 = r34_z0"
			`(ax_mp ir_czIsSet
				(mEqTrd ,(p `(Lsyl sxb_glEq ,(sxc-arg 1 refl)) (p `(Lsyl sxb_glEq ,(sxc-arg 2 refl)) `(Lsyl natvEq ,(sxc-arg 3 refl))))
					,(p (cadr blocks) (p (cadr codes) '(La1i natv_Z))))))))
