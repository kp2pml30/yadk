# Bridges of the frontend walk's state: `Block c`, the traversal state `r34_st`, the start state `r34_z0`
(define-library (bootstrap sx-compiler bridge walk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler bridge ty) sxc-arg)
		(only (bootstrap sx-compiler bridge term) sxc-memT)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(prefix (only (bootstrap sx-compiler bridge data) F) bootstrap/sx-compiler/bridge/data:)
		(prefix (only (bootstrap sx-compiler bridge tmpl) F) bootstrap/sx-compiler/bridge/tmpl:)
		(prefix (only (bootstrap sx-compiler bridge front) F) bootstrap/sx-compiler/bridge/front:)
		(prefix (only (bootstrap sx-compiler export fe walk) F) bootstrap/sx-compiler/export/fe/walk:)
		(prefix (only (bootstrap sx-compiler export bk layout) F) bootstrap/sx-compiler/export/bk/layout:)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:)
		(prefix (only (e2e defs) F) e2e/defs:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/walk"))
		(import-unit F bootstrap/sx-compiler/bridge/data:F)
		(import-unit F bootstrap/sx-compiler/bridge/tmpl:F)
		(import-unit F bootstrap/sx-compiler/bridge/front:F)
		(import-unit F bootstrap/sx-compiler/export/fe/walk:F)
		(import-unit F bootstrap/sx-compiler/export/bk/layout:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(import-unit F e2e/defs:F)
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
					,(p (cadr blocks) (p (cadr codes) '(La1i natv_Z))))))
		# the Code/Instr group's rule disjuncts in order: (shape bound-variables head)
		(define (sy . parts) (string->symbol (apply string-append (map (λ (p) (if (symbol? p) (symbol->string p) p)) parts))))
		(define (str x) (if (symbol? x) (symbol->string x) x))
		(define shapes
			(append
				(map (λ (K) (list 'eq '() K)) '(A32 A64 S32 S64 E32 E64 Z32 Z64 Ret Size))
				(map (λ (K) (list 'n1 '(a) K)) '(C32 C64 Get Set))
				(map (λ (K) (list 'blk '(a b) K)) '(Block Loop))
				(map (λ (K) (list 'n1 '(a) K)) '(Br BrIf Call))
				(map (λ (K) (list 'n2 '(a b) K)) '(Load Store))
				'((eq () CNil) (cons (a b) CCons))))
		(define tags '(C32 C64 A32 A64 S32 S64 E32 E64 Z32 Z64 Get Set Block Loop Br BrIf Call Ret Load Store Size))
		(define (idx x l) (if (eq? (car l) x) 0 (+ 1 (idx x (cdr l)))))
		(define (join l s) (fold (λ (acc x) (string-append acc s x)) (car l) (cdr l)))
		(define (shape-stmt s X)
			(lets ((K (str (caddr s))) (e (λ (args) (string-append X " = sx_" K args))))
				(case (car s)
					((eq) (e ""))
					((n1) (string-append "E. a (sx_isNat a /\\ " (e " a") ")"))
					((n2) (string-append "E. a E. b (sx_isNat a /\\ (sx_isNat b /\\ " (e " a b") "))"))
					((blk) (string-append "E. a E. b (sx_isc_Seq sxt_c_ValTy a /\\ (sx_isc_Code b /\\ " (e " a b") "))"))
					(else (string-append "E. a E. b (sx_isc_Instr a /\\ (sx_isc_Code b /\\ " (e " a b") "))")))))
		(define (inv-stmt X) (join (map (λ (s) (shape-stmt s X)) shapes) " \\/ "))
		# per shape, in the context `G /\ case`: the path of `X = ..`
		(define (shape-ye s)
			(case (car s) ((eq) 'anr) ((n1) '(Lsyl anr anr)) (else '(Lsyl anr (Lsyl anr anr)))))
		(define t1 '(Lsyl anl anr))
		(define t2 '(Lsyl anl (Lsyl anr anr)))
		# a case of `eord` over the shapes, from its body in the context `G /\ case`
		(define (wrap s body)
			(if (null? (cadr s)) `(exp ,body)
				`(Lcom12 @ ,@(apply append (map (λ (v) `(!! eex ,v @)) (cadr s))) Lcom12 @ exp ,body)))
		(define (eords bs) (fold (λ (acc b) `(eord ,acc ,b)) (car bs) (cdr bs)))
		(define (hd ye) `(mEqTrd (Lsyl sx_headEq ,ye) (La1i sx_headNode)))
		(define (hq h) `(Lsyl Teqeq1 (Lsyl sx_headEq ,h)))
		(define (code-cong h) (let ((e (hq h))) `(aneqd (Lsyl sx_indCong ,h) (oreqd ,e ,e))))
		(define (instr-cong h)
			(let ((e (hq h))) `(aneqd (Lsyl sx_indCong ,h) ,(fold (λ (acc _) `(oreqd ,acc ,e)) e (cdr tags)))))
		# `~ sx_head Y = sym_H` for each H of `hs` (a disjunction) from `hk: sx_head Y = sym_K`
		(define (ne1 hk K H) `(mtbird (Lsyl Teqeq1 ,hk) (La1i ,(sx-sym-ne K H))))
		(define (nh hk K hs) (fold (λ (acc H) `(Lsyl (bi2i notor) (iand ,acc ,(ne1 hk K H)))) (ne1 hk K (car hs)) (cdr hs)))
		# the tags `ws_tK` are numerals: `~ ws_tK = ws_tJ`
		(define (nat n) (if (= n 0) 'pZeroNat `(ax_mp ,(nat (- n 1)) pSuccNat)))
		(define (ne k j)
			(if (= j 0) `(ax_mp ,(nat (- k 1)) pPeano1)
				`(mtbir (ax_mp ,(nat (- j 1)) (ax_mp ,(nat (- k 1)) pPeano2)) ,(ne (- k 1) (- j 1)))))
		(define (tne k j) (if (> k j) (ne k j) `(ax_mp ,(ne j k) (con3 Teqcom))))
		(define (tag-set K) `(ax_mp ,(nat (idx K tags)) ws_natSet))
		(define mzs '(ax_mp pZeroNat ws_natSet))
		# inversion of the Code/Instr group
		(theorem F sxw_inv ((X class) (bound a b set)) (string-append "sx_ind sxr_c_Instr X -> " (inv-stmt "X"))
			(lets ((all '(Lsyl anl (Lsyl anr anl))) (xe '(Lsyl Teqcom (Lsyl anl anl)))
					(at (λ (m) `(sylc sx_allAt ,all ,m)))
					(one (λ (s)
						(case (car s)
							((eq) `(exp (mEqTrd ,xe anr)))
							((n1) `(!! eximd a @ exp @ iand ,t1 (mEqTrd ,xe (Lsyl anr anr))))
							((n2) `(!! eximd a @ !! eximd b @ exp @ iand ,t1 (iand ,t2 (mEqTrd ,xe (Lsyl anr (Lsyl anr anr))))))
							((blk) `(!! eximd a @ !! eximd b @ exp @ iand ,t1
								(iand (iand ,(at t2) (Lsyl anl (Lsyl anr (Lsyl anr anr)))) (mEqTrd ,xe (Lsyl anr (Lsyl anr (Lsyl anr anr)))))))
							(else `(!! eximd a @ !! eximd b @ exp @ iand (iand ,(at t1) ,t2)
								(iand (iand ,(at '(Lsyl anl (Lsyl anr (Lsyl anr anr)))) (Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anr anr)))))
									(mEqTrd ,xe (Lsyl anr (Lsyl anr (Lsyl anr (Lsyl anr anr)))))))))))
					(ms (map one shapes)))
				`(Lsyl (!! eex x @ imp @ Lcom12 @ !! eex j @ Lcom12 @ exp @ Lmpd (Lsyl (bi1i (!! sxbr_codeAt a b)) (Lsyl anr anr))
						,(fold (λ (acc m) `(orimd ,acc ,m)) (car ms) (cdr ms)))
					(ax_mp sxr_c_InstrMono (!! sx_indInv x j z)))))
		(theorem F sxw_codeInv ((C class))
			#"sx_isc_Code C -> C = sx_CNil \/ sx_isc_Instr (sx_arg1 C) /\ (sx_isc_Code (sx_arg2 C) /\ C = sx_CCons (sx_arg1 C) (sx_arg2 C))"
			(lets ((one (λ (s)
						(lets ((K (caddr s)) (ye (shape-ye s)))
							(wrap s
								(case K
									((CNil) '(Lsyl orl anr))
									((CCons)
										(lets ((a1 (sxc-arg 1 ye)) (a2 (sxc-arg 2 ye)))
											`(Lsyl orr (iand (mpbird ,(instr-cong a1) ,t1)
												(iand (mpbird ,(code-cong a2) ,t2) (mEqTrd ,ye (sylc sx_CCons_eq ,(sym a1) ,(sym a2))))))))
									(else `(sylc absurd ,(nh (hd ye) K '(CCons CNil)) (Lsyl anr anl)))))))))
				`(Lmpd (Lsyl sxw_inv anl) ,(eords (map one shapes)))))
		(theorem F sxw_instrNC ((I class)) #"sx_isc_Instr I -> ~ sx_head I = sym_CCons"
			`(Lsyl ,(fold (λ (acc K) `(eori ,acc ,(ne1 'Lid K 'CCons))) (ne1 'Lid (car tags) 'CCons) (cdr tags)) anr))
		(theorem F sxw_fst0 () #"ws_fst mz = mz"
			'(ax_mp tru @ Lsyl (bi2i df_cleq) @ !! iald x @ ibid
				(La1i @ Lsyl (!! eex t @ !! eex p @ Lsyl (absurd mNoBits) anr) (bi1i ws_fstAt))
				(La1i @ absurd mNoBits)))
		(theorem F sxw_snd0 () #"ws_snd mz = mz"
			'(ax_mp tru @ Lsyl (bi2i df_cleq) @ !! iald x @ ibid
				(La1i @ Lsyl (!! eex t @ !! eex p @ Lsyl (absurd mNoBits) anr) (bi1i ws_sndAt))
				(La1i @ absurd mNoBits)))
		# the tag of a decoded instruction: `ws_fst (sxb_code I) = ws_tX <-> sx_head I = sym_X`
		(define (tag-proof X)
			(lets ((xi (idx X tags))
					(one (λ (s)
						(lets ((K (caddr s)) (ye (shape-ye s)))
							(wrap s
								(case K
									((CCons) `(sylc absurd (Lsyl sxw_instrNC anl) ,(hd ye)))
									((CNil)
										(lets ((ci `(mEqTrd (Lsyl sxb_trEq anr) (La1i sxb_codeNil)))
												(f0 `(mEqTrd (Lsyl ws_fstEq ,ci) (La1i sxw_fst0))))
											`(binthd (mtbird (Lsyl Teqeq1 ,f0) (La1i ,(tne 0 xi))) ,(ne1 (hd 'anr) 'CNil X))))
									(else
										(lets ((ie (case (car s)
													((eq) `(La1i ,(sy "sxb_inst" K)))
													((n1) `(Lsyl ,(sy "sxb_inst" K) ,t1))
													(else `(sylc ,(sy "sxb_inst" K) ,t1 ,t2))))
												(fk `(mEqTrd (Lsyl ws_fstEq (mEqTrd (Lsyl sxb_trEq ,ye) ,ie)) (La1i ws_fstPr)))
												(hk (hd ye)))
											(if (eq? K X) `(bithd ,fk ,hk)
												`(binthd (mtbird (Lsyl Teqeq1 ,fk) (La1i ,(tne (idx K tags) xi))) ,(ne1 hk K X)))))))))))
				`(Lmpd (Lsyl sxw_inv anl) ,(eords (map one shapes)))))
		(theorem F sxw_tagBlock ((I class)) #"sx_isc_Instr I -> (ws_fst (sxb_code I) = ws_tBlock <-> sx_head I = sym_Block)"
			(tag-proof 'Block))
		(theorem F sxw_tagLoop ((I class)) #"sx_isc_Instr I -> (ws_fst (sxb_code I) = ws_tLoop <-> sx_head I = sym_Loop)"
			(tag-proof 'Loop))
		(theorem F sxw_tagBr ((I class)) #"sx_isc_Instr I -> (ws_fst (sxb_code I) = ws_tBr <-> sx_head I = sym_Br)"
			(tag-proof 'Br))
		(theorem F sxw_tagBrIf ((I class)) #"sx_isc_Instr I -> (ws_fst (sxb_code I) = ws_tBrIf <-> sx_head I = sym_BrIf)"
			(tag-proof 'BrIf))
		# the immediates of `block`/`loop` and `br`/`br_if`, context `sx_isc_Instr I /\ head`
		(define (pay-proof xs)
			(lets ((one (λ (s)
						(lets ((K (caddr s)) (ye (shape-ye s)))
							(wrap s
								(cond
									((not (memq K xs)) `(sylc absurd ,(nh (hd ye) K xs) (Lsyl anr anl)))
									((eq? (car s) 'blk)
										(lets ((a2 (sxc-arg 2 ye))
												(ce `(mEqTrd (Lsyl sxb_trEq ,ye) (sylc ,(sy "sxb_inst" K) ,t1 ,t2)))
												(ss `(mEqTrd (Lsyl ws_sndEq (mEqTrd (Lsyl ws_sndEq ,ce) (La1i ws_sndPr))) (La1i ws_sndPr))))
											`(iand (mpbird ,(code-cong a2) ,t2) (mEqTrd ,ss (Lsyl sxb_trEq ,(sym a2))))))
									(else
										(lets ((a1 (sxc-arg 1 ye))
												(ce `(mEqTrd (Lsyl sxb_trEq ,ye) (Lsyl ,(sy "sxb_inst" K) ,t1)))
												(ss `(mEqTrd (Lsyl ws_sndEq ,ce) (La1i ws_sndPr))))
											`(iand (mpbird (Lsyl sx_indCong ,a1) ,t1) (mEqTrd ,ss (Lsyl natvEq ,(sym a1))))))))))))
				`(exp @ Lmpd (Lsyl sxw_inv (Lsyl anl anl)) ,(eords (map one shapes)))))
		(theorem F sxw_pBlk ((I class))
			#"sx_isc_Instr I -> sx_head I = sym_Block \/ sx_head I = sym_Loop -> sx_isc_Code (sx_arg2 I) /\ ws_snd (ws_snd (sxb_code I)) = sxb_code (sx_arg2 I)"
			(pay-proof '(Block Loop)))
		(theorem F sxw_pBr ((I class)) #"sx_isc_Instr I -> sx_head I = sym_Br -> sx_isNat (sx_arg1 I) /\ ws_snd (sxb_code I) = natv (sx_arg1 I)"
			(pay-proof '(Br)))
		(theorem F sxw_pBrIf ((I class)) #"sx_isc_Instr I -> sx_head I = sym_BrIf -> sx_isNat (sx_arg1 I) /\ ws_snd (sxb_code I) = natv (sx_arg1 I)"
			(pay-proof '(BrIf)))
		(theorem F sxw_set ((A class)) #"ws_isSet A -> fe_set A = A" 'ws_ifT)
		# `fe_set A = V` from `e: A = V` and `s: ws_isSet V`
		(define (fset e s) `(mEqTrd (Lsyl sxw_set (sylc sxb_setEq ,(sym e) ,s)) ,e))
		# contexts of a successor slot: `sx_isc_Code C /\ C = sx_CNil`, and `sx_isc_Code C /\ (I typed /\ (R typed /\ C =
		# sx_CCons I R))` reached by path `b`
		(define cn '(mEqTrd (Lsyl sxb_trEq anr) (La1i sxb_codeNil)))
		(define hn (hd 'anr))
		(define ncc (ne1 hn 'CNil 'CCons))
		(define op0 `(mEqTrd (Lsyl ws_fstEq (mEqTrd (Lsyl ws_fstEq ,cn) (La1i sxw_fst0))) (La1i sxw_fst0)))
		(define (nop X) `(mtbird (Lsyl Teqeq1 ,op0) (La1i ,(tne 0 (idx X tags)))))
		(define (ia b) `(Lsyl anl (Lsyl anr ,b)))
		(define (cr b) `(Lsyl anl (Lsyl anr (Lsyl anr ,b))))
		(define (ce b) `(Lsyl anr (Lsyl anr (Lsyl anr ,b))))
		(define (cc b) `(mEqTrd (Lsyl sxb_trEq ,(ce b)) (sylc sxb_codeCons ,(ia b) ,(cr b))))
		(define (hc b) (hd (ce b)))
		(define (fc b) `(mEqTrd (Lsyl ws_fstEq ,(cc b)) (La1i ws_fstPr)))
		(define (opc b) `(Lsyl ws_fstEq ,(fc b)))
		(define (imm b) `(Lsyl ws_sndEq ,(fc b)))
		(define (rest b) `(mEqTrd (Lsyl ws_sndEq ,(cc b)) (La1i ws_sndPr)))
		(define (rs b) `(Lsyl sxb_codeSet (Lsyl anl ,(cr b))))
		(define (slot pn pc) `(Lmpd sxw_codeInv (eord (exp ,pn) (exp ,pc))))
		(theorem F sxw_s1 ((C class)) #"sx_isc_Code C -> sx_isc_Code (c_r34_s1 C) /\ sxb_code (c_r34_s1 C) = r34_s1 (sxb_code C)"
			(lets ((en `(Lsyl ws_ifT ,hn))
					(sn `(mEqTrd (Lsyl ws_sndEq ,cn) (La1i sxw_snd0)))
					(ec `(Lsyl ws_ifF ,(ne1 (hc 'Lid) 'CCons 'CNil))))
				(slot
					`(iand (mpbird ,(code-cong en) (La1i sx_isc_Code_CNil))
						(mEqTrd (mEqTrd (Lsyl sxb_trEq ,en) (La1i sxb_codeNil)) ,(sym (fset sn `(La1i ,mzs)))))
					`(iand (mpbird ,(code-cong ec) ,(cr 'Lid)) (mEqTrd (Lsyl sxb_trEq ,ec) ,(sym (fset (rest 'Lid) (rs 'Lid))))))))
		(theorem F pub sxc_r34_s1 ((C class)) #"sx_isc_Code C -> sxb_code (c_r34_s1 C) = r34_s1 (sxb_code C)" '(Lsyl anr sxw_s1))
		(theorem F sxw_or2 ((p q r wff)) #"p -> q \/ r -> p /\ q \/ p /\ r" '(exp (bi1i andi)))
		(theorem F sxw_nor ((p q r wff)) #"~ (q \/ r) -> ~ (p /\ q \/ p /\ r)" '(ax_mp (ax_mp anr (ax_mp anr orim)) con3))
		(theorem F sxw_nor1 ((p q r wff)) #"~ p -> ~ (p /\ q \/ p /\ r)" '(ax_mp (eori anl anl) con3))
		# both conditions false: the slot repeats `c_r34_s1`/`r34_s1`; `g` the path of `sx_isc_Code C`
		(define (fb g sxf oldf)
			(lets ((e `(Lsyl ws_ifF ,sxf)) (s1 `(Lsyl sxw_s1 ,g)))
				`(iand (mpbird ,(code-cong e) (Lsyl anl ,s1))
					(mEqTrd (Lsyl sxb_trEq ,e) (mEqTrd (Lsyl anr ,s1) ,(sym `(Lsyl ws_ifF ,oldf)))))))
		(define (tagq X b) `(bitrd (Lsyl Teqeq1 ,(opc b)) (Lsyl ,(sy "sxw_tag" X) ,(ia b))))
		(theorem F sxw_s2 ((C class)) #"sx_isc_Code C -> sx_isc_Code (c_r34_s2 C) /\ sxb_code (c_r34_s2 C) = r34_s2 (sxb_code C)"
			(lets ((old (λ (b) `(oreqd ,(tagq 'Block b) ,(tagq 'Loop b))))
					(lv `(Lsyl ws_ifT (sylc sxw_or2 ,(hc 'anl) anr)))
					(pay `(sylc sxw_pBlk ,(ia 'anl) anr))
					(val `(mEqTrd (Lsyl ws_sndEq ,(imm 'anl)) (Lsyl anr ,pay)))
					(vs `(Lsyl sxb_codeSet (Lsyl anl (Lsyl anl ,pay)))))
				(slot
					(fb 'anl `(Lsyl sxw_nor1 ,ncc) `(Lsyl (bi2i notor) (iand ,(nop 'Block) ,(nop 'Loop))))
					`(casesd
						(exp (iand (mpbird ,(code-cong lv) (Lsyl anl ,pay))
							(mEqTrd (Lsyl sxb_trEq ,lv) ,(sym `(mEqTrd (Lsyl ws_ifT (mpbird ,(old 'anl) anr)) ,(fset val vs))))))
						(exp ,(fb '(Lsyl anl anl) '(Lsyl sxw_nor anr) `(mtbird ,(old 'anl) anr)))))))
		(theorem F pub sxc_r34_s2 ((C class)) #"sx_isc_Code C -> sxb_code (c_r34_s2 C) = r34_s2 (sxb_code C)" '(Lsyl anr sxw_s2))
		# `fe_brCode D R` is a set
		(define (brs d r) `(sylc ws_prSet (sylc ws_prSet (La1i ,(tag-set 'Br)) (Lsyl ws_natSet (Lsyl natvNat ,d))) ,r))
		(theorem F sxw_s3 ((C class)) #"sx_isc_Code C -> sx_isc_Code (c_r34_s3 C) /\ sxb_code (c_r34_s3 C) = r34_s3 (sxb_code C)"
			(lets ((lv `(Lsyl ws_ifT (iand ,(hc 'anl) anr)))
					(pay `(sylc sxw_pBrIf ,(ia 'anl) anr))
					(sv `(sylc sxc_fe_brCode (Lsyl anl ,pay) ,(cr 'anl)))
					(bv `(sylc ws_prEq (sylc ws_prEq ,refl (mEqTrd ,(imm 'anl) (Lsyl anr ,pay))) ,(rest 'anl))))
				(slot
					(fb 'anl `(Lsyl (ax_mp anl con3) ,ncc) (nop 'BrIf))
					`(casesd
						(exp (iand (mpbird ,(code-cong lv) (sylc c_fe_brCodeTy (Lsyl anl ,pay) ,(cr 'anl)))
							(mEqTrd (Lsyl sxb_trEq ,lv)
								(mEqTrd ,sv ,(sym `(mEqTrd (Lsyl ws_ifT (mpbird ,(tagq 'BrIf 'anl) anr)) ,(fset bv (brs `(Lsyl anl ,pay) (rs 'anl)))))))))
						(exp ,(fb '(Lsyl anl anl) '(Lsyl (ax_mp anr con3) anr) `(mtbird ,(tagq 'BrIf 'anl) anr)))))))
		(theorem F pub sxc_r34_s3 ((C class)) #"sx_isc_Code C -> sxb_code (c_r34_s3 C) = r34_s3 (sxb_code C)" '(Lsyl anr sxw_s3))
		(theorem F sxw_s4 ((C class)) #"sx_isc_Code C -> sx_isc_Code (c_r34_s4 C) /\ sxb_code (c_r34_s4 C) = r34_s4 (sxb_code C)"
			(lets ((out `(Lsyl ws_ifT (iand ,(hc 'anl) anr)))
					(pay `(sylc sxw_pBr ,(ia 'anl) anr))
					(immd `(mEqTrd ,(imm 'anl) (Lsyl anr ,pay)))
					(opt `(mpbird ,(tagq 'Br 'anl) anr))
					# the argument `d` of `br` is `sx_Z`
					(nz `(mEqTrd (Lsyl natvEq (sylc sxc_natHeadZ (Lsyl anl (Lsyl ,pay anl)) anr)) (La1i natv_Z)))
					(zv `(mEqTrd (Lsyl ,out anl) (Lsyl ws_ifT anr)))
					(s1 '(Lsyl sxw_s1 (Lsyl anl (Lsyl anl anl))))
					(zcase `(iand (mpbird ,(code-cong zv) (Lsyl anl ,s1))
						(mEqTrd (Lsyl sxb_trEq ,zv)
							(mEqTrd (Lsyl anr ,s1) ,(sym `(Lsyl ws_ifF (Lsyl (ax_mp anr con3) (Lsyl notnot1 (mEqTrd (Lsyl ,immd anl) ,nz)))))))))
					# it is not
					(natd `(Lsyl anl (Lsyl ,pay anl)))
					(nd `(Lsyl (ax_mp ,(hd 'Lid) con3) anr))
					(pt `(Lsyl nat_predTy ,natd))
					(oldt `(iand (Lsyl ,opt anl) (mtbird (Lsyl Teqeq1 (Lsyl ,immd anl)) (sylc sxa_nvz ,natd ,nd))))
					(pred `(mEqTrd (Lsyl ws_predEq (Lsyl ,immd anl))
						(mEqTrd (Lsyl ws_predEq ,(sym `(sylc sxa_predV ,natd ,nd))) (Lsyl ws_predS (Lsyl natvNat ,pt)))))
					(bv `(sylc ws_prEq (sylc ws_prEq ,refl ,pred) ,refl))
					(sxv `(mEqTrd (Lsyl ,out anl) (Lsyl ws_ifF anr)))
					(sv `(mEqTrd (sylc sxc_fe_brCode ,pt (La1i sx_isc_Code_CNil)) (sylc ws_prEq ,refl (La1i sxb_codeNil))))
					(ncase `(iand (mpbird ,(code-cong sxv) (sylc c_fe_brCodeTy ,pt (La1i sx_isc_Code_CNil)))
						(mEqTrd (Lsyl sxb_trEq ,sxv)
							(mEqTrd ,sv ,(sym `(mEqTrd (Lsyl ws_ifT ,oldt) ,(fset bv (brs pt `(La1i ,mzs))))))))))
				(slot
					(fb 'anl `(Lsyl (ax_mp anl con3) ,ncc) `(Lsyl (ax_mp anl con3) ,(nop 'Br)))
					`(casesd
						(exp (casesd (exp ,zcase) (exp ,ncase)))
						(exp ,(fb '(Lsyl anl anl) '(Lsyl (ax_mp anr con3) anr) `(Lsyl (ax_mp anl con3) (mtbird ,(tagq 'Br 'anl) anr))))))))
		(theorem F pub sxc_r34_s4 ((C class)) #"sx_isc_Code C -> sxb_code (c_r34_s4 C) = r34_s4 (sxb_code C)" '(Lsyl anr sxw_s4))
		(theorem F pub sxc_r34_push ((C W class))
			#"sx_isc_Code C -> sx_isc_IrList sxt_c_Code W -> sxb_gl sxb_codeG (c_r34_push C W) = r34_push (sxb_code C) (sxb_gl sxb_codeG W)"
			(lets ((node (λ (k acc)
						(lets ((sk `(Lsyl ,(sy "sxw_s" (number->string k)) anl)) (t `(Lsyl anl ,sk)) (m `(Lsyl sxc_codeT ,t))
								(ga `(Lsyl sxb_codeGAt ,t))
								(st `(sylc sxb_setEq ,(sym ga) (Lsyl sxb_codeSet (Lsyl anl ,t)))))
							(list `(sylc sx_isc_IrList_pair ,m ,(car acc))
								`(mEqTrd (sxn_syl3 sxb_glCons ,m ,(car acc) ,st) ,(p `(mEqTrd ,ga (Lsyl anr ,sk)) (cadr acc)))))))
					(r (fold (λ (acc k) (node k acc)) (list 'anr refl) '(4 3 2 1))))
				`(exp ,(cadr r))))
		# the state's parts, sets
		(define st-inv '(Lsyl anr sx_isc_StateInv))
		(define st-b `(Lsyl sxb_glSet (Lsyl anl ,st-inv)))
		(define st-w `(Lsyl sxb_glSet (Lsyl anl (Lsyl anr ,st-inv))))
		(define st-i `(Lsyl ws_natSet (Lsyl natvNat (Lsyl anr (Lsyl anr ,st-inv)))))
		(theorem F pub sxc_r34_B ((K U class)) #"sx_isc_State U -> sxb_gl (sxb_blkG K) (c_r34_B U) = r34_B (sxb_st K U)"
			(sym `(sylc sxb_fstPr ,st-b ,(ps st-w st-i))))
		(theorem F pub sxc_r34_W ((K U class)) #"sx_isc_State U -> sxb_gl K (c_r34_W U) = r34_W (sxb_st K U)"
			(sym `(mEqTrd (Lsyl sxb_fstCg (sylc sxb_sndPr ,st-b ,(ps st-w st-i))) (sylc sxb_fstPr ,st-w ,st-i))))
		(theorem F pub sxc_r34_I ((K U class)) #"sx_isc_State U -> natv (c_r34_I U) = r34_I (sxb_st K U)"
			(sym `(mEqTrd (Lsyl sxb_sndCg (sylc sxb_sndPr ,st-b ,(ps st-w st-i))) (sylc sxb_sndPr ,st-w ,st-i))))
		# the value of a graph at any `Y` is a set: `E` at `Y` or empty
		(theorem F pub sxw_apSet ((bound y set) (E (class y)) (Y EY class) (h #"y = Y -> E = EY")) #"ws_isSet (sxb_ap (sxb_fn y E) Y)"
			(lets ((inj '(Lsyl ws_prInj (sylc Teqtr (Lsyl Teqcom anll) anr)))
					(res `(iand (sylc sxb_setEq (Lsyl Teqcom (Lsyl anl ,inj)) (La1i ws_setSet))
						(sylc sxb_setEq (mEqTrd (Lsyl anr ,inj) (Lsyl h (Lsyl Teqcom (Lsyl anl ,inj)))) (La1i ws_setSet))))
					(kk `(Lsyl (!! eex w @ !! eex p @ Lsyl (imp @ Lcom12 @ !! eex y @ Lcom12 @ exp ,res)
							(iand (iand anl anrr) (Lsyl (bi1i sxb_fnAt) anrl)))
						(bi1i (!! sxb_apAt w p))))
					(apz `(Lsyl (bi2i (!! df_cleq z)) @ !! iald z @ ibid (exp @ sylc absurd anl (Lsyl ,kk anr)) (La1i @ absurd mNoBits))))
				`(cases (sylc sxb_setEq ,(sym '(sylc (sxb_apFn h) anl anr)) anr) (sylc sxb_setEq ,(sym apz) (La1i ,mzs)))))
		(theorem F pub sxw_cvSet ((K X class)) #"ws_isSet (sxb_ap (sxb_cvG K) X)" (with-dummies (x) '(sxw_apSet sxb_cvCg)))
		(theorem F sxw_iltCg ((X Y class)) #"X = Y -> (sx_isc_IrList__c_Ty X <-> sx_isc_IrList__c_Ty Y)"
			`(aneqd sx_indCong (oreqd ,(hq 'Lid) ,(hq 'Lid))))
		(theorem F sxw_iltT ((X class)) #"sx_isc_IrList sxt_c_Ty X -> sx_isc_IrList__c_Ty X"
			(lets ((e (hq '(bi2i mSetEq)))
					(ty `(Lsyl (bi1i (!! mBeta x (aneqd (Lsyl sx_indCong (bi2i mSetEq)) (oreqd (oreqd (oreqd ,e ,e) ,e) ,e)))) anll))
					(ih '(Lsyl (bi1i (!! mBeta x (Lsyl sxw_iltCg (bi2i mSetEq)))) anr)))
				`(Lsyl (!! sx_abE x v sxw_iltCg) (!! sx_isc_IrListInd a b
					(ax_mp sx_isc_IrList__c_Ty_nil (ax_mp sx_nil_set (!! sx_abI x v sxw_iltCg)))
					(exp @ exp @ sylc (!! sx_abI x v sxw_iltCg) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_pair_set)))
						(sylc sx_isc_IrList__c_Ty_pair ,ty ,ih))))))
		(theorem F pub sxc_bk_bv ((K B class))
			#"sx_isc_Block sxt_c_CodeVal B -> bk_fst (sxb_blk K B) = sxb_ap (sxb_cvG K) (c_bk_bv B)"
			`(sylc sxb_fstPr (La1i sxw_cvSet)
				,(ps '(Lsyl sxb_tySet (Lsyl anl (Lsyl sxw_iltT (Lsyl anl (Lsyl anr (Lsyl anr sx_isc_BlockInv))))))
					'(Lsyl sxb_tmSet (Lsyl anr (Lsyl anr (Lsyl anr sx_isc_BlockInv)))))))
		(theorem F pub sxc_bk_bvAt ((K B L J class))
			#"bk_at L J = sxb_blk K B -> sx_isc_Block sxt_c_CodeVal B -> bk_bv L J = sxb_ap (sxb_cvG K) (c_bk_bv B)"
			'(exp (mEqTrd (Lsyl sxb_fstCg anl) (Lsyl sxc_bk_bv anr))))
		(theorem F pub sxb_blkSet ((T K X class)) #"sx_isc_Block T X -> ws_isSet (sxb_blk K X)"
			(ps '(La1i sxw_cvSet)
				(ps '(Lsyl sxb_tySet (Lsyl anl (Lsyl sxw_iltT (Lsyl anl (Lsyl anr (Lsyl anr sx_isc_BlockInv))))))
					'(Lsyl sxb_tmSet (Lsyl anr (Lsyl anr (Lsyl anr sx_isc_BlockInv)))))))
		(theorem F sxw_instrNN ((I class)) #"sx_isc_Instr I -> ~ sx_head I = sym_CNil"
			`(Lsyl ,(fold (λ (acc K) `(eori ,acc ,(ne1 'Lid K 'CNil))) (ne1 'Lid (car tags) 'CNil) (cdr tags)) anr))
		# `fe_tmpl` at any code: split the code, then its first instruction, onto the per-shape bridges of `front`
		(theorem F pub sxc_fe_tmpl ((M C class))
			#"sx_isc_Module M -> sx_isc_Code C -> sxb_tm (sxb_cvG sxb_codeG) (c_fe_tmpl M C) = fe_tmpl (sxb_mod M) (sxb_code C)"
			(lets ((L (λ (h) `(Lsyl ,h anl)))
					(hM (L '(Lsyl anl anl))) (hI '(Lsyl anl anr)) (hR (L '(Lsyl anl (Lsyl anr anr))))
					(hCE (L '(Lsyl anr (Lsyl anr anr))))
					(app (λ (thm hs) (fold (λ (acc h) `(Lmpd ,h ,acc)) `(La1i ,thm) hs)))
					(one (λ (s)
						(lets ((K (caddr s)) (ye (shape-ye s))
								(cE `(mEqTrd ,hCE (sylc sx_CCons_eq ,ye ,refl)))
								(thm (sy "sxc_tmpl" K))
								(m (if (memq K '(Size Call Load Store)) (list hM) '())))
							(wrap s
								(case (car s)
									((eq)
										(case K
											((CNil) `(sylc absurd (Lsyl sxw_instrNN ,(L hI)) ,(hd ye)))
											(else (app thm (append m (list hR cE))))))
									((n1) (app thm (append m (list t1 hR cE))))
									((cons) `(sylc absurd (Lsyl sxw_instrNC ,(L hI)) ,(hd ye)))
									(else (app thm (append m (list t1 t2 hR cE))))))))))
				`(exp (Lmpd (Lsyl sxw_codeInv anr)
					(eord (exp (Lsyl sxc_tmplCNil anr))
						(exp (Lmpd (Lsyl sxw_inv (Lsyl anl ,hI)) ,(eords (map one shapes)))))))))))
