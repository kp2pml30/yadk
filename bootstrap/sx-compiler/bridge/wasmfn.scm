# Bridges of the frontend's WASM functions (`src/fe/wasm`): `seq-len`, `seq-at`, the accessors, `w64?`, `mem-size`,
# `fits`, `func-cost`
(define-library (bootstrap sx-compiler bridge wasmfn)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (bootstrap sx-compiler bridge wasm) F) bootstrap/sx-compiler/bridge/wasm:)
		(prefix (only (bootstrap sx-compiler decode bytes) F) bootstrap/sx-compiler/decode/bytes:)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:)
		(prefix (only (model wasm run host) F) model/wasm/run/host:)
		(prefix (only (model wasm validation validation) F) model/wasm/validation/validation:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/wasmfn"))
		(import-unit F bootstrap/sx-compiler/bridge/wasm:F)
		(import-unit F bootstrap/sx-compiler/decode/bytes:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(import-unit F model/wasm/run/host:F)
		(import-unit F model/wasm/validation/validation:F)
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(define (up2 p) `(Lsyl ,p (Lsyl anl anl)))
		(define sets '(La1i ws_setSet))
		(define (node-sized s) `(ax_mp (ax_mp sx_lsizedZ (ax_mp sx_nilSet (ax_mp (ax_mp ,s ws_natSet) sx_sizedNode))) anl))
		(define (mem-at cong) `(bi1i (!! mBeta x (Lsyl ,cong (bi2i mSetEq)))))
		(define set-scons '(La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_SCons_set))))
		(define hd-fst `(mEqTrd (Lsyl sx_headEq (La1i ws_fstPr)) (La1i sx_headNode)))
		(define ne-nil `(mtbird (Lsyl Teqeq1 ,hd-fst) (La1i sym_SCons_ne_SNil)))
		# sizedness: of the constructors, of a typed Seq whose elements are sized
		(theorem F sxbr_sizedNil () #"sx_sized sx_SNil" (node-sized 'sym_SNil_nat))
		(theorem F sxbr_sizedCons ((A B class))
			#"ws_isSet A -> ws_isSet B -> sx_sized A -> sx_sized B -> sx_sized (sx_SCons A B)"
			(lets ((sA '(Lsyl anl anll)) (sB '(Lsyl anr anll))
					(setPB `(sylc ws_prSet ,sB (La1i sx_nilSet)))
					(l1 `(Lsyl anl (Lmpd (La1i sx_lsizedZ) (Lmpd anr (sylc sx_lsizedCons ,sB (La1i sx_nilSet))))))
					(l2 `(Lsyl anl (Lmpd ,l1 (Lmpd anlr (sylc sx_lsizedCons ,sA ,setPB))))))
				`(exp (exp (exp (Lsyl anl (sxn_syl3 sx_sizedNode (La1i (ax_mp sym_SCons_nat ws_natSet)) (sylc ws_prSet ,sA ,setPB) ,l2)))))))
		(theorem F sxbr_seqSized ((T X class) (bound a b x v set) (hS #"a ec. T -> sx_sized a"))
			#"sx_isc_Seq T X -> sx_sized X"
			(lets ((h0 '(ax_mp sx_SNil_set (sylc (!! sx_abI x v sx_sizedEq) Lid (La1i sxbr_sizedNil))))
					(zs `(Lmpd (Lsyl ,(mem-at 'sx_sizedEq) anr) (Lmpd (Lsyl hS anll) (sylc sxbr_sizedCons ,sets ,sets))))
					(h1 `(exp (exp (sylc (!! sx_abI x v sx_sizedEq) ,set-scons ,zs)))))
				`(Lsyl (!! sx_abE x v sx_sizedEq) (!! sx_isc_SeqInd a b ,h0 ,h1))))
		(theorem F sxbr_vtSz ((bound a x set)) #"a ec. sxt_c_ValTy -> sx_sized a"
			(let ((c (λ (s) `(exp (mpbird (Lsyl sx_sizedEq anr) (La1i ,(node-sized s)))))))
				`(Lmpd (Lsyl sx_isc_ValTyInv ,(mem-at 'sx_indCong)) (eord ,(c 'sym_I32_nat) ,(c 'sym_I64_nat)))))
		(theorem F sxbr_natSz ((bound a x set)) #"a ec. sxt_Nat -> sx_sized a"
			`(Lsyl sx_natSized ,(mem-at 'sx_indCong)))
		# `seq-len`: its case equations, and by induction its type and the sequence of that length
		(theorem F sxbr_lenNil () #"c_seq_len sx_SNil = sx_Z"
			`(ax_mp tru ,(tr '(La1i (ax_mp sx_SNil_set c_seq_len_eq)) '(La1i (ax_mp sxbr_sizedNil ws_ifT))
				'(La1i (ax_mp sx_headNode ws_ifT)))))
		(theorem F sxbr_lenCons ((A B class))
			#"ws_isSet A -> ws_isSet B -> sx_sized (sx_SCons A B) -> c_seq_len (sx_SCons A B) = nat_inc (c_seq_len B)"
			`(exp (exp ,(tr '(Lsyl c_seq_len_eq (sylc sx_SCons_set anll anlr)) '(Lsyl ws_ifT anr)
				'(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i sym_SCons_ne_SNil)))
				'(Lsyl nat_incEq (La1i (ax_mp sx_arg2Node c_seq_lenEq)))))))
		(def F local sxbr_lenOk ((E X class)) wff
			#"sx_isNat (c_seq_len X) /\ seq_of (sxb_seq E X) (natv (c_seq_len X)) seq_univ")
		(theorem F sxbr_lenOkCong ((E X Y class)) #"X = Y -> (sxbr_lenOk E X <-> sxbr_lenOk E Y)"
			'(aneqd (Lsyl sx_indCong c_seq_lenEq)
				(bitrd (Lsyl seq_ofCong sxb_spEq) (Lsyl seq_lenCong (Lsyl natvEq c_seq_lenEq)))))
		(theorem F sxbr_lenS ((T E X class) (bound i y z b a c d p q v x e f g w set)
				(hE #"a ec. T -> ws_isSet (sxb_ap E a)") (hS #"a ec. T -> sx_sized a"))
			#"sx_isc_Seq T X -> sxbr_lenOk E X"
			(lets ((ok0 `(iand (mpbird (Lsyl sx_indCong (La1i sxbr_lenNil)) (La1i sx_isNat_Z))
						(mpbird (bitrd (Lsyl seq_ofCong (La1i sxb_seqNil))
								(Lsyl seq_lenCong (mEqTrd (Lsyl natvEq (La1i sxbr_lenNil)) (La1i natv_Z))))
							(La1i seq_emptySeq))))
					(h0 `(ax_mp sx_SNil_set (sylc (!! sx_abI x v sxbr_lenOkCong) Lid ,ok0)))
					(okq `(Lsyl ,(mem-at 'sxbr_lenOkCong) anr))
					(nq `(Lsyl anl ,okq))
					(sq `(Lsyl anr ,okq))
					(setA '(Lsyl (sxb_apSet1T hE) (Lsyl sx_elOf anll)))
					(ceq '(sylc (!! sxb_seqCons i y z b a c d e f g w hE) (Lsyl sx_elOf anll) anlr))
					(zs '(Lsyl (!! sxbr_seqSized a e f g hS) (sylc sx_isc_Seq_SCons (Lsyl sx_elOf anll) anlr)))
					(leq `(sxn_syl3 sxbr_lenCons ,sets ,sets ,zs))
					(n1 `(mpbird (Lsyl sx_indCong ,leq) (Lsyl nat_incTy ,nq)))
					(nv `(mEqTrd (Lsyl natvEq ,leq) (Lsyl sxa_incV ,nq)))
					(cs `(sylc ws_consSeq (Lsyl ws_univ ,setA) ,sq))
					(s1 `(mpbird (bitrd (Lsyl seq_ofCong ,ceq) (Lsyl seq_lenCong ,nv)) ,cs))
					(h1 `(exp (exp (sylc (!! sx_abI x v sxbr_lenOkCong) ,set-scons (iand ,n1 ,s1))))))
				`(Lsyl (!! sx_abE x v sxbr_lenOkCong) (!! sx_isc_SeqInd p q ,h0 ,h1))))
		(define len-vars '(i y z b a c d p q v x e f g w))
		(theorem F pub sxc_seq_len ((T E X class) (bound a set)
				(hE #"a ec. T -> ws_isSet (sxb_ap E a)") (hS #"a ec. T -> sx_sized a"))
			#"sx_isc_Seq T X -> natv (c_seq_len X) = ws_len (sxb_seq E X)"
			(sym `(Lsyl ws_lenOf (Lsyl anr (!! sxbr_lenS ,@len-vars hE hS)))))
		# `seq-at`: its case equations, and by induction its lookup at every index
		(theorem F sxbr_atEmpty ((I class) (bound x i b set)) #"ws_at bytes_empty I = mz"
			'(!! ax_gen x (ibii (Lsyl (!! eex i (!! eex b (Lsyl (absurd bytes_emptyAt) anlr))) (bi1i (!! ws_atAt i b)))
				(absurd mNoBits))))
		(theorem F sxbr_optEq ((E N X Y class)) #"X = Y -> sxb_opt E N X = sxb_opt E N Y"
			'(sxn_syl3 ws_ifEq (Lsyl Teqeq1 (Lsyl sx_headEq Lid))
				(sylc sxb_apEq (La1i mEqId) (Lsyl ws_fstEq (Lsyl sx_argsEq Lid))) (La1i mEqId)))
		(theorem F sxbr_atNil ((I class)) #"ws_isSet I -> c_seq_at sx_SNil I = sx_None"
			(tr '(sylc c_seq_at_eq (La1i sx_SNil_set) Lid)
				'(Lsyl ws_ifT (mpbird (Lsyl sx_sizedEq (La1i ws_fstPr)) (La1i sxbr_sizedNil)))
				`(Lsyl ws_ifT ,hd-fst)))
		(theorem F sxbr_atZ ((A B class))
			#"ws_isSet A -> ws_isSet B -> sx_sized (sx_SCons A B) -> c_seq_at (sx_SCons A B) sx_Z = sx_Some A"
			`(exp (exp ,(tr '(sylc c_seq_at_eq (sylc sx_SCons_set anll anlr) (La1i (ax_mp sx_isNat_Z sx_indSet)))
				'(Lsyl ws_ifT (mpbird (Lsyl sx_sizedEq (La1i ws_fstPr)) anr))
				`(Lsyl ws_ifF ,ne-nil)
				'(Lsyl ws_ifT (mEqTrd (Lsyl sx_headEq (La1i ws_sndPr)) (La1i sx_headNode)))
				'(Lsyl sx_Some_eq (mEqTrd (Lsyl ws_fstEq (Lsyl sx_argsEq (La1i ws_fstPr))) (La1i sx_arg1Node)))))))
		(theorem F sxbr_headNz ((I class)) #"sx_isNat I -> ~ I = sx_Z -> ~ sx_head I = sym_Z"
			(let ((c (λ (ne) `(exp (mtbird (Lsyl Teqeq1 (Lsyl anl anr)) (La1i (sxn_necom ,ne)))))))
				`(exp (Lmpd (Lsyl sx_isNatInv anl)
					(eord (eord (exp (sylc absurd (Lsyl anr anl) anr)) ,(c 'sym_Z_ne_B0)) ,(c 'sym_Z_ne_B1))))))
		(theorem F sxbr_atS ((A B I class))
			#"ws_isSet A -> ws_isSet B -> sx_sized (sx_SCons A B) -> sx_isNat I -> ~ I = sx_Z -> c_seq_at (sx_SCons A B) I = c_seq_at B (nat_pred I)"
			(lets ((sA '(Lsyl anll (Lsyl anl anl))) (sB '(Lsyl anlr (Lsyl anl anl))) (z '(Lsyl anr (Lsyl anl anl)))
					(nI 'anlr) (nz 'anr))
				`(exp (exp (exp (exp ,(tr `(sylc c_seq_at_eq (sylc sx_SCons_set ,sA ,sB) (Lsyl sx_indSet ,nI))
					`(Lsyl ws_ifT (mpbird (Lsyl sx_sizedEq (La1i ws_fstPr)) ,z))
					`(Lsyl ws_ifF ,ne-nil)
					`(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 (Lsyl sx_headEq (La1i ws_sndPr))) (sylc sxbr_headNz ,nI ,nz)))
					'(sylc c_seq_atEq (mEqTrd (Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl sx_argsEq (La1i ws_fstPr)))) (La1i sx_arg2Node))
						(Lsyl nat_predEq (La1i ws_sndPr))))))))))
		(def F local sxbr_atOk ((E X class) (dummy j set)) wff
			#"A. j (sx_isNat j -> sxb_opt E mz (c_seq_at X j) = ws_at (sxb_seq E X) (natv j))")
		(theorem F sxbr_atBodyCong ((E X I J class))
			#"I = J -> ((sx_isNat I -> sxb_opt E mz (c_seq_at X I) = ws_at (sxb_seq E X) (natv I)) <-> (sx_isNat J -> sxb_opt E mz (c_seq_at X J) = ws_at (sxb_seq E X) (natv J)))"
			'(imeqd (Lsyl sx_indCong Lid)
				(Teqeqd (Lsyl sxbr_optEq (sylc c_seq_atEq (La1i mEqId) Lid)) (sylc ws_atEq (La1i mEqId) (Lsyl natvEq Lid)))))
		(theorem F sxbr_atOkCong ((E X Y class)) #"X = Y -> (sxbr_atOk E X <-> sxbr_atOk E Y)"
			'(!! aleqd j (imeqd (La1i biid)
				(Teqeqd (Lsyl sxbr_optEq (sylc c_seq_atEq Lid (La1i mEqId))) (sylc ws_atEq sxb_spEq (La1i mEqId))))))
		(theorem F sxbr_atUse ((E X K class) (bound j k set))
			#"sxbr_atOk E X -> sx_isNat K -> sxb_opt E mz (c_seq_at X K) = ws_at (sxb_seq E X) (natv K)"
			(let ((inst '(!! get j (exp (mpbid (Lsyl sxbr_atBodyCong (Lsyl (bi2i mSetEq) anl)) anr)))))
				`(exp (!! opsUse k (Lsyl sx_indSet anr)
					(Lmpd (Lsyl anr anl) (mpbid (Lsyl sxbr_atBodyCong anr) (Lsyl ,inst (Lsyl anl anl))))))))
		(theorem F sxbr_atS0 ((T E X class) (bound i y z b a c d p q v x e f g w j r s t u set)
				(hE #"a ec. T -> ws_isSet (sxb_ap E a)") (hS #"a ec. T -> sx_sized a"))
			#"sx_isc_Seq T X -> sxbr_atOk E X"
			(lets ((ok0 `(!! iald j (exp (mEqTrd
						(mEqTrd (Lsyl sxbr_optEq (Lsyl sxbr_atNil (Lsyl sx_indSet anr))) (La1i sxb_optNone))
						,(sym `(mEqTrd (sylc ws_atEq (La1i sxb_seqNil) ,refl) (La1i (!! sxbr_atEmpty r s t))))))))
					(h0 `(ax_mp sx_SNil_set (sylc (!! sx_abI x v sxbr_atOkCong) Lid ,ok0)))
					# the context G of the step: `(p ec. T /\ sx_isc_Seq T q) /\ q ec. P`
					(okq `(Lsyl ,(mem-at 'sxbr_atOkCong) anr))
					(setA '(Lsyl (sxb_apSet1T hE) (Lsyl sx_elOf anll)))
					(ceq '(sylc (!! sxb_seqCons i y z b a c d e f g w hE) (Lsyl sx_elOf anll) anlr))
					(sq '(Lsyl anr (Lsyl (!! sxbr_lenS i y z b a c d r s t u e f g w hE hS) anlr)))
					(zs '(Lsyl (!! sxbr_seqSized a e f g hS) (sylc sx_isc_Seq_SCons (Lsyl sx_elOf anll) anlr)))
					# under `(G /\ sx_isNat j) /\ j = sx_Z` and `(G /\ sx_isNat j) /\ ~ j = sx_Z`
					(cz (tr `(Lsyl sxbr_optEq (mEqTrd (sylc c_seq_atEq ,refl anr) (sxn_syl3 sxbr_atZ ,sets ,sets ,(up2 zs))))
						'(La1i sxb_optSome)
						(sym (tr `(sylc ws_atEq ,(up2 ceq) (mEqTrd (Lsyl natvEq anr) (La1i natv_Z)))
							`(sylc ws_atCons0 ,(up2 setA) ,(up2 sq))))))
					(nj '(Lsyl anr anl))
					(cn (tr `(Lsyl sxbr_optEq (Lmpd anr (Lmpd ,nj (sxn_syl3 sxbr_atS ,sets ,sets ,(up2 zs)))))
						`(sylc (!! sxbr_atUse r s) ,(up2 okq) (Lsyl nat_predTy ,nj))
						(sym (tr `(sylc ws_atEq ,(up2 ceq) ,(sym `(sylc sxa_predV ,nj anr)))
							`(sylc ws_atConsS (Lsyl natvNat (Lsyl nat_predTy ,nj)) ,(up2 sq))))))
					(ok1 `(!! iald j (exp (casesda ,cz ,cn))))
					(h1 `(exp (exp (sylc (!! sx_abI x v sxbr_atOkCong) ,set-scons ,ok1)))))
				`(Lsyl (!! sx_abE x v sxbr_atOkCong) (!! sx_isc_SeqInd p q ,h0 ,h1))))
		(theorem F pub sxc_seq_at ((T E X I class) (bound a set)
				(hE #"a ec. T -> ws_isSet (sxb_ap E a)") (hS #"a ec. T -> sx_sized a"))
			#"sx_isc_Seq T X -> sx_isNat I -> sxb_opt E mz (c_seq_at X I) = ws_at (sxb_seq E X) (natv I)"
			'(Lsyl (!! sxbr_atUse j k) (!! sxbr_atS0 i y z b a c d p q v x e f g w j r s t u hE hS)))
		# the accessors
		(theorem F pub sxc_mod_funcs ((X class)) #"sx_isc_Module X -> sxb_funs (c_mod_funcs X) = ws_funcs (sxb_mod X)"
			'(La1i (ax_mp ws_getFuncs Teqcom)))
		(theorem F pub sxc_mod_pages ((X class)) #"sx_isc_Module X -> natv (c_mod_pages X) = ws_pages (sxb_mod X)"
			'(La1i (ax_mp ws_getPages Teqcom)))
		(theorem F pub sxc_mod_data ((X class)) #"sx_isc_Module X -> sxb_nats (c_mod_data X) = ws_data (sxb_mod X)"
			'(La1i (ax_mp ws_getData Teqcom)))
		(theorem F pub sxc_fn_params ((F class)) #"sx_isc_Func F -> sxb_vts (c_fn_params F) = ws_params (sxb_fun F)"
			'(La1i (ax_mp ws_getParams Teqcom)))
		(theorem F pub sxc_fn_results ((F class)) #"sx_isc_Func F -> sxb_vts (c_fn_results F) = ws_results (sxb_fun F)"
			'(La1i (ax_mp ws_getResults Teqcom)))
		(theorem F pub sxc_fn_locals ((F class)) #"sx_isc_Func F -> sxb_vts (c_fn_locals F) = ws_locals (sxb_fun F)"
			'(La1i (ax_mp ws_getLocals Teqcom)))
		(theorem F pub sxc_fn_body ((F class)) #"sx_isc_Func F -> sxb_code (c_fn_body F) = ws_body (sxb_fun F)"
			'(La1i (ax_mp ws_getBody Teqcom)))
		(theorem F pub sxc_fn_peak ((F class)) #"sx_isc_Func F -> natv (c_fn_peak F) = ws_peak (sxb_fun F)"
			'(La1i (ax_mp ws_getPeak Teqcom)))
		# `w64?`, `mem-size`, `fits`, `func-cost`
		(define m64 18446744073709551616)
		(theorem F pub sxc_w64 ((X class)) #"sx_isNat X -> (c_w64__p X = sx_True <-> ws_w64 (natv X))"
			`(bitr4d (bitrd (sylc sxa_ltV Lid (La1i ,(sxb-isnat m64))) (Lsyl ordLtCongR ,(sxb-natv m64)))
				(Lsyl bian1 (Lsyl natvNat Lid))))
		(theorem F pub sxc_mem_size ((X class)) #"sx_isc_Module X -> natv (c_mem_size X) = ws_memSize (sxb_mod X)"
			`(mEqTrd (sylc sxa_mulV (Lsyl c_mod_pagesTy Lid) (La1i ,(sxb-isnat 65536))) (sylc pMulEq sxc_mod_pages ,(sxb-natv 65536))))
		(define nat-sz '(!! sxbr_natSz a x))
		(define vt-sz '(!! sxbr_vtSz a x))
		(define (len-of hE hS) `(!! sxbr_lenS ,@len-vars ,hE ,hS))
		(define (len-v hE hS) `(!! sxc_seq_len a ,hE ,hS))
		(theorem F pub sxc_fits ((X class)) #"sx_isc_Module X -> (c_fits X = sx_True <-> ws_fits (sxb_mod X))"
			(lets ((dT '(Lsyl c_mod_dataTy Lid))
					(nD `(Lsyl anl (Lsyl ,(len-of 'sxb_natEs nat-sz) ,dT)))
					(mT '(Lsyl c_mem_sizeTy Lid))
					(vD `(mEqTrd (Lsyl ,(len-v 'sxb_natEs nat-sz) ,dT) (Lsyl ws_lenEq sxc_mod_data)))
					(vM `(mEqTrd (Lsyl sxa_incV ,mT) (Lsyl Tsuceq sxc_mem_size))))
				`(bitrd (sylc sxa_ltV ,nD (Lsyl nat_incTy ,mT)) (bitrd (Lsyl word_ltCongL ,vD) (Lsyl ordLtCongR ,vM)))))
		(theorem F pub sxc_func_cost ((F class)) #"sx_isc_Func F -> natv (c_func_cost F) = ws_cost (sxb_fun F)"
			(lets ((pT '(Lsyl c_fn_paramsTy Lid)) (lT '(Lsyl c_fn_localsTy Lid)) (kT '(Lsyl c_fn_peakTy Lid))
					(n (λ (t) `(Lsyl anl (Lsyl ,(len-of 'sxb_vtEs vt-sz) ,t))))
					(v (λ (t acc) `(mEqTrd (Lsyl ,(len-v 'sxb_vtEs vt-sz) ,t) (Lsyl ws_lenEq ,acc))))
					(t1 `(sylc nat_addTy ,(n pT) ,(n lT)))
					(t2 `(sylc nat_addTy ,t1 ,kT))
					(two `(mEqTrd ,(sxb-natv 2) (mEqTrd (La1i sxb_u2) (Lsyl Tsuceq (La1i sxb_u1))))))
				(tr `(sylc sxa_addV ,t2 (La1i ,(sxb-isnat 2)))
					`(sylc pAddEq
						,(tr `(sylc sxa_addV ,t1 ,kT)
							`(sylc pAddEq ,(tr `(sylc sxa_addV ,(n pT) ,(n lT)) `(sylc pAddEq ,(v pT 'sxc_fn_params) ,(v lT 'sxc_fn_locals)))
								sxc_fn_peak))
						,two))))
		(theorem F pub sxc_vtsLenT ((X class)) #"sx_isc_Seq sxt_c_ValTy X -> sx_isNat (c_seq_len X)"
			`(Lsyl anl ,(len-of 'sxb_vtEs vt-sz)))
		(theorem F pub sxc_vtsLen ((X class)) #"sx_isc_Seq sxt_c_ValTy X -> natv (c_seq_len X) = ws_len (sxb_vts X)"
			(len-v 'sxb_vtEs vt-sz))
		(theorem F pub sxc_headNz ((I class)) #"sx_isNat I -> ~ I = sx_Z -> ~ sx_head I = sym_Z" 'sxbr_headNz)
		# sizedness of typed Code and Func values, by the group's induction over the sized values
		(define (app thm . hs) (fold (λ (acc h) `(Lmpd ,h ,acc)) `(La1i ,thm) hs))
		(define (hk n k) (if (= k 1) (let loop ((j n) (p 'Lid)) (if (= j 1) p (loop (- j 1) (if (eq? p 'Lid) 'anl (list 'Lsyl p 'anl)))))
			(let loop ((j n) (p 'anr)) (if (= j k) p (loop (- j 1) (list 'Lsyl p 'anl))))))
		(define (exps n p) (if (= n 0) p (list 'exp (exps (- n 1) p))))
		(define (nsz s szs)
			(let loop ((as (reverse szs)) (setL '(La1i sx_nilSet)) (lsL '(La1i sx_lsizedZ)))
				(if (null? as)
					`(Lsyl anl ,(app 'sx_sizedNode `(La1i (ax_mp ,s ws_natSet)) setL lsL))
					(loop (cdr as) `(sylc ws_prSet ,sets ,setL) `(Lsyl anl ,(app 'sx_lsizedCons sets setL (car as) lsL))))))
		(define abI '(!! sx_abI x v sx_sizedEq))
		(define abE '(!! sx_abE x v sx_sizedEq))
		(define ih (mem-at 'sx_sizedEq))
		# constructor `c` with `n` hypotheses, its arguments sized by `szs` (functions of the hypothesis paths)
		(define (szcase c n szs)
			(lets ((h (λ (k) (hk n k)))
					(sym-nat (string->symbol (string-append "sym_" c "_nat")))
					(cset (string->symbol (string-append "sx_" c "_set")))
					(p `(sylc ,abI ,(if (null? szs) `(La1i ,cset) (apply app (cons cset (map (λ (_) sets) szs))))
						,(nsz sym-nat (map (λ (f) (f h)) szs)))))
				(if (= n 0) `(ax_mp sx_nilSet ,p) (exps (- n 1) p))))
		(define (nat k) (λ (h) `(Lsyl sx_natSized ,(h k))))
		(define (vts k) (λ (h) `(Lsyl (!! sxc_vtsSized p q r s) ,(h k))))
		(define (by-ih k) (λ (h) `(Lsyl ,ih ,(h k))))
		(theorem F pub sxc_vtsSized ((X class) (bound a b x v set)) #"sx_isc_Seq sxt_c_ValTy X -> sx_sized X"
			`(!! sxbr_seqSized a b x v ,vt-sz))
		(theorem F pub sxc_codeSized ((X class) (bound a b x v p q r s set)) #"sx_isc_Code X -> sx_sized X"
			`(Lsyl ,abE (!! sx_isc_CodeInd a b
				,@(map (λ (c) (szcase c 0 '())) '("A32" "A64" "S32" "S64" "E32" "E64" "Z32" "Z64" "Ret" "Size"))
				,@(map (λ (c) (szcase c 1 (list (nat 1)))) '("C32" "C64" "Get" "Set"))
				,@(map (λ (c) (szcase c 3 (list (vts 1) (by-ih 3)))) '("Block" "Loop"))
				,@(map (λ (c) (szcase c 1 (list (nat 1)))) '("Br" "BrIf" "Call"))
				,@(map (λ (c) (szcase c 2 (list (nat 1) (nat 2)))) '("Load" "Store"))
				,(szcase "CNil" 0 '())
				,(szcase "CCons" 4 (list (by-ih 2) (by-ih 4))))))
		(theorem F pub sxc_funcSized ((X class) (bound a b c d e x v p q r s t u w y set)) #"sx_isc_Func X -> sx_sized X"
			`(Lsyl ,abE (!! sx_isc_FuncInd a b c d e
				,(szcase "Func" 5 (list (vts 1) (vts 2) (vts 3) (λ (h) `(Lsyl (!! sxc_codeSized p q r s t u w y) ,(h 4))) (nat 5))))))
		(theorem F pub sxc_funSz ((bound a x b c d e f g v p q r s t u w y set)) #"a ec. sxt_c_Func -> sx_sized a"
			`(Lsyl (!! sxc_funcSized b c d e f g v p q r s t u w y) ,(mem-at 'sx_indCong)))
		# the typing of `seq-at`: `None`, or `Some` of an element, by the induction of `sxbr_atS0`
		(theorem F sxbr_tyCong ((T Y Z class))
			#"Y = Z -> (Y = sx_None \/ sx_head Y = sym_Some /\ sx_arg1 Y e. T <-> Z = sx_None \/ sx_head Z = sym_Some /\ sx_arg1 Z e. T)"
			'(oreqd (Lsyl Teqeq1 Lid) (aneqd (Lsyl Teqeq1 (Lsyl sx_headEq Lid)) (Lsyl sxx_elEq (Lsyl ws_fstEq (Lsyl sx_argsEq Lid))))))
		(def F local sxbr_atTOk ((T X class) (dummy j set)) wff
			#"A. j (sx_isNat j -> c_seq_at X j = sx_None \/ sx_head (c_seq_at X j) = sym_Some /\ sx_arg1 (c_seq_at X j) e. T)")
		(theorem F sxbr_atTBodyCong ((T X I J class))
			#"I = J -> ((sx_isNat I -> c_seq_at X I = sx_None \/ sx_head (c_seq_at X I) = sym_Some /\ sx_arg1 (c_seq_at X I) e. T) <-> (sx_isNat J -> c_seq_at X J = sx_None \/ sx_head (c_seq_at X J) = sym_Some /\ sx_arg1 (c_seq_at X J) e. T))"
			'(imeqd (Lsyl sx_indCong Lid) (Lsyl sxbr_tyCong (sylc c_seq_atEq (La1i mEqId) Lid))))
		(theorem F sxbr_atTOkCong ((T X Y class)) #"X = Y -> (sxbr_atTOk T X <-> sxbr_atTOk T Y)"
			'(!! aleqd j (imeqd (La1i biid) (Lsyl sxbr_tyCong (sylc c_seq_atEq Lid (La1i mEqId))))))
		(theorem F sxbr_atTUse ((T X K class) (bound j k set))
			#"sxbr_atTOk T X -> sx_isNat K -> c_seq_at X K = sx_None \/ sx_head (c_seq_at X K) = sym_Some /\ sx_arg1 (c_seq_at X K) e. T"
			(let ((inst '(!! get j (exp (mpbid (Lsyl sxbr_atTBodyCong (Lsyl (bi2i mSetEq) anl)) anr)))))
				`(exp (!! opsUse k (Lsyl sx_indSet anr)
					(Lmpd (Lsyl anr anl) (mpbid (Lsyl sxbr_atTBodyCong anr) (Lsyl ,inst (Lsyl anl anl))))))))
		(theorem F sxbr_atTS0 ((T X class) (bound a b x v p q e f g j r s set) (hS #"a ec. T -> sx_sized a"))
			#"sx_isc_Seq T X -> sxbr_atTOk T X"
			(lets ((ok0 '(!! iald j (exp (mpbird (Lsyl sxbr_tyCong (Lsyl sxbr_atNil (Lsyl sx_indSet anr))) (La1i (ax_mp mEqId orl))))))
					(h0 `(ax_mp sx_SNil_set (sylc (!! sx_abI x v sxbr_atTOkCong) Lid ,ok0)))
					(okq `(Lsyl ,(mem-at 'sxbr_atTOkCong) anr))
					(zs '(Lsyl (!! sxbr_seqSized a e f g hS) (sylc sx_isc_Seq_SCons (Lsyl sx_elOf anll) anlr)))
					(nj '(Lsyl anr anl))
					(cz `(mpbird (Lsyl sxbr_tyCong (mEqTrd (sylc c_seq_atEq ,refl anr) (sxn_syl3 sxbr_atZ ,sets ,sets ,(up2 zs))))
						(Lsyl orr (iand (La1i sx_headNode) (mpbird (Lsyl sxx_elEq (La1i sx_arg1Node)) ,(up2 '(Lsyl sx_elOf anll)))))))
					(cn `(mpbird (Lsyl sxbr_tyCong (Lmpd anr (Lmpd ,nj (sxn_syl3 sxbr_atS ,sets ,sets ,(up2 zs)))))
						(sylc (!! sxbr_atTUse r s) ,(up2 okq) (Lsyl nat_predTy ,nj))))
					(h1 `(exp (exp (sylc (!! sx_abI x v sxbr_atTOkCong) ,set-scons (!! iald j (exp (casesda ,cz ,cn))))))))
				`(Lsyl (!! sx_abE x v sxbr_atTOkCong) (!! sx_isc_SeqInd p q ,h0 ,h1))))
		(theorem F pub sxc_seq_atT ((T X I class) (bound a set) (hS #"a ec. T -> sx_sized a"))
			#"sx_isc_Seq T X -> sx_isNat I -> c_seq_at X I = sx_None \/ sx_head (c_seq_at X I) = sym_Some /\ sx_arg1 (c_seq_at X I) e. T"
			'(Lsyl (!! sxbr_atTUse j k) (!! sxbr_atTS0 a b x v p q e f g j r s hS)))
		(theorem F pub sxc_func_costT ((F class)) #"sx_isc_Func F -> sx_isNat (c_func_cost F)"
			`(sylc nat_addTy (sylc nat_addTy (sylc nat_addTy (Lsyl sxc_vtsLenT c_fn_paramsTy) (Lsyl sxc_vtsLenT c_fn_localsTy))
				c_fn_peakTy) (La1i ,(sxb-isnat 2))))))
