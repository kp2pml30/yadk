# The decoder of dec.mm0 from the functions of code.scm to a module, with the proof terms of backend/object/proof/dectac.scm
(define-library (backend wasm proof dec)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(except (backend object proof dectac) skel-cong skel-set lst-cons)
		(prefix (only (backend wasm proof export module) F) backend/wasm/proof/export/module:)
		(prefix (only (backend amd64-bootstrap proof sx dec) F) backend/amd64-bootstrap/proof/sx/dec:)
		(prefix (only (model wasm wasm32 file) F) model/wasm/wasm32/file:)
		(prefix (only (model wasm wasm32 example vec) F) model/wasm/wasm32/example/vec:)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (backend object proof newstore) F) backend/object/proof/newstore:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/dec"))
		(import-unit F backend/wasm/proof/export/module:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/dec:F)
		(import-unit F model/wasm/wasm32/file:F)
		(import-unit F model/wasm/wasm32/example/vec:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F backend/object/proof/newstore:F)
		(define (str . xs) (apply string-append (map (λ (x) (if (symbol? x) (symbol->string x) x)) xs)))
		(define (tr a b) `(mEqTrd ,a ,b))
		(define nat-set '(La1i sxd_natvSet))

		# The model's tuples over their holes 1, 2, ..: congruence and sethood from those of the holes
		(define (num-nat t)
			(cond ((assq t '((mz . pZeroNat) (u1 . tu1) (u2 . tu2) (u4 . tu4) (u8 . tu8) (u20 . tu20) (u40 . tu40))) => cdr)
				(else (list (cdr (assq (car t) '((Tb0 . gd0) (Tb1 . gd1) (ms . pSuccNat)))) (num-nat (cadr t))))))
		(define (walk t hole pair const)
			(let go ((t t))
				(cond ((integer? t) (hole t)) ((and (pair? t) (eq? (car t) 'pr)) (pair (go (cadr t)) (go (caddr t)))) (else (const t)))))
		(define (cong t . ps) (walk t (λ (k) (list-ref ps (- k 1))) (λ (a b) `(sylc xPairEq ,a ,b)) (λ (t) refl)))
		(define (set-of t . ss)
			(walk t (λ (k) (list-ref ss (- k 1))) (λ (a b) `(sylc sxd_prSet ,a ,b)) (λ (t) `(La1i (ax_mp ,(num-nat t) ws_natSet)))))
		(define if-of '(pr u2 (pr u4 (pr (pr mz mz) (pr 1 2)))))
		(define func-of '(pr u1 (pr 1 (pr 2 3))))

		(def F bwd_ld ((N K O class)) class #"w32_load N K mz O mz")
		(def F bwd_st ((N K O class)) class #"w32_storeInt N K O mz")
		# WIns: the constructor, the instruction, and its tuple, where hole 1 is the argument and 2 the type of a tail call
		(define (num2 o k) `(pr mz (pr ,o (pr ,k u40))))
		(define (low2 o k) `(pr mz (pr ,o (pr ,k u20))))
		(define (load n k s) `(pr u1 (pr mz (pr ,n (pr ,k (pr mz (pr ,s mz)))))))
		(define (store n k s) `(pr u1 (pr u1 (pr ,n (pr ,k (pr ,s mz))))))
		(define ins
			`((wGet "w32_localGet (natv (sx_arg1 X))" (pr (ms u2) (pr u2 1)))
				(wSet "w32_localSet (natv (sx_arg1 X))" (pr (ms u2) (pr (ms u2) 1)))
				(wConst "w32_const u40 (natv (sx_arg1 X))" (pr mz (pr mz (pr u40 1))))
				(wConst32 "w32_const u20 (natv (sx_arg1 X))" (pr mz (pr mz (pr u20 1))))
				(wAdd "w32_binop w32_op_add u40" ,(num2 'u2 'mz))
				(wSub "w32_binop w32_op_sub u40" ,(num2 'u2 'u1))
				(wShl "w32_binop w32_op_shl u40" ,(num2 'u2 '(Tb0 (ms u4))))
				(wShr "w32_binop w32_op_shr_u u40" ,(num2 'u2 '(Tb0 (Tb0 (ms u2)))))
				(wMul "w32_binop w32_op_mul u40" ,(num2 'u2 'u2))
				(wDivu "w32_binop w32_op_div_u u40" ,(num2 'u2 'u4))
				(wRemu "w32_binop w32_op_rem_u u40" ,(num2 'u2 '(Tb0 (ms u2))))
				(wEq "w32_relop w32_op_eq u40" ,(num2 '(ms u2) 'mz))
				(wLtu "w32_relop w32_op_lt_u u40" ,(num2 '(ms u2) '(ms u2)))
				(wEqz32 "w32_unop w32_op_eqz u20" (pr mz (pr u1 (pr mz u20))))
				(wWrap "w32_wrap" (pr mz (pr u4 mz)))
				(wExtend "w32_extendI32 mz" (pr mz (pr (ms u4) mz)))
				(wAnd "w32_binop w32_op_and u40" ,(num2 'u2 '(Tb1 (ms u2))))
				(wOr "w32_binop w32_op_or u40" ,(num2 'u2 'u8))
				(wXor "w32_binop w32_op_xor u40" ,(num2 'u2 '(ms u8)))
				(wSar "w32_binop w32_op_shr_s u40" ,(num2 'u2 '(Tb1 (ms u4))))
				(wLts "w32_relop w32_op_lt_s u40" ,(num2 '(ms u2) 'u2))
				(wDivs "w32_binop w32_op_div_s u40" ,(num2 'u2 '(ms u2)))
				(wRems "w32_binop w32_op_rem_s u40" ,(num2 'u2 '(ms u4)))
				(wShl32 "w32_binop w32_op_shl u20" ,(low2 'u2 '(Tb0 (ms u4))))
				(wShr32 "w32_binop w32_op_shr_u u20" ,(low2 'u2 '(Tb0 (Tb0 (ms u2)))))
				(wSar32 "w32_binop w32_op_shr_s u20" ,(low2 'u2 '(Tb1 (ms u4))))
				(wLts32 "w32_relop w32_op_lt_s u20" ,(low2 '(ms u2) 'u2))
				(wDivs32 "w32_binop w32_op_div_s u20" ,(low2 'u2 '(ms u2)))
				(wRems32 "w32_binop w32_op_rem_s u20" ,(low2 'u2 '(ms u4)))
				(wLoad "bwd_ld u40 u8 mz" ,(load 'u40 'u8 'mz))
				(wLoad8 "bwd_ld u40 u1 mz" ,(load 'u40 'u1 'mz))
				(wStore "bwd_st u40 u8 mz" ,(store 'u40 'u8 'mz))
				(wStore8 "bwd_st u40 u1 mz" ,(store 'u40 'u1 'mz))
				(wLoad32 "bwd_ld u20 u4 (natv (sx_arg1 X))" ,(load 'u20 'u4 1))
				(wStore32 "bwd_st u20 u4 (natv (sx_arg1 X))" ,(store 'u20 'u4 1))
				(wGrow "w32_memoryGrow" (pr u1 (pr (ms u2) mz)))
				(wCall "w32_call (natv (sx_arg1 X))" (pr u4 (pr mz 1)))
				(wTail "w32_returnCall (natv (sx_arg1 X))" (pr u4 (pr u2 1)))
				(wTailInd "w32_returnCallIndirect (pAdd u2 (natv (sx_arg1 X)))" (pr u4 (pr (ms u2) 2)))))
		(def F bwd_ins ((X class)) class
			(let loop ((l ins))
				(if (null? (cdr l)) (cadar l) (str "ws_if (sx_head X = sym_" (caar l) ") (" (cadar l) ") (" (loop (cdr l)) ")"))))
		(define (ne j) `(Lsyl natvEq ,(aq j 'Lid)))
		(define (add2 h) `(sylc pAddEq ,refl ,h))
		(theorem F bwd_insEq ((X Y class)) #"X = Y -> bwd_ins X = bwd_ins Y"
			(let loop ((l ins))
				(let ((leaf (cong (caddar l) (ne 1) (add2 (ne 1)))))
					(if (null? (cdr l)) leaf (ifq (hq 'Lid) leaf (loop (cdr l)))))))
		# `pAdd` is always a set, as a sum is unique
		(theorem F bwd_finAt ((n v set) (bound a b set)) #"iterEdge n v (relationClass a b (finiteNat a)) <-> finiteNat n"
			'(relationAt @ a1d opsFiniteEq))
		(theorem F bwd_plusFin ((a b c set)) #"zPlus a b c -> finiteNat b"
			'(Lsyl (bi1i (!! bwd_finAt aux1 aux2)) @ ax_mp
				(iani (!! ax_gen e @ Lsyl (bi2i bwd_finAt) finiteZero)
					(!! ax_gen n @ !! ax_gen m @ !! ax_gen v @ !! ax_gen w @ exp @ exp @ Lsyl
						(bi2i bwd_finAt) @ sylc finiteStep (Lsyl (bi1i bwd_finAt) anll) anlr))
				foldInduction))
		(theorem F bwd_addSet ((A B class)) #"ws_isSet (pAdd A B)"
			'(cases
				(!! eex a @ !! eex b @ !! eex c @ Lsyl iex @ opsAddPick anll anlr (Lsyl bwd_plusFin anr) anr)
				(mpbird
					(Lsyl ws_isSetCong @ Lsyl (bi2i df_cleq) @ !! iald i @ ibid
						(syl5 (Lsyl (eximi @ eximi @ eximi anl) (bi1i @ !! mBeta aux1 @ exeqd @ exeqd @ exeqd @ aneq2d elemEq)) absurd)
						(La1i @ Lsyl (ax_mp tru (Lcom12 absurd)) (bi1i mEmptyBit)))
					(La1i (ws_natSet pZeroNat)))))
		(theorem F bwd_insSet ((X class)) #"ws_isSet (bwd_ins X)"
			`(ax_mp tru ,(let loop ((l ins))
				(let ((leaf (set-of (caddar l) nat-set '(La1i bwd_addSet))))
					(if (null? (cdr l)) leaf `(sylc sxd_ifSet ,leaf ,(loop (cdr l))))))))

		# Lists: `ev` that `E` gives a value to the head, `eS` that this is a set, `es` that `E` gives sets, `hel` the head's typing
		(define (lst-cons ev eS es hel)
			`(exp ,(tr `(Lmpd anr (Lmpd ,hel (Lmpd (La1i sym_Cons_ne_Nil) (Lmpd (La1i (ax_mp sym_Cons_nat ws_natSet))
						(La1i (!! sxb_lstCons i y z b a c d ,es sxd_byKs sx_nilSet))))))
				(tr `(sylc sxd_byKAt (sylc sxb_setEq (Lsyl Teqcom ,ev) ,eS) (La1i sxd_spSet)) `(sylc sxd_scGEq ,ev ,refl)))))
		(define lst-nil '(ax_mp sx_nilSet (ax_mp (ax_mp sym_Nil_nat ws_natSet) sxb_lstNil)))
		(def F bwd_insE ((dummy x set)) class #"sxb_fn x (bwd_ins x)")
		(def F bwd_line ((X class)) class #"sxb_lst sym_Nil bwd_insE sxd_byK mz X")
		(theorem F bwd_insEAt ((X class)) #"ws_isSet X -> sxb_ap bwd_insE X = bwd_ins X"
			(with-dummies (x) '(sylc (sxb_apFn bwd_insEq) Lid (La1i bwd_insSet))))
		(theorem F bwd_insEs ((bound a set)) #"ws_isSet (sxb_ap bwd_insE a)"
			'(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom bwd_insEAt) (La1i bwd_insSet))))
		(theorem F bwd_lineConsG ((I L class)) #"sx_isWIns I -> sx_isList sxt_WIns L -> bwd_line (sx_Cons I L) = sxd_scG (bwd_ins I) (bwd_line L)"
			(lst-cons '(Lsyl bwd_insEAt (Lsyl sx_indSet anl)) '(La1i bwd_insSet) '(La1i bwd_insEs) '(Lsyl sx_isWIns_el anl)))

		# WCode
		(def F bwd_codeR1v ((Y class)) class #"ws_if (sx_head Y = sym_wFork) (sx_arg1 Y) sx_wEnd")
		(def F bwd_codeR2v ((Y class)) class #"ws_if (sx_head Y = sym_wIf) (sx_arg3 Y) (sx_arg2 Y)")
		(def F bwd_codeCv ((Y D class)) class
			#"ws_if (sx_head Y = sym_wThen) (sxd_scG (bwd_ins (sx_arg1 Y)) (ws_snd D)) (ws_if (sx_head Y = sym_wIf) (sxd_scG (w32_if (w32_sig mz mz) (bwd_line (sx_arg1 Y)) (bwd_line (sx_arg2 Y))) (ws_snd D)) (sxd_scG (w32_if (w32_sig mz mz) (ws_fst D) (ws_snd D)) mz))")
		(def F bwd_codeR1 ((dummy y set)) class #"sxb_fn y (bwd_codeR1v y)")
		(def F bwd_codeR2 ((dummy y set)) class #"sxb_fn y (bwd_codeR2v y)")
		(def F bwd_codeC ((dummy y d set)) class #"sxb_fn2 y d (bwd_codeCv y d)")
		(def F bwd_code ((X class)) class #"sxb_tr bwd_codeR1 bwd_codeR2 bwd_codeC sym_wEnd mz X")
		(theorem F bwd_codeR1vEq ((X Y class)) #"X = Y -> bwd_codeR1v X = bwd_codeR1v Y" (ifq (hq 'Lid) (aq 1 'Lid) refl))
		(theorem F bwd_codeR2vEq ((X Y class)) #"X = Y -> bwd_codeR2v X = bwd_codeR2v Y" (ifq (hq 'Lid) (aq 3 'Lid) (aq 2 'Lid)))
		(theorem F bwd_codeCvEq ((X Y D E class)) #"X = Y -> D = E -> bwd_codeCv X D = bwd_codeCv Y E"
			(lets ((h (hq 'anl)) (f '(Lsyl ws_fstEq anr)) (s '(Lsyl ws_sndEq anr)) (l (λ (j) `(Lsyl sxb_spEq ,(aq j 'anl)))))
				`(exp ,(ifq h `(sylc sxd_scGEq (Lsyl bwd_insEq ,(aq 1 'anl)) ,s)
					(ifq h `(sylc sxd_scGEq ,(cong if-of (l 1) (l 2)) ,s) `(sylc sxd_scGEq ,(cong if-of f s) ,refl))))))
		(theorem F bwd_codeR1At ((X class)) #"ws_isSet X -> ws_isSet (bwd_codeR1v X) -> sxb_ap bwd_codeR1 X = bwd_codeR1v X"
			(with-dummies (y) '(sxb_apFn bwd_codeR1vEq)))
		(theorem F bwd_codeR2At ((X class)) #"ws_isSet X -> ws_isSet (bwd_codeR2v X) -> sxb_ap bwd_codeR2 X = bwd_codeR2v X"
			(with-dummies (y) '(sxb_apFn bwd_codeR2vEq)))
		(theorem F bwd_codeCAt ((X D class)) #"ws_isSet X -> ws_isSet D -> ws_isSet (bwd_codeCv X D) -> sxb_ap bwd_codeC (ws_pr X D) = bwd_codeCv X D"
			(with-dummies (y d) '(sxb_apFn2 bwd_codeCvEq)))
		(theorem F bwd_codeCvSet ((Y D class)) #"ws_isSet (ws_fst D) -> ws_isSet (ws_snd D) -> ws_isSet (bwd_codeCv Y D)"
			'(exp @ sylc sxd_ifSet (La1i sxd_scGSet) @ sylc sxd_ifSet (La1i sxd_scGSet) (La1i sxd_scGSet)))
		(theorem F bwd_codeCs ((y b c set)) #"ws_isSet (sxb_ap bwd_codeC (ws_pr y (ws_pr b c)))" (tree-cs 'bwd_codeCvSet 'bwd_codeCAt))
		(theorem F bwd_codeS ((i y b c set)) #"iterEdge i y sxr_WCode -> ~ sx_head y = sym_wEnd -> ws_isSet (sxb_ap bwd_codeC (ws_pr y (ws_pr b c)))"
			'(La1i (La1i bwd_codeCs)))
		(define code-cases
			'((() () wEnd nil nil)
				((a b) (k m) wThen nil (2 . 1))
				((a b c) (k k m) wIf nil (3 . 2))
				((a b) (m m) wFork (1 . 0) (2 . 1))))
		(theorem F bwd_codeAt ((i y set) (bound a b c set))
			#"iterEdge i y sxr_WCode <-> y = sx_wEnd \/ E. a E. b (sx_isWIns a /\ (b es. i /\ y = sx_wThen a b)) \/ E. a E. b E. c (sx_isList sxt_WIns a /\ (sx_isList sxt_WIns b /\ (c es. i /\ y = sx_wIf a b c))) \/ E. a E. b (a es. i /\ (b es. i /\ y = sx_wFork a b))"
			(tree-at code-cases))
		(define code-g
			`((cases . ,code-cases) (vars a b c) (base . wEnd) (at . bwd_codeAt) (at1 . bwd_codeR1At) (at2 . bwd_codeR2At)
				(r1 (wFork . 1)) (r2 (wIf . 3)) (d2 . 2)
				(t1 . bwd_codeT1) (t2 . bwd_codeT2) (s . bwd_codeS) (nil . bwd_codeNil) (step . bwd_codeStep) (cat . bwd_codeCAt) (cvset . bwd_codeCvSet)
				(heads wThen wIf)))
		(theorem F bwd_codeT1 ((i y set) (bound a b c x set))
			#"iterEdge i y sxr_WCode -> ~ sx_head y = sym_wEnd -> sxb_ap bwd_codeR1 y e. i \/ (ws_isSet (sxb_ap bwd_codeR1 y) /\ sx_head (sxb_ap bwd_codeR1 y) = sym_wEnd)"
			(tree-hT code-g 1))
		(theorem F bwd_codeT2 ((i y set) (bound a b c x set))
			#"iterEdge i y sxr_WCode -> ~ sx_head y = sym_wEnd -> sxb_ap bwd_codeR2 y e. i \/ (ws_isSet (sxb_ap bwd_codeR2 y) /\ sx_head (sxb_ap bwd_codeR2 y) = sym_wEnd)"
			(tree-hT code-g 2))
		(theorem F bwd_codeNil () #"bwd_code sx_wEnd = mz" '(ax_mp sx_headNode (ax_mp sx_nilSet (ax_mp sx_wEnd_set sxb_trZ))))
		(theorem F bwd_codeStep ((X class))
			#"sx_ind sxr_WCode X -> ~ sx_head X = sym_wEnd -> bwd_code X = sxb_ap bwd_codeC (ws_pr X (ws_pr (bwd_code (sxb_ap bwd_codeR1 X)) (bwd_code (sxb_ap bwd_codeR2 X))))"
			`(!! sxb_trS i y z b c ,@(tree-obl code-g)))
		(define f1 '(La1i ws_fstPr))
		(define s1 '(La1i ws_sndPr))
		(define (setsOf . ps) (map (λ (p) `(Lsyl sx_indSet ,p)) ps))
		(theorem F bwd_codeThenG ((I K class)) #"sx_isWIns I -> sx_isWCode K -> bwd_code (sx_wThen I K) = sxd_scG (bwd_ins I) (bwd_code K)"
			`(exp ,(tree-eq code-g 'wThen '(sylc sx_isWCode_wThen anl anr) `(sylc sx_wThen_set ,@(setsOf 'anl 'anr)) 'nil '(2 . anr)
				`(sylc sxd_scGEq (Lsyl bwd_insEq ,(sxd-arg 1 refl)) ,s1))))
		(theorem F bwd_codeIfG ((A B K class))
			#"sx_isList sxt_WIns A -> sx_isList sxt_WIns B -> sx_isWCode K -> bwd_code (sx_wIf A B K) = sxd_scG (w32_if (w32_sig mz mz) (bwd_line A) (bwd_line B)) (bwd_code K)"
			(let ((l (λ (j) `(Lsyl sxb_spEq ,(sxd-arg j refl)))))
				`(exp @ exp ,(tree-eq code-g 'wIf '(sxn_syl3 sx_isWCode_wIf anll anlr anr) `(sxn_syl3 sx_wIf_set ,@(setsOf 'anll 'anlr 'anr)) 'nil '(3 . anr)
					`(sylc sxd_scGEq ,(cong if-of (l 1) (l 2)) ,s1)))))
		(theorem F bwd_codeForkG ((U V class))
			#"sx_isWCode U -> sx_isWCode V -> bwd_code (sx_wFork U V) = sxd_scG (w32_if (w32_sig mz mz) (bwd_code U) (bwd_code V)) mz"
			`(exp ,(tree-eq code-g 'wFork '(sylc sx_isWCode_wFork anl anr) `(sylc sx_wFork_set ,@(setsOf 'anl 'anr)) '(1 . anl) '(2 . anr)
				`(sylc sxd_scGEq ,(cong if-of f1 s1) ,refl))))

		# WFunc
		(define octaves (iota 1 1 13))
		(define c4096 (fold (λ (t _) (str "sx_B0 (" t ")")) "sx_B1 sx_Z" octaves))
		(define c4096-nat
			(car (fold (λ (p _) (cons `(ax_mp ,(cdr p) (ax_mp ,(car p) sx_isNat_B0)) 'sxb_b0nz)) (cons '(ax_mp sx_isNat_Z sx_isNat_B1) 'sxb_b1nz) octaves)))
		(def F bwd_func ((X class)) class
			(str "w32_defined (pAdd u2 (natv (sx_arg1 X))) (seq_rep u40 (natv (nat_sub (" c4096 ") (sx_arg1 X)))) (bwd_code (sx_arg2 X))"))
		(theorem F bwd_funcEq ((X Y class)) #"X = Y -> bwd_func X = bwd_func Y"
			(cong func-of (add2 (ne 1)) `(Lsyl congr_seq_rep (iand ,refl (Lsyl natvEq (sylc nat_subEq ,refl ,(aq 1 'Lid))))) `(Lsyl sxb_trEq ,(aq 2 'Lid))))
		(theorem F bwd_repSet ((N class)) #"pNat N -> ws_isSet (seq_rep u40 N)"
			`(!! opsUse x (La1i (ws_natSet tu40)) @ Lsyl (!! seq_materialize a) @
				mpbid (Lsyl seq_ofCong (Lsyl congr_seq_rep (iand anr ,refl))) (sylc seq_repSeq anl (La1i seq_univAt))))
		(theorem F bwd_funcSet ((X class)) #"sx_isWFunc X -> ws_isSet (bwd_func X)"
			(set-of func-of '(La1i bwd_addSet)
				`(Lsyl bwd_repSet (Lsyl natvNat (sylc nat_subTy (La1i ,c4096-nat) (Lsyl anl (Lsyl anr sx_isWFuncInv))))) '(La1i sxd_trSet)))
		(def F bwd_funcE ((dummy x set)) class #"sxb_fn x (bwd_func x)")
		(def F bwd_funcs ((F class)) class #"sxb_lst sym_Nil bwd_funcE sxd_byK mz F")
		(theorem F bwd_funcEAt ((X class)) #"sx_isWFunc X -> sxb_ap bwd_funcE X = bwd_func X"
			(with-dummies (x) '(sylc (sxb_apFn bwd_funcEq) sx_indSet bwd_funcSet)))
		(theorem F bwd_funcEs ((bound a set)) #"a ec. sxt_WFunc -> ws_isSet (sxb_ap bwd_funcE a)"
			'(Lsyl (sylc sxb_setEq (Lsyl Teqcom bwd_funcEAt) bwd_funcSet) (Lsyl sx_isWFunc_elE sx_elOf)))
		(theorem F bwd_funcsConsG ((H L class)) #"sx_isWFunc H -> sx_isList sxt_WFunc L -> bwd_funcs (sx_Cons H L) = sxd_scG (bwd_func H) (bwd_funcs L)"
			(lst-cons '(Lsyl bwd_funcEAt anl) '(Lsyl bwd_funcSet anl) 'bwd_funcEs '(Lsyl sx_isWFunc_el anl)))

		# The module
		(def F bwd_types ((M class) (dummy i y set)) class
			#"seq_cons wp1_ioSig (seq_cons wp1_exitSig (relationClass i y (word_below (ms M) i /\ y = w32_sig (seq_rep u40 i) mz)))")
		(def F bwd_imports () class
			#"seq_cons (w32_import wp1_module wp1_read mz) (seq_cons (w32_import wp1_module wp1_write mz) (seq_cons (w32_import wp1_module wp1_exit u1) mz))")
		(def F bwd_elem ((N class) (dummy i y set)) class #"w32_segment u1 (relationClass i y (word_below N i /\ y = w32_some (pAdd wb_3 i)))")
		(def F bwd_exports () class #"seq_cons (w32_export wp1_memory u2 mz) (seq_cons (w32_export wp1_start mz wb_3) mz)")
		(def F bwd_module ((M F class)) class
			#"w32_module (bwd_types (natv M)) (w32_cat bwd_imports (bwd_funcs F)) (w32_some (ms (natv (list_len F)))) (w32_limits u10 u10000) mz (bytes_one (bwd_elem (natv (list_len F)))) mz bwd_exports mz")

		# Vectors, and with them the equations without `sxd_scG`
		(theorem F bwd_vecEq ((A B class)) #"A = B -> (w32_vec A <-> w32_vec B)" '(bitrd seq_ofCong (Lsyl seq_lenCong ws_lenEq)))
		(theorem F bwd_vecNil () #"w32_vec mz" '(w32ex_vecOf (! seq_emptySeq seq_univ)))
		(theorem F bwd_vecG ((A D class)) #"ws_isSet A -> w32_vec D -> sxd_scG A D = seq_cons A D" 'sxd_scGT)
		(theorem F bwd_vecCons ((A D class)) #"ws_isSet A -> w32_vec D -> w32_vec (seq_cons A D)" '(exp (Lsyl w32ex_vecOf (sylc sxd_consSeqU anl anr))))
		# a value that is a cons with a tail that is a vector: its equation, and that it is a vector
		(define (cons-eq g set vec) (tr g `(sylc bwd_vecG ,set ,vec)))
		(define (cons-vec g set vec) `(mpbird (Lsyl bwd_vecEq ,(cons-eq g set vec)) (sylc bwd_vecCons ,set ,vec)))
		(define ins-set '(La1i bwd_insSet))
		(define if-lines (set-of if-of '(La1i sxd_spSet) '(La1i sxd_spSet)))
		(define if-codes (set-of if-of '(La1i sxd_trSet) '(La1i sxd_trSet)))
		(define (in-of c) `(!! sx_abI w v ,c))
		(define (out-of c p) `(Lsyl (!! sx_abE w v ,c) (Lsyl sx_elOf ,p)))

		(theorem F pub bwd_lineNil () #"bwd_line sx_Nil = mz" lst-nil)
		(theorem F bwd_lineC ((X Y class)) #"X = Y -> (w32_vec (bwd_line X) <-> w32_vec (bwd_line Y))" '(Lsyl bwd_vecEq sxb_spEq))
		(theorem F bwd_lineV ((X class)) #"sx_isList sxt_WIns X -> w32_vec (bwd_line X)"
			(lets ((ty '(Lsyl sx_isWIns_elE (Lsyl sx_elOf anll))) (vec (out-of 'bwd_lineC 'anr)))
				`(Lsyl (!! sx_abE w v bwd_lineC) @ !! sx_isListInd x l
					(ax_mp (mpbir (ax_mp bwd_lineNil bwd_vecEq) bwd_vecNil) (ax_mp sx_Nil_set ,(in-of 'bwd_lineC)))
					(exp @ exp @ sylc ,(in-of 'bwd_lineC) (sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr))
						,(cons-vec `(sylc bwd_lineConsG ,ty anlr) ins-set vec)))))
		(theorem F pub bwd_lineCons ((I L class))
			#"sx_isWIns I -> sx_isList sxt_WIns L -> bwd_line (sx_Cons I L) = seq_cons (bwd_ins I) (bwd_line L)"
			`(exp ,(cons-eq '(sylc bwd_lineConsG anl anr) ins-set '(Lsyl bwd_lineV anr))))

		(theorem F pub bwd_codeEnd () #"bwd_code sx_wEnd = mz" 'bwd_codeNil)
		(theorem F bwd_codeCg ((X Y class)) #"X = Y -> (w32_vec (bwd_code X) <-> w32_vec (bwd_code Y))" '(Lsyl bwd_vecEq sxb_trEq))
		(theorem F bwd_codeV ((X class)) #"sx_isWCode X -> w32_vec (bwd_code X)"
			(let ((in (in-of 'bwd_codeCg)))
				`(Lsyl (!! sx_abE w v bwd_codeCg)@ !! sx_isWCodeInd a b c
					(ax_mp (mpbir (ax_mp bwd_codeEnd bwd_vecEq) bwd_vecNil) (ax_mp sx_wEnd_set ,in))
					(exp @ exp @ sylc ,in (sylc sx_wThen_set ,@(setsOf 'anll 'anlr))
						,(cons-vec '(sylc bwd_codeThenG anll anlr) ins-set (out-of 'bwd_codeCg'anr)))
					(exp @ exp @ exp @ sylc ,in (sxn_syl3 sx_wIf_set ,@(setsOf '(Lsyl anll anl) '(Lsyl anlr anl) 'anlr))
						,(cons-vec '(sxn_syl3 bwd_codeIfG (Lsyl anll anl) (Lsyl anlr anl) anlr) if-lines (out-of 'bwd_codeCg'anr)))
					(exp @ exp @ exp @ sylc ,in (sylc sx_wFork_set ,@(setsOf '(Lsyl anll anl) 'anlr))
						,(cons-vec '(sylc bwd_codeForkG (Lsyl anll anl) anlr) if-codes '(La1i bwd_vecNil))))))
		(theorem F pub bwd_codeThen ((I K class)) #"sx_isWIns I -> sx_isWCode K -> bwd_code (sx_wThen I K) = seq_cons (bwd_ins I) (bwd_code K)"
			`(exp ,(cons-eq '(sylc bwd_codeThenG anl anr) ins-set '(Lsyl bwd_codeV anr))))
		(theorem F pub bwd_codeIf ((A B K class))
			#"sx_isList sxt_WIns A -> sx_isList sxt_WIns B -> sx_isWCode K -> bwd_code (sx_wIf A B K) = seq_cons (w32_if (w32_sig mz mz) (bwd_line A) (bwd_line B)) (bwd_code K)"
			`(exp @ exp ,(cons-eq '(sxn_syl3 bwd_codeIfG anll anlr anr) if-lines '(Lsyl bwd_codeV anr))))
		(theorem F pub bwd_codeFork ((U V class))
			#"sx_isWCode U -> sx_isWCode V -> bwd_code (sx_wFork U V) = bytes_one (w32_if (w32_sig mz mz) (bwd_code U) (bwd_code V))"
			`(exp ,(tr (cons-eq '(sylc bwd_codeForkG anl anr) if-codes '(La1i bwd_vecNil)) `(La1i (w32ex_consOne (ax_mp tru ,if-codes))))))

		(def F local bwd_funcsOk ((X class)) wff #"seq_of (bwd_funcs X) (natv (list_len X)) seq_univ")
		(theorem F bwd_funcsC ((X Y class)) #"X = Y -> (bwd_funcsOk X <-> bwd_funcsOk Y)"
			'(bitrd (Lsyl seq_ofCong sxb_spEq) (Lsyl seq_lenCong (Lsyl natvEq list_lenEq))))
		(theorem F pub bwd_funcsNil () #"bwd_funcs sx_Nil = mz" lst-nil)
		(theorem F bwd_lenAt ((X class)) #"sx_isList sxt_WFunc X -> list_len X = ws_if (sx_head X = sym_Nil) sx_Z (nat_inc (list_len (sx_arg2 X)))"
			(tr '(Lsyl list_len_eq sx_indSet)
				(tr '(Lsyl ws_ifT (sylc sx_isListSized (La1i sxt_WFuncSized) Lid)) `(sxn_syl3 ws_ifEq (La1i Lbiid) ,refl (Lsyl nat_incEq (La1i list_len__rc_app))))))
		(theorem F bwd_lenNil () #"natv (list_len sx_Nil) = mz"
			'(mEqTr (ax_mp (mEqTr (ax_mp sx_isList_Nil bwd_lenAt) (ax_mp sx_headNode ws_ifT)) natvEq) natv_Z))
		(theorem F bwd_lenCons ((H L class)) #"sx_isWFunc H -> sx_isList sxt_WFunc L -> natv (list_len (sx_Cons H L)) = ms (natv (list_len L))"
			`(exp ,(tr `(Lsyl natvEq ,(tr '(Lsyl bwd_lenAt (sylc sx_isList_Cons (Lsyl sx_isWFunc_el anl) anr))
							(tr `(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne 'Cons 'Nil)))) '(Lsyl nat_incEq (Lsyl list_lenEq (La1i sx_arg2Node))))))
					'(Lsyl sxa_incV (sylc list_lenTy anr (La1i sxt_WFuncSized))))))
		(define (funcs-eq h l vec) (tr `(sylc bwd_funcsConsG ,h ,l) `(sylc sxd_scGT (Lsyl bwd_funcSet ,h) ,vec)))
		(theorem F bwd_funcsV ((X class)) #"sx_isList sxt_WFunc X -> seq_of (bwd_funcs X) (natv (list_len X)) seq_univ"
			(lets ((ty '(Lsyl sx_isWFunc_elE (Lsyl sx_elOf anll))) (vec (out-of 'bwd_funcsC 'anr)) (in (in-of 'bwd_funcsC)))
				`(Lsyl (!! sx_abE w v bwd_funcsC) @ !! sx_isListInd x l
					(ax_mp (mpbir (ax_mp bwd_funcsNil seq_ofCong) (mpbir (ax_mp bwd_lenNil seq_lenCong) seq_emptySeq)) (ax_mp sx_Nil_set ,in))
					(exp @ exp @ sylc ,in (sylc sx_Cons_set (La1i ws_setSet) (Lsyl sx_indSet anlr)) @
						mpbird (Lsyl seq_ofCong ,(funcs-eq ty 'anlr vec)) @ mpbird (Lsyl seq_lenCong (sylc bwd_lenCons ,ty anlr)) @
							sylc sxd_consSeqU (Lsyl bwd_funcSet ,ty) ,vec))))
		(theorem F pub bwd_funcsCons ((H L class)) #"sx_isWFunc H -> sx_isList sxt_WFunc L -> bwd_funcs (sx_Cons H L) = seq_cons (bwd_func H) (bwd_funcs L)"
			`(exp ,(funcs-eq 'anl 'anr '(Lsyl bwd_funcsV anr))))
		(theorem F pub bwd_lineVec ((X class)) #"sx_isList sxt_WIns X -> w32_vec (bwd_line X)" 'bwd_lineV)
		(theorem F pub bwd_codeVec ((X class)) #"sx_isWCode X -> w32_vec (bwd_code X)" 'bwd_codeV)
		(theorem F pub bwd_funcsVec ((X class)) #"sx_isList sxt_WFunc X -> seq_of (bwd_funcs X) (natv (list_len X)) seq_univ" 'bwd_funcsV)))
