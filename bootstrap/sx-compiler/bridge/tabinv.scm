# The invocation's tables `c_r34_tabs`: every value of a row has the constructor of the row's type
(define-library (bootstrap sx-compiler bridge tabinv)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(prefix (only (bootstrap sx-compiler bridge data) F) bootstrap/sx-compiler/bridge/data:)
		(prefix (only (bootstrap sx-compiler bridge wasmfn) F) bootstrap/sx-compiler/bridge/wasmfn:)
		(prefix (only (bootstrap sx-compiler export top data) F) bootstrap/sx-compiler/export/top/data:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/tabinv"))
		(import-unit F bootstrap/sx-compiler/bridge/data:F)
		(import-unit F bootstrap/sx-compiler/bridge/wasmfn:F)
		(import-unit F bootstrap/sx-compiler/export/top/data:F)
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define refl '(La1i mEqId))
		(define (chain l) (cond ((null? l) 'Lid) ((null? (cdr l)) (car l)) (else `(Lsyl ,(car l) ,(chain (cdr l))))))
		(define (anls n) (if (= n 0) '() (cons 'anl (anls (- n 1)))))
		# the K-th of N hypotheses introduced by `exp`
		(define (hyp k n) (chain (if (= k 1) (anls (- n 1)) (cons 'anr (anls (- n k))))))
		(define (app thm . hs) (fold (λ (acc h) `(Lmpd ,h ,acc)) `(La1i ,thm) hs))
		(define (mem-at cong) `(bi1i (!! mBeta w (Lsyl ,cong (bi2i mSetEq)))))
		(define (a1 h) `(mEqTrd (Lsyl ws_fstEq (Lsyl sx_argsEq ,h)) (La1i sx_arg1Node)))
		(define (a2 h) `(mEqTrd (Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,h))) (La1i sx_arg2Node)))
		(define (aq2 h) `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,h))))
		(define (aq3 h) `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,h)))))
		(define (hd h) `(mEqTrd (Lsyl sx_headEq ,h) (La1i sx_headNode)))
		(define (node-sized s) `(ax_mp (ax_mp sx_lsizedZ (ax_mp sx_nilSet (ax_mp (ax_mp ,s ws_natSet) sx_sizedNode))) anl))
		# a 1-argument node is sized when its argument is, in a context
		(define (sized1 s setA szA)
			`(Lsyl anl (sxn_syl3 sx_sizedNode (La1i (ax_mp ,s ws_natSet)) (sylc ws_prSet ,setA (La1i sx_nilSet))
				(Lsyl anl (Lmpd (La1i sx_lsizedZ) (Lmpd ,szA (sylc sx_lsizedCons ,setA (La1i sx_nilSet))))))))
		(define (fit y x)
			(string-append "(sx_head " y " = sym_tCode -> sx_head " x " = sym_codeV) /\\ (sx_head " y " = sym_tTable -> sx_head "
				x " = sym_handleV) /\\ (sx_head " y " = sym_tMem -> sx_head " x " = sym_handleV) /\\ (sx_head " y
				" = sym_tWord -> sx_head " x " = sym_wordV)"))
		(define fit-tags '((tCode . codeV) (tTable . handleV) (tMem . handleV) (tWord . wordV)))
		# the values a row of type `Y` may hold, by the constructor of `Y`
		(def F sxb_vfit ((Y class) (dummy x set)) class (string-append "{x | " (fit "Y" "x") "}"))
		# a `Tab c` whose values all fit its type
		(def F sxb_rowFit ((dummy r set)) class #"{r | sx_isc_IrList (sxb_vfit (sx_arg2 r)) (sx_arg3 r)}")
		# sized members of `C`
		(def F local sxb_szc ((C class) (dummy x set)) class #"{x | x e. C /\ sx_sized x}")
		(theorem F sxb_szcCg ((C X Y class)) #"X = Y -> (X e. C /\ sx_sized X <-> Y e. C /\ sx_sized Y)"
			'(aneqd sxx_elEq sx_sizedEq))
		(theorem F sxb_szcAt ((C class) (t set)) #"t ec. sxb_szc C <-> t e. C /\ sx_sized t"
			'(!! mBeta x @ Lsyl sxb_szcCg (bi2i mSetEq)))
		(theorem F sxb_szcI ((C X class)) #"X e. C -> sx_sized X -> X e. sxb_szc C"
			'(exp @ sylc (!! sx_abI x v sxb_szcCg) (Lsyl sx_elSet anl) Lid))
		(theorem F sxb_szcSz ((C class) (t set)) #"t ec. sxb_szc C -> sx_sized t" '(Lsyl anr (bi1i sxb_szcAt)))
		(theorem F sxb_szcL ((C L class)) #"sx_isList (sxb_szc C) L -> sx_sized L"
			'(ax_mp (!! ax_gen u sxb_szcSz) (!! rec_sizedList i y z w v u a b)))
		(theorem F sxb_sizedNil () #"sx_sized sx_Nil" (node-sized 'sym_Nil_nat))
		# `list-append`: its equations, and it keeps a list type
		(define hd-fst (hd '(La1i ws_fstPr)))
		(theorem F sxb_laNil ((B class)) #"ws_isSet B -> list_append sx_Nil B = B"
			(tr '(sylc list_append_eq (La1i sx_Nil_set) Lid)
				'(Lsyl ws_ifT (mpbird (Lsyl sx_sizedEq (La1i ws_fstPr)) (La1i sxb_sizedNil)))
				`(Lsyl ws_ifT ,hd-fst)
				'(La1i ws_sndPr)))
		(theorem F sxb_laCons ((H L B class))
			#"ws_isSet H -> ws_isSet L -> ws_isSet B -> sx_sized (sx_Cons H L) -> list_append (sx_Cons H L) B = sx_Cons H (list_append L B)"
			(let ((sH (hyp 1 4)) (sL (hyp 2 4)) (sB (hyp 3 4)) (z (hyp 4 4)))
				`(exp @ exp @ exp ,(tr `(sylc list_append_eq (sylc sx_Cons_set ,sH ,sL) ,sB)
					`(Lsyl ws_ifT (mpbird (Lsyl sx_sizedEq (La1i ws_fstPr)) ,z))
					`(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 ,hd-fst) (La1i sym_Cons_ne_Nil)))
					`(sylc sx_Cons_eq ,(a1 '(La1i ws_fstPr))
						(Lsyl list_append__rcEq (sylc ws_prEq ,(a2 '(La1i ws_fstPr)) (La1i ws_sndPr))))))))
		(theorem F sxb_laCg ((T B X Y class))
			#"X = Y -> ((sx_isList T B -> sx_isList T (list_append X B)) <-> (sx_isList T B -> sx_isList T (list_append Y B)))"
			'(imeq2d (Lsyl sx_indCong (sylc list_appendEq Lid (La1i mEqId)))))
		(theorem F sxb_laT ((C A B class))
			#"sx_isList (sxb_szc C) A -> sx_isList (sxb_szc C) B -> sx_isList (sxb_szc C) (list_append A B)"
			(lets ((h0 `(ax_mp (mpbird (Lsyl sx_indCong (Lsyl sxb_laNil sx_indSet)) Lid) (ax_mp sx_Nil_set (!! sx_abI w v sxb_laCg))))
					(xT (hyp 1 4)) (ll (hyp 2 4)) (lP (hyp 3 4)) (lB (hyp 4 4))
					(ih `(Lmpd ,lB (Lsyl ,(mem-at 'sxb_laCg) ,lP)))
					(z `(Lsyl sxb_szcL (sylc sx_isList_Cons (Lsyl sx_elOf ,xT) ,ll)))
					(q `(mpbird (Lsyl sx_indCong ,(app 'sxb_laCons '(La1i ws_setSet) '(La1i ws_setSet) `(Lsyl sx_indSet ,lB) z))
						(sylc sx_isList_Cons (Lsyl sx_elOf ,xT) ,ih)))
					(h1 `(exp @ exp @ sylc (!! sx_abI w v sxb_laCg) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set))) (exp ,q))))
				`(Lsyl (!! sx_abE w v sxb_laCg) (!! sx_isListInd x l ,h0 ,h1))))
		# `list-rep` along the bits of its count
		(define (rep-r a) `(Lsyl list_rep__rcEq (sylc ws_prEq ,a (La1i ws_sndPr))))
		(theorem F sxb_repZ ((D class)) #"ws_isSet D -> list_rep sx_Z D = sx_Nil"
			(tr '(sylc list_rep_eq (La1i sx_Z_set) Lid)
				'(Lsyl ws_ifT (mpbird (Lsyl sx_indCong (La1i ws_fstPr)) (La1i sx_isNat_Z)))
				`(Lsyl ws_ifT ,hd-fst)))
		(theorem F sxb_repB0 ((N D class))
			#"sx_isNat N -> ~ N = sx_Z -> ws_isSet D -> list_rep (sx_B0 N) D = list_append (list_rep N D) (list_rep N D)"
			(lets ((nN (hyp 1 3)) (zN (hyp 2 3)) (sD (hyp 3 3)) (r (rep-r (a1 '(La1i ws_fstPr)))))
				`(exp @ exp ,(tr `(sylc list_rep_eq (Lsyl sx_B0_set (Lsyl sx_indSet ,nN)) ,sD)
					`(Lsyl ws_ifT (mpbird (Lsyl sx_indCong (La1i ws_fstPr)) (sylc sx_isNat_B0 ,nN ,zN)))
					`(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 ,hd-fst) (La1i ,(sx-sym-ne 'B0 'Z))))
					`(Lsyl ws_ifT ,hd-fst)
					`(sylc list_appendEq ,r ,r)))))
		(theorem F sxb_repB1 ((N D class))
			#"sx_isNat N -> ws_isSet D -> list_rep (sx_B1 N) D = sx_Cons D (list_append (list_rep N D) (list_rep N D))"
			(lets ((nN (hyp 1 2)) (sD (hyp 2 2)) (r (rep-r (a1 '(La1i ws_fstPr)))))
				`(exp ,(tr `(sylc list_rep_eq (Lsyl sx_B1_set (Lsyl sx_indSet ,nN)) ,sD)
					`(Lsyl ws_ifT (mpbird (Lsyl sx_indCong (La1i ws_fstPr)) (Lsyl sx_isNat_B1 ,nN)))
					`(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 ,hd-fst) (La1i ,(sx-sym-ne 'B1 'Z))))
					`(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 ,hd-fst) (La1i ,(sx-sym-ne 'B1 'B0))))
					`(sylc sx_Cons_eq (La1i ws_sndPr) (sylc list_appendEq ,r ,r))))))
		(theorem F sxb_repCg ((T D X Y class)) #"X = Y -> (sx_isList T (list_rep X D) <-> sx_isList T (list_rep Y D))"
			'(Lsyl sx_indCong (sylc list_repEq Lid (La1i mEqId))))
		(theorem F sxb_repT ((C N D class)) #"D e. sxb_szc C -> sx_isNat N -> sx_isList (sxb_szc C) (list_rep N D)"
			(lets ((abI '(!! sx_abI w v sxb_repCg))
					(hz `(sylc ,abI (La1i sx_Z_set) (mpbird (Lsyl sx_indCong (Lsyl sxb_repZ (Lsyl sx_elSet Lid))) (La1i sx_isList_Nil))))
					# context ((D e. T /\ nat x) /\ x e. K) /\ ~ x = Z
					(g0 (hyp 1 4)) (n0 (hyp 2 4)) (k0 (hyp 3 4)) (z0 (hyp 4 4))
					(ih0 `(Lsyl ,(mem-at 'sxb_repCg) (Lsyl sx_elAt ,k0)))
					(q0 `(mpbird (Lsyl sx_indCong (sxn_syl3 sxb_repB0 ,n0 ,z0 (Lsyl sx_elSet ,g0))) (sylc sxb_laT ,ih0 ,ih0)))
					(h0 `(exp @ exp @ exp @ sylc ,abI (La1i (ax_mp ws_setSet sx_B0_set)) ,q0))
					(g1 (hyp 1 3)) (n1 (hyp 2 3)) (k1 (hyp 3 3))
					(ih1 `(Lsyl ,(mem-at 'sxb_repCg) (Lsyl sx_elAt ,k1)))
					(q1 `(mpbird (Lsyl sx_indCong (sylc sxb_repB1 ,n1 (Lsyl sx_elSet ,g1))) (sylc sx_isList_Cons ,g1 (sylc sxb_laT ,ih1 ,ih1))))
					(h1 `(exp @ exp @ sylc ,abI (La1i (ax_mp ws_setSet sx_B1_set)) ,q1)))
				`(Lsyl (imim2i (!! sx_abE w v sxb_repCg)) (!! sxa_natIndD x ,hz ,h0 ,h1))))
		# `list-irl`: its equations, and from a list of `C` an IrList of `C`
		(theorem F sxb_lirNil () #"c_list_irl sx_Nil = sx_nil"
			`(ax_mp tru ,(tr '(La1i (ax_mp sx_Nil_set c_list_irl_eq)) '(La1i (ax_mp sxb_sizedNil ws_ifT))
				'(La1i (ax_mp sx_headNode ws_ifT)))))
		(theorem F sxb_lirCons ((A B class))
			#"ws_isSet A -> ws_isSet B -> sx_sized (sx_Cons A B) -> c_list_irl (sx_Cons A B) = sx_pair A (c_list_irl B)"
			`(exp (exp ,(tr '(Lsyl c_list_irl_eq (sylc sx_Cons_set anll anlr)) '(Lsyl ws_ifT anr)
				'(Lsyl ws_ifF (mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i sym_Cons_ne_Nil)))
				'(sylc sx_pair_eq (La1i sx_arg1Node) (La1i (ax_mp sx_arg2Node c_list_irlEq)))))))
		(theorem F sxb_lirCg ((C X Y class)) #"X = Y -> (sx_isc_IrList C (c_list_irl X) <-> sx_isc_IrList C (c_list_irl Y))"
			'(Lsyl sx_indCong c_list_irlEq))
		(theorem F sxb_lirT ((C L class)) #"sx_isList (sxb_szc C) L -> sx_isc_IrList C (c_list_irl L)"
			(lets ((h0 '(ax_mp (mpbir (ax_mp sxb_lirNil sx_indCong) sx_isc_IrList_nil) (ax_mp sx_Nil_set (!! sx_abI w v sxb_lirCg))))
					(xT (hyp 1 3)) (ll (hyp 2 3)) (lP (hyp 3 3))
					(ih `(Lsyl ,(mem-at 'sxb_lirCg) ,lP))
					(xC `(Lsyl anl (Lsyl (bi1i sxb_szcAt) ,xT)))
					(z `(Lsyl sxb_szcL (sylc sx_isList_Cons (Lsyl sx_elOf ,xT) ,ll)))
					(q `(mpbird (Lsyl sx_indCong (sxn_syl3 sxb_lirCons (La1i ws_setSet) (La1i ws_setSet) ,z))
						(sylc sx_isc_IrList_pair ,xC ,ih)))
					(h1 `(exp @ exp @ sylc (!! sx_abI w v sxb_lirCg) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set))) ,q)))
				`(Lsyl (!! sx_abE w v sxb_lirCg) (!! sx_isListInd x l ,h0 ,h1))))
		(theorem F sxb_ifNat ((p wff) (A B class)) #"sx_isNat A -> sx_isNat B -> sx_isNat (ws_if p A B)"
			'(exp @ casesd (exp @ mpbird (Lsyl sx_indCong (Lsyl ws_ifT anr)) (Lsyl anl anl))
				(exp @ mpbird (Lsyl sx_indCong (Lsyl ws_ifF anr)) (Lsyl anr anl))))
		# the cells of `c_r34_tab` are `X` and `Z`, so in `C` when they are
		(theorem F pub sxb_r34Tab ((C T X Z N class))
			#"X e. C -> sx_sized X -> Z e. C -> sx_sized Z -> sx_isNat T -> sx_isNat N -> sx_isc_IrList C (c_r34_tab T X Z N)"
			(lets ((h (λ (k) (hyp k 6)))
					(m `(sylc sxb_ifNat ,(h 5) ,(h 6)))
					(xs `(sylc sxb_szcI ,(h 1) ,(h 2)))
					(zs `(sylc sxb_szcI ,(h 3) ,(h 4))))
				`(exp @ exp @ exp @ exp @ exp @ Lsyl sxb_lirT
					(sylc sxb_laT (sylc sxb_repT ,xs ,m) (sylc sxb_repT ,zs (sylc nat_subTy ,(h 6) ,m))))))
		# fitting values: congruences, and an IrList of fitting values under equal types
		(theorem F sxb_fitCgY ((Y Z X class)) (string-append "Y = Z -> (" (fit "Y" "X") " <-> " (fit "Z" "X") ")")
			(let ((c '(imeqd (Lsyl Teqeq1 sx_headEq) biidd)))
				`(aneqd (aneqd (aneqd ,c ,c) ,c) ,c)))
		(theorem F sxb_fitCgX ((Y X W class)) (string-append "X = W -> (" (fit "Y" "X") " <-> " (fit "Y" "W") ")")
			(let ((c '(imeqd biidd (Lsyl Teqeq1 sx_headEq))))
				`(aneqd (aneqd (aneqd ,c ,c) ,c) ,c)))
		(theorem F sxb_vfitAt ((Y class) (t set)) (string-append "t ec. sxb_vfit Y <-> " (fit "Y" "t"))
			'(!! mBeta x @ Lsyl sxb_fitCgX (bi2i mSetEq)))
		(theorem F sxb_vfit1 ((Y Z class) (t set)) #"Y = Z -> t ec. sxb_vfit Y -> t ec. sxb_vfit Z"
			'(exp @ Lsyl (bi2i sxb_vfitAt) (mpbid (Lsyl sxb_fitCgY anl) (Lsyl (bi1i sxb_vfitAt) anr))))
		(theorem F sxb_vfit2 ((Y Z class) (t set)) #"Y = Z -> t ec. sxb_vfit Z -> t ec. sxb_vfit Y"
			'(exp @ Lsyl (bi2i sxb_vfitAt) (mpbird (Lsyl sxb_fitCgY anl) (Lsyl (bi1i sxb_vfitAt) anr))))
		(theorem F sxb_irlMono ((G wff) (C D X class) (bound a b w v set) (h #"G -> a ec. C -> a ec. D"))
			#"G -> sx_isc_IrList C X -> sx_isc_IrList D X"
			(lets ((cg '(imeq2d sx_indCong))
					(h0 `(ax_mp (La1i sx_isc_IrList_nil) (ax_mp sx_nil_set (!! sx_abI w v ,cg))))
					# context ((a ec. C /\ IrList C b) /\ b ec. P) /\ G
					(aD `(Lmpd ,(hyp 1 4) (Lsyl h ,(hyp 4 4))))
					(ih `(Lmpd ,(hyp 4 4) (Lsyl ,(mem-at cg) ,(hyp 3 4))))
					(h1 `(exp @ exp @ sylc (!! sx_abI w v ,cg) (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_pair_set)))
						(exp @ sylc sx_isc_IrList_pair (Lsyl sx_elOf ,aD) ,ih))))
				`(Lcom12 @ Lsyl (!! sx_abE w v ,cg) (!! sx_isc_IrListInd a b ,h0 ,h1))))
		(theorem F sxb_irlVf ((Y Z X W class))
			#"Y = Z -> X = W -> (sx_isc_IrList (sxb_vfit Y) X <-> sx_isc_IrList (sxb_vfit Z) W)"
			(lets ((m1 '(!! sxb_irlMono a b w v sxb_vfit1))
					(m2 '(!! sxb_irlMono a b w v sxb_vfit2))
					(yz '(Lsyl anl anl)) (xw '(Lsyl anr anl)))
				`(exp @ ibid (exp @ mpbid (Lsyl sx_indCong ,xw) (Lmpd anr (Lsyl ,m1 ,yz)))
					(exp @ mpbird (Lsyl sx_indCong ,xw) (Lmpd anr (Lsyl ,m2 ,yz))))))
		# the rows and their values
		(theorem F sxb_rowI ((H E T X Y K class))
			#"ws_isSet H -> ws_isSet E -> X e. sxb_vfit E -> sx_sized X -> Y e. sxb_vfit E -> sx_sized Y -> sx_isNat T -> sx_isNat K -> c_r34_row H E T X Y K e. sxb_rowFit"
			(lets ((h (λ (k) (hyp k 8)))
					(tab (app 'sxb_r34Tab (h 3) (h 4) (h 5) (h 6) (h 7) `(Lsyl nat_pow2Ty ,(h 8))))
					(rs `(sxn_syl3 sx_tab_set ,(h 1) ,(h 2) (Lsyl sx_indSet ,tab)))
					(cg `(sylc sxb_irlVf ,(aq2 'Lid) ,(aq3 'Lid)))
					(q `(mpbird (La1i (ax_mp sx_arg3Node (ax_mp sx_arg2Node sxb_irlVf))) ,tab)))
				`(exp @ exp @ exp @ exp @ exp @ exp @ exp @ sylc (!! sx_abI r v ,cg) ,rs ,q)))
		(define (fit-of ety)
			(let ((c (λ (e) (let ((k (car e)))
						(if (eq? k ety) '(La1i sx_headNode)
							`(ax_mp (mtbir (ax_mp sx_headNode Teqeq1) ,(sx-sym-ne ety k)) absurd))))))
				`(iani (iani (iani ,(c (list-ref fit-tags 0)) ,(c (list-ref fit-tags 1))) ,(c (list-ref fit-tags 2))) ,(c (list-ref fit-tags 3)))))
		(theorem F sxb_wFit ((N class)) #"ws_isSet N -> sx_wordV N e. sxb_vfit c_r34_tabs_w"
			`(sylc (!! sx_abI x v sxb_fitCgX) sx_wordV_set (La1i ,(fit-of 'tWord))))
		(theorem F sxb_eFit () #"c_r34_tabs_e e. sxb_vfit c_r34_tabs_c"
			`(ax_mp ,(fit-of 'tCode) (ax_mp (ax_mp (ax_mp sx_CNil_set sx_vCode_set) sx_codeV_set)
				(!! sx_abI x v sxb_fitCgX))))
		(theorem F sxb_wordSz ((N class)) #"sx_isNat N -> sx_sized (sx_wordV N)" (sized1 'sym_wordV_nat 'sx_indSet 'sx_natSized))
		(theorem F sxb_eSz () #"sx_sized c_r34_tabs_e"
			`(ax_mp tru ,(sized1 'sym_codeV_nat '(La1i (ax_mp sx_CNil_set sx_vCode_set))
				(sized1 'sym_vCode_nat '(La1i sx_CNil_set) `(La1i ,(node-sized 'sym_CNil_nat))))))
		(theorem F sxb_optNat ((O class))
			#"O = sx_None \/ sx_head O = sym_Some /\ sx_arg1 O e. sxt_Nat -> sx_isNat (ws_if (sx_head O = sym_None) sx_Z (sx_arg1 O))"
			`(Lmpd Lid @ eord (exp @ mpbird (Lsyl sx_indCong (Lsyl ws_ifT ,(hd 'anr))) (La1i sx_isNat_Z))
				(exp @ mpbird (Lsyl sx_indCong (Lsyl ws_ifF (mtbird (Lsyl Teqeq1 (Lsyl anl anr)) (La1i sym_Some_ne_None))))
					(Lsyl sx_isNat_elE (Lsyl anr anr)))))
		(define nat-sz '(!! sxbr_natSz a x))
		(theorem F sxb_argNat ((M A class)) #"sx_isc_Seq sxt_Nat A -> sx_isNat (c_r34_arg M A)"
			(let ((nV `(Lsyl sxb_optNat (sylc (!! sxc_seq_atT a ,nat-sz) Lid (La1i sx_isNat_Z)))))
				`(sylc sxb_ifNat (sylc nat_mulTy ,nV (La1i ,(sxb-isnat 4294967296))) ,nV)))
		(theorem F sxb_lenNat ((A class)) #"sx_isc_Seq sxt_Nat A -> sx_isNat (c_seq_len A)"
			`(Lsyl anl (!! sxbr_lenS i y z b a c d p q v x e f g w sxb_natEs ,nat-sz)))
		# every row of the invocation's tables holds values of its type's constructor
		(theorem F pub sxb_r34Fit ((M A B K class))
			#"sx_isc_Seq sxt_Nat A -> sx_isNat B -> sx_isNat K -> sx_isc_IrList sxb_rowFit (sx_arg3 (c_r34_tabs M A B K))"
			(lets ((pA (hyp 1 3)) (pB (hyp 2 3)) (pK (hyp 3 3))
					(sw '(La1i c_r34_tabs_wSet)) (sc '(La1i c_r34_tabs_cSet))
					(zf '(La1i (ax_mp sx_Z_set sxb_wFit))) (zs '(La1i (ax_mp sx_isNat_Z sxb_wordSz)))
					(ef '(La1i sxb_eFit)) (es '(La1i sxb_eSz))
					(n0 '(La1i sx_isNat_Z))
					(row (λ (h e t x xs y ys) (app 'sxb_rowI `(La1i ,h) e x xs y ys t pK)))
					(an `(Lsyl sxb_argNat ,pA))
					(rows (list
						(row 'c_fe_hOSSet sw `(Lsyl sxb_lenNat ,pA) `(Lsyl sxb_wFit (Lsyl sx_indSet ,an)) `(Lsyl sxb_wordSz ,an) zf zs)
						(row 'c_fe_hKSet sw n0 zf zs zf zs)
						(row 'c_fe_hNSet sw n0 zf zs zf zs)
						(row 'c_fe_hBSet sw n0 zf zs zf zs)
						(row 'c_fe_hFSet sw n0 zf zs zf zs)
						(row 'c_fe_hUSet sw n0 zf zs zf zs)
						(row 'c_fe_hC1Set sc n0 ef es ef es)
						(row 'c_fe_hC2Set sc n0 ef es ef es)
						(row 'c_fe_hBTSet sw '(La1i (ax_mp sx_isNat_Z sx_isNat_B1)) `(Lsyl sxb_wFit (Lsyl sx_indSet ,pB))
							`(Lsyl sxb_wordSz ,pB) zf zs)))
					(l (foldr (λ (r acc) `(sylc sx_isc_IrList_pair ,r ,acc)) '(La1i sx_isc_IrList_nil) rows)))
				`(exp @ exp @ mpbird (La1i (ax_mp sx_arg3Node sx_indCong)) ,l)))))
