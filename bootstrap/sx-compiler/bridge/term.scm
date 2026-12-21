# The decoders of YAIR's `IrList Idx`, `Op c`, `Eff` and `Term c` to R3.1.3's `ir_*`, for a decoding graph `G` of `c`
(define-library (bootstrap sx-compiler bridge term)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler bridge ty) sxc-arg sxc-case)
		(prefix (only (bootstrap sx-compiler bridge ty) F) bootstrap/sx-compiler/bridge/ty:))
	(export F sxc-memT)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/term"))
		(import-unit F bootstrap/sx-compiler/bridge/ty:F)
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (L . l) (Ll l))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		(define (anrs k) (Ll (rep 'anr k)))
		(define (p a b) `(sylc ir_pairEq ,a ,b))
		(define (ps a b) `(sylc ir_pairIsSet ,a ,b))
		(define (ifq c a b) `(sxn_syl3 ws_ifEq ,c ,a ,b))
		(define (hq h) `(Lsyl Teqeq1 (Lsyl sx_headEq ,h)))
		(define (aq j h) (case j ((1) `(Lsyl ws_fstEq (Lsyl sx_argsEq ,h))) (else `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,h))))))
		(define n1s '(ax_mp ir_czIsSet (ax_mp ir_czIsSet ir_pairIsSet)))
		(define (ns k) (if (= k 1) n1s `(ax_mp ,(ns (- k 1)) (ax_mp ir_czIsSet ir_pairIsSet))))
		# `X e. {x | P x}` from `P X`, `cg h` the congruence `G -> (P a <-> P b)` from `h: G -> a = b`
		(define (sxc-memT cg st)
			`(!! opsUse u (Lsyl (!! sxb_setE u) ,st) @ Lsyl (bi2i (!! df_clel u)) @ Lsyl (!! iex u) @
				iand anr (Lsyl (bi2i (!! mBeta x ,(cg '(bi2i mSetEq)))) (mpbird ,(cg 'anr) anl))))
		(define (indcg h) `(Lsyl sx_indCong ,h))
		(theorem F pub sxc_idxT ((X class)) #"sx_isc_Idx X -> X e. sxt_c_Idx" (sxc-memT indcg 'sx_indSet))
		(theorem F pub sxc_tyT ((X class)) #"sx_isc_Ty X -> X e. sxt_c_Ty"
			(sxc-memT (λ (h) (let ((e (hq h))) `(aneqd ,(indcg h) (oreqd (oreqd (oreqd ,e ,e) ,e) ,e))))
				'(Lsyl sx_indSet anl)))
		(theorem F pub sxb_idxEq ((X Y class)) #"X = Y -> sxb_idx X = sxb_idx Y" 'sxb_spEq)
		# `IrList Idx`
		(def F sxb_idxE ((dummy x set)) class #"sxb_fn x (sxb_idx x)")
		(def F sxb_il ((X class)) class #"sxb_lst sym_nil sxb_idxE sxb_irK cz X")
		(theorem F pub sxb_ilEq ((X Y class)) #"X = Y -> sxb_il X = sxb_il Y" 'sxb_spEq)
		(theorem F sxb_idxEAt ((X class)) #"sx_isc_Idx X -> sxb_ap sxb_idxE X = sxb_idx X"
			(with-dummies (x) '(sylc (sxb_apFn sxb_idxEq) sx_indSet sxb_idxSet)))
		(theorem F sxb_idxEs ((bound a set)) #"a ec. sxt_c_Idx -> ws_isSet (sxb_ap sxb_idxE a)"
			'(Lsyl (sylc sxb_setEq (Lsyl Teqcom sxb_idxEAt) sxb_idxSet) (bi1i (!! mBeta x (Lsyl sx_indCong (bi2i mSetEq))))))
		(theorem F pub sxb_ilNil () #"sxb_il sx_nil = cz" '(ax_mp ir_czIsSet (ax_mp (ax_mp sym_nil_nat ws_natSet) sxb_lstNil)))
		(theorem F pub sxb_ilSet ((X class)) #"sx_isc_IrList sxt_c_Idx X -> ws_isSet (sxb_il X)"
			'(!! sxb_spSet i y z b (!! sxbr_lT a c) (!! sxbr_lS a c d sxb_idxEs sxb_irKs) ir_czIsSet))
		(theorem F pub sxb_ilCons ((H L class))
			#"sx_isc_Idx H -> sx_isc_IrList sxt_c_Idx L -> sxb_il (sx_pair H L) = ir_pair (sxb_idx H) (sxb_il L)"
			(lets ((lc '(!! sxb_lstCons i y z b a c d sxb_idxEs sxb_irKs ir_czIsSet)))
				`(exp ,(tr `(Lmpd anr (Lmpd (Lsyl sxc_idxT anl) (Lmpd (La1i sym_pair_ne_nil) (Lmpd (La1i (ax_mp sym_pair_nat ws_natSet)) (La1i ,lc)))))
					`(sylc sxb_irKAt (Lsyl (!! sxb_apSet1T a sxb_idxEs) (Lsyl sxc_idxT anl)) (Lsyl sxb_ilSet anr))
					(p '(Lsyl sxb_idxEAt anl) refl)))))
		# `Op c`
		(def F sxb_op ((G X class)) class
			#"ws_if (sx_head X = sym_fConst1) (ir_fConst1 (natv (sx_arg1 X))) (ws_if (sx_head X = sym_fConst64) (ir_fConst64 (natv (sx_arg1 X))) (ws_if (sx_head X = sym_fEq64) ir_fEq64 (ws_if (sx_head X = sym_fAdd64) ir_fAdd64 (ws_if (sx_head X = sym_fSub64) ir_fSub64 (ws_if (sx_head X = sym_fZext8) ir_fZext8 (ws_if (sx_head X = sym_fLoad8) ir_fLoad8 (ws_if (sx_head X = sym_fLoad64) ir_fLoad64 (ws_if (sx_head X = sym_fGet) (ir_fGet (sxb_ty (sx_arg1 X))) (ws_if (sx_head X = sym_fAddr) (ir_fAddr (sxb_ap G (sx_arg1 X)) (sxb_ty (sx_arg2 X))) (ws_if (sx_head X = sym_fMem) (ir_fMem (sxb_idx (sx_arg1 X))) (ws_if (sx_head X = sym_fTable) (ir_fTable (sxb_idx (sx_arg1 X)) (sxb_ty (sx_arg2 X))) (ws_if (sx_head X = sym_fLtU64) ir_fLtU64 (ws_if (sx_head X = sym_fTrunc8) ir_fTrunc8 (ws_if (sx_head X = sym_fShr32) ir_fShr32 ir_fShl32))))))))))))))")
		(define op-heads '(fConst1 fConst64 fEq64 fAdd64 fSub64 fZext8 fLoad8 fLoad64 fGet fAddr fMem fTable fLtU64 fTrunc8 fShr32))
		(define (op-cg h)
			(lets ((a1 (aq 1 h)) (a2 (aq 2 h)) (ty (λ (e) `(Lsyl sxb_trEq ,e))) (ix (λ (e) `(Lsyl sxb_spEq ,e)))
					(bodies `(,(p refl `(Lsyl natvEq ,a1)) ,(p refl `(Lsyl natvEq ,a1)) ,refl ,refl ,refl ,refl ,refl ,refl ,(p refl (ty a1))
						,(p refl (p `(sylc sxb_apEq ,refl ,a1) (ty a2))) ,(p refl (ix a1)) ,(p refl (p (ix a1) (ty a2))) ,refl ,refl ,refl)))
				(foldr (λ (b acc) (ifq (hq h) b acc)) refl bodies)))
		(theorem F pub sxb_opCg ((G X Y class)) #"X = Y -> sxb_op G X = sxb_op G Y" (op-cg 'Lid))
		# `sxb_op G (sx_K ..) = V`: `leaf` proves the branch's value equal to V, in the context `ir_isSet cz`
		(define (op-eq K leaf) `(ax_mp ir_czIsSet ,(sxc-case refl K (map (λ (s) (cons s leaf)) op-heads) leaf)))
		(define a1 (sxc-arg 1 refl))
		(define a2 (sxc-arg 2 refl))
		(theorem F pub sxb_opConst1 ((G L class)) #"sxb_op G (sx_fConst1 L) = ir_fConst1 (natv L)" (op-eq 'fConst1 (p refl `(Lsyl natvEq ,a1))))
		(theorem F pub sxb_opConst64 ((G L class)) #"sxb_op G (sx_fConst64 L) = ir_fConst64 (natv L)" (op-eq 'fConst64 (p refl `(Lsyl natvEq ,a1))))
		(theorem F pub sxb_opEq64 ((G class)) #"sxb_op G sx_fEq64 = ir_fEq64" (op-eq 'fEq64 refl))
		(theorem F pub sxb_opAdd64 ((G class)) #"sxb_op G sx_fAdd64 = ir_fAdd64" (op-eq 'fAdd64 refl))
		(theorem F pub sxb_opSub64 ((G class)) #"sxb_op G sx_fSub64 = ir_fSub64" (op-eq 'fSub64 refl))
		(theorem F pub sxb_opZext8 ((G class)) #"sxb_op G sx_fZext8 = ir_fZext8" (op-eq 'fZext8 refl))
		(theorem F pub sxb_opLoad8 ((G class)) #"sxb_op G sx_fLoad8 = ir_fLoad8" (op-eq 'fLoad8 refl))
		(theorem F pub sxb_opGet ((G E class)) #"sxb_op G (sx_fGet E) = ir_fGet (sxb_ty E)" (op-eq 'fGet (p refl `(Lsyl sxb_trEq ,a1))))
		(theorem F pub sxb_opAddr ((G V S class)) #"sxb_op G (sx_fAddr V S) = ir_fAddr (sxb_ap G V) (sxb_ty S)"
			(op-eq 'fAddr (p refl (p `(sylc sxb_apEq ,refl ,a1) `(Lsyl sxb_trEq ,a2)))))
		(theorem F pub sxb_opMem ((G H class)) #"sxb_op G (sx_fMem H) = ir_fMem (sxb_idx H)" (op-eq 'fMem (p refl `(Lsyl sxb_spEq ,a1))))
		(theorem F pub sxb_opTable ((G H E class)) #"sxb_op G (sx_fTable H E) = ir_fTable (sxb_idx H) (sxb_ty E)"
			(op-eq 'fTable (p refl (p `(Lsyl sxb_spEq ,a1) `(Lsyl sxb_trEq ,a2)))))
		(theorem F pub sxb_opLtU64 ((G class)) #"sxb_op G sx_fLtU64 = ir_fLtU64" (op-eq 'fLtU64 refl))
		(theorem F pub sxb_opTrunc8 ((G class)) #"sxb_op G sx_fTrunc8 = ir_fTrunc8" (op-eq 'fTrunc8 refl))
		(theorem F pub sxb_opShr32 ((G class)) #"sxb_op G sx_fShr32 = ir_fShr32" (op-eq 'fShr32 refl))
		(theorem F pub sxb_opShl32 ((G class)) #"sxb_op G sx_fShl32 = ir_fShl32" (op-eq 'fShl32 refl))
		(theorem F pub sxb_opLoad64 ((G class)) #"sxb_op G sx_fLoad64 = ir_fLoad64" (op-eq 'fLoad64 refl))
		# `Eff`
		(def F sxb_ef ((X class)) class #"ws_if (sx_head X = sym_eStore8) ir_eStore8 (ws_if (sx_head X = sym_eStore64) ir_eStore64 (ir_eSet (sxb_ty (sx_arg1 X))))")
		(define ef-stores `((eStore8 . ,refl) (eStore64 . ,refl)))
		(theorem F pub sxb_efCg ((X Y class)) #"X = Y -> sxb_ef X = sxb_ef Y"
			(ifq (hq 'Lid) refl (ifq (hq 'Lid) refl (p refl `(Lsyl sxb_trEq ,(aq 1 'Lid))))))
		(theorem F pub sxb_efStore8 () #"sxb_ef sx_eStore8 = ir_eStore8" `(ax_mp ir_czIsSet ,(sxc-case refl 'eStore8 ef-stores refl)))
		(theorem F pub sxb_efStore64 () #"sxb_ef sx_eStore64 = ir_eStore64" `(ax_mp ir_czIsSet ,(sxc-case refl 'eStore64 ef-stores refl)))
		(theorem F pub sxb_efSet ((E class)) #"sxb_ef (sx_eSet E) = ir_eSet (sxb_ty E)"
			`(ax_mp ir_czIsSet ,(sxc-case refl 'eSet ef-stores (p refl `(Lsyl sxb_trEq ,a1)))))
		# `Term c` on `sxb_tr`: R1 the continuation of `op`/`eff` and the `then` of `br`, R2 the `else` of `br`
		(def F sxb_tmR1v ((Y class)) class
			#"ws_if (sx_head Y = sym_op) (sx_arg3 Y) (ws_if (sx_head Y = sym_eff) (sx_arg3 Y) (ws_if (sx_head Y = sym_br) (sx_arg2 Y) sx_nil))")
		(def F sxb_tmR2v ((Y class)) class #"ws_if (sx_head Y = sym_br) (sx_arg3 Y) sx_nil")
		(def F sxb_tmCv ((G Y D class)) class
			#"ws_if (sx_head Y = sym_op) (ir_op (sxb_op G (sx_arg1 Y)) (sxb_il (sx_arg2 Y)) (ws_fst D)) (ws_if (sx_head Y = sym_eff) (ir_eff (sxb_ef (sx_arg1 Y)) (sxb_il (sx_arg2 Y)) (ws_fst D)) (ws_if (sx_head Y = sym_br) (ir_br (sxb_idx (sx_arg1 Y)) (ws_fst D) (ws_snd D)) (ws_if (sx_head Y = sym_jmp) (ir_jmp (sxb_idx (sx_arg1 Y)) (sxb_il (sx_arg2 Y))) (ir_exit (sxb_idx (sx_arg1 Y))))))")
		(def F sxb_tmR1 ((dummy y set)) class #"sxb_fn y (sxb_tmR1v y)")
		(def F sxb_tmR2 ((dummy y set)) class #"sxb_fn y (sxb_tmR2v y)")
		(def F sxb_tmC ((G class) (dummy y d set)) class #"sxb_fn2 y d (sxb_sg (sxb_tmCv G y d))")
		(def F sxb_tm ((G X class)) class #"sxb_tr sxb_tmR1 sxb_tmR2 (sxb_tmC G) sym_nil cz X")
		(define (aq3 h) `(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl ws_sndEq (Lsyl sx_argsEq ,h)))))
		(theorem F sxb_tmR1vEq ((X Y class)) #"X = Y -> sxb_tmR1v X = sxb_tmR1v Y"
			(ifq (hq 'Lid) (aq3 'Lid) (ifq (hq 'Lid) (aq3 'Lid) (ifq (hq 'Lid) (aq 2 'Lid) refl))))
		(theorem F sxb_tmR2vEq ((X Y class)) #"X = Y -> sxb_tmR2v X = sxb_tmR2v Y" (ifq (hq 'Lid) (aq3 'Lid) refl))
		(theorem F sxb_tmCvEq ((G X Y D E class)) #"X = Y -> D = E -> sxb_sg (sxb_tmCv G X D) = sxb_sg (sxb_tmCv G Y E)"
			(lets ((h (hq 'anl)) (a1 (aq 1 'anl)) (a2 (aq 2 'anl)) (f '(Lsyl ws_fstEq anr)) (s '(Lsyl ws_sndEq anr))
					(il `(Lsyl sxb_ilEq ,a2)) (ix `(Lsyl sxb_spEq ,a1)))
				`(exp (Lsyl sxb_sgEq ,(ifq h (p refl (p `(Lsyl sxb_opCg ,a1) (p il f)))
					(ifq h (p refl (p `(Lsyl sxb_efCg ,a1) (p il f)))
						(ifq h (p refl (p ix (p f s))) (ifq h (p refl (p ix il)) (p refl ix)))))))))
		(theorem F sxb_tmR1At ((X class)) #"ws_isSet X -> ws_isSet (sxb_tmR1v X) -> sxb_ap sxb_tmR1 X = sxb_tmR1v X"
			(with-dummies (y) '(sxb_apFn sxb_tmR1vEq)))
		(theorem F sxb_tmR2At ((X class)) #"ws_isSet X -> ws_isSet (sxb_tmR2v X) -> sxb_ap sxb_tmR2 X = sxb_tmR2v X"
			(with-dummies (y) '(sxb_apFn sxb_tmR2vEq)))
		(theorem F sxb_tmCAt ((G X D class)) #"ws_isSet X -> ws_isSet D -> sxb_ap (sxb_tmC G) (ws_pr X D) = sxb_sg (sxb_tmCv G X D)"
			(with-dummies (y d) '(exp (sxn_syl3 (sxb_apFn2 sxb_tmCvEq) anl anr (La1i sxb_sgSet)))))
		(define prs '(ax_mp ws_setSet (ax_mp ws_setSet ws_prSet)))
		(theorem F sxbr_tmCs ((G class) (y b c set)) #"ws_isSet (sxb_ap (sxb_tmC G) (ws_pr y (ws_pr b c)))"
			`(ax_mp sxb_sgSet (ax_mp (ax_mp (ax_mp ,prs (ax_mp ws_setSet sxb_tmCAt)) Teqcom) sxb_setEq)))
		(theorem F sxbr_tmS ((T G class) (i y b c set))
			#"iterEdge i y (sxr_c_Term T) -> ~ sx_head y = sym_nil -> ws_isSet (sxb_ap (sxb_tmC G) (ws_pr y (ws_pr b c)))"
			'(La1i (La1i sxbr_tmCs)))
		(theorem F sxbr_tmAt ((T class) (i y set) (bound a b c set))
			#"iterEdge i y (sxr_c_Term T) <-> E. a E. b E. c (sx_isc_Op T a /\ (sx_isc_IrList sxt_c_Idx b /\ (c es. i /\ y = sx_op a b c))) \/ E. a E. b E. c (sx_isc_Eff a /\ (sx_isc_IrList sxt_c_Idx b /\ (c es. i /\ y = sx_eff a b c))) \/ E. a E. b E. c (sx_isc_Idx a /\ (b es. i /\ (c es. i /\ y = sx_br a b c))) \/ E. a E. b (sx_isc_Idx a /\ (sx_isc_IrList sxt_c_Idx b /\ y = sx_jmp a b)) \/ E. a (sx_isc_Idx a /\ y = sx_exit a)"
			(lets ((eqy '(Lsyl (Lsyl Teqeq1 (bi2i mSetEq)) anr)) (memi '(Lsyl (ibid ax_9 (Lsyl ax_9 eqcom)) anl))
					(e3 (λ (x) `(!! exeqd a @ !! exeqd b @ !! exeqd c @ ,@x))))
				`(!! relationAt p q @ exp @ oreqd
					(oreqd (oreqd (oreqd ,(e3 `(aneq2d @ aneq2d @ aneqd ,memi ,eqy)) ,(e3 `(aneq2d @ aneq2d @ aneqd ,memi ,eqy)))
						,(e3 `(aneq2d @ aneqd ,memi @ aneqd ,memi ,eqy)))
						(!! exeqd a @ !! exeqd b @ aneq2d @ aneq2d ,eqy))
					(!! exeqd a @ aneq2d ,eqy))))
		# per rule case: bound variables, path of `y = ..`, head, R1's and R2's child (argument . membership path) or `nil`
		(define tm-cases
			`(((a b c) ,(anrs 4) op (3 . ,(L 'anl 'anr 'anr 'anr)) nil)
				((a b c) ,(anrs 4) eff (3 . ,(L 'anl 'anr 'anr 'anr)) nil)
				((a b c) ,(anrs 4) br (2 . ,(L 'anl 'anr 'anr)) (3 . ,(L 'anl 'anr 'anr 'anr)))
				((a b) ,(anrs 3) jmp nil nil)
				((a) ,(anrs 2) exit nil nil)))
		(define (r1-clauses ye) `((op . ,(sxc-arg 3 ye)) (eff . ,(sxc-arg 3 ye)) (br . ,(sxc-arg 2 ye))))
		(define (r2-clauses ye) `((br . ,(sxc-arg 3 ye))))
		(define (tm-hT k)
			(define (body c)
				(lets ((ye (cadr c)) (K (caddr c)) (v (if (= k 1) (cadddr c) (list-ref c 4)))
						(at (if (= k 1) 'sxb_tmR1At 'sxb_tmR2At))
						(ev (sxc-case ye K ((if (= k 1) r1-clauses r2-clauses) ye) refl))
						(vs (if (eq? v 'nil) '(La1i sx_nil_set) '(La1i ws_setSet)))
						(eq (tr `(sylc ,at (La1i ws_setSet) (sylc sxb_setEq ,(sym ev) ,vs)) ev)))
					(if (eq? v 'nil)
						`(Lsyl orr (iand (sylc sxb_setEq ,(sym eq) (La1i sx_nil_set)) (mEqTrd (Lsyl sx_headEq ,eq) (La1i sx_headNode))))
						`(Lsyl orl (mpbird (Lsyl sxb_elEq ,eq) (Lsyl (!! sxc_esEl x) ,(cdr v)))))))
			(define (wrap c) `(Lcom12 @ ,@(apply append (map (λ (v) `(!! eex ,v @)) (car c))) Lcom12 @ exp ,(body c)))
			(let ((bs (map wrap tm-cases)))
				`(exp @ Lmpd (Lsyl (bi1i (!! sxbr_tmAt a b c)) anl) @
					,@(fold (λ (acc b) `(eord ,acc ,b)) (car bs) (cdr bs)))))
		(theorem F sxbr_tmT1 ((T class) (i y set) (bound a b c x set))
			#"iterEdge i y (sxr_c_Term T) -> ~ sx_head y = sym_nil -> sxb_ap sxb_tmR1 y e. i \/ (ws_isSet (sxb_ap sxb_tmR1 y) /\ sx_head (sxb_ap sxb_tmR1 y) = sym_nil)"
			(tm-hT 1))
		(theorem F sxbr_tmT2 ((T class) (i y set) (bound a b c x set))
			#"iterEdge i y (sxr_c_Term T) -> ~ sx_head y = sym_nil -> sxb_ap sxb_tmR2 y e. i \/ (ws_isSet (sxb_ap sxb_tmR2 y) /\ sx_head (sxb_ap sxb_tmR2 y) = sym_nil)"
			(tm-hT 2))
		(define obl '((!! sxbr_tmT1 a b c x) (!! sxbr_tmT2 a b c x) sxbr_tmS ir_czIsSet))
		(theorem F pub sxb_tmNil ((G class)) #"sxb_tm G sx_nil = cz" '(ax_mp sx_headNode (ax_mp ir_czIsSet (ax_mp sx_nil_set sxb_trZ))))
		(theorem F pub sxb_tmSet ((T G X class)) #"sx_isc_Term T X -> ws_isSet (sxb_tm G X)" `(!! sxb_trSet i y z b c ,@obl))
		(theorem F sxb_tmS ((T G X class))
			#"sx_ind (sxr_c_Term T) X -> ~ sx_head X = sym_nil -> sxb_tm G X = sxb_ap (sxb_tmC G) (ws_pr X (ws_pr (sxb_tm G (sxb_ap sxb_tmR1 X)) (sxb_tm G (sxb_ap sxb_tmR2 X))))"
			`(!! sxb_trS i y z b c ,@obl))
		# a constructor equation in the context of its hypotheses: `ind` the node's typing, children as in `tm-cases`
		# with typing proofs, `leaf` the proof `branch = V` of the matching branch, `rset` the proof `ws_isSet V`
		(define (tm-eq K ind c1 c2 leaf rset)
			(lets ((ye refl) (sX `(Lsyl sx_indSet ,ind))
					(child (λ (c clauses at)
						(lets ((ev (sxc-case ye K (clauses ye) refl))
								(vs (if (eq? c 'nil) '(La1i sx_nil_set) `(Lsyl sx_indSet ,(cdr c))))
								(rx (tr `(sylc ,at ,sX (sylc sxb_setEq ,(sym ev) ,vs)) ev)))
							(if (eq? c 'nil)
								(list (tr `(Lsyl sxb_trEq ,rx) '(La1i sxb_tmNil)) '(La1i ir_czIsSet))
								(list `(Lsyl sxb_trEq ,rx) `(Lsyl sxb_tmSet ,(cdr c)))))))
					(r1 (child c1 r1-clauses 'sxb_tmR1At))
					(r2 (child c2 r2-clauses 'sxb_tmR2At))
					(nhd `(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne K 'nil)))))
				(tr `(sylc sxb_tmS ,ind ,nhd)
					`(sylc sxb_apEq ,refl (sylc ws_prEq ,refl (sylc ws_prEq ,(car r1) ,(car r2))))
					`(sylc sxb_tmCAt ,sX (sylc ws_prSet ,(cadr r1) ,(cadr r2)))
					`(Lsyl sxb_sgEq ,(sxc-case ye K (map (λ (s) (cons s leaf)) '(op eff br jmp)) leaf))
					`(Lsyl sxb_sgT ,rset))))
		(define a3 (sxc-arg 3 refl))
		(define f1 '(La1i ws_fstPr))
		(define s1 '(La1i ws_sndPr))
		(define cz1 '(La1i ir_czIsSet))
		(theorem F pub sxb_tmOp ((T G A B K class))
			#"sx_isc_Op T A -> sx_isc_IrList sxt_c_Idx B -> sx_isc_Term T K -> ws_isSet (sxb_op G A) -> sxb_tm G (sx_op A B K) = ir_op (sxb_op G A) (sxb_il B) (sxb_tm G K)"
			(lets ((pa (L 'anl 'anl 'anl)) (pb (L 'anr 'anl 'anl)) (pc (L 'anr 'anl)))
				`(exp (exp (exp ,(tm-eq 'op `(sxn_syl3 sx_isc_Term_op ,pa ,pb ,pc) (cons 3 pc) 'nil
					(p refl (p `(Lsyl sxb_opCg ,a1) (p `(Lsyl sxb_ilEq ,a2) f1)))
					(ps cz1 (ps 'anr (ps `(Lsyl sxb_ilSet ,pb) `(Lsyl sxb_tmSet ,pc))))))))))
		(theorem F pub sxb_tmEff ((T G A B K class))
			#"sx_isc_Eff A -> sx_isc_IrList sxt_c_Idx B -> sx_isc_Term T K -> ws_isSet (sxb_ef A) -> sxb_tm G (sx_eff A B K) = ir_eff (sxb_ef A) (sxb_il B) (sxb_tm G K)"
			(lets ((pa (L 'anl 'anl 'anl)) (pb (L 'anr 'anl 'anl)) (pc (L 'anr 'anl)))
				`(exp (exp (exp ,(tm-eq 'eff `(sxn_syl3 sx_isc_Term_eff ,pa ,pb ,pc) (cons 3 pc) 'nil
					(p refl (p `(Lsyl sxb_efCg ,a1) (p `(Lsyl sxb_ilEq ,a2) f1)))
					(ps `(La1i ,n1s) (ps 'anr (ps `(Lsyl sxb_ilSet ,pb) `(Lsyl sxb_tmSet ,pc))))))))))
		(theorem F pub sxb_tmBr ((T G I B C class))
			#"sx_isc_Idx I -> sx_isc_Term T B -> sx_isc_Term T C -> sxb_tm G (sx_br I B C) = ir_br (sxb_idx I) (sxb_tm G B) (sxb_tm G C)"
			(lets ((pi (L 'anl 'anl)) (pb (L 'anr 'anl)) (pc 'anr))
				`(exp (exp ,(tm-eq 'br `(sxn_syl3 sx_isc_Term_br ,pi ,pb ,pc) (cons 2 pb) (cons 3 pc)
					(p refl (p `(Lsyl sxb_spEq ,a1) (p f1 s1)))
					(ps `(La1i ,(ns 2)) (ps `(Lsyl sxb_idxSet ,pi) (ps `(Lsyl sxb_tmSet ,pb) `(Lsyl sxb_tmSet ,pc)))))))))
		# the typings of the leaves at `T = cz`
		(theorem F sxc_tmJmp0 ((I A class)) #"sx_isc_Idx I -> sx_isc_IrList sxt_c_Idx A -> sx_isc_Term cz (sx_jmp I A)" 'sx_isc_Term_jmp)
		(theorem F sxc_tmExit0 ((I class)) #"sx_isc_Idx I -> sx_isc_Term cz (sx_exit I)" 'sx_isc_Term_exit)
		(theorem F pub sxb_tmJmp ((G I A class))
			#"sx_isc_Idx I -> sx_isc_IrList sxt_c_Idx A -> sxb_tm G (sx_jmp I A) = ir_jmp (sxb_idx I) (sxb_il A)"
			`(exp ,(tm-eq 'jmp '(sylc sxc_tmJmp0 anl anr) 'nil 'nil
				(p refl (p `(Lsyl sxb_spEq ,a1) `(Lsyl sxb_ilEq ,a2)))
				(ps `(La1i ,(ns 3)) (ps '(Lsyl sxb_idxSet anl) '(Lsyl sxb_ilSet anr))))))
		(theorem F pub sxb_tmExit ((G I class)) #"sx_isc_Idx I -> sxb_tm G (sx_exit I) = ir_exit (sxb_idx I)"
			(tm-eq 'exit 'sxc_tmExit0 'nil 'nil (p refl `(Lsyl sxb_spEq ,a1)) (ps `(La1i ,(ns 4)) '(Lsyl sxb_idxSet Lid))))))
