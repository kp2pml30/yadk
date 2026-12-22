(define-library (e2e kinds)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (e2e tmplLib) F) e2e/tmplLib:)
		(only (backend amd64 step auto) tags-ne)
		(only (model yair irData) ir_numSet)
		(only (backend amd64 block sNode) bkA bkE))
	(export F)
	(begin
		(define F (unit "e2e/kinds"))
		(import-unit F e2e/tmplLib:F)
		# What `p4c_op0`, `p4c_op1`, `p4c_eff0` and `p4c_eff1` ask of the operation `F A` at `(M, T)`
		(def F local tm_d0 ((L D J M T F A class) (dummy b e h j l r s v x y set)) wff
			#"E. l ((F = ir_fConst1 l /\ A = cz) /\ word_below word_mod1 l) \/ E. l ((F = ir_fConst64 l /\ A = cz) /\ word_below word_mod64 l) \/ ((F = ir_fEq64 \/ F = ir_fAdd64 \/ F = ir_fSub64 \/ F = ir_fLtU64) /\ E. x E. y (A = ir_l2 x y /\ (p4c_arg L J M T x (ir_tWord ir_w64) /\ p4c_arg L J M T y (ir_tWord ir_w64)))) \/ E. v E. s ((F = ir_fAddr v s /\ A = cz) /\ E. j E. b (word_below (bk_nb L) j /\ bk_at L j = ir_block v s b)) \/ E. h E. e ((F = ir_fTable h e /\ A = cz) /\ E. r (word_below (bk_nt (p4_old D)) r /\ (bk_th (p4_old D) r = h /\ bk_te (p4_old D) r = e))) \/ E. e (F = ir_fGet e /\ E. x E. y (A = ir_l2 x y /\ (p4c_arg L J M T x (ir_tTable ir_w64 e) /\ p4c_arg L J M T y (ir_tWord ir_w64))))")
		(def F local tm_d1 ((L D J M T F A class) (dummy h r x y set)) wff
			#"E. h ((F = ir_fMem h /\ A = cz) /\ E. r (word_below (p4_nh D) r /\ p4_handle D r = h)) \/ ((F = ir_fShr32 \/ F = ir_fShl32 \/ F = ir_fTrunc8) /\ E. x (A = ir_l1 x /\ p4c_arg L J M T x (ir_tWord ir_w64))) \/ (F = ir_fZext8 /\ E. x (A = ir_l1 x /\ p4c_arg L J M T x (ir_tWord ir_w8))) \/ (p4c_load F /\ E. x E. y (A = ir_l2 x y /\ (E. r p4c_direct L D J M T x r /\ p4c_arg L J M T y (ir_tWord ir_w64))))")
		(def F local tm_e0 ((L J M T F A class) (dummy e x y z set)) wff
			#"E. e (F = ir_eSet e /\ E. x E. y E. z (A = ir_l3 x y z /\ (p4c_arg L J M T x (ir_tTable ir_w64 e) /\ (p4c_arg L J M T y (ir_tWord ir_w64) /\ p4c_arg L J M T z e))))")
		(def F local tm_e1 ((L D J M T F A class) (dummy r x y z set)) wff
			#"p4c_store F /\ E. x E. y E. z (A = ir_l3 x y z /\ (E. r p4c_direct L D J M T x r /\ (p4c_arg L J M T y (ir_tWord ir_w64) /\ p4c_arg L J M T z (p4c_stTy F))))")
		(theorem F tm_d0Cong ((G wff) (L D J M T F A F2 A2 class) (hF #"G -> F = F2") (hA #"G -> A = A2")) #"G -> (tm_d0 L D J M T F A <-> tm_d0 L D J M T F2 A2)" (proof (by cong)))
		(theorem F tm_d1Cong ((G wff) (L D J M T F A F2 A2 class) (hF #"G -> F = F2") (hA #"G -> A = A2")) #"G -> (tm_d1 L D J M T F A <-> tm_d1 L D J M T F2 A2)" (proof (by cong)))
		(theorem F tm_e0Cong ((G wff) (L J M T F A F2 A2 class) (hF #"G -> F = F2") (hA #"G -> A = A2")) #"G -> (tm_e0 L J M T F A <-> tm_e0 L J M T F2 A2)" (proof (by cong)))
		(theorem F tm_e1Cong ((G wff) (L D J M T F A F2 A2 class) (hF #"G -> F = F2") (hA #"G -> A = A2")) #"G -> (tm_e1 L D J M T F A <-> tm_e1 L D J M T F2 A2)" (proof (by cong)))
		# the node at a position of `n` antecedents, the `i`-th its equation, by the sets `f` and `a`, then `rest` of it
		(define (node-ex n i inj rest)
			`(Lsyl ,inj @ !! tm_exI f (La1i hF) @ !! tm_exI a (La1i hA) @ Lsyl (!! iex k) @
				iand (mEqTrd (Lsyl ,(bkA n i) anll) (Lsyl (ir_pairEq mEqId) @ opsSym @ sylc ir_pairEq anlr @ sylc ir_pairEq anr (La1i mEqId))) ,rest))
		(define (needs n cong) `(mpbird (,cong anlr anr) (Lsyl (Lmpd ,(bkA n n) (Lsyl hd ,(bkA n 1))) anll)))
		(define (op-intro inj cong)
			`(iand (La1i (iani hF hA)) (!! iald m @ !! iald t @ exp @ exp @ !! iald k @ exp @ exp @ exp @ iand
				,(node-ex 6 4 inj `(iand (Lsyl anlr anll) ,(needs 6 cong)))
				(iand (mpbird (Lsyl p4cS_nresCong ,(bkA 6 4)) (La1i hy)) (exp @ mpbird (Lsyl tm_memCong (Lsyl ,(bkA 6 4) anl)) (Lmpd anr (Lsyl hm (Lsyl ,(bkA 6 1) anl))))))))
		(define (eff-intro inj cong)
			`(iand (La1i (iani hF hA)) (!! iald m @ !! iald t @ exp @ exp @ !! iald k @ exp @ exp ,(node-ex 5 4 inj (needs 5 cong)))))
		(theorem F tm_op0 ((L D J M T class) (bound f a k set)) #"E. f E. a E. k (bk_node L J M T = ir_op f a k /\ (paLT (bk_en L J M T) bk_fs /\ tm_d0 L D J M T f a)) -> p4c_midOk L D J M T"
			(with-dummies () '(Lsyl orl orl)))
		(theorem F tm_eff0 ((L D J M T class) (bound f a k set)) #"E. f E. a E. k (bk_node L J M T = ir_eff f a k /\ tm_e0 L J M T f a) -> p4c_midOk L D J M T"
			(with-dummies () '(Lsyl orl orr)))
		(theorem F tm_op1 ((L D J M T class) (bound f a k set)) #"E. f E. a E. k (bk_node L J M T = ir_op f a k /\ (paLT (bk_en L J M T) bk_fs /\ tm_d1 L D J M T f a)) -> p4c_midOk L D J M T"
			(with-dummies () '(Lsyl orr orl)))
		(theorem F tm_eff1 ((L D J M T class) (bound f a k set)) #"E. f E. a E. k (bk_node L J M T = ir_eff f a k /\ tm_e1 L D J M T f a) -> p4c_midOk L D J M T"
			(with-dummies () '(Lsyl orr orr)))
		(theorem F tm_memCong ((D O O2 class)) #"O = O2 -> (tm_mem D O <-> tm_mem D O2)" (proof (by cong)))
		(theorem F tm_opI0
			((P wff) (L D J G F A Y class) (bound k m t set) (hF #"ir_isSet F") (hA #"ir_isSet A") (hy #"p4c_resTy (ir_op F A k) Y")
				(hm #"P -> Y = ir_tMem ir_w64 -> tm_mem D (ir_op F A k)") (hd #"P -> tm_env L D J m t G -> tm_d0 L D J m t F A"))
			#"P -> tm_op L D J G F A Y"
			(op-intro '(!! tm_op0 f a k) 'tm_d0Cong))
		(theorem F tm_opI1
			((P wff) (L D J G F A Y class) (bound k m t set) (hF #"ir_isSet F") (hA #"ir_isSet A") (hy #"p4c_resTy (ir_op F A k) Y")
				(hm #"P -> Y = ir_tMem ir_w64 -> tm_mem D (ir_op F A k)") (hd #"P -> tm_env L D J m t G -> tm_d1 L D J m t F A"))
			#"P -> tm_op L D J G F A Y"
			(op-intro '(!! tm_op1 f a k) 'tm_d1Cong))
		(theorem F tm_effI0 ((P wff) (L D J G F A class) (bound m t set) (hF #"ir_isSet F") (hA #"ir_isSet A") (hd #"P -> tm_env L D J m t G -> tm_e0 L J m t F A"))
			#"P -> tm_eff L D J G F A"
			(eff-intro '(!! tm_eff0 f a k) 'tm_e0Cong))
		(theorem F tm_effI1 ((P wff) (L D J G F A class) (bound m t set) (hF #"ir_isSet F") (hA #"ir_isSet A") (hd #"P -> tm_env L D J m t G -> tm_e1 L D J m t F A"))
			#"P -> tm_eff L D J G F A"
			(eff-intro '(!! tm_eff1 f a k) 'tm_e1Cong))
		# The `i`-th of `n` alternatives
		(define (alt i n p)
			(define (down n) (if (= n i) (if (= i 1) 'Lid 'orr) `(Lsyl orl ,(down (- n 1)))))
			`(Lsyl ,(down n) ,p))
		# `ir_l1 X ..` of the sets given by the equations `ps`
		(define (same-list ps) (if (null? ps) '(La1i mEqId) `(sylc ir_pairEq (Lsyl Teqcom ,(car ps)) ,(same-list (cdr ps)))))
		(define (typed env p h) `(mpbird (Lsyl p4cS_fargCong ,p) (sylc tm_atArg ,env (La1i ,h))))
		(define (direct env p h) `(mpbird (!! exeqd r (Lsyl tm_dirCong ,p)) (sylc (!! tm_atDirect r) ,env (La1i ,h))))
		# the context after `P`, the environment and `n` equations of sets, the newest last
		(define (eqn n i) (bkA (+ n 2) (+ i 2)))
		(define (ctx n i) (bkA (+ n 2) i))
		(define (no-mem p) `(La1i (absurd (ax_mp ,p tm_notMem))))
		(define word-1 '(Lsyl orl orl))
		(theorem F tm_belowI ((P wff) (V M class) (l set) (he #"P -> l = V") (hn #"P -> pNat V") (hl #"P -> paLT V M")) #"P -> word_below M l"
			'(iand (Lsyl bkS_Tfin (mpbird (Lsyl bNatCong he) hn)) (mpbird (Lsyl word_ltCongL he) hl)))
		(theorem F tm_lookCong ((G wff) (L R S R2 S2 class) (hR #"G -> R = R2") (hS #"G -> S = S2")) #"G -> (tm_look L R S <-> tm_look L R2 S2)" (proof (by cong)))
		(theorem F tm_declCong ((G wff) (D H E H2 E2 class) (hH #"G -> H = H2") (hE #"G -> E = E2")) #"G -> (tm_decl D H E <-> tm_decl D H2 E2)" (proof (by cong)))
		(theorem F tm_word1 () #"bk_valTy (ir_tWord ir_w1)" (with-dummies (aux1) '(orl (orl mEqId))))
		(theorem F tm_word64 () #"bk_valTy (ir_tWord ir_w64)" (with-dummies (aux1) '(orl (orr mEqId))))
		(theorem F tm_code ((S class) (hS #"ir_isSet S")) #"bk_valTy (ir_tCode S)"
			(with-dummies () '(orr (ax_mp hS (!! eximi s @ Lsyl (ir_pairEq mEqId) Teqcom)))))
		(define (const-rule i tag res val)
			`(!! tm_opI0 k m t (ir_pairIsSet ,(ir_numSet tag) hV) ir_czIsSet (orl (,res hV ir_czIsSet ir_setIsSet mEqId)) ,(no-mem val)
				(exp ,(alt i 6 `(!! tm_exI l (La1i hV) (iand (iand (Lsyl (ir_pairEq mEqId) (Lsyl Teqcom anr)) (La1i mEqId)) (tm_belowI anr (Lsyl anl (Lsyl h anll)) (Lsyl anr (Lsyl h anll)))))))))
		(theorem F tm_const1 ((P wff) (L D J G V class) (hV #"ir_isSet V") (h #"P -> pNat V /\ paLT V word_mod1")) #"P -> tm_op L D J G (ir_fConst1 V) cz (ir_tWord ir_w1)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (const-rule 1 0 'xs_resC1 'tm_word1)))
		(theorem F tm_const64 ((P wff) (L D J G V class) (hV #"ir_isSet V") (h #"P -> tm_lit V")) #"P -> tm_op L D J G (ir_fConst64 V) cz (ir_tWord ir_w64)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9) (const-rule 2 1 'xs_resC64 'tm_word64)))
		(define (set-list hs) (if (null? hs) 'ir_czIsSet `(ir_pairIsSet (tm_atX ,(car hs)) ,(set-list (cdr hs)))))
		(define xy (set-list '(hX hY)))
		(define (bin-rule i tag res val)
			`(!! tm_opI0 k m t (ir_pairIsSet ,(ir_numSet tag) ir_czIsSet) ,xy (orl (,res ,xy ir_setIsSet mEqId)) ,(no-mem val)
				(exp ,(alt 3 6 `(iand ,(alt i 4 '(La1i mEqId)) (!! tm_exI x (La1i (tm_atX hX)) @ !! tm_exI y (La1i (tm_atX hY)) @
					iand ,(same-list (list (eqn 2 1) (eqn 2 2))) (iand ,(typed (ctx 2 2) (eqn 2 1) 'hX) ,(typed (ctx 2 2) (eqn 2 2) 'hY))))))))
		(theorem F tm_eq ((P wff) (L D J G X Y class) (hX #"tm_at G X (ir_tWord ir_w64)") (hY #"tm_at G Y (ir_tWord ir_w64)")) #"P -> tm_op L D J G ir_fEq64 (ir_l2 X Y) (ir_tWord ir_w1)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bin-rule 1 2 'xs_resEq 'tm_word1)))
		(theorem F tm_add ((P wff) (L D J G X Y class) (hX #"tm_at G X (ir_tWord ir_w64)") (hY #"tm_at G Y (ir_tWord ir_w64)")) #"P -> tm_op L D J G ir_fAdd64 (ir_l2 X Y) (ir_tWord ir_w64)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bin-rule 2 3 'xs_resAdd 'tm_word64)))
		(theorem F tm_sub ((P wff) (L D J G X Y class) (hX #"tm_at G X (ir_tWord ir_w64)") (hY #"tm_at G Y (ir_tWord ir_w64)")) #"P -> tm_op L D J G ir_fSub64 (ir_l2 X Y) (ir_tWord ir_w64)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bin-rule 3 4 'xs_resSub 'tm_word64)))
		(theorem F tm_ltu ((P wff) (L D J G X Y class) (hX #"tm_at G X (ir_tWord ir_w64)") (hY #"tm_at G Y (ir_tWord ir_w64)")) #"P -> tm_op L D J G ir_fLtU64 (ir_l2 X Y) (ir_tWord ir_w1)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bin-rule 4 11 'bk_typeLt 'tm_word1)))
		# The type an operation of the byte fragment gives
		(def F local tm_gives ((F Y class) (dummy h set)) wff
			#"((F = ir_fLoad8 \/ F = ir_fTrunc8) /\ Y = ir_tWord ir_w8) \/ (((F = ir_fZext8 \/ F = ir_fShr32 \/ F = ir_fShl32 \/ F = ir_fLoad64) /\ Y = ir_tWord ir_w64) \/ E. h (F = ir_fMem h /\ Y = ir_tMem ir_w64))")
		(theorem F tm_givesCong ((F F2 Y class)) #"F = F2 -> (tm_gives F Y <-> tm_gives F2 Y)" (proof (by cong)))
		(theorem F tm_givesEx ((O Y class) (bound f a k set)) #"E. f E. a E. k (O = ir_op f a k /\ tm_gives f Y) -> p4c_resTy O Y" (with-dummies () '(Lsyl orr Lid)))
		(theorem F tm_extra ((F A K Y class) (hF #"ir_isSet F") (hA #"ir_isSet A") (hK #"ir_isSet K") (h #"tm_gives F Y")) #"p4c_resTy (ir_op F A K) Y"
			'(ax_mp (ax_mp (! mEqId mz) @ !! tm_exI f (La1i hF) @ !! tm_exI a (La1i hA) @ !! tm_exI k (La1i hK) @
				iand (Lsyl (ir_pairEq mEqId) @ sylc ir_pairEq (Lsyl Teqcom anllr) @ sylc ir_pairEq (Lsyl Teqcom anlr) (Lsyl Teqcom anr)) @
				mpbird (Lsyl tm_givesCong anllr) (La1i h)) (!! tm_givesEx f a k)))
		(theorem F tm_memHandle ((D H K class) (bound r set) (hH #"ir_isSet H") (hK #"ir_isSet K")) #"E. r (word_below (p4_nh D) r /\ p4_handle D r = H) -> tm_mem D (ir_op (ir_fMem H) cz K)"
			(with-dummies () '(!! eximi r @ !! tm_exI h (La1i hH) @ !! tm_exI k (La1i hK) @
				iand (iand (Lsyl anl anll) (mEqTrd anlr (Lsyl Teqcom (Lsyl anr anll))))
					(Lsyl (ir_pairEq mEqId) @ sylc ir_pairEq (Lsyl (ir_pairEq mEqId) (Lsyl Teqcom anlr)) (Lsyl (ir_pairEq mEqId) (Lsyl Teqcom anr))))))
		(theorem F tm_argY ((L J M T X Y Y2 class)) #"Y = Y2 -> (p4c_arg L J M T X Y <-> p4c_arg L J M T X Y2)" (proof (by cong)))
		(theorem F tm_addr ((P wff) (L D J G R S class) (hR #"ir_isSet R") (hS #"ir_isSet S") (h #"P -> tm_look L R S")) #"P -> tm_op L D J G (ir_fAddr R S) cz (ir_tCode S)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) `(!! tm_opI0 k m t (ir_pairIsSet ,(ir_numSet 8) (ir_pairIsSet hR hS)) ir_czIsSet (orl (xs_resAddr hR hS ir_czIsSet ir_setIsSet mEqId)) ,(no-mem '(tm_code hS))
				(exp ,(alt 4 6 `(!! tm_exI v (La1i hR) @ !! tm_exI s (La1i hS) @
					iand (iand (Lsyl (ir_pairEq mEqId) (sylc ir_pairEq (Lsyl Teqcom ,(eqn 2 1)) (Lsyl Teqcom ,(eqn 2 2)))) (La1i mEqId))
						(mpbird (tm_lookCong ,(eqn 2 1) ,(eqn 2 2)) (Lsyl h ,(ctx 2 1)))))))))
		(theorem F tm_table ((P wff) (L D J G H E class) (hH #"ir_isSet H") (hE #"ir_isSet E") (h #"P -> tm_decl (p4_old D) H E")) #"P -> tm_op L D J G (ir_fTable H E) cz (ir_tTable ir_w64 E)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) `(!! tm_opI0 k m t (ir_pairIsSet ,(ir_numSet 10) (ir_pairIsSet hH hE)) ir_czIsSet (orl (xs_resTab hH hE ir_czIsSet ir_setIsSet mEqId))
				(La1i (absurd ,(tags-ne 3 '(ir_pairIsSet ir_catS2 hE) 2 'ir_catS2)))
				(exp ,(alt 5 6 `(!! tm_exI h (La1i hH) @ !! tm_exI e (La1i hE) @
					iand (iand (Lsyl (ir_pairEq mEqId) (sylc ir_pairEq (Lsyl Teqcom ,(eqn 2 1)) (Lsyl Teqcom ,(eqn 2 2)))) (La1i mEqId))
						(mpbird (tm_declCong ,(eqn 2 1) ,(eqn 2 2)) (Lsyl h ,(ctx 2 1)))))))))
		(theorem F tm_tabCong ((E E2 class)) #"E = E2 -> ir_tTable ir_w64 E = ir_tTable ir_w64 E2" '(Lsyl (ir_pairEq mEqId) (ir_pairEq mEqId)))
		(theorem F tm_get ((P wff) (L D J G E X Y class) (hE #"ir_isSet E") (hv #"bk_valTy E") (hX #"tm_at G X (ir_tTable ir_w64 E)") (hY #"tm_at G Y (ir_tWord ir_w64)"))
			#"P -> tm_op L D J G (ir_fGet E) (ir_l2 X Y) E"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7) `(!! tm_opI0 k m t (ir_pairIsSet ,(ir_numSet 7) hE) ,xy (orl (xs_resGet hE ,xy ir_setIsSet mEqId)) ,(no-mem 'hv)
				(exp ,(alt 6 6 `(!! tm_exI e (La1i hE) @ iand (Lsyl (ir_pairEq mEqId) (Lsyl Teqcom anr)) @ !! tm_exI x (La1i (tm_atX hX)) @ !! tm_exI y (La1i (tm_atX hY)) @
					iand ,(same-list (list (eqn 3 2) (eqn 3 3)))
						(iand (mpbird (Lsyl tm_argY (Lsyl tm_tabCong ,(eqn 3 1))) ,(typed (ctx 3 2) (eqn 3 2) 'hX)) ,(typed (ctx 3 2) (eqn 3 3) 'hY))))))))
		(theorem F tm_memOp ((P wff) (L D J G H class) (bound r set) (hH #"ir_isSet H") (h #"P -> E. r (word_below (p4_nh D) r /\ p4_handle D r = H)"))
			#"P -> tm_op L D J G (ir_fMem H) cz (ir_tMem ir_w64)"
			(with-dummies (aux1 aux2) `(!! tm_opI1 k m t (ir_pairIsSet ,(ir_numSet 9) hH) ir_czIsSet
				(tm_extra (ir_pairIsSet ,(ir_numSet 9) hH) ir_czIsSet ir_setIsSet
					(orr (orr (ax_mp (! mEqId mz) (!! tm_exI h (La1i hH) @ iand (Lsyl (ir_pairEq mEqId) (Lsyl Teqcom anr)) (La1i mEqId))))))
				(exp (Lsyl (!! tm_memHandle r hH ir_setIsSet) (Lsyl h anl)))
				(exp ,(alt 1 4 `(!! tm_exI h (La1i hH) @ iand (iand (Lsyl (ir_pairEq mEqId) (Lsyl Teqcom anr)) (La1i mEqId))
					(Lmpd (Lsyl h anll) (!! eximd r @ anim2d @ exp @ mEqTrd anr (Lsyl Teqcom (Lsyl anr anl))))))))))
		(define x1 (set-list '(hX)))
		(define (un-rule i tag cond gives val)
			`(!! tm_opI1 k m t (ir_pairIsSet ,(ir_numSet tag) ir_czIsSet) ,x1
				(tm_extra (ir_pairIsSet ,(ir_numSet tag) ir_czIsSet) ,x1 ir_setIsSet ,gives) ,(if (eq? val 'w8) '(La1i (absurd tm_word8)) (no-mem val))
				(exp ,(alt i 4 `(iand (La1i ,cond) (!! tm_exI x (La1i (tm_atX hX)) @ iand ,(same-list (list (eqn 1 1))) ,(typed (ctx 1 2) (eqn 1 1) 'hX)))))))
		(theorem F tm_word8 () #"~ ir_tWord ir_w8 = ir_tMem ir_w64" (tags-ne 0 'ir_catS1 2 'ir_catS2))
		(theorem F tm_shr ((P wff) (L D J G X class) (hX #"tm_at G X (ir_tWord ir_w64)")) #"P -> tm_op L D J G ir_fShr32 (ir_l1 X) (ir_tWord ir_w64)"
			(with-dummies (aux1 aux2 aux3 aux4) (un-rule 2 13 '(orl (orl mEqId)) '(orr (orl (iani (orl (orl (orr mEqId))) mEqId))) 'tm_word64)))
		(theorem F tm_shl ((P wff) (L D J G X class) (hX #"tm_at G X (ir_tWord ir_w64)")) #"P -> tm_op L D J G ir_fShl32 (ir_l1 X) (ir_tWord ir_w64)"
			(with-dummies (aux1 aux2 aux3 aux4) (un-rule 2 14 '(orl (orr mEqId)) '(orr (orl (iani (orl (orr mEqId)) mEqId))) 'tm_word64)))
		(theorem F tm_trunc ((P wff) (L D J G X class) (hX #"tm_at G X (ir_tWord ir_w64)")) #"P -> tm_op L D J G ir_fTrunc8 (ir_l1 X) (ir_tWord ir_w8)"
			(with-dummies (aux1 aux2 aux3 aux4) (un-rule 2 12 '(orr mEqId) '(orl (iani (orr mEqId) mEqId)) 'w8)))
		(theorem F tm_zext ((P wff) (L D J G X class) (hX #"tm_at G X (ir_tWord ir_w8)")) #"P -> tm_op L D J G ir_fZext8 (ir_l1 X) (ir_tWord ir_w64)"
			(with-dummies (aux1 aux2 aux3 aux4) (un-rule 3 5 'mEqId '(orr (orl (iani (orl (orl (orl mEqId))) mEqId))) 'tm_word64)))
		(theorem F tm_load ((P wff) (L D J G X Y class) (hX #"tm_at G X (ir_tMem ir_w64)") (hY #"tm_at G Y (ir_tWord ir_w64)")) #"P -> tm_op L D J G ir_fLoad8 (ir_l2 X Y) (ir_tWord ir_w8)"
			(with-dummies (aux1 aux2) `(!! tm_opI1 k m t (ir_pairIsSet ,(ir_numSet 6) ir_czIsSet) ,xy (tm_extra (ir_pairIsSet ,(ir_numSet 6) ir_czIsSet) ,xy ir_setIsSet (orl (iani (orl mEqId) mEqId)))
				(La1i (absurd tm_word8))
				(exp ,(alt 4 4 `(iand (La1i (orl mEqId)) (!! tm_exI x (La1i (tm_atX hX)) @ !! tm_exI y (La1i (tm_atX hY)) @
					iand ,(same-list (list (eqn 2 1) (eqn 2 2))) (iand ,(direct (ctx 2 2) (eqn 2 1) 'hX) ,(typed (ctx 2 2) (eqn 2 2) 'hY)))))))))
		(define xyz (set-list '(hX hY hZ)))
		(theorem F tm_set ((P wff) (L D J G E X Y Z class) (hE #"ir_isSet E") (hX #"tm_at G X (ir_tTable ir_w64 E)") (hY #"tm_at G Y (ir_tWord ir_w64)") (hZ #"tm_at G Z E"))
			#"P -> tm_eff L D J G (ir_eSet E) (ir_l3 X Y Z)"
			(with-dummies () `(!! tm_effI0 m t (ir_pairIsSet ir_catS1 hE) ,xyz
				(exp (!! tm_exI e (La1i hE) @ iand (Lsyl (ir_pairEq mEqId) (Lsyl Teqcom anr)) @
					!! tm_exI x (La1i (tm_atX hX)) @ !! tm_exI y (La1i (tm_atX hY)) @ !! tm_exI z (La1i (tm_atX hZ)) @
					iand ,(same-list (list (eqn 4 2) (eqn 4 3) (eqn 4 4)))
						(iand (mpbird (Lsyl tm_argY (Lsyl tm_tabCong ,(eqn 4 1))) ,(typed (ctx 4 2) (eqn 4 2) 'hX)) @
							iand ,(typed (ctx 4 2) (eqn 4 3) 'hY) (mpbird (Lsyl tm_argY ,(eqn 4 1)) ,(typed (ctx 4 2) (eqn 4 4) 'hZ))))))))
		(theorem F tm_stTy8 ((bound f set)) #"p4c_stTy ir_eStore8 = ir_tWord ir_w8"
			'(ax_mp (! mEqId mz) (!! bkS_duse f (ir_pairIsSet ir_czIsSet ir_czIsSet)
				(exp (mEqTrd (Lsyl p4cL_stTyCong (Lsyl Teqcom anr)) (Lsyl wr_iteF (Lsyl (! p4c_wide8 f) (Lsyl orr anr))))))))
		(theorem F tm_store ((P wff) (L D J G X Y Z class) (hX #"tm_at G X (ir_tMem ir_w64)") (hY #"tm_at G Y (ir_tWord ir_w64)") (hZ #"tm_at G Z (ir_tWord ir_w8)"))
			#"P -> tm_eff L D J G ir_eStore8 (ir_l3 X Y Z)"
			(with-dummies () `(!! tm_effI1 m t (ir_pairIsSet ir_czIsSet ir_czIsSet) ,xyz
				(exp (iand (La1i (orl mEqId)) (!! tm_exI x (La1i (tm_atX hX)) @ !! tm_exI y (La1i (tm_atX hY)) @ !! tm_exI z (La1i (tm_atX hZ)) @
					iand ,(same-list (list (eqn 3 1) (eqn 3 2) (eqn 3 3)))
						(iand ,(direct (ctx 3 2) (eqn 3 1) 'hX) @ iand ,(typed (ctx 3 2) (eqn 3 2) 'hY)
							(mpbird (Lsyl tm_argY (La1i (!! tm_stTy8 f))) ,(typed (ctx 3 2) (eqn 3 3) 'hZ)))))))))))
