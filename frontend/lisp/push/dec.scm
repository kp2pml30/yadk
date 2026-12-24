# Decoders from the SX values of the pushing (datum.scm) to the values of the language and the programs of the dialect
(define-library (frontend lisp push dec)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(except (backend object proof dectac) skel-cong skel-set lst-cons)
		(prefix (only (backend amd64-bootstrap proof sx dec) F) backend/amd64-bootstrap/proof/sx/dec:)
		(prefix (only (frontend lisp push export datum) F) frontend/lisp/push/export/datum:)
		(prefix (only (frontend lisp source text) F) frontend/lisp/source/text:)
		(prefix (only (frontend lisp dialect machine) F) frontend/lisp/dialect/machine:)
		(prefix (only (frontend sx text unique) F) frontend/sx/text/unique:)
		(prefix (only (frontend sx source example) F) frontend/sx/source/example:)
		(prefix (only (frontend lisp source names) F) frontend/lisp/source/names:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/dec"))
		(import-unit F backend/amd64-bootstrap/proof/sx/dec:F)
		(import-unit F frontend/lisp/push/export/datum:F)
		(import-unit F frontend/lisp/source/text:F)
		(import-unit F frontend/lisp/dialect/machine:F)
		(import-unit F frontend/sx/text/unique:F)
		(import-unit F frontend/sx/source/example:F)
		(import-unit F frontend/lisp/source/names:F)
		(define f1 '(La1i ws_fstPr))
		(define s1 '(La1i ws_sndPr))
		(define h (hq 'anl))
		(define hx (hq 'Lid))
		(define (nv j) `(Lsyl natvEq ,(sxd-arg j refl)))
		(define (ne j) `(Lsyl natvEq ,(aq j 'Lid)))
		(define (nl j) `(Lsyl natvEq ,(aq j 'anl)))
		(define nat-set '(La1i sxd_natvSet))
		(define (sets . l) (fold (λ (d s) `(sylc sxd_ifSet ,s ,d)) (car (reverse l)) (cdr (reverse l))))

		# -- The tuples of the 2 machines over their holes 1, 2, ..: congruence and sethood from those of the holes
		(define op '(Tb1 (Tb1 (Tb1 u1))))
		(define skels
			`((lm_nil (pr mz mz)) (lm_false (pr u1 mz)) (lm_pair (pr u2 (pr 1 2))) (lm_prim (pr (Tb0 (Tb1 u1)) 1)) (lp_true (pr (Tb1 (Tb1 u1)) mz))
				(lp_nat (pr u8 1)) (lp_neg (pr (Tb1 u4) 1)) (lp_sym (pr (Tb0 (Tb1 u2)) 1)) (lp_bytes (pr u4 1)) (lp_typed (pr (Tb1 (Tb1 u2)) (pr 1 2)))
				(ll_value (pr (Tb1 u1) mz)) (ll_env (pr u4 mz)) (ll_cont (pr (Tb1 u2) mz))
				(ll_const (pr ,op (pr mz 1))) (ll_var (pr ,op (pr u1 (pr 1 (pr 2 3))))) (ll_count (pr 1 2)) (ll_closure (pr ,op (pr u2 (pr 1 (pr 2 3)))))
				(ll_rec (pr ,op (pr (Tb1 u1) (pr 1 2)))) (ll_frame (pr ,op (pr u4 (pr 1 2)))) (ll_isFalse (pr ,op (pr (Tb1 u2) 1)))
				(yb_let (pr (Tb1 u2) (pr 1 (pr 2 3)))) (yb_branch (pr (Tb1 (Tb1 u1)) (pr 1 (pr 2 3))))
				(ll_return (pr (Tb1 (Tb0 (Tb1 u1))) (pr 1 2))) (ll_apply (pr (Tb0 (Tb1 (Tb1 u1))) (pr 1 (pr 2 3))))))
		(define (num-nat t)
			(cond ((assq t '((mz . pZeroNat) (u1 . tu1) (u2 . tu2) (u4 . tu4) (u8 . tu8))) => cdr)
				((eq? (car t) 'Tb0) `(gd0 ,(num-nat (cadr t))))
				(else `(gd1 ,(num-nat (cadr t))))))
		(define (skel-walk name hole pair const)
			(let walk ((t (cadr (assq name skels))))
				(cond ((integer? t) (hole t)) ((and (pair? t) (eq? (car t) 'pr)) (pair (walk (cadr t)) (walk (caddr t)))) (else (const t)))))
		(define (cong name . ps) (skel-walk name (λ (k) (list-ref ps (- k 1))) (λ (a b) `(sylc xPairEq ,a ,b)) (λ (t) refl)))
		(define (set-of name . ss)
			(skel-walk name (λ (k) (list-ref ss (- k 1))) (λ (a b) `(sylc sxd_prSet ,a ,b)) (λ (t) `(La1i (ax_mp ,(num-nat t) ws_natSet)))))
		(define (closed p) `(ax_mp tru ,p))

		# -- Lists: E of each element and K behind it. The lemmas of a K are its value, that it is a set, its congruence
		(define nil-set '(ax_mp sym_Nil_nat ws_natSet))
		(define (tr a b) `(mEqTrd ,a ,b))
		(define (lst-cons e-at e-set e-sets head-in end k)
			(let ((hset '(Lsyl sx_indSet anl)))
				`(exp ,(tr `(Lmpd anr (Lmpd ,head-in (Lmpd (La1i sym_Cons_ne_Nil) (Lmpd (La1i (ax_mp sym_Cons_nat ws_natSet))
							(La1i (!! sxb_lstCons i y z b a c d (La1i ,e-sets) ,(cadr k) ,end))))))
					(tr `(sylc ,(car k) (sylc sxb_setEq (Lsyl Teqcom (Lsyl ,e-at ,hset)) ,e-set) (La1i sxd_spSet))
						`(sylc ,(caddr k) (Lsyl ,e-at ,hset) ,refl))))))
		(define (elem-sets at) `(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom ,at) ,(if (pair? at) (cadr at) nat-set))))
		(define consK '(sxd_consKAt sxd_consKs sxd_consEq))

		(def F lpd_charE ((dummy x set)) class #"sxb_fn x (lp_nat (natv x))")
		(def F lpd_pairK ((dummy a d set)) class #"sxb_fn2 a d (lm_pair a d)")
		(def F lpd_chars ((X class)) class #"sxb_lst sym_Nil lpd_charE lpd_pairK lm_nil X")
		(theorem F lpnNatC ((X Y class)) #"X = Y -> lp_nat (natv X) = lp_nat (natv Y)" (cong 'lp_nat '(Lsyl natvEq Lid)))
		(theorem F lpnNatSet ((X class)) #"ws_isSet (lp_nat (natv X))" (closed (set-of 'lp_nat nat-set)))
		(theorem F lpnPairC ((A B C D class)) #"A = B -> C = D -> lm_pair A C = lm_pair B D" `(exp ,(cong 'lm_pair 'anl 'anr)))
		(theorem F lpnPairSet ((A B class)) #"ws_isSet A -> ws_isSet B -> ws_isSet (lm_pair A B)" `(exp ,(set-of 'lm_pair 'anl 'anr)))
		(theorem F lpnNilSet () #"ws_isSet lm_nil" (closed (set-of 'lm_nil)))
		(theorem F lpnCharAt ((X class)) #"ws_isSet X -> sxb_ap lpd_charE X = lp_nat (natv X)"
			(with-dummies (x) '(sylc (sxb_apFn lpnNatC) Lid (La1i lpnNatSet))))
		(theorem F lpnCharSets ((bound a set)) #"ws_isSet (sxb_ap lpd_charE a)"
			'(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom lpnCharAt) (La1i lpnNatSet))))
		(theorem F lpnPairAt ((A D class)) #"ws_isSet A -> ws_isSet D -> sxb_ap lpd_pairK (ws_pr A D) = lm_pair A D"
			(with-dummies (a d) '(exp (sxn_syl3 (sxb_apFn2 lpnPairC) anl anr (sylc lpnPairSet anl anr)))))
		(theorem F lpnPairSets ((bound a d set)) #"ws_isSet (sxb_ap lpd_pairK (ws_pr a d))"
			'(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom (sylc lpnPairAt Lid (La1i ws_setSet))) (sylc lpnPairSet Lid (La1i ws_setSet)))))
		(define pairK '(lpnPairAt lpnPairSets lpnPairC))
		(theorem F pub lpd_charsNil () #"lpd_chars sx_Nil = lm_nil" `(ax_mp lpnNilSet (ax_mp ,nil-set sxb_lstNil)))
		(theorem F pub lpd_charsCons ((H L class)) #"sx_isNat H -> sx_isList sxt_Nat L -> lpd_chars (sx_Cons H L) = lp_c (natv H) (lpd_chars L)"
			(lst-cons 'lpnCharAt '(La1i lpnNatSet) 'lpnCharSets '(Lsyl sx_isNat_el anl) 'lpnNilSet pairK))

		# -- Datums
		(define (chars p) `(Lsyl sxb_spEq ,p))
		(define chars-set '(La1i sxd_spSet))
		(def F lpd_datumR1v ((Y class)) class
			#"ws_if (sx_head Y = sym_ldTyped) (sx_arg2 Y) (ws_if (sx_head Y = sym_ldPair) (sx_arg1 Y) sx_Nil)")
		(def F lpd_datumR2v ((Y class)) class #"ws_if (sx_head Y = sym_ldPair) (sx_arg2 Y) sx_Nil")
		(def F lpd_datumCv ((Y D class)) class
			#"ws_if (sx_head Y = sym_ldNil) lm_nil (ws_if (sx_head Y = sym_ldTrue) lp_true (ws_if (sx_head Y = sym_ldFalse) lm_false (ws_if (sx_head Y = sym_ldInt) (lp_nat (natv (sx_arg1 Y))) (ws_if (sx_head Y = sym_ldNeg) (lp_neg (natv (sx_arg1 Y))) (ws_if (sx_head Y = sym_ldSym) (lp_sym (lpd_chars (sx_arg1 Y))) (ws_if (sx_head Y = sym_ldBytes) (lp_bytes (sxd_bytes (sx_arg1 Y))) (ws_if (sx_head Y = sym_ldTyped) (lp_typed (lp_sym (lpd_chars (sx_arg1 Y))) (ws_fst D)) (lm_pair (ws_fst D) (ws_snd D)))))))))")
		(def F lpd_datumR1 ((dummy y set)) class #"sxb_fn y (lpd_datumR1v y)")
		(def F lpd_datumR2 ((dummy y set)) class #"sxb_fn y (lpd_datumR2v y)")
		(def F lpd_datumC ((dummy y d set)) class #"sxb_fn2 y d (lpd_datumCv y d)")
		(def F lpd_datum ((X class)) class #"sxb_tr lpd_datumR1 lpd_datumR2 lpd_datumC sym_Nil mz X")
		(theorem F lpd_datumR1vEq ((X Y class)) #"X = Y -> lpd_datumR1v X = lpd_datumR1v Y" (ifq hx (aq 2 'Lid) (ifq hx (aq 1 'Lid) refl)))
		(theorem F lpd_datumR2vEq ((X Y class)) #"X = Y -> lpd_datumR2v X = lpd_datumR2v Y" (ifq hx (aq 2 'Lid) refl))
		(theorem F lpd_datumCvEq ((X Y D E class)) #"X = Y -> D = E -> lpd_datumCv X D = lpd_datumCv Y E"
			`(exp ,(ifq h refl (ifq h refl (ifq h refl (ifq h (cong 'lp_nat (nl 1)) (ifq h (cong 'lp_neg (nl 1))
				(ifq h (cong 'lp_sym (chars (aq 1 'anl))) (ifq h (cong 'lp_bytes (chars (aq 1 'anl)))
					(ifq h (cong 'lp_typed (cong 'lp_sym (chars (aq 1 'anl))) '(Lsyl ws_fstEq anr))
						(cong 'lm_pair '(Lsyl ws_fstEq anr) '(Lsyl ws_sndEq anr))))))))))))
		(theorem F lpd_datumR1At ((X class)) #"ws_isSet X -> ws_isSet (lpd_datumR1v X) -> sxb_ap lpd_datumR1 X = lpd_datumR1v X"
			(with-dummies (y) '(sxb_apFn lpd_datumR1vEq)))
		(theorem F lpd_datumR2At ((X class)) #"ws_isSet X -> ws_isSet (lpd_datumR2v X) -> sxb_ap lpd_datumR2 X = lpd_datumR2v X"
			(with-dummies (y) '(sxb_apFn lpd_datumR2vEq)))
		(theorem F lpd_datumCAt ((X D class)) #"ws_isSet X -> ws_isSet D -> ws_isSet (lpd_datumCv X D) -> sxb_ap lpd_datumC (ws_pr X D) = lpd_datumCv X D"
			(with-dummies (y d) '(sxb_apFn2 lpd_datumCvEq)))
		(theorem F lpd_datumCvSet ((Y D class)) #"ws_isSet (ws_fst D) -> ws_isSet (ws_snd D) -> ws_isSet (lpd_datumCv Y D)"
			`(exp ,(sets (set-of 'lm_nil) (set-of 'lp_true) (set-of 'lm_false) (set-of 'lp_nat nat-set) (set-of 'lp_neg nat-set)
				(set-of 'lp_sym chars-set) (set-of 'lp_bytes chars-set) (set-of 'lp_typed (set-of 'lp_sym chars-set) 'anl) (set-of 'lm_pair 'anl 'anr))))
		(theorem F lpd_datumCs ((y b c set)) #"ws_isSet (sxb_ap lpd_datumC (ws_pr y (ws_pr b c)))" (tree-cs 'lpd_datumCvSet 'lpd_datumCAt))
		(theorem F lpd_datumS ((i y b c set)) #"iterEdge i y sxr_LDatum -> ~ sx_head y = sym_Nil -> ws_isSet (sxb_ap lpd_datumC (ws_pr y (ws_pr b c)))"
			'(La1i (La1i lpd_datumCs)))
		(define datum-cases
			'((() () ldNil nil nil) (() () ldTrue nil nil) (() () ldFalse nil nil) ((a) (k) ldInt nil nil) ((a) (k) ldNeg nil nil) ((a) (k) ldSym nil nil)
				((a) (k) ldBytes nil nil) ((a b) (k m) ldTyped (2 . 1) nil) ((a b) (m m) ldPair (1 . 0) (2 . 1))))
		(theorem F lpd_datumAt ((i y set) (bound a b set))
			#"iterEdge i y sxr_LDatum <-> y = sx_ldNil \/ y = sx_ldTrue \/ y = sx_ldFalse \/ E. a (sx_isNat a /\ y = sx_ldInt a) \/ E. a (sx_isNat a /\ y = sx_ldNeg a) \/ E. a (sx_isList sxt_Nat a /\ y = sx_ldSym a) \/ E. a (sx_isList sxt_Nat a /\ y = sx_ldBytes a) \/ E. a E. b (sx_isList sxt_Nat a /\ (b es. i /\ y = sx_ldTyped a b)) \/ E. a E. b (a es. i /\ (b es. i /\ y = sx_ldPair a b))"
			(tree-at datum-cases))
		(define datum-g
			`((cases . ,datum-cases) (vars a b) (at . lpd_datumAt) (at1 . lpd_datumR1At) (at2 . lpd_datumR2At) (r1 (ldTyped . 2) (ldPair . 1)) (r2 (ldPair . 2))
				(t1 . lpd_datumT1) (t2 . lpd_datumT2) (s . lpd_datumS) (nil . lpd_datumEnd) (step . lpd_datumStep) (cat . lpd_datumCAt) (cvset . lpd_datumCvSet)
				(heads ldNil ldTrue ldFalse ldInt ldNeg ldSym ldBytes ldTyped)))
		(theorem F lpd_datumT1 ((i y set) (bound a b x set))
			#"iterEdge i y sxr_LDatum -> ~ sx_head y = sym_Nil -> sxb_ap lpd_datumR1 y e. i \/ (ws_isSet (sxb_ap lpd_datumR1 y) /\ sx_head (sxb_ap lpd_datumR1 y) = sym_Nil)"
			(tree-hT datum-g 1))
		(theorem F lpd_datumT2 ((i y set) (bound a b x set))
			#"iterEdge i y sxr_LDatum -> ~ sx_head y = sym_Nil -> sxb_ap lpd_datumR2 y e. i \/ (ws_isSet (sxb_ap lpd_datumR2 y) /\ sx_head (sxb_ap lpd_datumR2 y) = sym_Nil)"
			(tree-hT datum-g 2))
		(define tree-end '(ax_mp sx_headNode (ax_mp sx_nilSet (ax_mp sx_Nil_set sxb_trZ))))
		(theorem F lpd_datumEnd () #"lpd_datum sx_Nil = mz" tree-end)
		(theorem F lpd_datumStep ((X class))
			#"sx_ind sxr_LDatum X -> ~ sx_head X = sym_Nil -> lpd_datum X = sxb_ap lpd_datumC (ws_pr X (ws_pr (lpd_datum (sxb_ap lpd_datumR1 X)) (lpd_datum (sxb_ap lpd_datumR2 X))))"
			`(!! sxb_trS i y z b c ,@(tree-obl datum-g)))
		(define (atom name ty set) (closed (tree-eq datum-g name `(La1i ,ty) `(La1i ,set) 'nil 'nil refl)))
		(theorem F pub lpd_datumNil () #"lpd_datum sx_ldNil = lm_nil" (atom 'ldNil 'sx_isLDatum_ldNil 'sx_ldNil_set))
		(theorem F pub lpd_datumTrue () #"lpd_datum sx_ldTrue = lp_true" (atom 'ldTrue 'sx_isLDatum_ldTrue 'sx_ldTrue_set))
		(theorem F pub lpd_datumFalse () #"lpd_datum sx_ldFalse = lm_false" (atom 'ldFalse 'sx_isLDatum_ldFalse 'sx_ldFalse_set))
		(define (leaf name ty set value) (tree-eq datum-g name ty `(Lsyl ,set sx_indSet) 'nil 'nil value))
		(theorem F pub lpd_datumInt ((N class)) #"sx_isNat N -> lpd_datum (sx_ldInt N) = lp_nat (natv N)"
			(leaf 'ldInt 'sx_isLDatum_ldInt 'sx_ldInt_set (cong 'lp_nat (nv 1))))
		(theorem F pub lpd_datumNeg ((N class)) #"sx_isNat N -> lpd_datum (sx_ldNeg N) = lp_neg (natv N)"
			(leaf 'ldNeg 'sx_isLDatum_ldNeg 'sx_ldNeg_set (cong 'lp_neg (nv 1))))
		(theorem F pub lpd_datumSym ((L class)) #"sx_isList sxt_Nat L -> lpd_datum (sx_ldSym L) = lp_sym (lpd_chars L)"
			(leaf 'ldSym 'sx_isLDatum_ldSym 'sx_ldSym_set (cong 'lp_sym (chars (sxd-arg 1 refl)))))
		(theorem F pub lpd_datumBytes ((L class)) #"sx_isList sxt_Nat L -> lpd_datum (sx_ldBytes L) = lp_bytes (sxd_bytes L)"
			(leaf 'ldBytes 'sx_isLDatum_ldBytes 'sx_ldBytes_set (cong 'lp_bytes (chars (sxd-arg 1 refl)))))
		(define (sets-of . ps) (map (λ (p) `(Lsyl sx_indSet ,p)) ps))
		(theorem F pub lpd_datumTyped ((L X class))
			#"sx_isList sxt_Nat L -> sx_isLDatum X -> lpd_datum (sx_ldTyped L X) = lp_typed (lp_sym (lpd_chars L)) (lpd_datum X)"
			`(exp ,(tree-eq datum-g 'ldTyped '(sylc sx_isLDatum_ldTyped anl anr) `(sylc sx_ldTyped_set ,@(sets-of 'anl 'anr)) '(2 . anr) 'nil
				(cong 'lp_typed (cong 'lp_sym (chars (sxd-arg 1 refl))) f1))))
		(theorem F pub lpd_datumPair ((A R class)) #"sx_isLDatum A -> sx_isLDatum R -> lpd_datum (sx_ldPair A R) = lm_pair (lpd_datum A) (lpd_datum R)"
			`(exp ,(tree-eq datum-g 'ldPair '(sylc sx_isLDatum_ldPair anl anr) `(sylc sx_ldPair_set ,@(sets-of 'anl 'anr)) '(1 . anl) '(2 . anr)
				(cong 'lm_pair f1 s1))))
		(def F lpd_const ((X class)) class #"ws_if (sx_head X = sym_lvDatum) (lpd_datum (sx_arg1 X)) (lm_prim (natv (sx_arg1 X)))")
		(theorem F lpnConstC ((X Y class)) #"X = Y -> lpd_const X = lpd_const Y" (ifq hx `(Lsyl sxb_trEq ,(aq 1 'Lid)) (cong 'lm_prim (ne 1))))
		(theorem F lpnConstSet ((X class)) #"ws_isSet (lpd_const X)" (closed (sets '(La1i sxd_trSet) (set-of 'lm_prim nat-set))))
		(theorem F pub lpd_constDatum ((X1 class)) #"lpd_const (sx_lvDatum X1) = lpd_datum X1"
			(closed (sxd-case refl 'lvDatum `((lvDatum . (Lsyl sxb_trEq ,(sxd-arg 1 refl)))) refl)))
		(theorem F pub lpd_constPrim ((X1 class)) #"lpd_const (sx_lvPrim X1) = lm_prim (natv X1)"
			(closed (sxd-case refl 'lvPrim `((lvDatum . ,refl)) (cong 'lm_prim (nv 1)))))

		(def F lpd_count ((X class)) class #"ll_count (ws_if (sx_head (sx_arg1 X) = sym_True) u1 mz) (natv (sx_arg2 X))")
		(theorem F lpnCountC ((X Y class)) #"X = Y -> lpd_count X = lpd_count Y" (cong 'll_count (ifq (hq (aq 1 'Lid)) refl refl) (ne 2)))
		(define (word-set n) `(La1i (ax_mp ,n ws_natSet)))
		(theorem F lpnCountSet ((X class)) #"ws_isSet (lpd_count X)" (closed (set-of 'll_count (sets (word-set 'tu1) (word-set 'pZeroNat)) nat-set)))
		(define (count-of name)
			(closed (cong 'll_count (sxd-case (sxd-arg 1 refl) name `((True . ,refl)) refl) (nv 2))))
		(theorem F pub lpd_countTrue ((N class)) #"lpd_count (sx_lCount sx_True N) = ll_count u1 (natv N)" (count-of 'True))
		(theorem F pub lpd_countFalse ((N class)) #"lpd_count (sx_lCount sx_False N) = ll_count mz (natv N)" (count-of 'False))

		# -- Lists of an op
		(def F lpd_lamE ((dummy x set)) class #"sxb_fn x (pr (lpd_count (sx_arg1 x)) (natv (sx_arg2 x)))")
		(def F lpd_lams ((X class)) class #"sxb_lst sym_Nil lpd_lamE sxd_consK mz X")
		(theorem F lpnLamC ((X Y class)) #"X = Y -> pr (lpd_count (sx_arg1 X)) (natv (sx_arg2 X)) = pr (lpd_count (sx_arg1 Y)) (natv (sx_arg2 Y))"
			`(sylc xPairEq (Lsyl lpnCountC ,(aq 1 'Lid)) ,(ne 2)))
		(theorem F lpnLamSet ((A B class)) #"ws_isSet (pr (lpd_count A) (natv B))" (closed `(sylc sxd_prSet (La1i lpnCountSet) ,nat-set)))
		(theorem F lpnLamAt ((X class)) #"ws_isSet X -> sxb_ap lpd_lamE X = pr (lpd_count (sx_arg1 X)) (natv (sx_arg2 X))"
			(with-dummies (x) '(sylc (sxb_apFn lpnLamC) Lid (La1i lpnLamSet))))
		(theorem F lpnLamSets ((bound a set)) #"ws_isSet (sxb_ap lpd_lamE a)"
			'(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom lpnLamAt) (La1i lpnLamSet))))
		(theorem F pub lpd_lamsNil () #"lpd_lams sx_Nil = mz" `(ax_mp sx_nilSet (ax_mp ,nil-set sxb_lstNil)))
		(theorem F lpnLams ((H L class))
			#"sx_isLLam H -> sx_isList sxt_LLam L -> lpd_lams (sx_Cons H L) = sxd_cons (pr (lpd_count (sx_arg1 H)) (natv (sx_arg2 H))) (lpd_lams L)"
			(lst-cons 'lpnLamAt '(La1i lpnLamSet) 'lpnLamSets '(Lsyl sx_isLLam_el anl) 'sx_nilSet consK))
		(theorem F pub lpd_lamsCons ((N B L class))
			#"sx_isLLam (sx_lLam N B) -> sx_isList sxt_LLam L -> lpd_lams (sx_Cons (sx_lLam N B) L) = sxd_cons (pr (lpd_count N) (natv B)) (lpd_lams L)"
			`(exp ,(tr '(sylc lpnLams anl anr) `(sylc sxd_consEq (sylc xPairEq (Lsyl lpnCountC ,(sxd-arg 1 refl)) ,(nv 2)) ,refl))))
		(def F lpd_prK ((dummy a d set)) class #"sxb_fn2 a d (pr a d)")
		(def F lpd_list ((X class)) class #"sxb_lst sym_Nil sxd_natE lpd_prK mz X")
		(theorem F lpnPrC ((A B C D class)) #"A = B -> C = D -> pr A C = pr B D" 'xPairEq)
		(theorem F lpnPrAt ((A D class)) #"ws_isSet A -> ws_isSet D -> sxb_ap lpd_prK (ws_pr A D) = pr A D"
			(with-dummies (a d) '(exp (sxn_syl3 (sxb_apFn2 lpnPrC) anl anr (sylc sxd_prSet anl anr)))))
		(theorem F lpnPrSets ((bound a d set)) #"ws_isSet (sxb_ap lpd_prK (ws_pr a d))"
			'(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom (sylc lpnPrAt Lid (La1i ws_setSet))) (sylc sxd_prSet Lid (La1i ws_setSet)))))
		(theorem F lpnNatAt ((X class)) #"ws_isSet X -> sxb_ap sxd_natE X = natv X"
			(with-dummies (x) '(sylc (sxb_apFn natvEq) Lid (La1i sxd_natvSet))))
		(theorem F lpnNatSets ((bound a set)) #"ws_isSet (sxb_ap sxd_natE a)"
			'(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom lpnNatAt) (La1i sxd_natvSet))))
		(theorem F pub lpd_listNil () #"lpd_list sx_Nil = mz" `(ax_mp sx_nilSet (ax_mp ,nil-set sxb_lstNil)))
		(theorem F pub lpd_listCons ((H L class)) #"sx_isNat H -> sx_isList sxt_Nat L -> lpd_list (sx_Cons H L) = pr (natv H) (lpd_list L)"
			(lst-cons 'lpnNatAt '(La1i sxd_natvSet) 'lpnNatSets '(Lsyl sx_isNat_el anl) 'sx_nilSet '(lpnPrAt lpnPrSets lpnPrC)))

		# -- Ops
		(def F lpd_op ((X class)) class
			#"ws_if (sx_head X = sym_loConst) (ll_const (lpd_const (sx_arg1 X))) (ws_if (sx_head X = sym_loVar) (ll_var (natv (sx_arg1 X)) (natv (sx_arg2 X)) (natv (sx_arg3 X))) (ws_if (sx_head X = sym_loClosure) (ll_closure (lpd_count (sx_arg1 X)) (natv (sx_arg2 X)) (natv (sx_arg3 X))) (ws_if (sx_head X = sym_loRec) (ll_rec (lpd_lams (sx_arg1 X)) (natv (sx_arg2 X))) (ws_if (sx_head X = sym_loFrame) (ll_frame (natv (sx_arg1 X)) (sxd_from1 (sxd_nats (sx_arg2 X)))) (ll_isFalse (natv (sx_arg1 X)))))))")
		# the 6 values, from N for a number, A for the argument J itself
		(define (ops n a)
			`((loConst . ,(cong 'll_const `(Lsyl lpnConstC ,(a 1)))) (loVar . ,(cong 'll_var (n 1) (n 2) (n 3))) (loClosure . ,(cong 'll_closure `(Lsyl lpnCountC ,(a 1)) (n 2) (n 3)))
				(loRec . ,(cong 'll_rec `(Lsyl sxb_spEq ,(a 1)) (n 2))) (loFrame . ,(cong 'll_frame (n 1) `(Lsyl sxd_from1Eq (Lsyl sxb_spEq ,(a 2)))))
				(loIsFalse . ,(cong 'll_isFalse (n 1)))))
		(theorem F lpnOpC ((X Y class)) #"X = Y -> lpd_op X = lpd_op Y"
			(let loop ((l (ops ne (λ (j) (aq j 'Lid))))) (if (null? (cdr l)) (cdar l) (ifq hx (cdar l) (loop (cdr l))))))
		(theorem F lpnOpSet ((X class)) #"ws_isSet (lpd_op X)"
			(closed (sets (set-of 'll_const '(La1i lpnConstSet)) (set-of 'll_var nat-set nat-set nat-set) (set-of 'll_closure '(La1i lpnCountSet) nat-set nat-set)
				(set-of 'll_rec '(La1i sxd_spSet) nat-set) (set-of 'll_frame nat-set '(Lsyl sxd_from1Set (La1i sxd_spSet))) (set-of 'll_isFalse nat-set))))
		(define (op-is name) (let ((l (ops nv (λ (j) (sxd-arg j refl))))) (closed (sxd-case refl name (reverse (cdr (reverse l))) (cdr (assq 'loIsFalse l))))))
		(theorem F pub lpd_opConst ((X1 class)) #"lpd_op (sx_loConst X1) = ll_const (lpd_const X1)" (op-is 'loConst))
		(theorem F pub lpd_opVar ((X1 X2 X3 class)) #"lpd_op (sx_loVar X1 X2 X3) = ll_var (natv X1) (natv X2) (natv X3)" (op-is 'loVar))
		(theorem F pub lpd_opClosure ((X1 X2 X3 class)) #"lpd_op (sx_loClosure X1 X2 X3) = ll_closure (lpd_count X1) (natv X2) (natv X3)" (op-is 'loClosure))
		(theorem F pub lpd_opRec ((X1 X2 class)) #"lpd_op (sx_loRec X1 X2) = ll_rec (lpd_lams X1) (natv X2)" (op-is 'loRec))
		(theorem F pub lpd_opFrame ((X1 X2 class)) #"lpd_op (sx_loFrame X1 X2) = ll_frame (natv X1) (sxd_from1 (sxd_nats X2))" (op-is 'loFrame))
		(theorem F pub lpd_opIsFalse ((X1 class)) #"lpd_op (sx_loIsFalse X1) = ll_isFalse (natv X1)" (op-is 'loIsFalse))

		# -- Bodies
		(def F lpd_termR1v ((Y class)) class #"ws_if (sx_head Y = sym_ltLet) (sx_arg3 Y) (ws_if (sx_head Y = sym_ltBranch) (sx_arg2 Y) sx_Nil)")
		(def F lpd_termR2v ((Y class)) class #"ws_if (sx_head Y = sym_ltBranch) (sx_arg3 Y) sx_Nil")
		(def F lpd_termCv ((Y D class)) class
			#"ws_if (sx_head Y = sym_ltLet) (yb_let (natv (sx_arg1 Y)) (lpd_op (sx_arg2 Y)) (ws_fst D)) (ws_if (sx_head Y = sym_ltBranch) (yb_branch (natv (sx_arg1 Y)) (ws_fst D) (ws_snd D)) (ws_if (sx_head Y = sym_ltReturn) (ll_return (natv (sx_arg1 Y)) (natv (sx_arg2 Y))) (ll_apply (natv (sx_arg1 Y)) (lpd_list (sx_arg2 Y)) (natv (sx_arg3 Y)))))")
		(def F lpd_termR1 ((dummy y set)) class #"sxb_fn y (lpd_termR1v y)")
		(def F lpd_termR2 ((dummy y set)) class #"sxb_fn y (lpd_termR2v y)")
		(def F lpd_termC ((dummy y d set)) class #"sxb_fn2 y d (lpd_termCv y d)")
		(def F lpd_term ((X class)) class #"sxb_tr lpd_termR1 lpd_termR2 lpd_termC sym_Nil mz X")
		(theorem F lpd_termR1vEq ((X Y class)) #"X = Y -> lpd_termR1v X = lpd_termR1v Y" (ifq hx (aq 3 'Lid) (ifq hx (aq 2 'Lid) refl)))
		(theorem F lpd_termR2vEq ((X Y class)) #"X = Y -> lpd_termR2v X = lpd_termR2v Y" (ifq hx (aq 3 'Lid) refl))
		(theorem F lpd_termCvEq ((X Y D E class)) #"X = Y -> D = E -> lpd_termCv X D = lpd_termCv Y E"
			`(exp ,(ifq h (cong 'yb_let (nl 1) `(Lsyl lpnOpC ,(aq 2 'anl)) '(Lsyl ws_fstEq anr))
				(ifq h (cong 'yb_branch (nl 1) '(Lsyl ws_fstEq anr) '(Lsyl ws_sndEq anr))
					(ifq h (cong 'll_return (nl 1) (nl 2)) (cong 'll_apply (nl 1) `(Lsyl sxb_spEq ,(aq 2 'anl)) (nl 3)))))))
		(theorem F lpd_termR1At ((X class)) #"ws_isSet X -> ws_isSet (lpd_termR1v X) -> sxb_ap lpd_termR1 X = lpd_termR1v X"
			(with-dummies (y) '(sxb_apFn lpd_termR1vEq)))
		(theorem F lpd_termR2At ((X class)) #"ws_isSet X -> ws_isSet (lpd_termR2v X) -> sxb_ap lpd_termR2 X = lpd_termR2v X"
			(with-dummies (y) '(sxb_apFn lpd_termR2vEq)))
		(theorem F lpd_termCAt ((X D class)) #"ws_isSet X -> ws_isSet D -> ws_isSet (lpd_termCv X D) -> sxb_ap lpd_termC (ws_pr X D) = lpd_termCv X D"
			(with-dummies (y d) '(sxb_apFn2 lpd_termCvEq)))
		(theorem F lpd_termCvSet ((Y D class)) #"ws_isSet (ws_fst D) -> ws_isSet (ws_snd D) -> ws_isSet (lpd_termCv Y D)"
			`(exp ,(sets (set-of 'yb_let nat-set '(La1i lpnOpSet) 'anl) (set-of 'yb_branch nat-set 'anl 'anr) (set-of 'll_return nat-set nat-set)
				(set-of 'll_apply nat-set '(La1i sxd_spSet) nat-set))))
		(theorem F lpd_termCs ((y b c set)) #"ws_isSet (sxb_ap lpd_termC (ws_pr y (ws_pr b c)))" (tree-cs 'lpd_termCvSet 'lpd_termCAt))
		(theorem F lpd_termS ((i y b c set)) #"iterEdge i y sxr_LTerm -> ~ sx_head y = sym_Nil -> ws_isSet (sxb_ap lpd_termC (ws_pr y (ws_pr b c)))"
			'(La1i (La1i lpd_termCs)))
		(define term-cases
			'(((a b c) (k k m) ltLet (3 . 2) nil) ((a b c) (k m m) ltBranch (2 . 1) (3 . 2)) ((a b) (k k) ltReturn nil nil) ((a b c) (k k k) ltApply nil nil)))
		(theorem F lpd_termAt ((i y set) (bound a b c set))
			#"iterEdge i y sxr_LTerm <-> E. a E. b E. c (sx_isNat a /\ (sx_isLOp b /\ (c es. i /\ y = sx_ltLet a b c))) \/ E. a E. b E. c (sx_isNat a /\ (b es. i /\ (c es. i /\ y = sx_ltBranch a b c))) \/ E. a E. b (sx_isNat a /\ (sx_isNat b /\ y = sx_ltReturn a b)) \/ E. a E. b E. c (sx_isNat a /\ (sx_isList sxt_Nat b /\ (sx_isNat c /\ y = sx_ltApply a b c)))"
			(tree-at term-cases))
		(define term-g
			`((cases . ,term-cases) (vars a b c) (at . lpd_termAt) (at1 . lpd_termR1At) (at2 . lpd_termR2At) (r1 (ltLet . 3) (ltBranch . 2)) (r2 (ltBranch . 3))
				(t1 . lpd_termT1) (t2 . lpd_termT2) (s . lpd_termS) (nil . lpd_termEnd) (step . lpd_termStep) (cat . lpd_termCAt) (cvset . lpd_termCvSet)
				(heads ltLet ltBranch ltReturn)))
		(theorem F lpd_termT1 ((i y set) (bound a b c x set))
			#"iterEdge i y sxr_LTerm -> ~ sx_head y = sym_Nil -> sxb_ap lpd_termR1 y e. i \/ (ws_isSet (sxb_ap lpd_termR1 y) /\ sx_head (sxb_ap lpd_termR1 y) = sym_Nil)"
			(tree-hT term-g 1))
		(theorem F lpd_termT2 ((i y set) (bound a b c x set))
			#"iterEdge i y sxr_LTerm -> ~ sx_head y = sym_Nil -> sxb_ap lpd_termR2 y e. i \/ (ws_isSet (sxb_ap lpd_termR2 y) /\ sx_head (sxb_ap lpd_termR2 y) = sym_Nil)"
			(tree-hT term-g 2))
		(theorem F lpd_termEnd () #"lpd_term sx_Nil = mz" tree-end)
		(theorem F lpd_termStep ((X class))
			#"sx_ind sxr_LTerm X -> ~ sx_head X = sym_Nil -> lpd_term X = sxb_ap lpd_termC (ws_pr X (ws_pr (lpd_term (sxb_ap lpd_termR1 X)) (lpd_term (sxb_ap lpd_termR2 X))))"
			`(!! sxb_trS i y z b c ,@(tree-obl term-g)))
		(theorem F pub lpd_termLet ((X F K class)) #"sx_isNat X -> sx_isLOp F -> sx_isLTerm K -> lpd_term (sx_ltLet X F K) = yb_let (natv X) (lpd_op F) (lpd_term K)"
			`(exp (exp ,(tree-eq term-g 'ltLet '(sxn_syl3 sx_isLTerm_ltLet anll anlr anr) `(sxn_syl3 sx_ltLet_set ,@(sets-of 'anll 'anlr 'anr)) '(3 . anr) 'nil
				(cong 'yb_let (nv 1) `(Lsyl lpnOpC ,(sxd-arg 2 refl)) f1)))))
		(theorem F pub lpd_termBranch ((C K J class))
			#"sx_isNat C -> sx_isLTerm K -> sx_isLTerm J -> lpd_term (sx_ltBranch C K J) = yb_branch (natv C) (lpd_term K) (lpd_term J)"
			`(exp (exp ,(tree-eq term-g 'ltBranch '(sxn_syl3 sx_isLTerm_ltBranch anll anlr anr) `(sxn_syl3 sx_ltBranch_set ,@(sets-of 'anll 'anlr 'anr))
				'(2 . anlr) '(3 . anr) (cong 'yb_branch (nv 1) f1 s1)))))
		(theorem F pub lpd_termReturn ((K X class)) #"sx_isNat K -> sx_isNat X -> lpd_term (sx_ltReturn K X) = ll_return (natv K) (natv X)"
			`(exp ,(tree-eq term-g 'ltReturn '(sylc sx_isLTerm_ltReturn anl anr) `(sylc sx_ltReturn_set ,@(sets-of 'anl 'anr)) 'nil 'nil
				(cong 'll_return (nv 1) (nv 2)))))
		(theorem F pub lpd_termApply ((F L K class))
			#"sx_isNat F -> sx_isList sxt_Nat L -> sx_isNat K -> lpd_term (sx_ltApply F L K) = ll_apply (natv F) (lpd_list L) (natv K)"
			`(exp (exp ,(tree-eq term-g 'ltApply '(sxn_syl3 sx_isLTerm_ltApply anll anlr anr) `(sxn_syl3 sx_ltApply_set ,@(sets-of 'anll 'anlr 'anr)) 'nil 'nil
				(cong 'll_apply (nv 1) `(Lsyl sxb_spEq ,(sxd-arg 2 refl)) (nv 3))))))

		# -- Blocks
		(def F lpd_body () class #"sxd_cons ll_env (sxd_cons ll_cont mz)")
		(def F lpd_valueE ((dummy x set)) class #"sxb_fn x ll_value")
		(def F lpd_values ((X class)) class #"sxb_lst sym_Nil lpd_valueE sxd_consK mz X")
		(theorem F lpnValueC ((X Y class)) #"X = Y -> ll_value = ll_value" refl)
		(theorem F lpnValueSet () #"ws_isSet ll_value" (closed (set-of 'll_value)))
		(theorem F lpnValueAt ((X class)) #"ws_isSet X -> sxb_ap lpd_valueE X = ll_value"
			(with-dummies (x) '(sylc (sxb_apFn lpnValueC) Lid (La1i lpnValueSet))))
		(theorem F lpnValueSets ((bound a set)) #"ws_isSet (sxb_ap lpd_valueE a)"
			'(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom lpnValueAt) (La1i lpnValueSet))))
		(theorem F pub lpd_valuesNil () #"lpd_values sx_Nil = mz" `(ax_mp sx_nilSet (ax_mp ,nil-set sxb_lstNil)))
		(theorem F pub lpd_valuesCons ((H L class)) #"sx_isNat H -> sx_isList sxt_Nat L -> lpd_values (sx_Cons H L) = sxd_cons ll_value (lpd_values L)"
			(lst-cons 'lpnValueAt '(La1i lpnValueSet) 'lpnValueSets '(Lsyl sx_isNat_el anl) 'sx_nilSet consK))
		(def F lpd_rest ((X class)) class #"sxd_cons ll_value (sxd_cons ll_env (sxd_cons ll_cont (lpd_values X)))")
		(def F lpd_block ((X class)) class
			#"pr (natv (sx_arg1 X)) (ws_if (sx_head X = sym_lbBody) (pr lpd_body (lpd_term (sx_arg2 X))) (pr (lpd_rest (sx_arg2 X)) (lpd_term (sx_arg3 X))))")
		(define (cons-c a b) `(sylc sxd_consEq ,a ,b))
		(define (rest-c p) (cons-c refl (cons-c refl (cons-c refl `(Lsyl sxb_spEq ,p)))))
		(define (cons-s a b) `(sylc sxd_consSet ,a ,b))
		(define body-set (cons-s (set-of 'll_env) (cons-s (set-of 'll_cont) '(La1i sx_nilSet))))
		(define rest-set (cons-s (set-of 'll_value) (cons-s (set-of 'll_env) (cons-s (set-of 'll_cont) '(La1i sxd_spSet)))))
		(define (body-c p) `(sylc xPairEq ,refl (Lsyl sxb_trEq ,p)))
		(define (rest-block-c p q) `(sylc xPairEq ,(rest-c p) (Lsyl sxb_trEq ,q)))
		(theorem F lpnBlockC ((X Y class)) #"X = Y -> lpd_block X = lpd_block Y"
			`(sylc xPairEq ,(ne 1) ,(ifq hx (body-c (aq 2 'Lid)) (rest-block-c (aq 2 'Lid) (aq 3 'Lid)))))
		(theorem F lpnBlockSet ((X class)) #"ws_isSet (lpd_block X)"
			(closed `(sylc sxd_prSet ,nat-set
				,(sets `(sylc sxd_prSet ,body-set (La1i sxd_trSet)) `(sylc sxd_prSet ,rest-set (La1i sxd_trSet))))))
		(theorem F pub lpd_blockBody ((N K class)) #"lpd_block (sx_lbBody N K) = pr (natv N) (pr lpd_body (lpd_term K))"
			(closed `(sylc xPairEq ,(nv 1) ,(sxd-case refl 'lbBody `((lbBody . ,(body-c (sxd-arg 2 refl)))) refl))))
		(theorem F pub lpd_blockRest ((N L K class)) #"lpd_block (sx_lbRest N L K) = pr (natv N) (pr (lpd_rest L) (lpd_term K))"
			(closed `(sylc xPairEq ,(nv 1) ,(sxd-case refl 'lbRest `((lbBody . ,refl)) (rest-block-c (sxd-arg 2 refl) (sxd-arg 3 refl))))))
		(def F lpd_blockE ((dummy x set)) class #"sxb_fn x (lpd_block x)")
		(def F lpd_addK ((dummy a d set)) class #"sxb_fn2 a d (lt_add d a)")
		(def F lpd_prog ((X class)) class #"sxb_lst sym_Nil lpd_blockE lpd_addK mz X")
		(theorem F lpnBlockAt ((X class)) #"ws_isSet X -> sxb_ap lpd_blockE X = lpd_block X"
			(with-dummies (x) '(sylc (sxb_apFn lpnBlockC) Lid (La1i lpnBlockSet))))
		(theorem F lpnBlockSets ((bound a set)) #"ws_isSet (sxb_ap lpd_blockE a)"
			'(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom lpnBlockAt) (La1i lpnBlockSet))))
		(theorem F lpnAddC ((A B C D class)) #"A = B -> C = D -> lt_add C A = lt_add D B" '(exp (Lsyl lnAddC (iand anr anl))))
		(theorem F lpnAddSets2 ((bound a d set)) #"ws_isSet (lt_add d a)" '(lnAddSet xSetS xSetS))
		(theorem F lpnAddSet ((A D class) (bound a d set)) #"ws_isSet A -> ws_isSet D -> ws_isSet (lt_add D A)"
			'(!! eex a (Lcom12 (!! eex d (Lcom12 (exp (sylc sxb_setEq (sylc lpnAddC anl anr) (La1i (!! lpnAddSets2 a d)))))))))
		(theorem F lpnAddAt ((A D class)) #"ws_isSet A -> ws_isSet D -> sxb_ap lpd_addK (ws_pr A D) = lt_add D A"
			(with-dummies (a d b c) '(exp (sxn_syl3 (sxb_apFn2 lpnAddC) anl anr (sylc lpnAddSet anl anr)))))
		(theorem F lpnAddSets ((bound a d set)) #"ws_isSet (sxb_ap lpd_addK (ws_pr a d))"
			'(ax_mp ws_setSet (sylc sxb_setEq (Lsyl Teqcom (sylc lpnAddAt Lid (La1i ws_setSet))) (La1i (!! lpnAddSets2 a d)))))
		(theorem F pub lpd_progNil () #"lpd_prog sx_Nil = mz" `(ax_mp sx_nilSet (ax_mp ,nil-set sxb_lstNil)))
		(theorem F pub lpd_progCons ((H L class))
			#"sx_isLBlock H -> sx_isList sxt_LBlock L -> lpd_prog (sx_Cons H L) = lt_add (lpd_prog L) (lpd_block H)"
			(lst-cons 'lpnBlockAt '(La1i lpnBlockSet) 'lpnBlockSets '(Lsyl sx_isLBlock_el anl) 'sx_nilSet '(lpnAddAt lpnAddSets lpnAddC)))))
