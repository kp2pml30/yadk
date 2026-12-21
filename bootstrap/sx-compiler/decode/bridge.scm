# Decoders of the old encodings and the 4 generic bridge theorems, each with 1 real backend def bridged
(define-library (bootstrap sx-compiler decode bridge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (bootstrap sx-compiler decode nth) F) bootstrap/sx-compiler/decode/nth:)
		(prefix (only (backend amd64 step defs) F) backend/amd64/step/defs:))
	(export F sxb-lit sxb-isnat sxb-natv sxb-num sxb-pnat sxb-ms sxb-unary)
	(begin
		(define F (unit "bootstrap/sx-compiler/decode/bridge"))
		(import-unit F bootstrap/sx-compiler/decode/nth:F)
		(import-unit F backend/amd64/step/defs:F)
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (L . l) (Ll l))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		# Nat literals: the SX value, `sx_isNat` of it, and `natv` of it as a `Tb0`/`Tb1` numeral (in any context)
		(define (sxb-lit n)
			(cond ((= n 0) "sx_Z")
				((odd? n) (string-append "sx_B1 (" (sxb-lit (quotient n 2)) ")"))
				(else (string-append "sx_B0 (" (sxb-lit (quotient n 2)) ")"))))
		(define (nz n) (if (odd? n) 'sxb_b1nz 'sxb_b0nz))
		(define (sxb-isnat n)
			(let ((h (quotient n 2)))
				(cond ((= n 0) 'sx_isNat_Z)
					((odd? n) `(ax_mp ,(sxb-isnat h) sx_isNat_B1))
					(else `(ax_mp ,(nz h) (ax_mp ,(sxb-isnat h) sx_isNat_B0))))))
		(define (sxb-natv n)
			(let ((h (quotient n 2)))
				(cond ((= n 0) '(La1i natv_Z))
					((odd? n) `(mEqTrd (La1i (ax_mp ,(sxb-isnat h) natv_B1)) (Lsyl Tb1eq ,(sxb-natv h))))
					(else `(mEqTrd (La1i (ax_mp ,(nz h) (ax_mp ,(sxb-isnat h) natv_B0))) (Lsyl Tb0eq ,(sxb-natv h)))))))
		(define (head-ne ne)
			`(ax_mp (sxn_necom ,ne) (con3 (mEqTrd (La1i (ax_mp sx_headNode Teqcom)) (mEqTrd (Lsyl sx_headEq Lid) (La1i sx_headNode))))))
		(theorem F pub sxb_b1nz ((X class)) #"~ sx_B1 X = sx_Z" (head-ne 'sym_Z_ne_B1))
		(theorem F pub sxb_b0nz ((X class)) #"~ sx_B0 X = sx_Z" (head-ne 'sym_Z_ne_B0))
		# Nat to its numeral, as a graph; lists of Nat to `ir_pair` chains ending in `cz`
		(def F sxb_natE ((dummy x set)) class #"sxb_fn x (natv x)")
		(def F sxb_irK ((dummy a d set)) class #"sxb_fn2 a d (ir_pair a d)")
		(def F sxb_irl ((Ed X class)) class #"sxb_lst sym_Nil Ed sxb_irK cz X")
		(def F sxb_natl ((X class)) class #"sxb_irl sxb_natE X")
		(theorem F pub sxb_natEAt ((X class)) #"sx_isNat X -> sxb_ap sxb_natE X = natv X"
			(with-dummies (x) '(sylc (sxb_apFn natvEq) sx_indSet (Lsyl ws_natSet natvNat))))
		(theorem F pub sxb_irKAt ((A D class)) #"ws_isSet A -> ws_isSet D -> sxb_ap sxb_irK (ws_pr A D) = ir_pair A D"
			(with-dummies (a d) '(exp @ sxn_syl3 (sxb_apFn2 (exp @ sylc ir_pairEq anl anr)) anl anr (sylc ir_pairIsSet anl anr))))
		(theorem F sxb_natEs ((bound a set)) #"a ec. sxt_Nat -> ws_isSet (sxb_ap sxb_natE a)"
			'(Lsyl (sylc sxb_setEq (Lsyl Teqcom sxb_natEAt) (Lsyl ws_natSet natvNat)) (bi1i (!! mBeta x (Lsyl sx_indCong (bi2i mSetEq))))))
		(theorem F sxb_irKs ((bound a d set)) #"ws_isSet (sxb_ap sxb_irK (ws_pr a d))"
			'(ax_mp ws_setSet @ sylc sxb_setEq (Lsyl Teqcom (sylc sxb_irKAt Lid (La1i ws_setSet)))
				(sylc ir_pairIsSet Lid (La1i ws_setSet))))
		(theorem F pub sxb_irlNil ((Ed class)) #"sxb_irl Ed sx_Nil = cz"
			'(ax_mp ir_czIsSet (ax_mp (ax_mp sym_Nil_nat ws_natSet) sxb_lstNil)))
		(theorem F pub sxb_irlCons ((T Ed H L class) (bound i y z b a c d set) (hE #"a ec. T -> ws_isSet (sxb_ap Ed a)"))
			#"H e. T -> sx_isList T L -> sxb_irl Ed (sx_Cons H L) = ir_pair (sxb_ap Ed H) (sxb_irl Ed L)"
			(lets ((lc '(!! sxb_lstCons i y z b a c d hE sxb_irKs ir_czIsSet))
					(setV '(Lsyl (!! sxb_spSet i y z b (!! sxbr_lT a c) (!! sxbr_lS a c d hE sxb_irKs) ir_czIsSet) anr)))
				`(exp ,(tr `(Lmpd anr (Lmpd anl (Lmpd (La1i sym_Cons_ne_Nil) (Lmpd (La1i (ax_mp sym_Cons_nat ws_natSet)) (La1i ,lc)))))
					`(sylc sxb_irKAt (Lsyl (sxb_apSet1T hE) anl) ,setV)))))
		(theorem F pub sxb_irlSet ((T Ed L class) (bound i y z b a c d set) (hE #"a ec. T -> ws_isSet (sxb_ap Ed a)"))
			#"sx_isList T L -> ws_isSet (sxb_irl Ed L)"
			'(!! sxb_spSet i y z b (!! sxbr_lT a c) (!! sxbr_lS a c d hE sxb_irKs) ir_czIsSet))
		# binary carries of `natv`, for the bridges of the SX Nat arithmetic
		(theorem F pub sxb_add00 ((A B class)) #"pNat A -> pNat B -> pAdd (Tb0 A) (Tb0 B) = Tb0 (pAdd A B)"
			'(exp @ Dadd4 anl anl anr anr))
		(theorem F pub sxb_addS1 ((A B class)) #"pNat A -> pNat B -> pAdd (ms A) B = ms (pAdd A B)"
			`(exp ,(tr '(Daddcom (Lsyl pSuccNat anl) anr) '(sylc pAddS anr anl) '(Lsyl Tsuceq (Daddcom anr anl)))))
		(define (n0 p) `(sylc pAddNat ,p ,p))
		(theorem F pub sxb_add01 ((A B class)) #"pNat A -> pNat B -> pAdd (Tb0 A) (Tb1 B) = Tb1 (pAdd A B)"
			`(exp @ mEqTrd (sylc pAddS ,(n0 'anl) ,(n0 'anr)) (Lsyl Tsuceq (sylc sxb_add00 anl anr))))
		(theorem F pub sxb_add10 ((A B class)) #"pNat A -> pNat B -> pAdd (Tb1 A) (Tb0 B) = Tb1 (pAdd A B)"
			`(exp @ mEqTrd (sylc sxb_addS1 ,(n0 'anl) ,(n0 'anr)) (Lsyl Tsuceq (sylc sxb_add00 anl anr))))
		(theorem F pub sxb_tb0S ((A class)) #"pNat A -> Tb0 (ms A) = ms (ms (Tb0 A))"
			`(mEqTrd (sylc pAddS (Lsyl pSuccNat Lid) Lid) (Lsyl Tsuceq (sylc sxb_addS1 Lid Lid))))
		(theorem F pub sxb_add11 ((A B class)) #"pNat A -> pNat B -> pAdd (Tb1 A) (Tb1 B) = Tb0 (ms (pAdd A B))"
			`(exp ,(tr `(sylc pAddS (Lsyl pSuccNat ,(n0 'anl)) ,(n0 'anr)) `(Lsyl Tsuceq (sylc sxb_addS1 ,(n0 'anl) ,(n0 'anr)))
				'(Lsyl Tsuceq (Lsyl Tsuceq (sylc sxb_add00 anl anr))) (sym '(Lsyl sxb_tb0S (sylc pAddNat anl anr))))))
		(theorem F pub sxb_u1 () #"u1 = ms mz" '(ax_mp (Tadd0 pZeroNat) Tsuceq))
		(theorem F pub sxb_u2 () #"u2 = ms u1" '(ax_mp tu1 (bkS_nadd1 Lid)))
		# numerals `NUM n` (as `natv` gives them, = `u1`, `u2`, `u4` ..) and `NUM n = ms (NUM (n - 1))`, for slots
		(define (sxb-num n)
			(cond ((= n 0) "mz") ((odd? n) (string-append "Tb1 (" (sxb-num (quotient n 2)) ")"))
				(else (string-append "Tb0 (" (sxb-num (quotient n 2)) ")"))))
		(define (sxb-pnat n)
			(cond ((= n 0) 'pZeroNat) ((odd? n) `(sxn_nat_b1 ,(sxb-pnat (quotient n 2))))
				(else `(sxn_nat_b0 ,(sxb-pnat (quotient n 2))))))
		(define (sxb-ms n)
			(let ((h (quotient n 2)))
				(cond ((= n 1) '(La1i sxb_u1)) ((odd? n) refl)
					(else `(mEqTrd (Lsyl Tb0eq ,(sxb-ms h)) (La1i (ax_mp ,(sxb-pnat (- h 1)) sxb_tb0S)))))))
		(define (sxb-unary n) (if (= n 0) refl `(mEqTrd ,(sxb-ms n) (Lsyl Tsuceq ,(sxb-unary (- n 1))))))
		(define (ms-str n) (if (= n 0) "mz" (string-append "ms (" (ms-str (- n 1)) ")")))
		(theorem F pub sxb_num15 () (string-append (sxb-num 15) " = " (ms-str 15)) `(ax_mp pZeroNat ,(sxb-unary 15)))
		(theorem F pub sxb_num12 () (string-append (sxb-num 12) " = " (ms-str 12)) `(ax_mp pZeroNat ,(sxb-unary 12)))
		(theorem F pub sxb_natlNil () #"sxb_natl sx_Nil = cz" 'sxb_irlNil)
		(theorem F pub sxb_natlCons ((H L class))
			#"sx_isNat H -> sx_isList sxt_Nat L -> sxb_natl (sx_Cons H L) = ir_pair (natv H) (sxb_natl L)"
			`(exp ,(tr '(sylc (!! sxb_irlCons i y z b a c d sxb_natEs) (Lsyl sx_isNat_el anl) anr) `(sylc ir_pairEq (Lsyl sxb_natEAt anl) ,refl))))
		# (b) slot graph: lookup in a cons chain is `J = 0 /\ Y = head` or a lookup in the tail
		(theorem F pub sxb_nthEqJ ((L J K Y class)) #"J = K -> (bk_nth L J Y <-> bk_nth L K Y)"
			'(!! exeqd l @ !! exeqd r @ !! exeqd x @ aneq1d @ aneq1d sxb_dropEqJ))
		(theorem F pub sxb_slot ((A R J Y class) (bound k set))
			#"ir_isSet A -> ir_isSet R -> (bk_nth (ir_pair A R) J Y <-> (J = mz /\ Y = A) \/ E. k (finiteNat k /\ (J = ms k /\ bk_nth R k Y)))"
			(lets ((nrk '(mpbid (sxn_syl3 sxb_nthS an3l anllr (Lsyl bNatCv (Lsyl anl anr))) (mpbid (Lsyl sxb_nthEqJ (Lsyl anr anr)) anlr)))
					(c0 '(exp @ Lsyl orl @ iand anr (mpbid (sylc sxb_nthZ an3l anllr) (mpbid (Lsyl sxb_nthEqJ anr) anlr))))
					(cs `(exp @ Lsyl orr @ Lmpd anr @ Lsyl (!! eximd k @ exp @ iand (Lsyl anl anr) @ iand (Lsyl anr anr) ,nrk) anl))
					(b0 '(exp @ mpbird (Lsyl sxb_nthEqJ (Lsyl anl anr)) (mpbird (sylc sxb_nthZ anll anlr) (Lsyl anr anr))))
					(bs '(Lcom12 @ !! eex k @ Lcom12 @ exp @ mpbird (Lsyl sxb_nthEqJ (Lsyl anl anrr))
						(mpbird (sxn_syl3 sxb_nthS anll anlr (Lsyl bNatCv (Lsyl anl anr))) (Lsyl anr anrr)))))
				`(exp @ ibid (exp @ Lmpd (Lsyl word_splitNat (Lsyl bkS_snthNat anr)) @ eord ,c0 ,cs) (eord ,b0 ,bs))))
		(theorem F pub sxb_slotLast ((A J Y class))
			#"ir_isSet A -> (bk_nth (ir_pair A cz) J Y <-> J = mz /\ Y = A)"
			'(bitrd (sylc (!! sxb_slot k) Lid (La1i ir_czIsSet))
				(ibid (eord (exp anr) (Lcom12 @ !! eex k @ Lcom12 @ exp @ sylc absurd (La1i sxb_nthNil) (Lsyl anr anrr))) (La1i orl))))
		# (a) index graph of a decoded list
		(def F sxb_ix ((L class) (dummy i b set)) class #"relationClass i b (bk_nth L i b)")
		# the slots of `p4c_ucode` as a lookup in a 3-element chain; `s k b`: set `k` of the context at path `b`
		(define (s k b)
			(case k
				((0) (L 'anll b)) ((1) (L 'anlr b)) ((2) (L 'anr b))
				((r1) `(sylc ir_pairIsSet ,(s 2 b) (La1i ir_czIsSet)))
				((r0) `(sylc ir_pairIsSet ,(s 1 b) ,(s 'r1 b)))))
		(theorem F pub sxb_p4cSlots ((F X Z Q E class))
			#"ir_isSet (bk_eLd (p4c_ureg F) X) -> ir_isSet (p4c_uop F) -> ir_isSet (bk_eSt (p4c_ureg F) Z) -> (bk_nth (ir_pair (bk_eLd (p4c_ureg F) X) (ir_pair (p4c_uop F) (ir_pair (bk_eSt (p4c_ureg F) Z) cz))) Q E <-> p4c_ucode F X Z Q E)"
			(lets ((q '(Lsyl anl anr)) (e '(Lsyl anr anr))
					(ms0 '(La1i (mpbi (ax_mp sxb_u1 bNatCong) tu1)))
					(u2 `(La1i (ax_mp sxb_u1 Tsuceq)))
					(d0 `(exp @ mpbird (Lsyl sxb_nthEqJ ,q) (mpbird (sylc sxb_nthZ ,(s 0 'anl) ,(s 'r0 'anl)) ,e)))
					(d1 `(exp @ mpbird (Lsyl sxb_nthEqJ ,(tr q '(La1i sxb_u1)))
						(mpbird (sxn_syl3 sxb_nthS ,(s 0 'anl) ,(s 'r0 'anl) (La1i pZeroNat)) (mpbird (sylc sxb_nthZ ,(s 1 'anl) ,(s 'r1 'anl)) ,e))))
					(d2 `(exp @ mpbird (Lsyl sxb_nthEqJ ,(tr q '(La1i sxb_u2) u2))
						(mpbird (sxn_syl3 sxb_nthS ,(s 0 'anl) ,(s 'r0 'anl) ,ms0)
							(mpbird (sxn_syl3 sxb_nthS ,(s 1 'anl) ,(s 'r1 'anl) (La1i pZeroNat))
								(mpbird (sylc sxb_nthZ ,(s 2 'anl) (La1i ir_czIsSet)) ,e)))))
					(qk '(Lsyl anl (Lsyl anrr anl)))
					(last `(mpbid (Lsyl sxb_slotLast ,(s 2 'an3l)) (Lsyl anr anrr)))
					(body2 `(Lsyl orr (iand ,(tr qk '(Lsyl Tsuceq (Lsyl anl anrr)) `(Lsyl Tsuceq (Lsyl Tsuceq (Lsyl anl ,last)))
							(sym (tr '(La1i sxb_u2) u2))) (Lsyl anr ,last))))
					(c1 `(exp @ Lsyl orl @ Lsyl orr @ iand ,(tr qk '(Lsyl Tsuceq (Lsyl anl anr)) '(La1i (ax_mp sxb_u1 Teqcom))) (Lsyl anr anr)))
					(bodyk `(Lmpd (mpbid (sylc (!! sxb_slot k2) ,(s 1 'anll) ,(s 'r1 'anll)) (Lsyl anr anrr)) @
						eord ,c1 (Lcom12 @ !! eex k2 @ Lcom12 @ exp ,body2)))
					(fwd `(exp @ Lmpd (mpbid (sylc (!! sxb_slot k) ,(s 0 'anl) ,(s 'r0 'anl)) anr) @
						eord (exp @ Lsyl orl @ Lsyl orl anr) (Lcom12 @ !! eex k @ Lcom12 @ exp ,bodyk))))
				`(exp @ exp @ ibid ,fwd (eord (eord ,d0 ,d1) ,d2))))
		(theorem F pub sxb_p4c ((F X Z Q E T Ed V0 V1 V2 class) (bound i y z b a c d set) (hE #"a ec. T -> ws_isSet (sxb_ap Ed a)"))
			#"V0 e. T -> V1 e. T -> V2 e. T -> sxb_ap Ed V0 = bk_eLd (p4c_ureg F) X -> sxb_ap Ed V1 = p4c_uop F -> sxb_ap Ed V2 = bk_eSt (p4c_ureg F) Z -> (bk_nth (sxb_irl Ed (sx_Cons V0 (sx_Cons V1 (sx_Cons V2 sx_Nil)))) Q E <-> p4c_ucode F X Z Q E)"
			(lets ((t '(an5l an4lr an3lr)) (e '(anllr anlr anr))
					(irlc '(!! sxb_irlCons i y z b a c d hE))
					(isl2 '(La1i sx_isList_Nil))
					(isl1 `(sylc sx_isList_Cons ,(list-ref t 2) ,isl2))
					(isl0 `(sylc sx_isList_Cons ,(list-ref t 1) ,isl1))
					(eq (tr `(sylc ,irlc ,(list-ref t 0) ,isl0)
						`(sylc ir_pairEq ,(list-ref e 0) ,(tr `(sylc ,irlc ,(list-ref t 1) ,isl1)
							`(sylc ir_pairEq ,(list-ref e 1) ,(tr `(sylc ,irlc ,(list-ref t 2) ,isl2)
								`(sylc ir_pairEq ,(list-ref e 2) (La1i sxb_irlNil))))))))
					(st (λ (k) `(sylc sxb_setEq ,(list-ref e k) (Lsyl (sxb_apSet1T hE) ,(list-ref t k))))))
				`(exp @ exp @ exp @ exp @ exp @ bitrd (Lsyl sxb_nthEq ,eq) (sxn_syl3 sxb_p4cSlots ,(st 0) ,(st 1) ,(st 2)))))
		# (c) `pThe` of a predicate is its witness when the witness is unique under `G`
		(theorem F pub sxb_theI ((bound n y set) (G wff) (P (wff n)) (Q (wff y)) (A class) (QA wff)
				(hs #"n =s y -> (P <-> Q)") (hA #"y = A -> (Q <-> QA)") (hu #"G -> finiteNat y -> Q -> y = A"))
			#"G -> pNat A -> QA -> pThe (pAb n P) = A"
			'(exp @ exp @ sylc (bkS_Tthe hs) anlr @ !! iald y @ exp @
				ibid (exp @ sxn_syl3 hu (Lsyl anll anll) (Lsyl anr anl) anr) (exp @ mpbird (Lsyl hA anr) (Lsyl anr anll))))
		(theorem F pub sxb_hiNat ((G class)) #"pNat (bk_hi G)"
			'(cases (mpbird (Lsyl bNatCong wr_iteT) (La1i pZeroNat)) (mpbird (Lsyl bNatCong wr_iteF) (La1i tu1))))
		(theorem F pub sxb_bkLo ((G V class) (bound l y set)) #"pNat V /\ pAdd (pMul u8 (bk_hi G)) V = G -> bk_lo G = V"
			(lets ((q '(Lsyl Teqeq1 (Lsyl Taddeq2 (bi2i mSetEq))))
					(hu `(exp @ exp @ Lmpd ,(tr 'anr (sym '(Lsyl anr anll)))
						(sxn_syl3 word_cancel (Lsyl bNatCv anlr) (Lsyl anl anll) (La1i (ax_mp sxb_hiNat (ax_mp tu8 pMulNat)))))))
				`(sxn_syl3 (!! sxb_theI l y ,q (Lsyl Teqeq1 Taddeq2) ,hu) Lid anl anr)))
		# (d) a sum by `foldVal` is the Nat recursion `A 0 = 0`, `A (y + 1) = A y + F at y`
		(define (sum-cong e) `(bitrd (Lsyl Teqeq1 ,e) (Lsyl Teqeq2 bkS_ucong)))
		(theorem F pub sxb_sum ((bound x y set) (A (class x)) (Ay As (class y)) (A0 AN F N class)
				(e0 #"x = mz -> A = A0") (ey #"x = y -> A = Ay") (es #"x = ms y -> A = As") (eN #"x = N -> A = AN")
				(h0 #"A0 = mz") (hs #"pNat y -> As = pAdd Ay (x_at F y)"))
			#"pNat N -> AN = bk_sum F N"
			`(interpInd ,(sum-cong 'e0) ,(sum-cong 'eN) ,(sum-cong 'ey) ,(sum-cong 'es)
				(ax_mp pZeroNat ,(tr '(La1i h0) '(La1i (ax_mp bkS_sumZero Teqcom))))
				(exp ,(tr '(Lsyl hs anl) '(Lsyl Taddeq1 anr) (sym '(Lsyl bkS_sumSucc anl))))))
		(theorem F pub sxb_bkNs ((bound x y set) (A (class x)) (Ay As (class y)) (A0 AN L J M N class)
				(e0 #"x = mz -> A = A0") (ey #"x = y -> A = Ay") (es #"x = ms y -> A = As") (eN #"x = N -> A = AN")
				(h0 #"A0 = mz") (hs #"pNat y -> As = pAdd Ay (x_at (bk_szG L J M) y)"))
			#"pNat N -> AN = bk_ns L J M N"
			'(sxb_sum e0 ey es eN h0 hs))
		# enums by head (Bool, Option, IR and WASM tags): `sxb_case S0 A B X` is `A` at head `S0`, else `B`; chain it
		(def F sxb_case ((S0 A B X class)) class #"ws_if (sx_head X = S0) A B")
		(theorem F pub sxb_caseT ((S0 A B Y class)) #"sxb_case S0 A B (sx_node S0 Y) = A" '(ax_mp sx_headNode ws_ifT))
		(theorem F pub sxb_caseF ((S S0 A B Y class)) #"~ S = S0 -> sxb_case S0 A B (sx_node S Y) = B"
			'(Lsyl ws_ifF (mtbird (La1i (ax_mp sx_headNode Teqeq1)) Lid)))
		(theorem F pub sxb_iteIf ((p wff) (A B class)) #"ws_if p A B = wr_ite p A B" 'mEqId)
		(def F sxb_opt ((E N X class)) class #"sxb_case sym_Some (sxb_ap E (sx_arg1 X)) N X")
		(theorem F pub sxb_optSome ((E N Y class)) #"sxb_opt E N (sx_Some Y) = sxb_ap E Y"
			`(ax_mp sx_Z_set ,(tr '(La1i sxb_caseT) `(sylc sxb_apEq ,refl (La1i sx_arg1Node)))))
		(theorem F pub sxb_optNone ((E N class)) #"sxb_opt E N sx_None = N" '(ax_mp (sxn_necom sym_Some_ne_None) sxb_caseF))
		# `A` where it is a set, else `mz`: a decoder's value with its sethood for free
		(def F sxb_sg ((A class)) class #"ws_if (ws_isSet A) A mz")
		(theorem F pub sxb_sgSet ((A class)) #"ws_isSet (sxb_sg A)"
			'(cases (sylc sxb_setEq (Lsyl Teqcom ws_ifT) Lid) (sylc sxb_setEq (Lsyl Teqcom ws_ifF) (La1i sx_nilSet))))
		(theorem F pub sxb_sgT ((A class)) #"ws_isSet A -> sxb_sg A = A" 'ws_ifT)
		(theorem F pub sxb_sgEq ((A B class)) #"A = B -> sxb_sg A = sxb_sg B"
			'(sxn_syl3 ws_ifEq (ibid sxb_setEq (Lsyl sxb_setEq Teqcom)) Lid (La1i mEqId)))))
