# Decoders of the old encodings and the 4 generic bridge theorems, each with 1 real backend def bridged
(define-library (SX bridge bridge)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX bridge nth) F) SX/bridge/nth:))
	(export F sxb-lit sxb-isnat sxb-natv)
	(begin
		(define F (unit "SX/bridge/bridge"))
		(import-unit F SX/bridge/nth:F)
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
		(theorem F pub sxb_natT ((X class)) #"sx_isNat X -> X e. sxt_Nat"
			'(!! opsUse u (Lsyl (!! sxb_setE u) sx_indSet) @ Lsyl (bi2i (!! df_clel u)) @ Lsyl (!! iex u) @
				iand anr (Lsyl (bi2i (!! mBeta x (Lsyl sx_indCong (bi2i mSetEq)))) (mpbird (Lsyl sx_indCong anr) anl))))
		# Nat to its numeral, as a graph; lists of Nat to `ir_pair` chains ending in `cz`
		(def F sxb_natE ((dummy x set)) class #"sxb_fn x (natv x)")
		(def F sxb_irK ((dummy a d set)) class #"sxb_fn2 a d (ir_pair a d)")
		(def F sxb_natl ((X class)) class #"sxb_lst sym_Nil sxb_natE sxb_irK cz X")
		(theorem F pub sxb_natEAt ((X class)) #"sx_isNat X -> sxb_ap sxb_natE X = natv X"
			(with-dummies (x) '(sylc (sxb_apFn natvEq) sx_indSet (Lsyl ws_natSet natvNat))))
		(theorem F pub sxb_irKAt ((A D class)) #"ws_isSet A -> ws_isSet D -> sxb_ap sxb_irK (ws_pr A D) = ir_pair A D"
			(with-dummies (a d) '(exp @ sxn_syl3 (sxb_apFn2 (exp @ sylc ir_pairEq anl anr)) anl anr (sylc ir_pairIsSet anl anr))))
		(theorem F sxb_natEs ((bound a set)) #"a ec. sxt_Nat -> ws_isSet (sxb_ap sxb_natE a)"
			'(Lsyl (sylc sxb_setEq (Lsyl Teqcom sxb_natEAt) (Lsyl ws_natSet natvNat)) (bi1i (!! mBeta x (Lsyl sx_indCong (bi2i mSetEq))))))
		(theorem F sxb_irKs ((bound a d set)) #"ws_isSet (sxb_ap sxb_irK (ws_pr a d))"
			'(ax_mp ws_setSet @ sylc sxb_setEq (Lsyl Teqcom (sylc sxb_irKAt Lid (La1i ws_setSet)))
				(sylc ir_pairIsSet Lid (La1i ws_setSet))))
		(theorem F pub sxb_natlNil () #"sxb_natl sx_Nil = cz"
			'(ax_mp ir_czIsSet (ax_mp (ax_mp sym_Nil_nat ws_natSet) sxb_lstNil)))
		(theorem F pub sxb_natlCons ((H L class))
			#"sx_isNat H -> sx_isList sxt_Nat L -> sxb_natl (sx_Cons H L) = ir_pair (natv H) (sxb_natl L)"
			(lets ((lc '(!! sxb_lstCons i y z b a c d sxb_natEs sxb_irKs ir_czIsSet))
					(setV '(Lsyl (!! sxb_spSet i y z b (!! sxbr_lT a c) (!! sxbr_lS a c d sxb_natEs sxb_irKs) ir_czIsSet) anr)))
				`(exp ,(tr `(Lmpd anr (Lmpd (Lsyl sxb_natT anl) (Lmpd (La1i sym_Cons_ne_Nil) (Lmpd (La1i (ax_mp sym_Cons_nat ws_natSet)) (La1i ,lc)))))
					`(sylc sxb_apEq ,refl (sylc ws_prEq (Lsyl sxb_natEAt anl) ,refl))
					`(sylc sxb_irKAt (Lsyl ws_natSet (Lsyl natvNat anl)) ,setV)))))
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
		(def F c_x_movRax () class (sxb-lit 184))
		(def F c_bk_T0 () class #"sx_Cons c_x_movRax sx_Nil")
		(theorem F pub sxb_bkT0 () #"sxb_ix (sxb_natl c_bk_T0) = bk_T0"
			(lets ((nv (sxb-natv 184))
					(d (tr `(La1i (ax_mp sx_isList_Nil (ax_mp ,(sxb-isnat 184) sxb_natlCons)))
						`(sylc ir_pairEq ,nv (La1i sxb_natlNil))))
					(sa `(sylc sxb_setEq ,nv (La1i (ax_mp (ax_mp ,(sxb-isnat 184) natvNat) ws_natSet)))))
				`(ax_mp sx_isNat_Z @ !! wrCode_relCong i t @ bitrd (Lsyl sxb_nthEq ,d) (Lsyl sxb_slotLast ,sa))))))
