# A decoded node's slots `c_p4c_ins__at_cv_eq` against R3.1.3's `p4c_ins` in one theorem, over the node's kind and
# operand count; the element premises bundled per kind, quantified over the operands, counters and code values
(define-library (bootstrap sx-compiler bridge insn)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode nat eqs) sxn-case)
		(only (bootstrap sx-compiler bridge ty) sxc-arg)
		(prefix (only (bootstrap sx-compiler bridge ins) F) bootstrap/sx-compiler/bridge/ins:)
		(prefix (only (bootstrap sx-compiler bridge pred) F) bootstrap/sx-compiler/bridge/pred:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/insn"))
		(import-unit F bootstrap/sx-compiler/bridge/ins:F)
		(import-unit F bootstrap/sx-compiler/bridge/pred:F)
		(define (Ll l) (if (null? (cdr l)) (car l) `(Lsyl ,(car l) ,(Ll (cdr l)))))
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		(define (iota1 n) (let loop ((i n) (acc '())) (if (= i 0) acc (loop (- i 1) (cons i acc)))))
		(define (app thm . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,thm) ps))
		(define (appG pf . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) pf ps))
		(define (pj n i) (cond ((= n 1) 'Lid) ((= i n) 'anr) (else `(Lsyl ,(pj (- n 1) i) anl))))
		(define (base k) (if (= k 1) 'anl `(Lsyl anl ,(base (- k 1)))))
		(define (at k x) (if (= k 0) x `(Lsyl ,x ,(base k))))
		(define (exs k b) (if (= k 0) b `(exp ,(exs (- k 1) b))))
		(define (p a b) `(sylc ir_pairEq ,a ,b))
		(define (ps a b) `(sylc ir_pairIsSet ,a ,b))
		(define czS '(La1i ir_czIsSet))
		(define stS '(La1i ir_setIsSet))
		# the element bundles: an element of `Ty` decoded by `Ed` to `O`
		(def F sxbu_el ((Ty Ed S O class)) wff #"S e. Ty /\ sxb_ap Ed S = O")
		(def F sxbu_okX ((Ty Ed L X3 N U class)) wff
			#"sxbu_el Ty Ed (c_bk_eLd c_x_rax (c_p4c_xa X3 N U)) (bk_eLd x_rax (p4c_xa L (natv N) (sxb_idx U))) /\
          sxbu_el Ty Ed (c_bk_eLd c_x_rcx (c_p4c_xa X3 N U)) (bk_eLd x_rcx (p4c_xa L (natv N) (sxb_idx U))) /\
          sxbu_el Ty Ed (c_bk_eLd c_x_rdx (c_p4c_xa X3 N U)) (bk_eLd x_rdx (p4c_xa L (natv N) (sxb_idx U))) /\
          sxbu_el Ty Ed (c_bk_eLd c_x_rdi (c_p4c_xa X3 N U)) (bk_eLd x_rdi (p4c_xa L (natv N) (sxb_idx U)))")
		(def F sxbu_okH ((Ty Ed L D X2 X3 X7 U class)) wff
			#"sxbu_el Ty Ed (c_bk_eMovI c_x_rax (c_p4c_ta X3 X2 (c_bk_tix (c_p4_old X2) U)))
            (bk_eMovI x_rax (p4c_ta L D (bk_tix (p4_old D) (sxb_idx U)))) /\
          sxbu_el Ty Ed (c_bk_eMovI c_x_rax (c_p4c_ha X3 X2 (c_p4c_hix X2 U))) (bk_eMovI x_rax (p4c_ha L D (p4c_hix D (sxb_idx U)))) /\
          sx_isNat (c_p4c_direct X2 X7 U) /\
          sxbu_el Ty Ed (c_bk_eMovI c_x_rax (c_p4_hlen X2 (c_p4c_direct X2 X7 U)))
            (bk_eMovI x_rax (p4_hlen D (natv (c_p4c_direct X2 X7 U)))) /\
          sxbu_el Ty Ed (c_bk_eMovI c_x_rax (c_p4c_lim64 (c_p4_hlen X2 (c_p4c_direct X2 X7 U))))
            (bk_eMovI x_rax (p4_lim64 (p4_hlen D (natv (c_p4c_direct X2 X7 U)))))")
		(def F sxbu_okT ((Ty Ed L X3 S class)) wff
			#"sxbu_el Ty Ed (c_bk_eSt c_x_rax (c_p4c_ca X3 S)) (bk_eSt x_rax (p4c_ca L (natv S))) /\
          sxbu_el Ty Ed (c_bk_eSt c_x_rcx (c_p4c_ca X3 S)) (bk_eSt x_rcx (p4c_ca L (natv S))) /\
          sxbu_el Ty Ed (c_bk_eSt c_x_rdx (c_p4c_ca X3 S)) (bk_eSt x_rdx (p4c_ca L (natv S))) /\
          sxbu_el Ty Ed (c_bk_eLd c_x_rax (c_p4c_ca X3 S)) (bk_eLd x_rax (p4c_ca L (natv S))) /\
          sxbu_el Ty Ed (c_bk_eMovI c_x_rax S) (bk_eMovI x_rax (natv S))")
		(def F sxbu_okC ((Ty Ed L X1 G V class)) wff
			#"sxbu_el Ty Ed (c_bk_eMovI c_x_rax (c_p4c_cv__at_cv_eq X1 V)) (bk_eMovI x_rax (p4c_cv L (sxb_ap G V)))")
		(def F sxbu_okK ((Ty Ed L D J M X1 X2 X4 X5 class)) wff
			#"sxbu_el Ty Ed (c_bk_eMovI c_x_rax c_x_exitNr) (bk_eMovI x_rax x_exitNr) /\ sxbu_el Ty Ed c_bk_eSys bk_eSys /\
          sxbu_el Ty Ed (c_bk_eJrcxz (sx_B0 (sx_B0 (sx_B1 (sx_B1 (sx_B1 sx_Z)))))) (bk_eJrcxz (Tb0 (Tb0 (Tb1 (Tb1 u1))))) /\
          sxbu_el Ty Ed (c_bk_eMovI c_x_rcx (c_bk_addr (c_p4c_idx X1 X4 X5 (sx_B1 sx_Z) sx_Z))) (bk_eMovI x_rcx (bk_addr (p4c_idx L J M u1 mz))) /\
          sxbu_el Ty Ed c_bk_eJmp bk_eJmp /\
          sxbu_el Ty Ed (c_bk_eMovI c_x_rcx (c_bk_addr (c_p4c_idx X1 X4 (nat_inc X5) sx_Z sx_Z)))
            (bk_eMovI x_rcx (bk_addr (p4c_idx L J (ms M) mz mz))) /\
          sxbu_el Ty Ed (c_bk_eAdd c_x_rcx c_x_rax) (bk_eAdd x_rcx x_rax) /\ sxbu_el Ty Ed (c_bk_eSub c_x_rcx c_x_rax) (bk_eSub x_rcx x_rax) /\
          sxbu_el Ty Ed (c_bk_eSub c_x_rax c_x_rcx) (bk_eSub x_rax x_rcx) /\ sxbu_el Ty Ed (c_bk_eMovI c_x_rax (sx_B1 sx_Z)) (bk_eMovI x_rax u1) /\
          sxbu_el Ty Ed (c_bk_eJrcxz (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))) (bk_eJrcxz (Tb0 (Tb1 u4))) /\
          sxbu_el Ty Ed (c_bk_eMovI c_x_rax sx_Z) (bk_eMovI x_rax mz) /\ sxbu_el Ty Ed (c_bk_eShr c_bk_sh63) (bk_eShr bk_sh63) /\
          sxbu_el Ty Ed (c_bk_eMovR c_x_rcx c_x_rdx) (bk_eMovR x_rcx x_rdx) /\ sxbu_el Ty Ed (c_bk_eMovR c_x_rax c_x_rcx) (bk_eMovR x_rax x_rcx) /\
          sxbu_el Ty Ed (c_bk_eMovR c_x_rcx c_x_rax) (bk_eMovR x_rcx x_rax) /\ sxbu_el Ty Ed (c_bk_eMovR c_x_rax c_x_rdx) (bk_eMovR x_rax x_rdx) /\
          sxbu_el Ty Ed (c_bk_eShr (c_bk_dk (c_p4_old X2))) (bk_eShr (bk_dk (p4_old D))) /\
          sxbu_el Ty Ed (c_bk_eMovI c_x_rcx sx_Z) (bk_eMovI x_rcx mz) /\ sxbu_el Ty Ed c_bk_eLdx bk_eLdx /\ sxbu_el Ty Ed c_bk_eStx bk_eStx /\
          sxbu_el Ty Ed c_p4_eLoad8 p4_eLoad8 /\ sxbu_el Ty Ed c_p4_eStore8 p4_eStore8 /\ sxbu_el Ty Ed c_p4_eShl32 p4_eShl32 /\
          sxbu_el Ty Ed c_p4_eZx8 p4_eZx8 /\ sxbu_el Ty Ed (c_bk_eShr (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))) (bk_eShr u20) /\
          sxbu_el Ty Ed c_p4_eLoad64 p4_eLoad64 /\ sxbu_el Ty Ed c_p4_eStore64 p4_eStore64")
		(def F sxbu_dirU ((L D J M T X2 X7 U class)) wff #"sxbi_dir L D J M T (sxb_idx U) (natv (c_p4c_direct X2 X7 U))")
		(def F sxbu_okD ((L D J M T X2 X7 X class)) wff
			#"(sx_head X = sym_op -> sx_arg1 X = sx_fLoad8 \/ sx_arg1 X = sx_fLoad64 -> sxbu_dirU L D J M T X2 X7 (sx_arg1 (sx_arg2 X))) /\
          (sx_head X = sym_eff -> sx_arg1 X = sx_eStore8 \/ sx_arg1 X = sx_eStore64 -> sxbu_dirU L D J M T X2 X7 (sx_arg1 (sx_arg2 X)))")
		# the bundles at equal arguments
		(theorem F sxbu_elCg ((Ty Ed S O S2 O2 class)) #"S = S2 -> O = O2 -> (sxbu_el Ty Ed S O <-> sxbu_el Ty Ed S2 O2)"
			`(exp (aneqd (Lsyl ir_elCong anl) (Teqeqd (sylc sxb_apEq ,refl anl) anr))))
		(define (el se oe) `(sylc sxbu_elCg ,se ,oe))
		(theorem F sxbu_okXCg ((Ty Ed L X3 N U N2 U2 class))
			#"N = N2 -> U = U2 -> (sxbu_okX Ty Ed L X3 N U <-> sxbu_okX Ty Ed L X3 N2 U2)"
			(lets ((r (el `(sylc c_bk_eLdEq ,refl ,(app 'c_p4c_xaEq refl 'anl 'anr))
						'(Lsyl bkLc_k_bk_eLd_1 (mEqTrd (Lsyl sxbi_xaN (Lsyl natvEq anl)) (Lsyl sxbj_xaCg (Lsyl sxb_idxEq anr)))))))
				`(exp (aneqd (aneqd (aneqd ,r ,r) ,r) ,r))))
		(theorem F sxbu_okHCg ((Ty Ed L D X2 X3 X7 U U2 class)) #"U = U2 -> (sxbu_okH Ty Ed L D X2 X3 X7 U <-> sxbu_okH Ty Ed L D X2 X3 X7 U2)"
			(lets ((de (app 'c_p4c_directEq refl refl 'Lid))
					(ta (el `(sylc c_bk_eMovIEq ,refl ,(app 'c_p4c_taEq refl refl `(sylc c_bk_tixEq ,refl Lid)))
						'(Lsyl bkLc_k_bk_eMovI_1 (Lsyl sxbi_taCg (Lsyl bkLc_k_bk_tix_1 (Lsyl sxb_idxEq Lid))))))
					(ha (el `(sylc c_bk_eMovIEq ,refl ,(app 'c_p4c_haEq refl refl `(sylc c_p4c_hixEq ,refl Lid)))
						'(Lsyl bkLc_k_bk_eMovI_1 (Lsyl sxbi_haCg (Lsyl sxbi_hixCg (Lsyl sxb_idxEq Lid))))))
					(ce `(sylc c_p4_hlenEq ,refl ,de))
					(oe `(Lsyl p4_hlenCong (Lsyl natvEq ,de)))
					(hl (λ (c o) (el `(sylc c_bk_eMovIEq ,refl ,c) `(Lsyl bkLc_k_bk_eMovI_1 ,o)))))
				`(aneqd (aneqd (aneqd (aneqd ,ta ,ha) (Lsyl sx_indCong ,de)) ,(hl ce oe)) ,(hl `(Lsyl c_p4c_lim64Eq ,ce) `(Lsyl p4_lim64Cong ,oe)))))
		(theorem F sxbu_okTCg ((Ty Ed L X3 S S2 class)) #"S = S2 -> (sxbu_okT Ty Ed L X3 S <-> sxbu_okT Ty Ed L X3 S2)"
			(lets ((st (el `(sylc c_bk_eStEq ,refl (sylc c_p4c_caEq ,refl Lid)) '(Lsyl bkLc_k_bk_eSt_1 (Lsyl sxbj_caCg (Lsyl natvEq Lid)))))
					(ld (el `(sylc c_bk_eLdEq ,refl (sylc c_p4c_caEq ,refl Lid)) '(Lsyl bkLc_k_bk_eLd_1 (Lsyl sxbj_caCg (Lsyl natvEq Lid)))))
					(mv (el `(sylc c_bk_eMovIEq ,refl Lid) '(Lsyl bkLc_k_bk_eMovI_1 (Lsyl natvEq Lid)))))
				`(aneqd (aneqd (aneqd (aneqd ,st ,st) ,st) ,ld) ,mv)))
		(theorem F sxbu_okCCg ((Ty Ed L X1 G V V2 class)) #"V = V2 -> (sxbu_okC Ty Ed L X1 G V <-> sxbu_okC Ty Ed L X1 G V2)"
			(el `(sylc c_bk_eMovIEq ,refl (sylc c_p4c_cv__at_cv_eqEq ,refl Lid)) `(Lsyl bkLc_k_bk_eMovI_1 (Lsyl sxbi_cvCg (sylc sxb_apEq ,refl Lid)))))
		# the bundles at classes, from their quantified premises
		(theorem F sxbu_xI ((Ty Ed L X3 N U class) (bound n x set) (hX #"sx_isNat n -> x ec. sxt_c_Idx -> sxbu_okX Ty Ed L X3 n x"))
			#"sx_isNat N -> sx_isc_Idx U -> sxbu_okX Ty Ed L X3 N U"
			(lets ((g '(Lsyl anl anl)) (en '(Lsyl anr anl)))
				`(exp (!! opsUse n (Lsyl sx_indSet anl) (!! opsUse x (Lsyl sx_indSet (Lsyl anr anl))
					(mpbid (sylc sxbu_okXCg ,en anr)
						,(app 'hX `(mpbird (Lsyl sx_indCong ,en) (Lsyl anl ,g)) `(sylc sx_elEq anr (Lsyl sx_isc_Idx_el (Lsyl anr ,g))))))))))
		(theorem F sxbu_hI ((Ty Ed L D X2 X3 X7 U class) (bound x set) (hH #"x ec. sxt_c_Idx -> sxbu_okH Ty Ed L D X2 X3 X7 x"))
			#"sx_isc_Idx U -> sxbu_okH Ty Ed L D X2 X3 X7 U"
			`(!! opsUse x (Lsyl sx_indSet Lid) (mpbid (Lsyl sxbu_okHCg anr) ,(app 'hH '(sylc sx_elEq anr (Lsyl sx_isc_Idx_el anl))))))
		(theorem F sxbu_tI ((Ty Ed L X3 S class) (bound s set) (hT #"sx_isNat s -> sxbu_okT Ty Ed L X3 s"))
			#"sx_isNat S -> sxbu_okT Ty Ed L X3 S"
			`(!! opsUse s (Lsyl sx_indSet Lid) (mpbid (Lsyl sxbu_okTCg anr) ,(app 'hT '(mpbird (Lsyl sx_indCong anr) anl)))))
		(theorem F sxbu_cI ((Tt Ty Ed L X1 G V class) (bound g set) (hC #"g ec. Tt -> sxbu_okC Ty Ed L X1 G g"))
			#"ws_isSet V -> V e. Tt -> sxbu_okC Ty Ed L X1 G V"
			`(exp (!! opsUse g anl (mpbid (Lsyl sxbu_okCCg anr) ,(app 'hC '(sylc sx_elEq anr (Lsyl anr anl)))))))
		# no slots on either side
		(theorem F sxbu_ff ((G P wff) (Ed Y Q E class) (hY #"G -> Y = sx_Nil") (hP #"G -> ~ P"))
			#"G -> (bk_nth (sxb_irl Ed Y) Q E <-> P)"
			'(ibid (Lsyl absurd (mtbird (Lsyl sxb_nthEq (mEqTrd (Lsyl sxbl_irlEq hY) (La1i sxb_irlNil))) (La1i sxb_nthNil))) (Lsyl absurd hP)))
		# operand lists of 1 to 3 indices
		(theorem F sxbu_il1 ((U class)) #"sx_isc_Idx U -> sxb_il (sx_pair U sx_nil) = ir_l1 (sxb_idx U)"
			`(mEqTrd (sylc sxb_ilCons Lid (La1i sx_isc_IrList_nil)) ,(p refl '(La1i sxb_ilNil))))
		(define (ilc i l) `(sylc sx_isc_IrList_pair (Lsyl sx_isc_Idx_el ,i) ,l))
		(theorem F sxbu_il2 ((U W class)) #"sx_isc_Idx U -> sx_isc_Idx W -> sxb_il (sx_pair U (sx_pair W sx_nil)) = ir_l2 (sxb_idx U) (sxb_idx W)"
			`(exp (mEqTrd (sylc sxb_ilCons anl ,(ilc 'anr '(La1i sx_isc_IrList_nil))) ,(p refl '(Lsyl sxbu_il1 anr)))))
		(theorem F sxbu_il3 ((U W V class))
			#"sx_isc_Idx U -> sx_isc_Idx W -> sx_isc_Idx V -> sxb_il (sx_pair U (sx_pair W (sx_pair V sx_nil))) = ir_l3 (sxb_idx U) (sxb_idx W) (sxb_idx V)"
			(lets ((h (λ (i) (pj 3 i))))
				(exs 2 `(mEqTrd (sylc sxb_ilCons ,(h 1) ,(ilc (h 2) (ilc (h 3) '(La1i sx_isc_IrList_nil)))) ,(p refl `(sylc sxbu_il2 ,(h 2) ,(h 3)))))))
		# an IR list of the wrong length: `heads` the premises naming its first elements, `tail` its rest (`cz` or a
		# premise), against `ir_lN` of `n` sets
		(define (alls n b) (let loop ((vs (case n ((1) '(x)) ((2) '(x y)) (else '(x y z))))) (if (null? vs) b `(!! iald ,(car vs) ,(loop (cdr vs))))))
		(define (nlen k n heads tail)
			(lets ((hG (λ (i) (pj (+ k 1) i)))
					(g (λ (i) `(Lsyl ,(hG i) anl)))
					(m (length heads))
					(lset (λ (i) (let loop ((i i)) (if (= i m) (if (eq? tail 'cz) czS (g tail)) (ps (g (list-ref heads i)) (loop (+ i 1)))))))
					(rset (λ (i) (let loop ((i i)) (if (= i n) czS (ps stS (loop (+ i 1)))))))
					(d (min m n))
					(ed (let loop ((i 0) (e `(sylc ir_eqtr3 ,(g (+ k 1)) anr)))
						(if (= i d) e (loop (+ i 1) `(Lsyl anr ,(app 'ir_pairInjC (g (list-ref heads i)) (lset (+ i 1)) stS (rset (+ i 1)) e))))))
					(body (if (< m n)
						`(mtd (La1i (ax_mp ir_setIsSet ir_pairNeCz)) (exp ,(sym ed)))
						`(mtd (Lsyl ir_pairNeCz ,(hG (list-ref heads n))) (exp ,ed)))))
				(exs k (alls n body))))
		(theorem F sxbu_n1a ((A class) (bound x set)) #"A = cz -> sxbi_n1 A" (nlen 0 1 '() 'cz))
		(theorem F sxbu_n1b ((U W R A class) (bound x set))
			#"ir_isSet U -> ir_isSet W -> ir_isSet R -> A = ir_pair U (ir_pair W R) -> sxbi_n1 A" (nlen 3 1 '(1 2) 3))
		(theorem F sxbu_n2a ((A class) (bound x y set)) #"A = cz -> sxbi_n2 A" (nlen 0 2 '() 'cz))
		(theorem F sxbu_n2b ((U A class) (bound x y set)) #"ir_isSet U -> A = ir_pair U cz -> sxbi_n2 A" (nlen 1 2 '(1) 'cz))
		(theorem F sxbu_n2c ((U W V R A class) (bound x y set))
			#"ir_isSet U -> ir_isSet W -> ir_isSet V -> ir_isSet R -> A = ir_pair U (ir_pair W (ir_pair V R)) -> sxbi_n2 A" (nlen 4 2 '(1 2 3) 4))
		(theorem F sxbu_n3a ((A class) (bound x y z set)) #"A = cz -> sxbi_n3 A" (nlen 0 3 '() 'cz))
		(theorem F sxbu_n3b ((U A class) (bound x y z set)) #"ir_isSet U -> A = ir_pair U cz -> sxbi_n3 A" (nlen 1 3 '(1) 'cz))
		(theorem F sxbu_n3c ((U W A class) (bound x y z set))
			#"ir_isSet U -> ir_isSet W -> A = ir_pair U (ir_pair W cz) -> sxbi_n3 A" (nlen 2 3 '(1 2) 'cz))
		(theorem F sxbu_n3d ((U W V Y R A class) (bound x y z set))
			#"ir_isSet U -> ir_isSet W -> ir_isSet V -> ir_isSet Y -> ir_isSet R -> A = ir_pair U (ir_pair W (ir_pair V (ir_pair Y R))) -> sxbi_n3 A"
			(nlen 5 3 '(1 2 3 4) 5))
		# a typed index list is `nil` or a pair of its parts
		(def F local sxbu_ilV ((X class)) wff
			#"X = sx_nil \/ X = sx_pair (sx_arg1 X) (sx_arg2 X) /\ (sx_isc_Idx (sx_arg1 X) /\ sx_isc_IrList sxt_c_Idx (sx_arg2 X))")
		(define aq1 '(Lsyl ws_fstEq (Lsyl sx_argsEq Lid)))
		(define aq2 '(Lsyl ws_fstEq (Lsyl ws_sndEq (Lsyl sx_argsEq Lid))))
		(theorem F sxbu_ilVCg ((X Y class)) #"X = Y -> (sxbu_ilV X <-> sxbu_ilV Y)"
			`(oreqd Teqeq1 (aneqd (Teqeqd Lid (sylc sx_pair_eq ,aq1 ,aq2)) (aneqd (Lsyl sx_indCong ,aq1) (Lsyl sx_indCong ,aq2)))))
		(theorem F sxbu_ilInv ((X class)) #"sx_isc_IrList sxt_c_Idx X -> sxbu_ilV X"
			(lets ((ab '(!! sx_abI x v sxbu_ilVCg)) (a1e (sxc-arg 1 refl)) (a2e (sxc-arg 2 refl)))
				`(Lsyl (!! sx_abE x v sxbu_ilVCg) (!! sx_isc_IrListInd a b
					(ax_mp (ax_mp mEqId orl) (ax_mp sx_nil_set ,ab))
					(exp (exp (sylc ,ab (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_pair_set)))
						(Lsyl orr (iand ,(sym `(sylc sx_pair_eq ,a1e ,a2e))
							(iand (mpbird (Lsyl sx_indCong ,a1e) (Lsyl sx_isc_Idx_elE (Lsyl sx_elOf anll))) (mpbird (Lsyl sx_indCong ,a2e) anlr)))))))))))
		# split an index list `B` of a node needing `n` operands: the malformed lengths have no slots on either side, by
		# `h0 h1 ..` (`nil` after k pairs) and `hM` (n + 1 pairs) and `hO`; the well-formed by `hW`; at split depth `d`
		# the context is G, then the facts of the lists split
		(define (hd e) `(mEqTrd (Lsyl sx_headEq ,e) (La1i sx_headNode)))
		(define (fF d j) (at (- d j) 'anr))
		(define (fe d j) `(Lsyl anl ,(fF d j)))
		(define (fi d j) `(Lsyl anl (Lsyl anr ,(fF d j))))
		(define (fl d j) `(Lsyl anr (Lsyl anr ,(fF d j))))
		(define (ilP d j) `(mEqTrd (Lsyl sxb_ilEq ,(fe d j)) (sylc sxb_ilCons ,(fi d j) ,(fl d j))))
		(define (iS i) `(Lsyl sxb_idxSet ,i))
		(define (hn e a b) `(mtbird (Lsyl Teqeq1 ,(hd e)) (La1i ,(sx-sym-ne a b))))
		(define (disp n hcs hM nls nM)
			(let loop ((d 1))
				(lets ((v (if (= d 1) '(Lsyl sxbu_ilInv hB) `(Lsyl sxbu_ilInv ,(fl (- d 1) (- d 1)))))
						(k (- d 1))
						(heads (λ (d k) (map (λ (j) (hd (fe d j))) (iota1 k))))
						(sets (λ (d k) (map (λ (j) (iS (fi d j))) (iota1 k))))
						(ils (λ (d k last) (let build ((j 1)) (if (> j k) last `(mEqTrd ,(ilP d j) ,(p refl (build (+ j 1))))))))
						(nilc (if (= k n)
							(lets ((eb (let build ((j 1)) (if (> j k) (fF d d) `(mEqTrd ,(fe d j) (sylc sx_pair_eq ,refl ,(build (+ j 1))))))))
								(apply appG (cons `(Lsyl hW ,(base d)) (append (map (λ (j) (fi d j)) (iota1 k)) (list eb)))))
							`(sxbu_ff ,(apply app (cons (list-ref hcs k) (append (heads d k) (list (hn (fF d d) 'nil 'pair)))))
								,(appG `(Lsyl hO ,(base d))
									(apply app (cons (list-ref nls k)
										(append (sets d k) (list (ils d k `(mEqTrd (Lsyl sxb_ilEq ,(fF d d)) (La1i sxb_ilNil)))))))))))
						(pairc (if (= d (+ n 1))
							`(sxbu_ff ,(apply app (cons hM (append (heads d n) (list (hn (fe d d) 'pair 'nil)))))
								,(appG `(Lsyl hO ,(base d))
									(apply app (cons nM (append (sets d d) (list `(Lsyl sxb_ilSet ,(fl d d)) (ils d d `(La1i mEqId))))))))
							(loop (+ d 1)))))
					`(Lmpd ,v (eord (exp ,nilc) (exp ,pairc))))))
		(theorem F sxbu_d1 ((G P wff) (B Y Ed Q E class) (bound x set)
				(hB #"G -> sx_isc_IrList sxt_c_Idx B")
				(h0 #"~ sx_head B = sym_pair -> Y = sx_Nil")
				(hM #"sx_head B = sym_pair -> ~ sx_head (sx_arg2 B) = sym_nil -> Y = sx_Nil")
				(hO #"G -> sxbi_n1 (sxb_il B) -> ~ P")
				(hW #"G -> sx_isc_Idx (sx_arg1 B) -> B = sx_pair (sx_arg1 B) sx_nil -> (bk_nth (sxb_irl Ed Y) Q E <-> P)"))
			#"G -> (bk_nth (sxb_irl Ed Y) Q E <-> P)"
			(disp 1 '(h0) 'hM '((!! sxbu_n1a x)) '(!! sxbu_n1b x)))
		(theorem F sxbu_d2 ((G P wff) (B Y Ed Q E class) (bound x y set)
				(hB #"G -> sx_isc_IrList sxt_c_Idx B")
				(h0 #"~ sx_head B = sym_pair -> Y = sx_Nil")
				(h1 #"sx_head B = sym_pair -> ~ sx_head (sx_arg2 B) = sym_pair -> Y = sx_Nil")
				(hM #"sx_head B = sym_pair -> sx_head (sx_arg2 B) = sym_pair -> ~ sx_head (sx_arg2 (sx_arg2 B)) = sym_nil -> Y = sx_Nil")
				(hO #"G -> sxbi_n2 (sxb_il B) -> ~ P")
				(hW #"G -> sx_isc_Idx (sx_arg1 B) -> sx_isc_Idx (sx_arg1 (sx_arg2 B)) ->
            B = sx_pair (sx_arg1 B) (sx_pair (sx_arg1 (sx_arg2 B)) sx_nil) -> (bk_nth (sxb_irl Ed Y) Q E <-> P)"))
			#"G -> (bk_nth (sxb_irl Ed Y) Q E <-> P)"
			(disp 2 '(h0 h1) 'hM '((!! sxbu_n2a x y) (!! sxbu_n2b x y)) '(!! sxbu_n2c x y)))
		(theorem F sxbu_d3 ((G P wff) (B Y Ed Q E class) (bound x y z set)
				(hB #"G -> sx_isc_IrList sxt_c_Idx B")
				(h0 #"~ sx_head B = sym_pair -> Y = sx_Nil")
				(h1 #"sx_head B = sym_pair -> ~ sx_head (sx_arg2 B) = sym_pair -> Y = sx_Nil")
				(h2 #"sx_head B = sym_pair -> sx_head (sx_arg2 B) = sym_pair -> ~ sx_head (sx_arg2 (sx_arg2 B)) = sym_pair -> Y = sx_Nil")
				(hM #"sx_head B = sym_pair -> sx_head (sx_arg2 B) = sym_pair -> sx_head (sx_arg2 (sx_arg2 B)) = sym_pair ->
            ~ sx_head (sx_arg2 (sx_arg2 (sx_arg2 B))) = sym_nil -> Y = sx_Nil")
				(hO #"G -> sxbi_n3 (sxb_il B) -> ~ P")
				(hW #"G -> sx_isc_Idx (sx_arg1 B) -> sx_isc_Idx (sx_arg1 (sx_arg2 B)) -> sx_isc_Idx (sx_arg1 (sx_arg2 (sx_arg2 B))) ->
            B = sx_pair (sx_arg1 B) (sx_pair (sx_arg1 (sx_arg2 B)) (sx_pair (sx_arg1 (sx_arg2 (sx_arg2 B))) sx_nil)) ->
            (bk_nth (sxb_irl Ed Y) Q E <-> P)"))
			#"G -> (bk_nth (sxb_irl Ed Y) Q E <-> P)"
			(disp 3 '(h0 h1 h2) 'hM '((!! sxbu_n3a x y z) (!! sxbu_n3b x y z) (!! sxbu_n3c x y z)) '(!! sxbu_n3d x y z)))
		# the slots of the malformed nodes: `sx_Nil`
		(define (is X s) (list 'wceq (list 'sx_head X) (list s)))
		(define (bs j) (if (= j 1) 'B (list 'sx_arg2 (bs (- j 1)))))
		(define (pairs k) (map (λ (j) (is (bs j) 'sym_pair)) (iota1 k)))
		(define (nil-at k) (append (pairs k) (list (list 'wn (is (bs (+ k 1)) 'sym_pair)))))
		(define (more k) (append (pairs k) (list (list 'wn (is (bs (+ k 1)) 'sym_nil)))))
		(define (z name x hyps)
			(λ (env) (cons 'local (cdr (sxn-case env name 'c_p4c_ins__at_cv_eq (list 'X1 'X2 'X3 'X4 'X5 'X6 'X7 x) hyps '(sx_Nil) '() #t)))))
		(define (sy . parts) (string->symbol (apply string-append (map (λ (q) (if (symbol? q) (symbol->string q) q)) parts))))
		(define bin-ops '((Add (sx_fAdd64)) (Sub (sx_fSub64)) (Eq (sx_fEq64)) (Lt (sx_fLtU64)) (Get (sx_fGet V)) (L8 (sx_fLoad8))
			(L64 (sx_fLoad64))))
		(define un-ops '((Shr (sx_fShr32)) (Shl (sx_fShl32)) (Zx (sx_fZext8)) (Tr (sx_fTrunc8))))
		(generate F
			(λ (env m)
				(map (λ (c) (c env))
					(append
						(apply append (map (λ (o) (lets ((x `(sx_op ,(cadr o) B K)))
							(list (z (sy "sxbu_z" (car o) "0") x (nil-at 0)) (z (sy "sxbu_z" (car o) "1") x (nil-at 1)) (z (sy "sxbu_z" (car o) "M") x (more 2)))))
							bin-ops))
						(apply append (map (λ (o) (lets ((x `(sx_op ,(cadr o) B K)))
							(list (z (sy "sxbu_z" (car o) "0") x (nil-at 0)) (z (sy "sxbu_z" (car o) "M") x (more 1)))))
							un-ops))
						(lets ((x '(sx_eff F B K)))
							(list (z 'sxbu_zE0 x (nil-at 0)) (z 'sxbu_zE1 x (nil-at 1)) (z 'sxbu_zE2 x (nil-at 2)) (z 'sxbu_zEM x (more 3))))))))
		(define (ss . parts) (apply string-append (map (λ (q) (if (symbol? q) (symbol->string q) q)) parts)))
		(theorem F sxbu_dirUCg ((L D J M T X2 X7 U U2 class) (bound r set))
			#"U = U2 -> (sxbu_dirU L D J M T X2 X7 U <-> sxbu_dirU L D J M T X2 X7 U2)"
			`(!! aleqd r (bieqd (Lsyl (!! sxbi_dirX dh dk dn) (Lsyl sxb_idxEq Lid)) (Lsyl Teqeq2 (Lsyl natvEq ,(app 'c_p4c_directEq refl refl 'Lid))))))
		(theorem F sxbu_okDCg ((L D J M T X2 X7 X Y class)) #"X = Y -> (sxbu_okD L D J M T X2 X7 X <-> sxbu_okD L D J M T X2 X7 Y)"
			(lets ((f '(Lsyl Teqeq1 (Lsyl sxx_arg1Eq Lid)))
					(c `(imeqd (Lsyl Teqeq1 (Lsyl sx_headEq Lid))
					(imeqd (oreqd ,f ,f) (Lsyl (!! sxbu_dirUCg dr) (Lsyl sxx_arg1Eq (Lsyl sxx_arg2Eq Lid)))))))
				`(aneqd ,c ,c)))
		(theorem F sxbu_if6 ((X class)) #"sx_isNat (ws_if (sx_isNat X) X sx_Z)"
			'(cases (mpbird (Lsyl sx_indCong ws_ifT) Lid) (mpbird (Lsyl sx_indCong ws_ifF) (La1i sx_isNat_Z))))
		# a node's slots per kind: the antecedents of `Po`/`Pe` (op, eff) and `Pt` (any node)
		(define (Po F)
			(ss "sx_isNat X6 -> natv X6 = bk_en L J M T -> sxbu_okK Ty Ed L D J M X1 X2 X4 X5 -> sx_isc_IrList sxt_c_Idx B -> ir_isSet K0 -> ("
				F " = sx_fLoad8 \\/ " F " = sx_fLoad64 -> sxbu_dirU L D J M T X2 X7 (sx_arg1 B)) -> bk_node L J M T = ir_op (sxb_op G " F ") (sxb_il B) K0 -> "
				"(bk_nth (sxb_irl Ed (c_p4c_ins__at_cv_eq X1 X2 X3 X4 X5 X6 X7 (sx_op " F " B C))) Q E <-> p4c_ins L D J M T Q E)"))
		(define (Pe F)
			(ss "sx_isNat X6 -> natv X6 = bk_en L J M T -> sxbu_okK Ty Ed L D J M X1 X2 X4 X5 -> sx_isc_IrList sxt_c_Idx B -> ir_isSet K0 -> ("
				F " = sx_eStore8 \\/ " F " = sx_eStore64 -> sxbu_dirU L D J M T X2 X7 (sx_arg1 B)) -> bk_node L J M T = ir_eff (sxb_ef " F ") (sxb_il B) K0 -> "
				"(bk_nth (sxb_irl Ed (c_p4c_ins__at_cv_eq X1 X2 X3 X4 X5 X6 X7 (sx_eff " F " B C))) Q E <-> p4c_ins L D J M T Q E)"))
		(define (Pt X)
			(ss "ws_isSet X3 -> sx_isNat X6 -> natv X6 = bk_en L J M T -> sxbu_okK Ty Ed L D J M X1 X2 X4 X5 -> sxbu_okD L D J M T X2 X7 " X
				" -> bk_node L J M T = sxb_tm G " X " -> (bk_nth (sxb_irl Ed (c_p4c_ins__at_cv_eq X1 X2 X3 X4 X5 X6 X7 " X ")) Q E <-> p4c_ins L D J M T Q E)"))
		(define (nest f n x) (if (= n 0) x (list f (nest f (- n 1) x))))
		(define (nth-eqs es) `(Lsyl sxb_nthEq (Lsyl sxbl_irlEq ,(apply app (cons 'c_p4c_ins__at_cv_eqEq es)))))
		(define (nth-eq e) (nth-eqs (append (rep refl 7) (list e))))
		(theorem F sxbu_PoCg ((Ty Ed G L D J M T Q E X1 X2 X3 X4 X5 X6 X7 K0 B C X Y class)) (ss "X = Y -> (" (Po "X") " <-> " (Po "Y") ")")
			(nest 'imeq2d 5 `(imeqd (imeq1d (oreqd Teqeq1 Teqeq1))
				(imeqd (Lsyl Teqeq2 ,(p refl (p '(Lsyl sxb_opCg Lid) refl))) (bieq1d ,(nth-eq (app 'sx_op_eq 'Lid refl refl)))))))
		(theorem F sxbu_PeCg ((Ty Ed L D J M T Q E X1 X2 X3 X4 X5 X6 X7 K0 B C X Y class)) (ss "X = Y -> (" (Pe "X") " <-> " (Pe "Y") ")")
			(nest 'imeq2d 5 `(imeqd (imeq1d (oreqd Teqeq1 Teqeq1))
				(imeqd (Lsyl Teqeq2 ,(p refl (p '(Lsyl sxb_efCg Lid) refl))) (bieq1d ,(nth-eq (app 'sx_eff_eq 'Lid refl refl)))))))
		(theorem F sxbu_PtCg ((Ty Ed G L D J M T Q E X1 X2 X3 X4 X5 X6 X7 X Y class)) (ss "X = Y -> (" (Pt "X") " <-> " (Pt "Y") ")")
			(nest 'imeq2d 4 `(imeqd sxbu_okDCg (imeqd (Lsyl Teqeq2 sxb_trEq) (bieq1d ,(nth-eq 'Lid))))))
		# the callees' bound arguments: new dummies, but `a` of their `hE`/`hS`
		(define (bvn n a?) (map (λ (k) (if (and a? (= k 5)) 'a (sy "dv" (number->string k 10)))) (iota1 n)))
		(define (lf thm n . hs) (append (list '!! thm) (bvn n #t) hs))
		(define (lf0 thm n) (append (list '!! thm) (bvn n #f)))
		(define (mpl thm hs) (fold (λ (acc h) `(ax_mp ,h ,acc)) thm hs))
		(define (wrap n body) (cond ((= n 0) `(ax_mp ir_czIsSet ,body)) ((= n 1) body) (else `(exp ,(wrap (- n 1) body)))))
		(define (node h n) `(La1i ,(mpl (sy "sx_" h "_set") (rep 'ws_setSet n))))
		# an element's typing and decoding: `xa` an operand load (register, operand), `st`/`ld` a counter store or load,
		# `k` a bundle constant, `hl`/`hl64`/`ta`/`ha` a handle's length, 64-bit limit, table or heap, `mv` an immediate, `cv` a code value
		(define (elt nat en kk t)
			(lets ((pr (λ (e rw) (cons `(Lsyl anl ,e) (if rw `(mEqTrd (Lsyl anr ,e) ,rw) `(Lsyl anr ,e)))))
					(hI (λ (i) (app '(!! sxbu_hI u hH) i))))
				(case (car t)
					((xa) (pr `(Lsyl ,(pj 4 (cadr t)) ,(app '(!! sxbu_xI n u hX) nat (caddr t))) `(Lsyl bkLc_k_bk_eLd_1 (Lsyl sxbi_xaN ,en))))
					((st) (pr `(Lsyl ,(pj 5 (cadr t)) ,(app '(!! sxbu_tI s hT) nat)) `(Lsyl bkLc_k_bk_eSt_1 (Lsyl sxbj_caCg ,en))))
					((k) (pr `(Lsyl ,(pj 28 (cadr t)) ,kk) #f))
					((hl) (pr `(Lsyl ,(pj 5 4) ,(hI (cadr t))) #f))
					((hl64) (pr `(Lsyl ,(pj 5 5) ,(hI (cadr t))) #f))
					((ta) (pr `(Lsyl ,(pj 5 1) ,(hI (cadr t))) #f))
					((ha) (pr `(Lsyl ,(pj 5 2) ,(hI (cadr t))) #f))
					((mv) (pr `(Lsyl ,(pj 5 5) ,(app '(!! sxbu_tI s hT) (cadr t))) #f))
					(else (pr `(Lsyl hC ,(cadr t)) #f)))))
		(define (elts nat en kk toks) (lets ((ts (map (λ (t) (elt nat en kk t)) toks))) (append (map car ts) (map cdr ts))))
		(define (A7 j) (at (- 7 j) 'anr))
		(define (Cp n i) (at 7 (pj n i)))
		# a load or store node's handle, from its `dirU` antecedent at `F` itself, `or` its side
		(define (dir or L iU)
			`(iand (Lsyl ws_natSet (Lsyl natvNat (Lsyl ,(pj 5 3) ,(app '(!! sxbu_hI u hH) iU)))) (Lmpd (Lsyl ,or ,refl) ,(L (A7 6)))))
		# per `Op` rule: kind `nul` (operands unused), `un` or `bin` (split by `sxbu_d1`/`sxbu_d2`); `fset` the payload
		# sets at a lift, `toks` the elements at the operands' proofs, `ld` a load's side in `Po` or #f
		(define (op-case h n kind opq tag leaf lnb lhs mc mnb fset toks ld)
			(lets ((nd0 `(mEqTrd ,(A7 7) ,(p refl (p `(La1i ,opq) refl))))
					(id (λ (x) x))
					(hO (apply app (cons (lf0 mc mnb) (cons nd0 (append (map (λ (f) (f id)) fset) (list `(Lsyl sxb_ilSet ,(A7 4)) (A7 5)))))))
					(leafp (λ (L ile ops ts)
						(apply app (cons (apply lf (cons leaf (cons lnb lhs)))
							(cons `(mEqTrd ,(L (A7 7)) ,(p refl (p `(La1i ,opq) (p ile refl))))
								(append (map (λ (f) (f L)) fset) (map iS ops) (list (L (A7 5))) (if ld (list (dir ld L (car ops))) '())
									(elts (L (A7 1)) (L (A7 2)) (L (A7 3)) ts)))))))
					(body (case kind
						((nul)
							(apply app (cons (apply lf (cons leaf (cons lnb lhs)))
								(cons nd0 (append (map (λ (f) (f id)) fset) (list `(Lsyl sxb_ilSet ,(A7 4)) (A7 5)) (elts (A7 1) (A7 2) (A7 3) (toks)))))))
						((un)
							(lets ((L (λ (x) (at 2 x))) (iU (at 1 'anr)))
								`(!! sxbu_d1 dx ,(A7 4) ,(sy "sxbu_z" tag "0") ,(sy "sxbu_z" tag "M") ,hO
									,(exs 2 `(bitrd ,(nth-eq (app 'sx_op_eq refl 'anr refl))
										,(leafp L `(mEqTrd (Lsyl sxb_ilEq anr) (Lsyl sxbu_il1 ,iU)) (list iU) (toks iU)))))))
						(else
							(lets ((L (λ (x) (at 3 x))) (iU (at 2 'anr)) (iW (at 1 'anr)))
								`(!! sxbu_d2 dx dy ,(A7 4) ,(sy "sxbu_z" tag "0") ,(sy "sxbu_z" tag "1") ,(sy "sxbu_z" tag "M") ,hO
									,(exs 3 `(bitrd ,(nth-eq (app 'sx_op_eq refl 'anr refl))
										,(leafp L `(mEqTrd (Lsyl sxb_ilEq anr) (sylc sxbu_il2 ,iU ,iW)) (list iU iW) (toks iU iW))))))))))
				(wrap n `(sylc (!! sx_abI aw av sxbu_PoCg) ,(node h n) ,(exs 7 body)))))
		(define (tyS c) (λ (L) (L `(Lsyl sxb_tySet (Lsyl anl ,c)))))
		(define op-cases
			(list
				(list 'fEq64 0 'bin 'sxb_opEq64 "Eq" 'sxbi_opEq 22 '(hE) 'sxbi_mEqc 11 '()
					(λ (U W) `((xa 1 ,U) (xa 2 ,W) (k 9) (k 10) (k 11) (k 12) (st 1))) #f)
				(list 'fAdd64 0 'bin 'sxb_opAdd64 "Add" 'sxbi_opAdd 22 '(hE) 'sxbi_mAddc 11 '() (λ (U W) `((xa 1 ,U) (xa 2 ,W) (k 7) (st 1))) #f)
				(list 'fSub64 0 'bin 'sxb_opSub64 "Sub" 'sxbi_opSub 22 '(hE) 'sxbi_mSubc 11 '() (λ (U W) `((xa 1 ,U) (xa 2 ,W) (k 8) (st 1))) #f)
				(list 'fZext8 0 'un 'sxb_opZext8 "Zx" 'sxbi_opZext8 19 '(hE) 'sxbi_mZxc 10 '() (λ (U) `((xa 1 ,U) (k 25) (st 1))) #f)
				(list 'fLoad8 0 'bin 'sxb_opLoad8 "L8" 'sxbi_opLoad8 28 '(hE hS) 'sxbi_mL8c 12 '()
					(λ (U W) `((xa 2 ,W) (k 13) (k 3) (k 19) (k 5) (hl ,U) (k 9) (k 10) (xa 3 ,U) (k 22) (st 1))) 'orl)
				(list 'fLtU64 0 'bin 'sxb_opLtU64 "Lt" 'sxbi_opLtU 22 '(hE) 'sxbi_mLtc 11 '()
					(λ (U W) `((xa 2 ,U) (xa 1 ,W) (k 9) (k 13) (k 14) (k 15) (k 16) (k 11) (k 17) (st 3))) #f)
				(list 'fTrunc8 0 'un 'sxb_opTrunc8 "Tr" 'sxbi_opTrunc8 19 '(hE) 'sxbi_mTrc 10 '() (λ (U) `((xa 1 ,U) (k 25) (st 1))) #f)
				(list 'fShr32 0 'un 'sxb_opShr32 "Shr" 'sxbi_opShr 19 '(hE) 'sxbi_mShrc 10 '() (λ (U) `((xa 2 ,U) (k 26) (st 2))) #f)
				(list 'fShl32 0 'un 'sxb_opShl32 "Shl" 'sxbi_opShl 19 '(hE) 'sxbi_mShlc 10 '() (λ (U) `((xa 2 ,U) (k 24) (st 2))) #f)
				(list 'fLoad64 0 'bin 'sxb_opLoad64 "L64" 'sxbi_opLoad64 28 '(hE hS) 'sxbi_mL64c 12 '()
					(λ (U W) `((xa 2 ,W) (k 13) (k 3) (k 19) (k 5) (hl64 ,U) (k 9) (k 10) (xa 3 ,U) (k 27) (st 1))) 'orr)
				(list 'fConst1 1 'nul 'sxb_opConst1 #f 'sxbi_opConst1 19 '(hE) #f 0
					(list (λ (L) (L `(Lsyl ws_natSet (Lsyl natvNat ,(Cp 1 1)))))) (λ () `((mv ,(Cp 1 1)) (st 1))) #f)
				(list 'fConst64 1 'nul 'sxb_opConst64 #f 'sxbi_opConst64 19 '(hE) #f 0
					(list (λ (L) (L `(Lsyl ws_natSet (Lsyl natvNat ,(Cp 1 1)))))) (λ () `((mv ,(Cp 1 1)) (st 1))) #f)
				(list 'fGet 1 'bin 'sxb_opGet "Get" 'sxbi_opGet 29 '(hE hS) 'sxbi_mGetc 13 (list (tyS (Cp 1 1)))
					(λ (U W) `((xa 2 ,W) (k 18) (k 3) (k 19) (k 5) (xa 3 ,U) (k 20) (st 1))) #f)
				(list 'fAddr 2 'nul 'sxb_opAddr #f 'sxbi_opAddr 22 '(hE) #f 0
					(list (λ (L) (L `(Lsyl hG ,(Cp 2 1)))) (tyS `(Lsyl sxc_iltT ,(Cp 2 2))))
					(λ () `((cv ,(Cp 2 1)) (st 1))) #f)
				(list 'fMem 1 'nul 'sxb_opMem #f 'sxbi_opMem 19 '(hE) #f 0 (list (λ (L) (L (iS (Cp 1 1))))) (λ () `((ha ,(Cp 1 1)) (st 1))) #f)
				(list 'fTable 2 'nul 'sxb_opTable #f 'sxbi_opTable 22 '(hE) #f 0 (list (λ (L) (L (iS (Cp 2 1)))) (tyS (Cp 2 2)))
					(λ () `((ta ,(Cp 2 1)) (st 1))) #f)))
		(theorem F sxbu_op ((Tt Ty Ed G L D J M T Q E X1 X2 X3 X4 X5 X6 X7 K0 F B C class) (bound a n u s g set)
				(hE #"a ec. Ty -> ws_isSet (sxb_ap Ed a)") (hS #"a ec. Ty -> sx_sized a") (hG #"g ec. Tt -> ws_isSet (sxb_ap G g)")
				(hX #"sx_isNat n -> u ec. sxt_c_Idx -> sxbu_okX Ty Ed L X3 n u") (hH #"u ec. sxt_c_Idx -> sxbu_okH Ty Ed L D X2 X3 X7 u")
				(hT #"sx_isNat s -> sxbu_okT Ty Ed L X3 s") (hC #"g ec. Tt -> sxbu_okC Ty Ed L X1 G g"))
			(ss "sx_isc_Op Tt F -> " (Po "F"))
			`(Lsyl (!! sx_abE aw av sxbu_PoCg) (!! sx_isc_OpInd g ob ,@(map (λ (c) (apply op-case c)) op-cases))))
		# per `Eff` rule, split by `sxbu_d3`; `st` a store's rule, decoding, slots, side in `Pe`, bound and access, or #f
		(define (ef-case h n st)
			(lets ((st? (pair? st))
					(sp (λ (i) (list-ref st i)))
					(effp (if st? `(La1i ,(sp 0)) `(Lsyl sx_isc_Eff_eSet ,(Cp 1 1))))
					(hO (app (lf0 'sxbi_mEffc 11) (A7 7) `(Lsyl sxc_efS ,effp) `(Lsyl sxb_ilSet ,(A7 4)) (A7 5)))
					(L (λ (x) (at 4 x))) (iU (at 3 'anr)) (iW (at 2 'anr)) (iV (at 1 'anr))
					(ile `(mEqTrd (Lsyl sxb_ilEq anr) ,(app 'sxbu_il3 iU iW iV)))
					(ndl `(mEqTrd ,(L (A7 7)) ,(p refl (p (if st? `(La1i ,(sp 1)) '(La1i sxb_efSet)) (p ile refl)))))
					(sets (append (if st? '() (list ((tyS (Cp 1 1)) L))) (map iS (list iU iW iV)) (list (L (A7 5)))))
					(pre (list (if st? (dir (sp 3) L iU) '(La1i sx_headNode))))
					(toks (if st?
						`((xa 2 ,iW) (k 13) (k 3) (k 19) (k 5) (,(sp 4) ,iU) (k 9) (k 10) (xa 3 ,iU) (xa 1 ,iV) ,(sp 5))
						`((xa 2 ,iW) (k 18) (k 3) (k 19) (k 5) (xa 3 ,iU) (xa 1 ,iV) (k 21))))
					(lfp (apply app (cons (lf (if st? (sp 2) 'sxbi_effSet) 32 'hE 'hS)
						(cons ndl (append sets pre (elts (L (A7 1)) (L (A7 2)) (L (A7 3)) toks))))))
					(body `(!! sxbu_d3 dx dy dz ,(A7 4) sxbu_zE0 sxbu_zE1 sxbu_zE2 sxbu_zEM ,hO
						,(exs 4 `(bitrd ,(nth-eq (app 'sx_eff_eq refl 'anr refl)) ,lfp)))))
				(wrap n `(sylc (!! sx_abI aw av sxbu_PeCg) ,(node h n) ,(exs 7 body)))))
		(theorem F sxbu_ef ((Ty Ed L D J M T Q E X1 X2 X3 X4 X5 X6 X7 K0 F B C class) (bound a n u s set)
				(hE #"a ec. Ty -> ws_isSet (sxb_ap Ed a)") (hS #"a ec. Ty -> sx_sized a")
				(hX #"sx_isNat n -> u ec. sxt_c_Idx -> sxbu_okX Ty Ed L X3 n u") (hH #"u ec. sxt_c_Idx -> sxbu_okH Ty Ed L D X2 X3 X7 u")
				(hT #"sx_isNat s -> sxbu_okT Ty Ed L X3 s"))
			(ss "sx_isc_Eff F -> " (Pe "F"))
			`(Lsyl (!! sx_abE aw av sxbu_PeCg) (!! sx_isc_EffInd g
				,(ef-case 'eStore8 0 '(sx_isc_Eff_eStore8 sxb_efStore8 sxbi_effStore8 orl hl (k 23)))
				,(ef-case 'eStore64 0 '(sx_isc_Eff_eStore64 sxb_efStore64 sxbi_effStore64 orr hl64 (k 28))) ,(ef-case 'eSet 1 #f))))
		# per `Term` rule; a jump at the counter `X6` made a numeral whatever it is, for `sxbi_jmp`'s closed premises
		(define (B6 j) (at (- 6 j) 'anr))
		(define (Ct n i) (at 6 (pj n i)))
		(define (tm-case h n ar body) (wrap n `(sylc (!! sx_abI aw av sxbu_PtCg) ,(node h ar) ,(exs 6 body))))
		(define (dirT sel)
			`(exp (mpbid (Lsyl (!! sxbu_dirUCg dr) (Lsyl sxx_arg1Eq (La1i sx_arg2Node)))
				(Lmpd (mpbird (La1i (ax_mp sx_arg1Node (oreqd Teqeq1 Teqeq1))) anr) (Lmpd (La1i sx_headNode) (Lsyl ,sel ,(at 1 (B6 5))))))))
		(define tm-jmp
			(lets ((e6 `(Lsyl ws_ifT ,(B6 2)))
					(n6 '(La1i sxbu_if6))
					(xI '(!! sxbu_xI n u hX)) (tI '(!! sxbu_tI s hT))
					(ix '(Lsyl sx_isc_Idx_elE sx_elOf))
					(xc (λ (k) `(Lsyl ,(pj 4 k) ,(app xI n6 ix))))
					(na '(sylc nat_addTy (La1i sxbu_if6) Lid))
					(adv '(sylc sxa_addV (La1i sxbu_if6) Lid))
					(tc (λ (k s) `(Lsyl ,(pj 5 k) ,(app tI s))))
					(ip (Ct 2 1))
					(xp `(Lsyl ,(pj 4 2) ,(app xI n6 ip)))
					(kj `(Lsyl ,(pj 28 5) ,(B6 4)))
					(leaf (append (list '!! 'sxbi_jmp 'n 'u 's) (cdddr (bvn 54 #t))
						(list 'hE 'hS '(!! sxb_idxEs a) '(ax_mp sxt_c_IdxSized (!! sxx_inT dv4))
							`(Lsyl anl ,(xc 1))
							`(mEqTrd (Lsyl anr ,(xc 1)) (Lsyl bkLc_k_bk_eLd_1 (Lsyl sxbj_xaCg ,(sym `(Lsyl sxb_idxEAt ,ix)))))
							`(Lsyl anl ,(tc 1 na)) `(mEqTrd (Lsyl anr ,(tc 1 na)) (Lsyl bkLc_k_bk_eSt_1 (Lsyl sxbj_caCg ,adv)))
							`(Lsyl anl ,(tc 4 na)) `(mEqTrd (Lsyl anr ,(tc 4 na)) (Lsyl bkLc_k_bk_eLd_1 (Lsyl sxbj_caCg ,adv)))
							`(Lsyl anl ,(tc 1 'Lid)) `(Lsyl anr ,(tc 1 'Lid))))))
				`(bitrd ,(nth-eqs (list refl refl refl refl refl (sym e6) refl refl))
					,(app leaf `(mEqTrd ,(B6 6) ,(app 'sxb_tmJmp ip (Ct 2 2))) (iS ip) (B6 1) '(La1i (ax_mp sxbu_if6 sx_indSet)) (Ct 2 2)
						(sym `(mEqTrd (Lsyl natvEq ,e6) ,(B6 3))) `(Lsyl anl ,xp) `(Lsyl anl ,kj) `(Lsyl anr ,xp) `(Lsyl anr ,kj)))))
		# its own theorem: `sxbi_jmp`'s bound arguments fill mm0-c's 55 here
		(theorem F sxbu_tJmp ((Ty Ed G L D J M T Q E X1 X2 X3 X4 X5 X6 X7 U A class) (bound a n u s set)
				(hE #"a ec. Ty -> ws_isSet (sxb_ap Ed a)") (hS #"a ec. Ty -> sx_sized a")
				(hX #"sx_isNat n -> u ec. sxt_c_Idx -> sxbu_okX Ty Ed L X3 n u") (hH #"u ec. sxt_c_Idx -> sxbu_okH Ty Ed L D X2 X3 X7 u")
				(hT #"sx_isNat s -> sxbu_okT Ty Ed L X3 s"))
			(ss "sx_isc_Idx U -> sx_isc_IrList sxt_c_Idx A -> " (Pt "(sx_jmp U A)"))
			(exs 7 tm-jmp))
		(theorem F pub sxbu_ins ((Tt Ty Ed G L D J M T Q E X1 X2 X3 X4 X5 X6 X7 X class) (bound a n u s g set)
				(hE #"a ec. Ty -> ws_isSet (sxb_ap Ed a)") (hS #"a ec. Ty -> sx_sized a") (hG #"g ec. Tt -> ws_isSet (sxb_ap G g)")
				(hX #"sx_isNat n -> u ec. sxt_c_Idx -> sxbu_okX Ty Ed L X3 n u") (hH #"u ec. sxt_c_Idx -> sxbu_okH Ty Ed L D X2 X3 X7 u")
				(hT #"sx_isNat s -> sxbu_okT Ty Ed L X3 s") (hC #"g ec. Tt -> sxbu_okC Ty Ed L X1 G g"))
			(ss "sx_isc_Term Tt X -> " (Pt "X"))
			(lets ((ks (λ (c) `(Lsyl sxb_tmSet ,c))))
				`(Lsyl (!! sx_abE aw av sxbu_PtCg) (!! sx_isc_TermInd tp tq tr
					,(tm-case 'op 4 3
						(app '(!! sxbu_op a n u s g hE hS hG hX hH hT hC) (Ct 4 1) (B6 2) (B6 3) (B6 4) (Ct 4 2) (ks (Ct 4 3)) (dirT 'anl)
							`(mEqTrd ,(B6 6) ,(app 'sxb_tmOp (Ct 4 1) (Ct 4 2) (Ct 4 3) `(Lsyl (!! sxc_opSet g hG) ,(Ct 4 1))))))
					,(tm-case 'eff 4 3
						(app '(!! sxbu_ef a n u s hE hS hX hH hT) (Ct 4 1) (B6 2) (B6 3) (B6 4) (Ct 4 2) (ks (Ct 4 3)) (dirT 'anr)
							`(mEqTrd ,(B6 6) ,(app 'sxb_tmEff (Ct 4 1) (Ct 4 2) (Ct 4 3) `(Lsyl sxc_efS ,(Ct 4 1))))))
					,(tm-case 'br 5 3
						(apply app (cons (lf 'sxbi_br 13 'hE)
							(cons `(mEqTrd ,(B6 6) ,(app 'sxb_tmBr (Ct 5 1) (Ct 5 2) (Ct 5 4)))
								(cons (iS (Ct 5 1)) (cons (ks (Ct 5 2)) (cons (ks (Ct 5 4))
									(elts (B6 2) (B6 3) (B6 4) `((xa 2 ,(Ct 5 1)) (k 3) (k 4) (k 5) (k 6))))))))))
					,(wrap 2 `(sylc (!! sx_abI aw av sxbu_PtCg) ,(node 'jmp 2) (sylc (!! sxbu_tJmp a n u s hE hS hX hH hT) anl anr)))
					,(tm-case 'exit 1 1
						(apply app (cons (lf 'sxbi_exit 9 'hE)
							(cons `(mEqTrd ,(B6 6) ,(app 'sxb_tmExit (Ct 1 1))) (cons (iS (Ct 1 1))
								(elts (B6 2) (B6 3) (B6 4) `((xa 4 ,(Ct 1 1)) (k 1) (k 2))))))))))))))
