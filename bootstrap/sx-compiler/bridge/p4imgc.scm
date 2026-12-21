# `sxc_p4_image` at the compiler's slots `p4c_E` and cells `p4c_DV`: the slots by a decoder Ed of 10-octet lists, the
# cells by `p4cS_fdvAt`, `p4_parts` from `p4c_ok` by `p4cI_layout`
(define-library (bootstrap sx-compiler bridge p4imgc)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(only (bootstrap sx-compiler decode nat lsum) lst-all tsub len-nil)
		(only (bootstrap sx-compiler decode nat arith) pr-E)
		(only (bootstrap sx-compiler decode bytes) sxb-proj sxb-exps)
		(prefix (only (bootstrap sx-compiler bridge p4img) F) bootstrap/sx-compiler/bridge/p4img:)
		(prefix (only (backend amd64 step image) F) backend/amd64/step/image:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/p4imgc"))
		(import-unit F bootstrap/sx-compiler/bridge/p4img:F)
		(import-unit F backend/amd64/step/image:F)
		(define refl '(La1i mEqId))
		(define ws-x '(La1i ws_setSet))
		(define (set-of p) `(Lsyl sx_indSet ,p))
		(define (appl th ps) (fold (λ (acc p) (list 'Lmpd p acc)) (list 'sylc th (car ps) (cadr ps)) (cddr ps)))
		(define nat-all '(La1i sxt_NatSized))
		(define lst-sz '(La1i (ax_mp sxt_NatSized sxt_ListSized)))
		(define nil-lst '(La1i (ax_mp sx_isList_Nil sx_isList_el)))
		(define z-nat '(La1i (ax_mp sx_isNat_Z sx_isNat_el)))
		(define (g p) `(Lsyl ,p anl))
		# a padded take at the list's own length is the list
		(define (ti-psi) '(wi (wceq (natv (list_len (ws_fst (cv p)))) (natv (ws_snd (cv p))))
			(wceq (list_take_pad (ws_fst (cv p)) (ws_snd (cv p)) (sx_Z)) (ws_fst (cv p)))))
		(theorem F sxpc_takeId ((S N class))
			#"sx_isList sxt_Nat S -> sx_isNat N -> natv (list_len S) = natv N -> list_take_pad S N sx_Z = S"
			(lets ((head-z '(mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode)))
					(nil-z (lets ((ny (an 'l 'l)))
						(mp* 'sxbx_ltpZ '(La1i sx_Nil_set) (set-of ny) '(La1i sx_Z_set) '(La1i sxbl_sizedNil) head-z)))
					(nil-s (lets ((ny (an 'l 'l)) (e (an 'l 'r))
							(eq (tr `(sylc sxa_predV ,ny anr) (sym e) len-nil)))
						`(sylc absurd (Lsyl pPeano1 (Lsyl natvNat (Lsyl nat_predTy ,ny))) ,eq)))
					(xT (an 'l 'l 'l 'l 'l)) (lL (an 'l 'l 'l 'l 'r)) (ihp (an 'l 'l 'l 'r)) (ny (an 'l 'l 'r)) (e (an 'l 'r))
					(xN `(Lsyl (!! sxb_natTE x) ,xT)) (zx `(Lsyl sx_natSized ,xN)) (zl `(sylc sx_isListSized ,nat-all ,lL))
					(czs (mp* 'sxbl_sizedCons ws-x ws-x zx zl))
					(nl `(sylc list_lenTy ,lL ,nat-all))
					(lenC (tr `(Lsyl natvEq ,(mp* 'sxa_lenC ws-x ws-x czs)) `(Lsyl sxa_incV ,nl)))
					(cons-z `(sylc absurd (Lsyl pPeano1 (Lsyl natvNat ,nl)) ,(tr (sym lenC) e '(Lsyl natvEq anr) '(La1i natv_Z))))
					(cons-s (lets ((npy `(Lsyl nat_predTy ,ny))
							(ms-eq (tr (sym lenC) e (sym `(sylc sxa_predV ,ny anr))))
							(eqp `(mpbid (sylc pPeano2 (Lsyl natvNat ,nl) (Lsyl natvNat ,npy)) ,ms-eq))
							(ihv `(Lmpd ,eqp ,(pr-E (ti-psi) `(sylc sxa_allAt ,ihp ,npy)))))
						(tr (mp* 'sxbx_ltpCons ws-x ws-x '(La1i sx_Z_set) zx zl ny `(sylc sxa_nzHead ,ny anr))
							`(sylc sx_Cons_eq ,refl ,ihv)))))
				(tsub (lst-all (ti-psi) '(sxt_Nat) `(exp @ casesd (exp ,nil-z) (exp ,nil-s)) `(exp @ casesd (exp ,cons-z) (exp ,cons-s)))
					(list (cons 'hT '(Lsyl sx_natSized (!! sxb_natTE x)))))))
		# element K of an Ed-decoded list of slots, below its length
		(define (ni-psi) '(wi (paLT (natv (ws_snd (cv p))) (natv (list_len (ws_fst (cv p)))))
			(bk_nth (sxb_irl Ed (ws_fst (cv p))) (natv (ws_snd (cv p))) (sxb_ap Ed (list_nth_or (ws_fst (cv p)) (ws_snd (cv p)) (sx_Nil))))))
		(theorem F bk_nthEq ((L M J K Y Z class)) #"L = M -> J = K -> Y = Z -> (bk_nth L J Y <-> bk_nth M K Z)"
			'(exp @ exp @ bitrd (Lsyl sxb_nthEq (Lsyl anl anl)) @ bitrd (Lsyl sxb_nthEqJ (Lsyl anr anl)) @ Lsyl sxb_nthEqY anr))
		(theorem F sxb_irlEq ((Ed C D class)) #"Ed = Ed -> C = D -> sxb_irl Ed C = sxb_irl Ed D" '(La1i sxb_spEq))
		(define el-lst '(sylc sx_isListSized (La1i sxt_NatSized) (Lsyl sx_isList_elE sx_elOf)))
		# Ed's set premise at another variable
		(theorem F sxpc_hx ((Ed class) (bound a x set) (hE #"a ec. sxt_List sxt_Nat -> ws_isSet (sxb_ap Ed a)"))
			#"x ec. sxt_List sxt_Nat -> ws_isSet (sxb_ap Ed x)"
			(lets ((aT `(sylc ax_8b (Lsyl eqcom ,(an 'l 'l)) anr))
					(eqA `(sylc sxb_apEq ,refl (Lsyl (bi2i mSetEq) ,(an 'l 'l))))
					(body `(mpbid (!! exeqd b (Teqeqd ,refl ,eqA)) (Lmpd ,aT ,(an 'l 'r)))))
				`(ax_mp (!! ax_gen a hE) (! get a x _ _ (exp (exp ,body))))))
		(theorem F sxpc_nthIrl ((Ed X K class) (bound a x set) (hE #"a ec. sxt_List sxt_Nat -> ws_isSet (sxb_ap Ed a)"))
			#"sx_isList (sxt_List sxt_Nat) X -> sx_isNat K -> paLT (natv K) (natv (list_len X)) -> bk_nth (sxb_irl Ed X) (natv K) (sxb_ap Ed (list_nth_or X K sx_Nil))"
			(lets ((psi (ni-psi))
					(xT (an 'l 'l 'l 'l 'l)) (lL (an 'l 'l 'l 'l 'r)) (ihp (an 'l 'l 'l 'r)) (ny (an 'l 'l 'r)) (lt (an 'l 'r))
					(zx `(Lsyl ,el-lst ,xT)) (zl `(sylc sx_isListSized ,lst-sz ,lL))
					(czs (mp* 'sxbl_sizedCons ws-x ws-x zx zl))
					(irlC (mp* '(!! sxb_irlCons i2 y2 z2 b2 a c2 d2 hE) `(Lsyl sx_elOf ,xT) lL))
					(isA `(Lsyl (!! sxpc_hx a x hE) ,xT)) (isR (mp* '(!! sxb_irlSet i2 y2 z2 b2 a c2 d2 hE) lL))
					(nt0 (tr `(Lmpd ,refl (sylc list_nth_orEq ,refl anr)) (mp* 'sxa_nthZ ws-x ws-x czs '(La1i sx_Nil_set))))
					(zb `(mpbird (bitrd (Lsyl sxb_nthEq ,irlC) (bitrd (Lsyl sxb_nthEqJ ,(tr '(Lsyl natvEq anr) '(La1i natv_Z))) (sylc sxb_nthZ ,isA ,isR)))
						(sylc sxb_apEq ,refl ,nt0)))
					(npy `(Lsyl nat_predTy ,ny)) (hz `(sylc sxa_nzHead ,ny anr))
					(nl `(sylc list_lenTy ,lL ,lst-sz))
					(ltp (mp* 'sxa_ltCons ny 'anr nl `(mpbid (Lsyl ordLtCongR (Lsyl natvEq ,(mp* 'sxa_lenC ws-x ws-x czs))) ,lt)))
					(ihv `(Lmpd ,ltp ,(pr-E psi `(sylc sxa_allAt ,ihp ,npy))))
					(nt (mp* 'sxa_nthS ws-x ws-x czs '(La1i sx_Nil_set) ny hz))
					(nb `(mpbird (bitrd (Lsyl sxb_nthEq ,irlC) (bitrd (Lsyl sxb_nthEqJ ,(sym `(sylc sxa_predV ,ny anr)))
							(bitrd (sxn_syl3 sxb_nthS ,isA ,isR (Lsyl natvNat ,npy)) (Lsyl sxb_nthEqY (sylc sxb_apEq ,refl ,nt)))))
						,ihv)))
				(tsub (lst-all psi '(sxt_List (sxt_Nat)) '(Lsyl absurd (Lsyl sxa_nilLt Lid)) `(exp @ casesd (exp ,zb) (exp ,nb)))
					(list (cons 'hT el-lst)))))
		(theorem F sxpc_atIs ((L N X class)) #"bk_nth L N X -> bk_at L N = X"
			'(!! eex l1 @ !! eex r1 @ !! eex x1 @ mEqTrd
				(Lsyl bkS_nthAt (Lmpd anr (Lmpd (La1i mEqId) (Lsyl bkS_LnthI anll)))) anlr))
		# the hypotheses' quantifiers, hidden
		(def F local sxpc_edH ((Ed class) (dummy a set)) wff #"A. a (a ec. sxt_List sxt_Nat -> sxb_ap Ed a = sxb_bytes a)")
		(def F local sxpc_slotH ((L D Ed X class) (dummy k set)) wff
			#"A. k (word_below (p4c_total L) k -> x_at (p4c_E L D) k = bk_at (sxb_irl Ed X) k)")
		(theorem F sxpc_ed ((Ed S class)) #"sxpc_edH Ed -> S e. sxt_List sxt_Nat -> sxb_ap Ed S = sxb_bytes S"
			(lets ((aS (an 'r 'l)) (inner (tr (sym `(sylc sxb_apEq ,refl ,aS)) `(Lmpd ,(an 'r 'r) (Lsyl eal ,(an 'l 'l))) `(Lsyl sxb_bytesEq ,aS))))
				`(exp (Lmpd Lid (Lmpd anr (La1i (!! eex a (expcom ,inner))))))))
		(theorem F sxpc_slots ((L D Ed X class) (bound k a set) (hE #"a ec. sxt_List sxt_Nat -> ws_isSet (sxb_ap Ed a)"))
			#"sx_isList (sxt_List sxt_Nat) X -> natv (list_len X) = p4c_total L -> sxpc_edH Ed -> sxpc_slotH L D Ed X -> r34w_slotsOk (p4c_E L D) (p4c_total L) -> A. k (sx_isNat k -> paLT (natv k) (natv (list_len X)) -> x_at (p4c_E L D) (natv k) = sxb_bytes (c_bk_slot (list_nth_or X k sx_Nil)))"
			(lets (# under ((G /\ nk) /\ lt) /\ j = natv k, G the five premises
					(xL (an 'l 'l 'l 'l 'l 'l 'l)) (len (an 'l 'l 'l 'l 'l 'l 'r)) (ed (an 'l 'l 'l 'l 'l 'r)) (sl (an 'l 'l 'l 'l 'r)) (sok (an 'l 'l 'l 'r))
					(nk (an 'l 'l 'r)) (lt (an 'l 'r)) (jk 'anr)
					(mS (mp* 'list_nth_orTy xL nk nil-lst lst-sz)) (sT `(Lsyl sx_isList_elE ,mS))
					(wj `(iand (Lsyl sxb_natFin (mpbird (Lsyl bNatCong ,jk) (Lsyl natvNat ,nk)))
						(mpbird (Lsyl word_ltCongL ,jk) (mpbid (Lsyl ordLtCongR ,len) ,lt))))
					(e1 `(Lmpd ,wj (Lsyl eal ,sl)))
					(e2 `(Lsyl sxpc_atIs (mpbird (Lsyl sxb_nthEqJ ,jk) ,(mp* '(!! sxpc_nthIrl a x2 hE) xL nk lt))))
					(e3 `(sylc sxpc_ed ,ed ,mS))
					(xs (tr e1 e2 e3))
					(bs `(mpbid (Lsyl wrCode_seqCongL ,xs) (Lmpd ,wj (Lsyl eal ,sok))))
					(lenS (tr (sym `(Lsyl sxa_bytesLenV ,sT)) `(Lsyl ws_lenOf (Lsyl (bi1i seq_bytes) ,bs)) '(La1i (ax_mp sxc_bk_ten Teqcom))))
					(tid (mp* 'sxpc_takeId sT '(La1i c_x_lenMovTy) lenS))
					(body (tr `(Lsyl x_atCong (Lsyl Teqcom ,jk)) xs (sym `(Lsyl sxb_bytesEq ,tid))))
					(pk `(Lsyl ws_natSet (Lsyl natvNat ,(an 'l 'r))))
					(fin `(Lmpd Lid (Lmpd ,pk (La1i (!! eex j (expcom ,body)))))))
				`(exp @ exp @ exp @ exp @ !! iald k @ exp @ exp ,fin)))
		# the cells: `p4cS_fdvAt` at each k
		(theorem F sxpc_cells ((L D X class) (bound k c set))
			#"sx_isList sxt_Nat X -> A. k (sx_isNat k -> paLT (natv k) (natv (list_len X)) -> A. c (p4c_dcell L D (natv k) c <-> c = natv (list_nth_or X k sx_Z))) -> A. k (sx_isNat k -> paLT (natv k) (natv (list_len X)) -> x_at (p4c_DV L D) (natv k) = natv (list_nth_or X k sx_Z))"
			(lets ((xL (an 'l 'l 'l)) (pr (an 'l 'l 'r)) (nk (an 'l 'r)) (lt 'anr)
					(nT `(Lsyl sx_isNat_elE ,(mp* 'list_nth_orTy xL nk z-nat nat-all))))
				`(alimd (exp (exp (exp ,(mp* '(!! p4cS_fdvAt e) `(Lsyl ws_natSet (Lsyl natvNat ,nT)) `(Lsyl natvNat ,nk) `(Lmpd ,lt (Lmpd ,nk ,pr)))))))))
		(theorem F sxpc_partsT ((E V D A B class)) #"A = B -> (p4_parts E A V D <-> p4_parts E B V D)"
			'(aneqd (aneqd (Lsyl bNatCong Lid) (!! aleqd y (imeq1d (aneq2d (Lsyl ordLtCongR Lid))))) (La1i biid)))
		(theorem F pub sxc_p4_imageC ((G T Ld Ed X1 X2 X3 X4 class) (bound k a c set) (hE #"a ec. sxt_List sxt_Nat -> ws_isSet (sxb_ap Ed a)"))
			(string-append "sxc_hyp G T -> sx_isList (sxt_List sxt_Nat) X1 -> sx_isNat X2 -> sx_isList sxt_Nat X3 -> sx_isc_Data T X4 -> sxx_allSized T -> "
				"natv X2 = p4c_total Ld -> natv (list_len X1) = p4c_total Ld -> "
				"A. a (a ec. sxt_List sxt_Nat -> sxb_ap Ed a = sxb_bytes a) -> "
				"A. k (word_below (p4c_total Ld) k -> x_at (p4c_E Ld (sxb_data G X4)) k = bk_at (sxb_irl Ed X1) k) -> "
				"natv (list_len X3) = bk_ncells (p4_old (sxb_data G X4)) -> "
				"A. k (sx_isNat k -> paLT (natv k) (natv (list_len X3)) -> A. c (p4c_dcell Ld (sxb_data G X4) (natv k) c <-> c = natv (list_nth_or X3 k sx_Z))) -> "
				"sxb_bytes (c_p4_blob X4 (c_p4_nh X4)) = p4_blob (sxb_data G X4) (p4_nh (sxb_data G X4)) -> "
				"p4c_ok Ld (sxb_data G X4) -> "
				"sxb_bytes (c_p4_image X1 X2 X3 X4) = p4_image (p4c_E Ld (sxb_data G X4)) (natv X2) (p4c_DV Ld (sxb_data G X4)) (sxb_data G X4)")
			(lets ((p (λ (k) (sxb-proj k 14)))
					(lay `(Lsyl p4cI_layout ,(p 14)))
					(parts `(Lsyl anl ,lay)) (sok `(Lsyl anr (Lsyl anl ,parts)))
					(slots (mp* '(!! sxpc_slots k a hE) (p 2) (p 8) (p 9) (p 10) sok))
					(nl1 `(Lsyl natvNat (sylc list_lenTy ,(p 2) ,lst-sz)))
					(bS `(mpbird (Lsyl word_ltCongL ,(tr (p 7) (sym (p 8)))) (Lsyl ordLtSuccSelf ,nl1)))
					(cells (mp* 'sxpc_cells (p 4) (p 12)))
					(nc (mp* 'sxc_bk_ncells (p 1) `(Lsyl c_p4_oldTy ,(p 5))))
					(ncEq (tr `(Lsyl anr ,nc) `(Lsyl sxc_bk_ncellsEq (Lsyl sxc_p4_old ,(p 5))) (sym (p 11))))
					(nl3 `(Lsyl natvNat (sylc list_lenTy ,(p 4) ,nat-all)))
					(bC `(mpbird (Lsyl word_ltCongL ,ncEq) (Lsyl ordLtSuccSelf ,nl3)))
					(pX `(mpbird (Lsyl sxpc_partsT ,(p 7)) ,parts)))
				(sxb-exps 13 (appl 'sxc_p4_image (list (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) slots bS cells bC (p 13) pX)))))
		(def F sxb_bytesG ((dummy x set)) class #"sxb_fn x (sxb_bytes x)")
		(theorem F pub sxc_bytesGAt ((X class)) #"sx_isList sxt_Nat X -> sxb_ap sxb_bytesG X = sxb_bytes X"
			(with-dummies (x0 i1 y1 z1 b1 a1 c1 d1 x1 l1 w1 v1)
				'(sylc (sxb_apFn sxb_bytesEq) sx_indSet (sxb_bytesSet sxb_natTE))))
		(theorem F sxc_bytesGSet ((bound a set)) #"a ec. sxt_List sxt_Nat -> ws_isSet (sxb_ap sxb_bytesG a)"
			(with-dummies (i1 y1 z1 b1 a1 c1 d1 x1 l1 w1 v1)
				'(Lsyl (sylc sxb_setEq (Lsyl Teqcom (Lsyl sxc_bytesGAt anl)) anr)
					(Lsyl (iand Lid (sxb_bytesSet sxb_natTE)) (Lsyl sx_isList_elE sx_elOf)))))
		(theorem F sxpc_edB ((bound a set)) #"A. a (a ec. sxt_List sxt_Nat -> sxb_ap sxb_bytesG a = sxb_bytes a)"
			'(!! ax_gen a (Lsyl sxc_bytesGAt (Lsyl sx_isList_elE sx_elOf))))
		(theorem F pub sxc_p4_imageB ((G T Ld X1 X2 X3 X4 class) (bound k a c set))
			(string-append "sxc_hyp G T -> sx_isList (sxt_List sxt_Nat) X1 -> sx_isNat X2 -> sx_isList sxt_Nat X3 -> sx_isc_Data T X4 -> sxx_allSized T -> "
				"natv X2 = p4c_total Ld -> natv (list_len X1) = p4c_total Ld -> "
				"A. k (word_below (p4c_total Ld) k -> x_at (p4c_E Ld (sxb_data G X4)) k = bk_at (sxb_irl sxb_bytesG X1) k) -> "
				"natv (list_len X3) = bk_ncells (p4_old (sxb_data G X4)) -> "
				"A. k (sx_isNat k -> paLT (natv k) (natv (list_len X3)) -> A. c (p4c_dcell Ld (sxb_data G X4) (natv k) c <-> c = natv (list_nth_or X3 k sx_Z))) -> "
				"sxb_bytes (c_p4_blob X4 (c_p4_nh X4)) = p4_blob (sxb_data G X4) (p4_nh (sxb_data G X4)) -> "
				"p4c_ok Ld (sxb_data G X4) -> "
				"sxb_bytes (c_p4_image X1 X2 X3 X4) = p4_image (p4c_E Ld (sxb_data G X4)) (natv X2) (p4c_DV Ld (sxb_data G X4)) (sxb_data G X4)")
			(lets ((p (λ (k) (sxb-proj k 13)))
					(ed '(La1i (!! sxpc_edB a))))
				(sxb-exps 12 (appl '(!! sxc_p4_imageC k a c (!! sxc_bytesGSet a))
					(list (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) ed (p 9) (p 10) (p 11) (p 12) (p 13))))))))
