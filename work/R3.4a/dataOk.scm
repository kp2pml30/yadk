# Transpiled once from R3.4a/dataOk.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a dataOk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a dataD) F) R3.4a/dataD:)
		(prefix (only (R3.4a dataA) F) R3.4a/dataA:)
		(prefix (only (R3.2.3 bk bkScong) bkSc-tab) bkScong:)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.2.3 a64 sem) bkM-lt bkM-suc)
		(only (R3.4a step) r34t-cong))
	(export F r34o-num r34o-range r34o-ev r34o-isn r34o-ne r34o-row r34o-all)
	(begin
		(define F (unit "R3.4a/dataOk"))
		(import-unit F R3.4a/dataD:F)
		(import-unit F R3.4a/dataA:F)
		(define (r34o-num k) (if (= k 0) '(mz) (list 'ms (r34o-num (- k 1)))))
		(define (r34o-range a b) (if (< a b) (cons a (r34o-range (+ a 1) b)) '()))
		(define (r34o-ev k)
			(if (= k 0) 'mEqId (list 'Teqtr (list 'Tsuceq (r34o-ev (- k 1))) (bkM-suc (- k 1)))))
		(define (r34o-isn k) (if (= k 0) 'ir_czIsSet (list 'ir_sIsSet (r34o-isn (- k 1)))))
		(define (r34o-ne i j)
			(if (< i j)
				(if (= i 0) 'ir_czNeS
					(list 'ir_sNe (r34o-isn (- i 1)) (r34o-isn (- j 1)) (r34o-ne (- i 1) (- j 1))))
				(list 'mt 'ir_eqcom (r34o-ne j i))))
		(define (r34o-row k) (string->symbol (string-append "r34_row" (mm1-string k))))
		(define (r34o-all xs)
			(if (mm1-null? xs) '(La1i (ax_mp r34t_nthCz absurd))
				(let* ((e (car xs))) (list 'r34o_nthAll (nth 0 e) (nth 1 e) (nth 2 e) (r34o-all (cdr xs))))))
		# Numerals and generic facts
		(theorem F r34o_one64 () #"paLT (ms mz) word_mod64"
			(list 'mpbir (list 'word_ltCongL (r34o-ev 1)) (bkM-lt 1 18446744073709551616)))
		(theorem F r34o_asym ((A B class)) #"pNat A -> paLT A B -> ~ paLT B A"
			'(exp @ mtd (Lsyl ordIrrefl anl) (exp @ bkS_Tsyl3 ordTrans anll anlr anr)))
		(theorem F r34o_wbEq ((A B class) (x set)) #"A = B -> word_below A x -> word_below B x"
			'(exp @ iand (Lsyl anl anr) (mpbid (Lsyl ordLtCongR anl) (Lsyl anr anr))))
		(theorem F r34o_vtyC ((Xc Yc class)) #"Xc = Yc -> (bk_valTy Xc <-> bk_valTy Yc)"
			(mm1-proof (r34t-cong bkScong:bkSc-tab 'bk_valTy 0)))
		(theorem F r34o_vt64 () #"bk_valTy (ir_tWord ir_w64)"
			(with-dummies (aux1) '(ax_mp (ax_mp mEqId orr) orl)))
		(theorem F r34o_vtC () #"bk_valTy (ir_tCode fe_S0)"
			'(ax_mp (ax_mp (!! sv_isE s r34t_S0S) (!! eximi s (sylc ir_pairEq (La1i mEqId) ir_eqcom))) orr))
		(theorem F r34o_neq
			((G wff) (A B H1 H2 X Y class) (ne #"~ H1 = H2") (h1 #"G -> A = H1") (h2 #"G -> B = H2"))
			#"G -> A = B -> X = Y"
			'(exp @ sylc absurd (La1i ne) (mEqTrd (Lsyl ir_eqcom (Lsyl h1 anl)) (mEqTrd anr (Lsyl h2 anl)))))
		(theorem F r34o_th ((G wff) (D R H E T X Y K class) (h #"G -> r34_rowIs D R H E T X Y K"))
			#"G -> bk_th D R = H"
			'(Lsyl anl (Lsyl anl h)))
		# Values
		(theorem F r34o_wb64
			((bound y set) (G (wff y)) (X class) (nX #"G -> pNat X") (lX #"G -> paLT X word_mod64"))
			#"G -> y = X -> word_below word_mod64 y"
			'(exp @ iand (Lsyl bkS_Tfin (mpbird (Lsyl bNatCong anr) (Lsyl nX anl)))
				(mpbird (Lsyl word_ltCongL anr) (Lsyl lX anl))))
		(theorem F r34o_v64
			((bound t x set) (G (wff t x)) (P X class) (nX #"G -> pNat X") (lX #"G -> paLT X word_mod64"))
			#"G -> x = X -> t = ir_tWord ir_w64 -> ir_val word_V P t x"
			'(exp @ exp @ mpbird (Lsyl bkS_valW64 anr) @ iand
				(Lsyl bkS_Tfin (mpbird (Lsyl bNatCong anlr) (Lsyl nX anll)))
				(mpbird (Lsyl word_ltCongL anlr) (Lsyl lX anll))))
		(theorem F r34o_vC
			((bound t x set) (G (wff t x)) (P class) (bound b set) (h #"G -> E. b ir_block mz fe_S0 b e. P"))
			#"G -> x = mz -> t = ir_tCode fe_S0 -> ir_val word_V P t x"
			(with-dummies (aux1 aux2)
				'(exp @ exp @ !! opsUse s (La1i (!! sv_isE s r34t_S0S)) @ orld @ orld @ orrd @ Lsyl (!! iex s)
					@ iand (mEqTrd (Lsyl anr anl) (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr)))
					(Lmpd (Lsyl h an3l) @ !! eximd b @ bi2d @ Lsyl ir_catElCong @ sylc ir_pairEq
						(Lsyl anlr anl) (sylc ir_pairEq anr (La1i mEqId))))))
		(theorem F r34o_root
			((G wff) (M D class) (bound b set) (h1 #"G -> ws_valid M") (h2 #"G -> fg_deep M D"))
			#"G -> E. b ir_block mz fe_S0 b e. bk_prog (r34_blocks M)"
			(with-dummies (aux1)
				'(Lmpd (!! fev_bRoot b d fev_mzS (La1i (Lsyl orl (Lsyl orl orr))))
					(!! eximd b @ bi2d @ Lsyl fev_elP (sylc r34_prog h1 h2)))))
		# Lists: a property of every element of `ir_pair X L`
		(theorem F r34o_nthAll
			((bound k y set) (G (wff y)) (X L J class) (Q (wff y)) (hx #"G -> ir_isSet X")
				(hl #"G -> ir_isSet L") (h0 #"G -> y = X -> Q") (h1 #"G -> bk_nth L k y -> Q"))
			#"G -> bk_nth (ir_pair X L) J y -> Q"
			'(exp @ Lmpd (Lmpd anr @ sylc r34t_nthPair (Lsyl hx anl) (Lsyl hl anl)) @ eord
				(exp @ Lmpd (Lsyl anr anr) (Lsyl h0 anll))
				(Lcom12 @ !! eex k @ Lcom12 @ exp @ Lmpd (Lsyl anrr anr) (Lsyl h1 anll))))
		(theorem F r34o_pow2N ((K class)) #"pNat (a64_pow2 K)"
			(with-dummies (aux1 aux2 aux3) 'pTheNat))
		# Entry: 4 cells `sp 0 0 0` of signature `fe_S0`
		(theorem F r34o_entry
			((G wff) (M Args B K class) (bound i t x set) (nK #"G -> pNat K") (nA #"G -> pNat (ws_len Args)")
				(cA #"G -> ws_len Args = mz \/ ws_len Args = ms mz"))
			#"G -> (bk_list (bk_dp (r34_data M Args B K)) (bk_k (r34_blocks M) mz) /\ ~ paLT bk_fs (bk_k (r34_blocks M) mz)) /\ A. i (word_below (bk_k (r34_blocks M) mz) i -> E. t E. x ((bk_nth (bk_sig (r34_blocks M) mz) i t /\ bk_nth (bk_dp (r34_data M Args B K)) i x) /\ ir_val word_V (bk_prog (r34_blocks M)) t x))"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				(begin (define W '(ir_pairIsSet ir_czIsSet ir_catS2)) (define Z 'ir_czIsSet)
					(define T1 (list 'ir_pairIsSet W Z)) (define T2 (list 'ir_pairIsSet W T1))
					(define T3 (list 'ir_pairIsSet W T2))
					(define LS0
						(list 'r34t_listCons W T3
							(list 'r34t_listCons W T2
								(list 'r34t_listCons W T1 (list 'r34t_listCons W Z 'r34t_listCz)))))
					(define U1 '(ir_pairIsSet fev_mzS ir_czIsSet))
					(define U2 (list 'ir_pairIsSet 'fev_mzS U1)) (define U3 (list 'ir_pairIsSet 'fev_mzS U2))
					(define LU3
						(list 'r34t_listCons 'fev_mzS U2
							(list 'r34t_listCons 'fev_mzS U1 '(r34t_listCons fev_mzS ir_czIsSet r34t_listCz))))
					(define SLEN '(Lsyl ws_natSet nA)) (define DP '(sylc r34_dp nK nA))
					(define LDP
						(list 'mpbird '(Lsyl r34t_listCongL (sylc r34_dp nK nA))
							(list 'bkS_Tsyl3 'r34t_listCons SLEN (list 'La1i U3) (list 'La1i LU3))))
					(define NFS
						(list 'mt '(bi1i (ordLtCongR r34_k0))
							(list 'r34o_asym '(pSuccNat (pSuccNat (pSuccNat (pSuccNat pZeroNat))))
								(list 'mpbir (list 'word_ltCongL (r34o-ev 4)) (bkM-lt 4 64)))))
					(define LSIG (list 'mpbir '(r34t_listCongL r34_sig0) LS0))
					(define LEN64
						'(Lmpd cA
							(eord (exp (mpbird (Lsyl word_ltCongL anr) (La1i wasm_zeroLt64)))
								(exp (mpbird (Lsyl word_ltCongL anr) (La1i r34o_one64))))))
					(define PI '(Lsyl indNatCv (Lsyl anl anr)))
					(define LTI '(mpbid (La1i (ordLtCongR r34_k0)) (Lsyl anr anr)))
					(define S0ALL
						(r34o-all
							(list (list (list 'La1i W) (list 'La1i T3) '(La1i Lid))
								(list (list 'La1i W) (list 'La1i T2) '(La1i Lid))
								(list (list 'La1i W) (list 'La1i T1) '(La1i Lid))
								(list (list 'La1i W) (list 'La1i Z) '(La1i Lid)))))
					(define MZ64 '(r34o_wb64 (La1i pZeroNat) (La1i wasm_zeroLt64)))
					(define DPALL
						(r34o-all
							(list
								(list (list 'Lsyl SLEN 'an3l) (list 'La1i U3) (list 'r34o_wb64 '(Lsyl nA an3l) (list 'Lsyl LEN64 'an3l)))
								(list '(La1i fev_mzS) (list 'La1i U2) MZ64)
								(list '(La1i fev_mzS) (list 'La1i U1) MZ64)
								(list '(La1i fev_mzS) '(La1i ir_czIsSet) MZ64))))
					(define TEQ (list 'Lmpd '(mpbid (La1i (bkS_LnthCongL r34_sig0)) (Lsyl anr anl)) S0ALL))
					(define WB
						(list 'Lmpd (list 'mpbid (list 'Lsyl 'bkS_LnthCongL (list 'Lsyl DP 'an3l)) 'anr) DPALL))
					`(iand (iand (mpbird (La1i (r34t_listCongN r34_k0)) ,LDP) (La1i ,NFS))
						(!! iald i
							(exp
								(Lmpd (bkS_Tsyl3 bkS_listNth (La1i ,LSIG) ,PI ,LTI) (!! eximd t (exp (Lmpd (Lsyl (bkS_Tsyl3 bkS_listNth (Lsyl ,LDP anl) ,PI ,LTI) anl) (!! eximd x (exp (iand (iand (Lsyl anr anl) anr) (mpbird (Lsyl bkS_valW64 ,TEQ) ,WB))))))))))))))
		# One table row: value type, `2^K` cells, typed cells; `hd` is its handle distinctness
		(theorem F r34o_row
			((bound r set) (G (wff r)) (D H E T X Y K P class) (bound i x t s set)
				(hr #"G -> r34_rowIs D r H E T X Y K") (hk #"G -> bk_dk D = K") (sX #"G -> ir_isSet X")
				(sY #"G -> ir_isSet Y") (sE #"ir_isSet E") (ve #"bk_valTy E")
				(hd #"G -> A. s (word_below (bk_nt D) s -> bk_th D r = bk_th D s -> r = s)")
				(hv #"G -> finiteNat i -> paLT i T -> x = X -> t = E -> ir_val word_V P t x")
				(hw #"G -> finiteNat i -> ~ paLT i T -> x = Y -> t = E -> ir_val word_V P t x"))
			#"G -> (bk_valTy (bk_te D r) /\ bk_list (bk_tc D r) (bk_ncell D)) /\ (A. s (word_below (bk_nt D) s -> bk_th D r = bk_th D s -> r = s) /\ A. i (word_below (bk_ncell D) i -> E. x E. t ((bk_nth (bk_tc D r) i x /\ t = bk_te D r) /\ ir_val word_V P t x)))"
			(begin (define TE '(Lsyl anr (Lsyl anl hr))) (define TC '(Lsyl anr hr))
				(define NC '(bkM_pow2D hk)) (define NP '(La1i r34o_pow2N))
				(define LT (list 'bkS_Tsyl3 'r34_tabList 'sX 'sY NP)) (define FI3 '(Lsyl anl anllr))
				(define (CASE h)
					(list 'exp
						(list 'Lmpd '(Lsyl anr anl)
							(list 'Lmpd '(Lsyl anr anr) (list 'Lmpd '(Lsyl anl anr) (list 'Lmpd (list 'Lsyl FI3 'anl) (list 'Lsyl h '(Lsyl an3l anl))))))))
				(define SEL
					(list 'Lmpd '(Lsyl anr anl)
						(list 'bkS_Tsyl3 'r34_tabNth '(Lsyl sX an3l) '(Lsyl sY an3l) (list 'Lsyl NP 'an3l))))
				`(iand
					(iand (mpbird (Lsyl r34o_vtyC ,TE) (La1i ve))
						(mpbird (Lsyl r34t_listCongL ,TC) (mpbird (Lsyl r34t_listCongN ,NC) ,LT)))
					(iand hd
						(!! iald i
							(exp (Lmpd (bkS_Tsyl3 bkS_listNth (Lsyl ,LT anl) (Lsyl indNatCv (Lsyl anl anr)) (mpbid (Lsyl ordLtCongR (Lsyl ,NC anl)) (Lsyl anr anr))) (!! eximd x (exp (Lmpd (La1i (!! sv_isE t sE)) (!! eximd t (exp (iand (iand (mpbird (Lsyl bkS_LnthCongL (Lsyl ,TC an3l)) (Lsyl anr anl)) (mEqTrd anr (Lsyl ir_eqcom (Lsyl ,TE an3l)))) (Lmpd ,SEL (eord ,(CASE 'hv) ,(CASE 'hw))))))))))))))))
		# Distinct handles: two rows with equal handles are equal, by both case splits
		(theorem F r34o_dist
			((G wff) (M Args B K class) (bound r s set) (nK #"G -> pNat K") (nA #"G -> pNat (ws_len Args)"))
			#"G -> word_below (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))) r -> A. s (word_below (bk_nt (r34_data M Args B K)) s -> bk_th (r34_data M Args B K) r = bk_th (r34_data M Args B K) s -> r = s)"
			(begin
				(define (TH k h)
					(list 'r34o_th (list 'bkS_Tsyl3 (r34o-row k) '(Lsyl nK anr) '(Lsyl nA anr) h)))
				(define (IN k j)
					(if (= k j)
						'(!! iald r
							(exp (exp (exp (mEqTrd (Lsyl anlr anl) (Lsyl ir_eqcom (Lsyl anll anl)))))))
						(list '!! 'iald 'r
							(list 'exp (list 'exp (list 'r34o_neq (r34o-ne k j) (TH k 'anlr) (TH j 'anll)))))))
				(define (OUT k)
					(list 'exp
						(list '!! 'iald 's
							(list 'exp (list 'Lmpd 'anlr (list 'Lmpd 'anll (list 'Lsyl '(!! eal r) (list 'Lmpd '(sylc r34o_wbEq (Lsyl (sylc r34_nt nK nA) anlr) anr) (list 'La1i (cons 'r34_rowsAll (map (lambda (j) (IN k j)) (r34o-range 0 9))))))))))))
				(list 'Lcom12 (cons 'r34_rowsAll (map OUT (r34o-range 0 9))))))
		# All table rows
		(theorem F r34o_tabs
			((G wff) (M Args B K class) (bound b r s i x t set) (nK #"G -> pNat K")
				(nA #"G -> pNat (ws_len Args)") (cA #"G -> ws_len Args = mz \/ ws_len Args = ms mz")
				(aW #"G -> ws_len Args = ms mz -> ws_w64 (r34_arg M Args)")
				(pB #"G -> E. b ir_block mz fe_S0 b e. bk_prog (r34_blocks M)") (wB #"G -> ws_w64 B"))
			#"G -> bk_list (bk_dt (r34_data M Args B K)) (bk_nt (r34_data M Args B K)) /\ A. r (word_below (bk_nt (r34_data M Args B K)) r -> ((bk_valTy (bk_te (r34_data M Args B K) r) /\ bk_list (bk_tc (r34_data M Args B K) r) (bk_ncell (r34_data M Args B K))) /\ (A. s (word_below (bk_nt (r34_data M Args B K)) s -> bk_th (r34_data M Args B K) r = bk_th (r34_data M Args B K) s -> r = s) /\ A. i (word_below (bk_ncell (r34_data M Args B K)) i -> E. x E. t ((bk_nth (bk_tc (r34_data M Args B K) r) i x /\ t = bk_te (r34_data M Args B K) r) /\ ir_val word_V (bk_prog (r34_blocks M)) t x)))))"
			(begin (define V0 '(a1d (a1d (r34o_v64 (La1i pZeroNat) (La1i wasm_zeroLt64)))))
				(define VC '(a1d (a1d (r34o_vC (Lsyl pB anrl)))))
				(define W
					'(Lmpd
						(Lmpd (Lsyl cA (Lsyl anrl anll))
							(eord (exp (sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv (Lsyl anlr anl))) (mpbid (Lsyl ordLtCongR anr) (Lsyl anr anl)))) idd))
						(Lsyl aW (Lsyl anrl anll))))
				(define HV0
					(list 'exp (list 'exp (list 'r34o_v64 (list 'Lsyl 'anl W) (list 'Lsyl 'anr W)))))
				(define WB
					'(Lsyl (mpbird (Lsyl r34v_w64Eq (Lsyl fg_setId (Lsyl ws_natSet (Lsyl anl wB)))) wB)
						anrl))
				(define HVB
					(list 'a1d (list 'a1d (list 'r34o_v64 (list 'Lsyl 'anl WB) (list 'Lsyl 'anr WB)))))
				(define W64 '(ir_pairIsSet ir_czIsSet ir_catS2))
				(define ROWS
					(list (list '(La1i fev_setS) '(La1i fev_mzS) W64 'r34o_vt64 HV0 V0)
						(list '(La1i fev_mzS) '(La1i fev_mzS) W64 'r34o_vt64 V0 V0)
						(list '(La1i fev_mzS) '(La1i fev_mzS) W64 'r34o_vt64 V0 V0)
						(list '(La1i fev_mzS) '(La1i fev_mzS) W64 'r34o_vt64 V0 V0)
						(list '(La1i fev_mzS) '(La1i fev_mzS) W64 'r34o_vt64 V0 V0)
						(list '(La1i fev_mzS) '(La1i fev_mzS) W64 'r34o_vt64 V0 V0)
						(list '(La1i fev_mzS) '(La1i fev_mzS) '(ir_pairIsSet ir_catS1 r34t_S0S) 'r34o_vtC
							VC VC)
						(list '(La1i fev_mzS) '(La1i fev_mzS) '(ir_pairIsSet ir_catS1 r34t_S0S) 'r34o_vtC
							VC VC) (list '(La1i fev_setS) '(La1i fev_mzS) W64 'r34o_vt64 HVB V0)))
				(define (CASE k)
					(let* ((sp (nth k ROWS)))
						(list 'exp
							(list 'r34o_row (list 'bkS_Tsyl3 (r34o-row k) '(Lsyl nK anrl) '(Lsyl nA anrl) 'anl) '(Lsyl (sylc r34_dk nK nA) anrl) (nth 0 sp) (nth 1 sp) (nth 2 sp) (nth 3 sp) '(sylc (r34o_dist nK nA) anrl (sylc r34o_wbEq (Lsyl (sylc r34_nt nK nA) anrl) anrr)) (nth 4 sp) (nth 5 sp)))))
				(list 'iand '(sylc r34_dtList nK nA)
					(list '!! 'iald 'r
						(list 'exp
							(list 'Lmpd 'Lid (list 'Lmpd '(sylc r34o_wbEq (Lsyl (sylc r34_nt nK nA) anl) anr) (list 'La1i (cons 'r34_rowsAll (map CASE (r34o-range 0 9)))))))))))
		(theorem F r34o_main
			((G wff) (M Args B K class) (bound b set) (nK #"G -> pNat K") (lK #"G -> paLT K u20")
				(nA #"G -> pNat (ws_len Args)") (cA #"G -> ws_len Args = mz \/ ws_len Args = ms mz")
				(aW #"G -> ws_len Args = ms mz -> ws_w64 (r34_arg M Args)")
				(pB #"G -> E. b ir_block mz fe_S0 b e. bk_prog (r34_blocks M)") (wB #"G -> ws_w64 B"))
			#"G -> bk_dataOk (r34_blocks M) (r34_data M Args B K)"
			'(iand
				(iand (mpbird (Lsyl bNatCong (sylc r34_dk nK nA)) nK)
					(mpbird (Lsyl word_ltCongL (sylc r34_dk nK nA)) lK))
				(iand (r34o_entry nK nA cA) (!! r34o_tabs _ aux1 aux2 aux3 aux4 aux5 nK nA cA aW pB wB))))
		# The data of an invocation is supported; the budget cell needs a 64-bit budget
		(theorem F pub r34_dataOk ((M D Args B K class))
			#"ws_valid M -> fg_deep M D -> fg_stk (ws_params (fe_fn M mz)) Args -> ws_le (ws_len (ws_params (fe_fn M mz))) (ms mz) -> pNat K -> paLT K u20 -> ws_w64 B -> bk_dataOk (r34_blocks M) (r34_data M Args B K)"
			'(exp @ exp @ exp @ exp @ exp @ exp @ !! r34o_main aux1 (Lsyl anr anll) anlr
				(Lsyl r34_spNat (Lsyl anr an4l)) (sylc r34_spCases (Lsyl anr an4l) (Lsyl anr an3l))
				(sylc r34_argW (Lsyl anr an4l) (Lsyl anr an3l)) (r34o_root an6l (Lsyl anr an5l)) anr))))
