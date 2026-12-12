# Transpiled once from R3.4a/dataD.mm1 at d09142bf0df9; this is the source
(define-library (R3.4a dataD)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.4a dataT) F) R3.4a/dataT:)
		(prefix (only (R3.4a main) F) R3.4a/main:)
		(only (R0.2b library logic) foldl)
		(only (R3.1.1 stage R2.3.2b yair sumDen) nth)
		(only (R3.1.2 fe valid) fev-solve)
		(only (R3.2.2 stage R2.3.2b yair sumValid) sv-deref))
	(export F r34d-solve r34d-auto r34d-pool r34d-by r34d-num r34d-nat r34d-range r34d-nthPf r34d-rowPf)
	(begin
		(define F (unit "R3.4a/dataD"))
		(import-unit F R3.4a/dataT:F)
		(import-unit F R3.4a/main:F)
		(define (r34d-solve t)
			(mm1-lazy
				(tac-bind (sv-deref t)
					(lambda (%m1)
						(cond
							((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'ir_isSet) (mm1-pair? (cdr %m1)) (mm1-pair? (car (cdr %m1))) (mm1-equal? (car (car (cdr %m1))) 'r34_tab) (mm1-pair? (cdr (car (cdr %m1)))) (mm1-pair? (cdr (cdr (car (cdr %m1))))) (mm1-pair? (cdr (cdr (cdr (car (cdr %m1)))))) (mm1-pair? (cdr (cdr (cdr (cdr (car (cdr %m1))))))) (mm1-null? (cdr (cdr (cdr (cdr (cdr (car (cdr %m1)))))))) (mm1-null? (cdr (cdr %m1))))
								(mm1-refine '(r34_tabS _ _ pTheNat)))
							((and (mm1-pair? %m1) (mm1-equal? (car %m1) 'ir_isSet) (mm1-pair? (cdr %m1)) (mm1-pair? (car (cdr %m1))) (mm1-equal? (car (car (cdr %m1))) 'r34_arg) (mm1-pair? (cdr (car (cdr %m1)))) (mm1-pair? (cdr (cdr (car (cdr %m1))))) (mm1-null? (cdr (cdr (cdr (car (cdr %m1)))))) (mm1-null? (cdr (cdr %m1))))
								(mm1-refine 'fev_setS)) (#true (fev-solve t))
							(else (mm1-error "match: no arm matches" %m1)))))))
		(define (r34d-auto)
			(mm1-lazy
				(tac-bind (mm1-get-goals)
					(lambda (%m6)
						(cond ((mm1-null? %m6) (tac-return mm1-undef))
							((mm1-pair? %m6)
								(let* ((g (car %m6)) (gs (cdr %m6))) (tac-bind (tac-bind (tac-bind (mm1-get! g) (lambda (%v8) (tac-return (mm1-goal? %v8)))) (lambda (%v10) (if (mm1-truthy %v10) (tac-bind (mm1-goal-type g) (lambda (%v9) (r34d-solve %v9))) (mm1-apply-variadic%m (mm1-efn mm1-set-goals) gs)))) (lambda (%_) (r34d-auto)))))
							(else (mm1-error "match: no arm matches" %m6)))))))
		(define (r34d-pool k)
			(if (= k 0) '()
				(cons (mm1-dummy (string->symbol (string-append "auy" (mm1-string k))) 'set)
					(r34d-pool (- k 1)))))
		(define (r34d-by pf)
			(mm1-lazy
				(mm1-focus
					(tac-bind (tac-bind (mm1-refine pf) mm1-refine-value)
						(lambda (%_)
							(tac-bind (tac-bind (r34d-auto) mm1-refine-value)
								(lambda (%_) (let ((pool (r34d-pool 30))) (tac-bind (mm1-ref! 0) (lambda (n) (tac-bind (tac-bind (tac-bind (mm1-get-mvars) (lambda (%v32) (mm1-map (mm1-efn (lambda (v) (mm1-lazy (tac-bind (tac-bind (tac-bind (mm1-get! n) (lambda (%v22) (tac-return (+ %v22 1)))) (lambda (%v23) (mm1-set! n %v23))) (lambda (%_) (tac-bind (let ((%m23 v)) (cond ((mm1-mvar? %m23) (let* ((s (mm1-mvar-sort %m23))) (if (mm1-equal? s 'set) (tac-bind (tac-bind (mm1-get! n) (lambda (%v25) (tac-return (modulo %v25 30)))) (lambda (%v26) (tac-return (nth %v26 pool)))) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-get! n) (lambda (%v27) (tac-return (mm1-string %v27)))) (lambda (%v28) (tac-return (string-append "auz" %v28)))) (lambda (%v29) (tac-return (string->symbol %v29)))) (lambda (%v30) (tac-return (mm1-dummy %v30 s))))))) (else (mm1-error "match: no arm matches" %m23)))) (lambda (%v31) (mm1-set! v %v31)))))))) %v32))) mm1-refine-value) (lambda (%_) (tac-return mm1-undef)))))))))))))
		(define (r34d-num k) (if (= k 0) '(mz) (list 'ms (r34d-num (- k 1)))))
		(define (r34d-nat k) (if (= k 0) 'pZeroNat (list 'pSuccNat (r34d-nat (- k 1)))))
		(define (r34d-range a b) (if (< a b) (cons a (r34d-range (+ a 1) b)) '()))
		# The 9 table declarations of `r34_data`
		(def F local r34d_rows ((M Args B K class)) class
			#"ir_pair (r34_row fe_hOS (ir_tWord ir_w64) (ws_len Args) (r34_arg M Args) mz K) (ir_pair (r34_row fe_hK (ir_tWord ir_w64) mz mz mz K) (ir_pair (r34_row fe_hN (ir_tWord ir_w64) mz mz mz K) (ir_pair (r34_row fe_hB (ir_tWord ir_w64) mz mz mz K) (ir_pair (r34_row fe_hF (ir_tWord ir_w64) mz mz mz K) (ir_pair (r34_row fe_hU (ir_tWord ir_w64) mz mz mz K) (ir_pair (r34_row fe_hC1 (ir_tCode fe_S0) mz mz mz K) (ir_pair (r34_row fe_hC2 (ir_tCode fe_S0) mz mz mz K) (ir_pair (r34_row fe_hBT (ir_tWord ir_w64) (ms mz) (fe_set B) mz K) cz))))))))")
		(theorem F r34d_rowsS ((M Args B K class)) #"ir_isSet (r34d_rows M Args B K)"
			(mm1-proof (r34d-by '(ir_pairIsSet _ _))))
		(theorem F r34d_rowsL ((M Args B K class))
			#"bk_list (r34d_rows M Args B K) (ms (ms (ms (ms (ms (ms (ms (ms (ms mz)))))))))"
			(mm1-proof
				(r34d-by
					(foldl (r34d-range 0 9) 'r34t_listCz (lambda (acc k) (list 'r34t_listCons '_ '_ acc))))))
		(define (r34d-nthPf k)
			(if (= k 0) '(r34t_nthHead _ _) (list 'r34t_nthCons '_ '_ (r34d-nthPf (- k 1)))))
		(theorem F r34d_dp0S () #"ir_isSet (ir_pair mz (ir_pair mz (ir_pair mz cz)))"
			(mm1-proof (r34d-by '(ir_pairIsSet _ _))))
		(theorem F r34d_parts ((K P R class))
			#"ir_isSet K -> ir_isSet P -> ir_isSet R -> (bk_dk (ir_pair K (ir_pair P R)) = K /\ bk_dp (ir_pair K (ir_pair P R)) = P) /\ bk_dt (ir_pair K (ir_pair P R)) = R"
			'(exp @ exp @ iand
				(iand (sylc r34t_ffst anll (sylc ir_pairIsSet anlr anr))
					(mEqTrd (Lsyl bkS_ffstCong (sylc r34t_fsnd anll (sylc ir_pairIsSet anlr anr)))
						(sylc r34t_ffst anlr anr)))
				(mEqTrd (Lsyl bkS_fsndCong (sylc r34t_fsnd anll (sylc ir_pairIsSet anlr anr)))
					(sylc r34t_fsnd anlr anr))))
		(theorem F r34d_D ((M Args B K class))
			#"pNat K -> pNat (ws_len Args) -> (bk_dk (r34_data M Args B K) = K /\ bk_dp (r34_data M Args B K) = ir_pair (ws_len Args) (ir_pair mz (ir_pair mz (ir_pair mz cz)))) /\ bk_dt (r34_data M Args B K) = r34d_rows M Args B K"
			'(exp @ Lmpd (La1i r34d_rowsS)
				(sylc r34d_parts (Lsyl r34h_natSet anl)
					(sylc ir_pairIsSet (Lsyl r34h_natSet anr) (La1i r34d_dp0S)))))
		(theorem F pub r34_dk ((M Args B K class))
			#"pNat K -> pNat (ws_len Args) -> bk_dk (r34_data M Args B K) = K"
			'(exp @ Lsyl anl (Lsyl anl (sylc r34d_D anl anr))))
		(theorem F pub r34_dp ((M Args B K class))
			#"pNat K -> pNat (ws_len Args) -> bk_dp (r34_data M Args B K) = ir_pair (ws_len Args) (ir_pair mz (ir_pair mz (ir_pair mz cz)))"
			'(exp @ Lsyl anr (Lsyl anl (sylc r34d_D anl anr))))
		(theorem F pub r34_nt ((M Args B K class))
			#"pNat K -> pNat (ws_len Args) -> bk_nt (r34_data M Args B K) = ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))"
			'(exp @ mEqTrd (Lsyl bkLc_k_bk_len_0 (Lsyl anr (sylc r34d_D anl anr)))
				(La1i (bkS_listLen r34d_rowsL))))
		(theorem F pub r34_dtList ((M Args B K class))
			#"pNat K -> pNat (ws_len Args) -> bk_list (bk_dt (r34_data M Args B K)) (bk_nt (r34_data M Args B K))"
			'(exp @ mpbird (Lsyl r34t_listCongL (Lsyl anr (sylc r34d_D anl anr)))
				(mpbird (Lsyl r34t_listCongN (sylc r34_nt anl anr)) (La1i r34d_rowsL))))
		(theorem F r34d_ltSuccOr ((Y N class)) #"pNat Y -> pNat N -> paLT Y (ms N) -> Y = N \/ paLT Y N"
			'(exp @ exp @ Lmpd (sylc ordSuccBound anll anr)
				(orimd (bi1d (sylc pPeano2 anll anlr)) (bi1d (sylc ordSucc anll anlr)))))
		(theorem F r34d_b0 ((bound r set) (P (wff r))) #"word_below mz r -> P"
			'(sylc absurd (Lsyl ordZeroLeast (Lsyl indNatCv anl)) anr))
		(theorem F r34d_bS
			((bound r set) (N class) (P (wff r)) (n #"pNat N") (h #"word_below N r -> P") (q #"r = N -> P"))
			#"word_below (ms N) r -> P"
			'(Lmpd (Lmpd anr (sylc r34d_ltSuccOr (Lsyl indNatCv anl) (La1i n))) @ eord (exp @ Lsyl q anr)
				(exp @ Lsyl h (iand anll anr))))
		# Case split over the 9 row indices
		(theorem F pub r34_rowsAll
			((bound r set) (P (wff r)) (h0 #"r = mz -> P") (h1 #"r = ms mz -> P") (h2 #"r = ms (ms mz) -> P")
				(h3 #"r = ms (ms (ms mz)) -> P") (h4 #"r = ms (ms (ms (ms mz))) -> P")
				(h5 #"r = ms (ms (ms (ms (ms mz)))) -> P") (h6 #"r = ms (ms (ms (ms (ms (ms mz))))) -> P")
				(h7 #"r = ms (ms (ms (ms (ms (ms (ms mz)))))) -> P")
				(h8 #"r = ms (ms (ms (ms (ms (ms (ms (ms mz))))))) -> P"))
			#"word_below (ms (ms (ms (ms (ms (ms (ms (ms (ms mz))))))))) r -> P"
			(foldl (r34d-range 0 9) 'r34d_b0
				(lambda (acc k)
					(list 'r34d_bS (r34d-nat k) acc (string->symbol (string-append "h" (mm1-string k)))))))
		(theorem F r34d_rowIs
			((D R Rs H E T X Y K class) (sH #"ir_isSet H") (sE #"ir_isSet E") (sX #"ir_isSet X")
				(sY #"ir_isSet Y"))
			#"bk_dt D = Rs -> bk_nth Rs R (r34_row H E T X Y K) -> r34_rowIs D R H E T X Y K"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind (mm1-formula #"ir_isSet (r34_tab T X Y (a64_pow2 K))")
								(lambda (%v33) (mm1-have 'hT %v33 '(r34_tabS sX sY pTheNat))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"ir_isSet (ir_pair E (r34_tab T X Y (a64_pow2 K)))") (lambda (%v34) (mm1-have 'hP %v34 '(ir_pairIsSet sE hT)))) mm1-refine-value)
								(lambda (%_) (tac-bind (tac-bind (tac-bind (mm1-formula #"bk_dt D = Rs -> bk_nth Rs R (r34_row H E T X Y K) -> bk_at (bk_dt D) R = r34_row H E T X Y K") (lambda (%v35) (mm1-have 'hA %v35 '(exp (mEqTrd (Lsyl bkLc_k_bk_at_0 anl) (Lsyl r34t_atIs anr)))))) mm1-refine-value) (lambda (%_) (tac-bind (r34d-by '(exp (iand (iand (mEqTrd (Lsyl bkS_ffstCong (sylc hA anl anr)) (La1i (bkS_ffst sH hP))) (mEqTrd (Lsyl bkS_ffstCong (mEqTrd (Lsyl bkS_fsndCong (sylc hA anl anr)) (La1i (bkS_fsnd sH hP)))) (La1i (bkS_ffst sE hT)))) (mEqTrd (Lsyl bkS_fsndCong (mEqTrd (Lsyl bkS_fsndCong (sylc hA anl anr)) (La1i (bkS_fsnd sH hP)))) (La1i (bkS_fsnd sE hT)))))) mm1-refine-value))))))))))
		(define (r34d-rowPf k)
			(mm1-lazy
				(r34d-by
					(list 'exp
						(list 'exp
							(list 'sylc '(r34d_rowIs _ _ _ _) '(Lsyl anr (sylc r34d_D anll anlr))
								(list 'mpbird '(Lsyl bkLc_k_bk_nth_1 anr) (list 'La1i (r34d-nthPf k)))))))))
		(theorem F pub r34_row0 ((M Args B K class) (r set))
			#"pNat K -> pNat (ws_len Args) -> r = mz -> r34_rowIs (r34_data M Args B K) r fe_hOS (ir_tWord ir_w64) (ws_len Args) (r34_arg M Args) mz K"
			(mm1-proof (r34d-rowPf 0)))
		(theorem F pub r34_row1 ((M Args B K class) (r set))
			#"pNat K -> pNat (ws_len Args) -> r = ms mz -> r34_rowIs (r34_data M Args B K) r fe_hK (ir_tWord ir_w64) mz mz mz K"
			(mm1-proof (r34d-rowPf 1)))
		(theorem F pub r34_row2 ((M Args B K class) (r set))
			#"pNat K -> pNat (ws_len Args) -> r = ms (ms mz) -> r34_rowIs (r34_data M Args B K) r fe_hN (ir_tWord ir_w64) mz mz mz K"
			(mm1-proof (r34d-rowPf 2)))
		(theorem F pub r34_row3 ((M Args B K class) (r set))
			#"pNat K -> pNat (ws_len Args) -> r = ms (ms (ms mz)) -> r34_rowIs (r34_data M Args B K) r fe_hB (ir_tWord ir_w64) mz mz mz K"
			(mm1-proof (r34d-rowPf 3)))
		(theorem F pub r34_row4 ((M Args B K class) (r set))
			#"pNat K -> pNat (ws_len Args) -> r = ms (ms (ms (ms mz))) -> r34_rowIs (r34_data M Args B K) r fe_hF (ir_tWord ir_w64) mz mz mz K"
			(mm1-proof (r34d-rowPf 4)))
		(theorem F pub r34_row5 ((M Args B K class) (r set))
			#"pNat K -> pNat (ws_len Args) -> r = ms (ms (ms (ms (ms mz)))) -> r34_rowIs (r34_data M Args B K) r fe_hU (ir_tWord ir_w64) mz mz mz K"
			(mm1-proof (r34d-rowPf 5)))
		(theorem F pub r34_row6 ((M Args B K class) (r set))
			#"pNat K -> pNat (ws_len Args) -> r = ms (ms (ms (ms (ms (ms mz))))) -> r34_rowIs (r34_data M Args B K) r fe_hC1 (ir_tCode fe_S0) mz mz mz K"
			(mm1-proof (r34d-rowPf 6)))
		(theorem F pub r34_row7 ((M Args B K class) (r set))
			#"pNat K -> pNat (ws_len Args) -> r = ms (ms (ms (ms (ms (ms (ms mz)))))) -> r34_rowIs (r34_data M Args B K) r fe_hC2 (ir_tCode fe_S0) mz mz mz K"
			(mm1-proof (r34d-rowPf 7)))
		(theorem F pub r34_row8 ((M Args B K class) (r set))
			#"pNat K -> pNat (ws_len Args) -> r = ms (ms (ms (ms (ms (ms (ms (ms mz))))))) -> r34_rowIs (r34_data M Args B K) r fe_hBT (ir_tWord ir_w64) (ms mz) (fe_set B) mz K"
			(mm1-proof (r34d-rowPf 8)))
		# Block 0 of the list: code value, signature `fe_S0` of 4 cells
		(theorem F pub r34_bv0 ((M class)) #"bk_bv (r34_blocks M) mz = fe_aEntry"
			(mm1-proof (r34d-by '(mEqTr (bkS_ffstCong r34_block0) (bkS_ffst _ _)))))
		(theorem F pub r34_sig0 ((M class)) #"bk_sig (r34_blocks M) mz = fe_S0"
			(mm1-proof
				(r34d-by
					'(mEqTr (bkS_ffstCong (mEqTr (bkS_fsndCong r34_block0) (bkS_fsnd _ _))) (bkS_ffst _ _)))))
		(theorem F r34d_S0L () #"bk_list fe_S0 (ms (ms (ms (ms mz))))"
			(mm1-proof
				(r34d-by
					(foldl (r34d-range 0 4) 'r34t_listCz (lambda (acc k) (list 'r34t_listCons '_ '_ acc))))))
		(theorem F pub r34_k0 ((M class)) #"bk_k (r34_blocks M) mz = ms (ms (ms (ms mz)))"
			'(mEqTr (bkLc_k_bk_len_0 r34_sig0) (bkS_listLen r34d_S0L)))))
