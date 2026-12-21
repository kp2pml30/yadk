# Transpiled once from R2.2-zf.3/sound/code.mm1 at b4bcc39179ce; this is the source
(define-library (model wasm extended sound code)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (model wasm extended sound vals) F) model/wasm/extended/sound/vals:)
		(only (logic zf logic) foldl)
		(only (model wasm core cong) ws-cong ws-cong-add ws-unfold)
		(prefix (only (model wasm extended sound vals) ws-cong-table ws-cw) vals:)
		(only (model wasm extended validation validation) ws-cat ws-fstName ws-upto))
	(export F ws-cd-map ws-cd-sndn ws-cd-field ws-cd-conj ws-cong-table ws-cc ws-cw)
	(begin
		(define F (unit "model/wasm/extended/sound/code"))
		(import-unit F model/wasm/extended/sound/vals:F)
		(define (ws-cd-map e)
			(let ((%m0 e))
				(cond
					((and (pair? %m0) (equal? (car %m0) 'wa) (pair? (cdr %m0)) (pair? (cdr (cdr %m0)))
							(null? (cdr (cdr (cdr %m0)))))
						(let* ((a (car (cdr %m0))) (b (car (cdr (cdr %m0)))))
							(list 'animd (ws-cd-map a) (ws-cd-map b))))
					((and (pair? %m0) (equal? (car %m0) 'or) (pair? (cdr %m0)) (pair? (cdr (cdr %m0)))
							(null? (cdr (cdr (cdr %m0)))))
						(let* ((a (car (cdr %m0))) (b (car (cdr (cdr %m0)))))
							(list 'orimd (ws-cd-map a) (ws-cd-map b))))
					((and (pair? %m0) (equal? (car %m0) 'ws_before) (pair? (cdr %m0)) (pair? (cdr (cdr %m0)))
							(pair? (cdr (cdr (cdr %m0)))) (null? (cdr (cdr (cdr (cdr %m0)))))) 'ws_cdBefore)
					(#true 'idd) (else (error "match: no arm matches" %m0)))))
		(define (ws-cd-sndn k) (if (= k 0) 'Lid (list 'Lsyl 'ws_sndEq (ws-cd-sndn (- k 1)))))
		(define (ws-cd-field k)
			(if (= k 5) (list 'mEqTrd (ws-cd-sndn 5) '(La1i ws_snd5))
				(list 'mEqTrd (list 'Lsyl 'ws_fstEq (ws-cd-sndn k)) (list 'La1i (ws-fstName k)))))
		(define (ws-cd-conj)
			(foldl (ws-cat (map ws-cd-field (ws-upto 1 6)) (map (lambda (k) '(La1i mEqId)) (ws-upto 0 10)))
				(ws-cd-field 0) (lambda (acc x) (list 'iand acc x))))
		(theorem F ws_cdBefore ((F L R I J class) (bound t set))
			#"ws_cert F L R t -> ws_before t I J -> ws_der F L R J"
			'(exp @ Lsyl (!! iex t) @ iand anl (Lsyl (!! eximi j @ !! eximi r @ iand anlr anr) anr)))
		(theorem F ws_cdRuleD ((F L R I G C D A Z P O V Bc K N U Q H J Fl class) (bound t set))
			#"ws_cert F L R t -> ws_rule F L R t I G C D A Z P O V Bc K N U Q H J Fl -> ws_ruleD F L R G C D A Z P O V Bc K N U Q H J Fl"
			(mm1-proof
				(tac-bind (ws-unfold '(ws_rule F L R t I G C D A Z P O V Bc K N U Q H J Fl))
					(lambda (%v2) (tac-return (ws-cd-map %v2))))))
		(theorem F ws_cdCertRow ((F L R class) (bound t i r set))
			#"ws_cert F L R t -> bytes_at t i r -> ws_rowOk F L R t i r"
			(with-dummies (aux1) '(Lsyl eal (Lsyl eal anr))))
		(theorem F ws_cdRow ((F L R I Y G C D A Z P class) (bound t set))
			#"ws_cert F L R t -> ws_fst Y = ws_jdg G C D A Z P -> ws_rowOk F L R t I Y -> ws_ruleX F L R G C D A Z P (ws_snd Y)"
			`(exp @ exp @ sylc ws_cdRuleD anll @ mpbid (Lsyl ws_ruleEq @ Lsyl ,(ws-cd-conj) anlr) anr))
		(theorem F ws_cdDerCong ((F L R J J2 class)) #"J = J2 -> (ws_der F L R J <-> ws_der F L R J2)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3) (vals:ws-cw '(ws_der F L R J) 'J))))
		(define ws-cong-table (ws-cong-add vals:ws-cong-table '((ws_der ws_cdDerCong (3)))))
		(define-values (ws-cc ws-cw) (ws-cong ws-cong-table))
		(theorem F ws_cdRuleXCong ((F L R G C D A Z P X Y class))
			#"X = Y -> (ws_ruleX F L R G C D A Z P X <-> ws_ruleX F L R G C D A Z P Y)"
			(mm1-proof (ws-cw '(ws_ruleX F L R G C D A Z P X) 'X)))
		(theorem F ws_cdEx ((F L R G C D A Z P X class) (bound x set))
			#"ws_isSet X -> ws_ruleX F L R G C D A Z P X -> E. x ws_ruleX F L R G C D A Z P x"
			'(!! eex y @ exp @ ! put x y _ _ @ exp @ mpbird
				(Lsyl ws_cdRuleXCong @ mEqTrd (Lsyl (bi2i mSetEq) anl) (Lsyl anl anr)) (Lsyl anr anr)))
		# Inversion: a derived judgment follows one rule whose premises are derived
		(theorem F pub ws_derInv ((F L R G C D A Z P class) (bound x set))
			#"ws_der F L R (ws_jdg G C D A Z P) -> E. x ws_ruleX F L R G C D A Z P x"
			'(!! eex t @ imp @ Lcom12 @ !! eex i @ !! eex r @ Lcom12 @ exp @ sylc ws_cdEx
				(La1i (ws_sndSet (! ws_setSet r))) @ Lmpd (sylc ws_cdCertRow anl (Lsyl anl anr)) @ sylc
				ws_cdRow anl (Lsyl anr anr)))
		# Live pops are exact splits
		(theorem F pub ws_popdLive ((A N K class)) #"ws_popd mz A N K -> A = ws_app N K"
			(with-dummies (aux1) '(eori Lid (Lsyl (absurd (pPeano1 pZeroNat)) (Lsyl Teqcom anll)))))
		# Lookups `ws_nth`
		(theorem F pub ws_nthSet ((L V X class)) #"ws_nth L V X -> ws_isSet V /\ ws_isSet X"
			'(!! eex i @ !! eex b @ iand (Lsyl (!! iex i) anll) (Lsyl (!! iex b) anr)))
		(theorem F pub ws_nthNat ((L N W V X class)) #"seq_of L N W -> ws_nth L V X -> pNat V"
			'(Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ opsNatI
				(Lsyl anl @ Lsyl anl @ sylc seq_bound anl (Lsyl anlr anr)) (Lsyl anll anr)))
		(theorem F pub ws_nthAtEq ((L N W V X class)) #"seq_of L N W -> ws_nth L V X -> ws_at L V = X"
			'(Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ mEqTrd
				(Lmpd (Lsyl anll anr) (sylc ws_atVal anl (Lsyl anlr anr))) (Lsyl anr anr)))
		(theorem F ws_cdIdxOne ((X V Y class) (i b set))
			#"ws_isSet X /\ ((i = V /\ bytes_at (seq_cons X bytes_empty) i b) /\ b = Y) -> i = mz"
			'(Lsyl lit_zeroIndex @ Lsyl anl @ sylc seq_bound
				(Lsyl (sylc ws_consSeq ws_univ (La1i (! seq_emptySeq seq_univ))) anl) (Lsyl anlr anr)))
		(theorem F pub ws_nthOne ((X V Y class))
			#"ws_isSet X -> ws_nth (seq_cons X bytes_empty) V Y -> V = mz /\ Y = X"
			'(Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ iand
				(mEqTrd (opsSym (Lsyl anll anr)) ws_cdIdxOne)
				(mEqTrd (opsSym (Lsyl anr anr))
					(mpbid (sylc seq_consHead (La1i (! seq_emptySeq seq_univ)) ws_cdIdxOne)
						(Lsyl anlr anr)))))
		(theorem F pub ws_nthHead ((X S N W Y class))
			#"ws_isSet X -> seq_of S N W -> ws_nth (seq_cons X S) mz Y -> Y = X"
			'(exp @ Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ mEqTrd (opsSym (Lsyl anr anr))
				(mpbid (sylc seq_consHead (Lsyl anr anl) (Lsyl anll anr)) (Lsyl anlr anr))))
		(theorem F pub ws_nthTail ((X S N W D Y class))
			#"seq_of S N W -> pNat D -> ws_nth (seq_cons X S) (ms D) Y -> ws_nth S D Y"
			'(exp @ Lcom12 @ !! eex i @ !! eex b @ Lcom12 @ exp @ !! opsUseNat j (Lsyl anr anl) @ Lsyl
				(!! iex j) @ Lsyl (!! iex b) @ iand
				(iand anrr
					(mpbid
						(Lmpd (mEqTrd (Lsyl anll (Lsyl anr anl)) (Tsuceqd (opsSym anrr)))
							(sylc ws_consTail (Lsyl anll anl) anrl)) (Lsyl anlr (Lsyl anr anl))))
				(Lsyl anr (Lsyl anr anl))))
		(theorem F pub ws_natCases ((D class)) #"pNat D -> D = mz \/ (pNat (ws_pred D) /\ D = ms (ws_pred D))"
			'(Lsyl
				(orim2 @ !! eex k @ iand
					(mpbird
						(Lsyl bNatCong @ mEqTrd (Lsyl ws_predEq anr) (Lsyl ws_predS (Lsyl indNatCv anl)))
						(Lsyl indNatCv anl))
					(mEqTrd anr
						(Tsuceqd @ opsSym @ mEqTrd (Lsyl ws_predEq anr)
							(Lsyl ws_predS (Lsyl indNatCv anl))))) word_splitNat))
		(theorem F ws_cdNthOk ((M I Fn class))
			#"ws_valid M -> ws_nth (ws_funcs M) I Fn -> ws_funcOk (ws_funcs M) Fn"
			(with-dummies (aux1)
				'(Lcom12 @ !! eex i @ !! eex f @ Lcom12 @ exp @ mpbid
					(Lsyl ws_funcOkEq @ iand (La1i mEqId) (Lsyl anr anr)) @ Lmpd (Lsyl anlr anr)
					(Lsyl eal (Lsyl eal (Lsyl anr anl))))))
		# A table entry of a valid module: typed, nonempty, the value of `ws_at`
		(theorem F pub ws_validFunc ((M I Fn class))
			#"ws_valid M -> ws_nth (ws_funcs M) I Fn -> ws_funcOk (ws_funcs M) Fn /\ ws_at (ws_funcs M) I = Fn /\ ws_isSet Fn"
			(with-dummies (aux1 aux2)
				'(exp @ iand
					(iand (sylc ws_cdNthOk anl anr)
						(!! opsUse n (Lsyl anlr anl) (sylc ws_nthAtEq anr (Lsyl anr anl))))
					(Lsyl anr (Lsyl ws_nthSet anr)))))
		(theorem F pub ws_validF0 ((M class)) #"ws_valid M -> ws_nth (ws_funcs M) mz (ws_f0 M)"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				'(!! opsUse n anlr @ !! opsUseZero e @ !! opsUse b
					(sylc seq_total (Lsyl anr anl) @ lit_belowRep (La1i pZeroNat)
						(sylc ordNonzero (Lsyl seq_nat (Lsyl anr anl)) @ mtd (Lsyl an5l (Lsyl anl anl)) @ exp
							@ mEqTrd
							(opsSym @ Lsyl ws_takeAll @ mpbid (Lsyl seq_lenCong anr) (Lsyl anr (Lsyl anl anl)))
							(La1i ws_takeZero)) (Lsyl mZeroBridge anr)) @ Lsyl (!! iex e) @ Lsyl (!! iex b) @
					iand (iand (Lsyl mZeroBridge (Lsyl anr anl)) anr)
					(Lsyl Teqcom @ Lmpd (Lsyl mZeroBridge (Lsyl anr anl)) @ sylc ws_atVal (Lsyl anr anll) anr))))
		(theorem F pub ws_validSeq ((M class)) #"ws_valid M -> ws_isSeq (ws_funcs M)"
			(with-dummies (aux1 aux2 aux3) 'anlr))
		(theorem F pub ws_validMax ((M class)) #"ws_valid M -> ws_le (ws_maxPages M) u10000"
			(with-dummies (aux1 aux2 aux3) '(Lsyl anr an3l)))
		(theorem F pub ws_funcOkNe ((F Fn class)) #"ws_funcOk F Fn -> ~ Fn = mz"
			'anl)
		(theorem F pub ws_funcOkTys ((F Fn class))
			#"ws_funcOk F Fn -> ws_tys (ws_params Fn) /\ ws_tys (ws_results Fn) /\ ws_tys (ws_locals Fn)"
			(with-dummies (aux1 aux2 aux3) '(Lsyl anl anr)))
		# The body of a typed function, from an empty operand stack to its results under the implicit function label
		(theorem F pub ws_derBody ((F Fn class))
			#"ws_funcOk F Fn -> ws_der F (ws_app (ws_params Fn) (ws_locals Fn)) (ws_rev (ws_results Fn)) (ws_jdg (seq_cons (ws_rev (ws_results Fn)) bytes_empty) (ws_body Fn) mz bytes_empty (ws_rev (ws_results Fn)) (ws_peak Fn))"
			'(Lsyl anr anr))
		(theorem F ws_cdSetEq ((A B class)) #"A = B -> ws_isSet A -> ws_isSet B"
			'(!! eximd a @ exp @ mEqTrd anr anl))
		(theorem F ws_cdDerSet ((F L R J class)) #"ws_der F L R J -> ws_isSet J"
			'(!! eex t @ Lsyl
				(!! eex i @ !! eex r @ sylc ws_cdSetEq anr (La1i (ws_fstSet (! ws_setSet r)))) anr))
		(theorem F ws_cdDerCongP ((F L R G C D A Z P P2 class))
			#"P = P2 -> (ws_der F L R (ws_jdg G C D A Z P) <-> ws_der F L R (ws_jdg G C D A Z P2))"
			(mm1-proof (ws-cw '(ws_der F L R (ws_jdg G C D A Z P)) 'P)))
		# Running code typings
		(theorem F pub ws_ctypeDer ((F L R G C A Z P class))
			#"ws_der F L R (ws_jdg G C mz A Z P) -> ws_ctype F L R G C A Z"
			(with-dummies (aux1 aux2 aux3 aux4)
				'(!! opsUse p
					(Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR @ Lsyl ws_prSetR
						ws_cdDerSet) @ Lsyl orl @ Lsyl orl @ Lsyl (!! iex p) @ mpbird (Lsyl ws_cdDerCongP anr)
					anl)))
		(theorem F pub ws_ctypeBr ((F L R G D X Fl K Z class))
			#"ws_isSet X -> ws_nth G D Fl -> ws_tys K -> ws_ctype F L R G (ws_cons (ws_inst ws_tBr D) X) (ws_app Fl K) Z"
			(with-dummies (aux1)
				'(exp @ exp @ !! opsUse d (Lsyl anl (Lsyl ws_nthSet anlr)) @ !! opsUse x (Lsyl anll anl) @ !!
					opsUse f (Lsyl anr (Lsyl ws_nthSet (Lsyl anlr anll))) @ !! opsUse k
					(Lsyl ws_tysSet (Lsyl anr an3l)) @ Lsyl orl @ Lsyl orr @ Lsyl (!! iex d) @ Lsyl (!! iex x)
					@ Lsyl (!! iex f) @ Lsyl (!! iex k) @ iand
					(iand
						(iand
							(sylc ws_prEq (sylc ws_prEq (La1i mEqId) (Lsyl Teqcom (Lsyl anr an3l)))
								(Lsyl Teqcom (Lsyl anr anll)))
							(mpbird (Lmpd anlr (Lmpd (Lsyl anr an3l) (La1i (ws_nthCong mEqId))))
								(Lsyl anlr an4l))) (sylc ws_appEq (Lsyl Teqcom anlr) (Lsyl Teqcom anr)))
					(mpbird (Lsyl ws_tysCong anr) (Lsyl anr an4l)))))
		(theorem F pub ws_ctypeRet ((F L R G X K Z class))
			#"ws_isSet X -> ws_tys K -> ws_ctype F L R G (ws_cons (ws_inst ws_tRet mz) X) (ws_app R K) Z"
			(with-dummies (aux1 aux2 aux3)
				'(exp @ !! opsUse x anl @ !! opsUse k (Lsyl ws_tysSet (Lsyl anr anl)) @ Lsyl orr @ Lsyl
					(!! iex x) @ Lsyl (!! iex k) @ iand
					(iand (sylc ws_prEq (La1i mEqId) (Lsyl Teqcom (Lsyl anr anl)))
						(sylc ws_appEq (La1i mEqId) (Lsyl Teqcom anr)))
					(mpbird (Lsyl ws_tysCong anr) (Lsyl anr anll)))))))
