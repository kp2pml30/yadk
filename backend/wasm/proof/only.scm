# States of classes that are sets, steps that are the only ones, and what the module is sure to come to
(define-library (backend wasm proof only)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) up at pth pS named)
		(prefix (only (backend wasm proof family) F) backend/wasm/proof/family:)
		(prefix (only (backend wasm proof ahead) F) backend/wasm/proof/ahead:)
		(prefix (only (backend amd64-baseline proof sure) F) backend/amd64-baseline/proof/sure:)
		(prefix (only (backend wasm proof rel) F) backend/wasm/proof/rel:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/only"))
		(import-unit F backend/wasm/proof/family:F)
		(import-unit F backend/wasm/proof/ahead:F)
		(import-unit F backend/amd64-baseline/proof/sure:F)
		(import-unit F backend/wasm/proof/rel:F)
		(define F (congr-lemmas F '((w32_run 6 #f) (w32_step 5 #t))))
		(define V 'xSetS)
		(define same '(La1i mEqId))
		(define (eqs . es) (let ((r (reverse es))) (fold (λ (t e) `(iand ,e ,t)) (car r) (cdr r))))

		(def F bwd_on ((S O K G V L B R class)) wff
			#"S = w32_run G (seq_cons O K) V L B R /\ (((ws_isSet O /\ w32_vec K) /\ (ws_isSet G /\ ws_isSet V)) /\ ((ws_isSet L /\ ws_isSet B) /\ ws_isSet R))")
		(define (part d . steps) (apply pth (cons (up d) steps)))
		(theorem F bwd_onUse ((S O K G V L B R class) (bound g c v l b r set) (Q wff)
				(h #"bwd_on S O K G V L B R /\ (bwd_at S O K g c v l b r /\ (((g = G /\ v = V) /\ (l = L /\ b = B)) /\ r = R)) -> Q"))
			#"bwd_on S O K G V L B R -> Q"
			`(!! opsUse g ,(part 0 'anr 'anl 'anr 'anl) (!! opsUse v ,(part 1 'anr 'anl 'anr 'anr) (!! opsUse l ,(part 2 'anr 'anr 'anl 'anl)
				(!! opsUse b ,(part 3 'anr 'anr 'anl 'anr) (!! opsUse r ,(part 4 'anr 'anr 'anr)
					(!! opsUse c (Lsyl ws_seqSet (sylc ws_consSeq (Lsyl ws_univ ,(part 5 'anr 'anl 'anl 'anl)) ,(part 5 'anr 'anl 'anl 'anr)))
						(Lsyl h (iand ,(up 6) (iand
							(iand (mEqTrd ,(part 6 'anl) (opsSym (Lsyl congr_w32_run ,(eqs (at 6 1) (at 6 6) (at 6 2) (at 6 3) (at 6 4) (at 6 5)))))
								(iand ,(at 6 6) ,(part 6 'anr 'anl 'anl)))
							(iand (iand (iand ,(at 6 1) ,(at 6 2)) (iand ,(at 6 3) ,(at 6 4))) ,(at 6 5))))))))))))
		(define (on k) `(!! bwd_onUse g0 c0 v0 l0 b0 r0 ,k))
		# in the context of `h`
		(define at-set (pth 'anr 'anl))
		(define eq-g (pth 'anr 'anr 'anl 'anl 'anl))
		(define eq-v (pth 'anr 'anr 'anl 'anl 'anr))
		(define eq-l (pth 'anr 'anr 'anl 'anr 'anl))
		(define eq-b (pth 'anr 'anr 'anl 'anr 'anr))
		(define eq-r (pth 'anr 'anr 'anr))

		(theorem F pub bwd_onSet ((S O K G V L B R class)) #"bwd_on S O K G V L B R -> ws_isSet S"
			(on `(!! opsUse s (La1i ,(pS '(xSetN pZeroNat) V V V V V V)) (Lsyl (!! iex s) (mEqTrd anr (opsSym ,(pth 'anl 'anr 'anl 'anl)))))))
		(theorem F pub bwd_onFetch ((S O K G V L B R class) (i h k w m a q set))
			#"bwd_on S O K G V L B R -> w32_fetch S i h k w m a q -> (i = O /\ k = K) /\ (((h = G /\ w = V) /\ (m = L /\ a = B)) /\ q = R)"
			(lets ((is `(sylc bwd_fetchIs (Lsyl (iand anl (iand ,(pth 'anr 'anl) ,(pth 'anr 'anr 'anr))) ,(pth 'anl 'anr 'anl)) anr))
					(to (λ (eq steps) `(mEqTrd ,(apply pth (cons is steps)) (Lsyl ,eq anl)))))
				(on `(exp (iand (Lsyl anl ,is) (iand (iand
					(iand ,(to eq-g '(anr anl anl anl)) ,(to eq-v '(anr anl anl anr)))
					(iand ,(to eq-l '(anr anl anr anl)) ,(to eq-b '(anr anl anr anr)))) ,(to eq-r '(anr anr))))))))
		(theorem F pub bwd_onFetchI ((S O K G V L B R class)) #"bwd_on S O K G V L B R -> w32_fetch S O G K V L B R"
			(on `(mpbid (Lsyl congr_w32_fetch ,(eqs same same eq-g same eq-v eq-l eq-b eq-r)) (Lsyl bwd_fetchI ,at-set))))
		(define (by rule) `(imp ,(on `(exp (Lsyl ,rule (iand ,(pth 'anl 'anr 'anl) anr))))))
		(theorem F pub bwd_onNumeric ((M H S O K G V L B R E T class))
			#"bwd_on S O K G V L B R /\ bwd_fam mz O -> w32_step M H S E T -> w32_numericStep M S E T" (by 'bwd_stepNumeric))
		(theorem F pub bwd_onMemory ((M H S O K G V L B R E T class))
			#"bwd_on S O K G V L B R /\ bwd_fam u1 O -> w32_step M H S E T -> w32_memoryStep M S E T" (by 'bwd_stepMemory))
		(theorem F pub bwd_onVariable ((M H S O K G V L B R E T class))
			#"bwd_on S O K G V L B R /\ bwd_fam (Tb1 u1) O -> w32_step M H S E T -> w32_variableStep M S E T" (by 'bwd_stepVariable))
		(theorem F pub bwd_onControl ((M H S O K G V L B R E T class))
			#"(bwd_on S O K G V L B R /\ bwd_fam u2 O) /\ ~ O = w32_return -> w32_step M H S E T -> w32_controlStep M S E T"
			`(imp (imp ,(on `(exp (exp (Lsyl bwd_stepControl (iand (iand ,(pth 'anl 'anl 'anr 'anl) anlr) anr))))))))
		(theorem F pub bwd_onCall ((M H S O K G V L B R E T class))
			#"bwd_on S O K G V L B R /\ bwd_fam u4 O -> w32_step M H S E T -> w32_callStep M S E T" (by 'bwd_stepCall))

		(theorem F bwd_stepsI ((M H E class) (a d set) (he #"xSet E")) #"w32_step M H a E d -> pr a (pr E d) e. w32_steps M H"
			`(Lsyl (!! xRelI s p xSetS (xSetP he xSetS)) (!! xPut s xSetS (!! xPut p (xSetP he xSetS) (iand (iand anlr anr)
				(!! xPut e he (!! xPut t xSetS (iand (mEqTrd ,(at 4 2) (opsSym (sylc xPairEq anlr anr)))
					(mpbird (Lsyl congr_w32_step ,(eqs same same (at 4 1) 'anlr 'anr)) ,(up 4))))))))))
		(theorem F bwd_stepsE ((M H class) (a e d set)) #"pr a (pr e d) e. w32_steps M H -> w32_step M H a e d"
			(let ((inj `(xInjD ,V ,V ,V ,V (mEqTrd (opsSym ,(pth 'anr 'anl)) ,(pth 'anl 'anr)))))
				`(Lsyl (!! eex s (!! eex p (Lmpd anr (Lsyl (Lcom12 (!! eex x (!! eex y (Lcom12 (exp
					(mpbid (Lsyl congr_w32_step ,(eqs same same (pth 'anl 'anl) `(Lsyl anl ,inj) `(Lsyl anr ,inj))) ,(pth 'anr 'anr))))))) anl))))
					(!! xRelE s p xSetS (xSetP xSetS xSetS)))))

		(def F bwd_only ((M S T class) (dummy e t set)) wff
			#"(ws_isSet T /\ w32_step M wp1_host S mz T) /\ A. e A. t (w32_step M wp1_host S e t -> e = mz /\ t = T)")
		(def F bwd_ok ((M F X S class) (dummy a set)) wff #"A. a (a = S -> abp_simSure (bwd_steps M F) X a)")
		(theorem F pub bwd_okOnly ((M F X S T class)) #"bwd_only (bwd_module M F) S T -> bwd_ok M F X T -> bwd_ok M F X S"
			(lets ((here (λ (s e t) `(Lsyl congr_w32_step ,(eqs same same s e t))))
					(is `(Lmpd (mpbid ,(here '(Lsyl anr anl) same same) (Lsyl bwd_stepsE anr))
						(Lsyl (Lsyl (!! eal d) (!! eal e)) ,(pth 'anl 'anl 'anl 'anr)))))
				(named `(exp (!! iald a (exp (!! abl_sureStep p e d
					(!! opsUse t ,(pth 'anl 'anl 'anl 'anl) (!! xPut p (xSetP (xSetN pZeroNat) xSetS) (sylc xElL (Lsyl xEq2 (opsSym anr))
						(Lsyl(Lsyl (bwd_stepsI (xSetN pZeroNat)) (mpbird ,(here '(Lsyl anr anl) same 'anr) ,(pth 'anl 'anl 'anl 'anl 'anr))) anl))))
					(iand (Lsyl anl ,is) (Lmpd (Lsyl anr ,is) (Lsyl (!! eal d) ,(pth 'anl 'anl 'anr)))))))))))
		(theorem F pub bwd_okNow ((M F X S class) (bound a set)) #"A. a (a = S -> a ec. X) -> bwd_ok M F X S"
			'(alimi (exp (Lsyl abl_sureNow (imp Lid)))))))
