# The steps of memory.grow
(define-library (backend wasm proof grown)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) up at pth pS dis named)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof mem) F) backend/wasm/proof/mem:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/grown"))
		(import-unit F backend/wasm/proof/mem:F)
		(define F (congr-lemmas F '((w32_growRun 5 #t))))
		(define (s . xs) (string-concatenate xs))
		(define on #"bwd_on S w32_memoryGrow K (w32_store B T H) V L R Q /\ bwd_machine M B T H")
		(define pages #"w32_vec V /\ (w32_numAt V mz u20 N /\ seq_drop V u1 = mz)")
		(define last #"yb_bits u20 X /\ ms X = u100000000")
		(define (after c w) (s "w32_run (w32_store " c " T H) K " w " L R Q"))
		(define machine `(Lsyl bwd_machineIs ,(pth 'anl 'anr)))
		(define octets-set `(Lsyl ws_seqSet (Lsyl (bi1i seq_bytes) ,(pth machine 'anl))))

		# -- The step that fails

		(theorem F bwd_growHappens ((M S K B T H V L R Q W class) (a0 h0 set))
			(s "((" on #") /\ (ws_isSet W /\ w32_growRun B h0 V B W)) /\ (w32_memLimits M a0 h0 /\ w32_limitsOk a0 h0) -> w32_memoryStep M S mz (" (after "B" "W") ")")
			(lets ((h (λ (p d) `(Lsyl (Lsyl ,p anl) ,(up d)))) (put (λ (x p d k) `(!! bwd_putD ,x ,(h p d) ,k))) (eq (λ (i) (at 14 i))))
				(named (fetched (pth 'anl 'anl 'anl) (λ (fetch)
					(put 'm octets-set 7 `(!! xPut a ,V (!! xPut h ,V ,(put 'j (pth machine 'anr 'anl) 10 (put 'q (pth machine 'anr 'anr) 11
						(put 'c octets-set 12 (put 'w '(Lsyl anl anr) 13 `(iand (iand (iand (iand (iand (iand
							(Lsyl ,fetch ,(up 7))
							(mEqTrd ,(eq 2) (opsSym (Lsyl bwd_storeEq ,(eqs (eq 8) (eq 11) (eq 12))))))
							(mpbird (Lsyl congr_w32_memLimits ,(eqs same (eq 9) (eq 10))) (Lsyl ,first ,(up 14))))
							(mpbird (Lsyl congr_w32_limitsOk ,(eqs (eq 9) (eq 10))) (Lsyl ,rest ,(up 14))))
							(mpbird (Lsyl bwd_octetsEq ,(eq 8)) ,(h (pth machine 'anl) 14)))
							,(dis 5 6 `(iand (iand ,(eq 1) ,same)
								(mpbird (Lsyl congr_w32_growRun ,(eqs (eq 8) (eq 10) (eq 4) (eq 13) (eq 14))) ,(h '(Lsyl anr anr) 14)))))
							(orld (iand ,same (opsSym (Lsyl congr_w32_run ,(eqs `(Lsyl bwd_storeEq ,(eqs (eq 13) (eq 11) (eq 12))) (eq 3) (eq 14) (eq 5) (eq 6) (eq 7)))))))))))))))))))
		(theorem F bwd_pagesOf ((B P Q class)) "P = Q -> (w32_memPages B P <-> w32_memPages B Q)" (proof (by congr)))
		(theorem F bwd_growNone ((B H V N X class) (p set))
			(s "((" pages #") /\ (" last #")) /\ w32_memPages B p -> w32_growRun B H V B (seq_cons (w32_val u20 X) mz)")
			(let ((num (pth 'anl 'anl 'anr 'anl)) (is-last (pth 'anl 'anr)))
				(named `(!! xPut p1 ,V (!! bwd_putD n (Lsyl (Lsyl ws_natSet ,(pth num 'anl 'anr 'anr 'anl)) anl) (iand
					(iand (mpbird (Lsyl bwd_pagesOf anlr) (Lsyl anr ,(up 2))) (mpbird (Lsyl congr_w32_numAt ,(eqs same same same 'anr)) (Lsyl ,num ,(up 2))))
					(orld (!! bwd_putD f (Lsyl (Lsyl ws_natSet ,(pth is-last 'anl 'anr 'anl)) ,(up 2)) (iand (iand (iand
						(mpbird (Lsyl xBits (iand ,same anr)) (Lsyl ,(pth is-last 'anl) ,(up 3)))
						(mEqTrd (Tsuceqd anr) (Lsyl ,(pth is-last 'anr) ,(up 3)))) ,same)
						(opsSym (Lsyl bwd_pushTo (iand (iand ,same anr) (Lsyl ,(pth 'anl 'anl 'anr 'anr) ,(up 3))))))))))))))
		(theorem F pub bwd_growSays ((M W S K B T H V L R Q N X class) (bound p set))
			(s "((" on #") /\ ((" pages #") /\ E. p w32_memPages B p)) /\ (" last ") -> w32_step M W S mz (" (after "B" "(seq_cons (w32_val u20 X) mz)") ")")
			`(iand (mpbird (Lsyl (noteqd bwd_eqNe) ,(pth 'anl 'anl 'anl 'anl)) (La1i bwd_runNe))
				,(dis 1 9 `(Lsyl ,(ex '(a0 h0) `(Lsyl bwd_growHappens (iand
						(iand ,(pth 'anl 'anl 'anl) (iand
							(Lsyl ws_seqSet (Lsyl bwd_pushVec (iand (La1i bwd_vecNil) (iand (La1i (orl mEqId)) ,(pth 'anl 'anr 'anl)))))
							(Lsyl ,(ex '(p) 'bwd_growNone) (iand (iand ,(pth 'anl 'anl 'anr 'anl) ,(pth 'anl 'anr)) ,(pth 'anl 'anl 'anr 'anr))))) anr)))
					(iand Lid ,(pth 'anl 'anl 'anr 'anl 'anl))))))

		# -- All steps

		(def F bwd_grew ((B N C W class) (dummy p f set)) wff (s #"E. p (w32_memPages B p /\ ("
			#"E. f ((yb_bits u20 f /\ ms f = u100000000) /\ (C = B /\ W = seq_cons (w32_val u20 f) mz)) \/ "
			#"~ paLT u10000 (pAdd p N) /\ (C = w32_cat B (seq_rep mz (pMul N u10000)) /\ W = seq_cons (w32_val u20 p) mz)))"))
		(theorem F bwd_limitSum ((H S class)) #"((pNat H /\ pNat S) /\ ~ paLT u10000 H) /\ ~ paLT H S -> ~ paLT u10000 S" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F bwd_grewC ((B N C W X Y class)) #"C = X /\ W = Y -> (bwd_grew B N C W <-> bwd_grew B N X Y)" (proof (by congr)))
		(theorem F bwd_sumC2 ((H A B C D class)) #"A = D /\ B = C -> (paLT H (pAdd A B) <-> paLT H (pAdd D C))" (proof (by congr)))
		(theorem F bwd_catC ((B N X class)) "X = N -> w32_cat B (seq_rep mz (pMul X u10000)) = w32_cat B (seq_rep mz (pMul N u10000))" (proof (by congr)))
		(define (failed f) (s "((yb_bits u20 " f #" /\ ms " f #" = u100000000) /\ (C = B /\ W = seq_cons (w32_val u20 " f ") mz))"))
		(theorem F bwd_failedC ((B C W class) (f g set)) (s "f = g -> (" (failed "f") " <-> " (failed "g") ")") (proof (by congr)))
		(theorem F bwd_grewNone ((B N C W class) (p f set)) (s #"w32_memPages B p /\ " (failed "f") " -> bwd_grew B N C W")
			(named `(!! xPut p1 ,V (iand (mpbird (Lsyl bwd_pagesOf anr) (Lsyl anl anl)) (orld (!! xPut f1 ,V (mpbird (Lsyl bwd_failedC anr) (Lsyl anr ,(up 2)))))))))
		(define old-facts #"((pNat H /\ ~ paLT u10000 H) /\ (w32_memPages B p /\ (pNat n /\ n = N))) /\ seq_drop V u1 = mz")
		(theorem F bwd_grewMore ((B H V N C W class) (p n set))
			(s "(" old-facts #") /\ (~ paLT H (pAdd p n) /\ C = w32_cat B (seq_rep mz (pMul n u10000)) /\ W = seq_cons (w32_val u20 p) (seq_drop V u1)) -> bwd_grew B N C W")
			(lets ((limit (pth 'anl 'anl 'anl)) (pages (pth 'anl 'anl 'anr 'anl)) (num (pth 'anl 'anl 'anr 'anr)) (late (λ (p) `(Lsyl ,p anl))))
				(named `(!! xPut p1 ,V (iand (mpbird (Lsyl bwd_pagesOf anr) ,(late pages)) (orrd (iand
					(mpbird (Lsyl (noteqd bwd_sumC2) (iand anr (opsSym ,(late (pth num 'anr)))))
						,(late `(Lsyl bwd_limitSum (iand (iand (iand ,(pth limit 'anl) (sylc pAddNat ,(pth pages 'anl 'anr 'anl) ,(pth num 'anl))) ,(pth limit 'anr)) ,(item 'anr 0 3)))))
					(iand ,(late `(mEqTrd ,(item 'anr 1 3) (Lsyl bwd_catC ,(pth num 'anr))))
						(mEqTrd ,(late (item 'anr 2 3)) (Lsyl bwd_pushTo (iand (iand ,same (opsSym anr)) ,(late (pth 'anl 'anr)))))))))))))
		(theorem F bwd_grewOf ((B V N C W class) (a h set))
			(s "((" pages #") /\ w32_limitsOk a h) /\ w32_growRun B h V C W -> bwd_grew B N C W")
			(let ((base (pth 'anl 'anl)) (limits (pth 'anl 'anr)))
				(named `(Lsyl ,(ex '(p n) `(Lsyl
						,(alts
							(ex '(f) `(Lsyl bwd_grewNone (iand ,(pth 'anl 'anl 'anr 'anl) (iand (iand ,(item 'anr 0 4) ,(item 'anr 1 4))
								(iand ,(item 'anr 2 4) (mEqTrd ,(item 'anr 3 4) (Lsyl bwd_pushTo (iand (La1i (iani mEqId mEqId)) ,(pth 'anl 'anr)))))))))
							'bwd_grewMore)
						(iand
						(iand (iand (iand ,(pth limits 'anl 'anl 'anr) ,(pth limits 'anr))
							(iand ,(item 'anr 0 3) (iand ,(pth (item 'anr 1 3) 'anl 'anr 'anr 'anl)
								(Lsyl anr (Lsyl bwd_numAtOne (iand ,(pth base 'anl) (iand ,(item 'anr 1 3) ,(pth base 'anr 'anl))))))))
							,(pth base 'anr 'anr))
						,(item 'anr 2 3))))
					(iand anl anr)))))
		(define the-op (pth 'anl 'anl 'anr 'anl 'anl))
		(define (not-grow p t y) (tag-clash 'u1 the-op '(ms u2) Z p t y))
		(theorem F pub bwd_growSteps ((M X S K B T H V L R Q N E D class) (bound c w set))
			(s "((" on #") /\ (" pages #")) /\ w32_step M X S E D -> E = mz /\ E. c E. w (bwd_grew B N c w /\ D = " (after "c" "w") ")")
			(lets ((fetch `(sylc bwd_onFetch ,(pth 'anl 'anl 'anl) ,(item 'anr 0 7))) (is (λ steps (apply pth (append '(anl anl anl anr) steps)))) (old (λ steps (apply pth (append '(anl anl anr) steps))))
					(none (item 'anr 1 3)))
				(named `(Lsyl
					,(ex '(i g k v l b r m a h j q c1 w1) `(Lsyl
						,(alts
							(into rest (ex '(n1 k1 s1 o1 a1 x1 d1) (not-grow (item 'anr 0 6) 'mz (pS V V V V V))))
							(ex '(n1 k1 o1 a1 x1 y1 d1) (not-grow (item 'anr 0 7) 'u1 (pS V V V V)))
							(not-grow first 'u4 Z)
							(not-grow first '(ms u4) Z)
							(not-grow first 'u2 Z)
							`(Lsyl
								,(alts
									`(iand ,first (!! xPut c ,V (!! xPut w ,V (iand
										(mpbird (Lsyl bwd_grewC (iand anlr anr)) (Lsyl (Lsyl bwd_grewOf (iand (iand ,(pth 'anl 'anl 'anl 'anl 'anr) ,(old 'anr 'anl))
											(mpbid (Lsyl congr_w32_growRun ,(eqs (old 'anl 'anl) same (is 'anr 'anl 'anl 'anr) same same)) ,(pth 'anl (item 'anr 2 3))))) ,(up 2)))
										(mEqTrd (Lsyl ,rest ,(up 2)) (Lsyl congr_w32_run ,(let ((late (λ (p) `(Lsyl ,p ,(up 2))))) (eqs
											`(Lsyl bwd_storeEq ,(eqs '(opsSym anlr) (late (old 'anl 'anr 'anl)) (late (old 'anl 'anr 'anr))))
											(late (is 'anl 'anr)) '(opsSym anr) (late (is 'anr 'anl 'anr 'anl)) (late (is 'anr 'anl 'anr 'anr)) (late (is 'anr 'anr))))))))))
									`(sylc absurd (La1i (xPairNe ,(set-of 'u2))) (mEqTrd (opsSym ,first) (Lsyl ,none anl))))
								(iand Lid ,(pth 'anl 'anr 'anr 'anr))))
						(iand (iand (iand anl ,fetch) (iand
							(Lsyl bwd_storeInj (iand (Lsyl (iand ,octets-set ,(pth machine 'anr)) anl) (mEqTrd (opsSym ,(pth fetch 'anr 'anl 'anl 'anl)) ,(item 'anr 1 7))))
							(iand ,(item 'anr 3 7) ,(item 'anr 6 7)))) ,(item 'anr 5 7))))
					(iand anl (Lmpd anr (Lsyl bwd_onMemory (iand ,(pth 'anl 'anl 'anl) (La1i (ax_mp (iani mEqId mEqId) (bwd_famI (xSetP ,(set-of '(ms u2)) ,Z))))))))))))
	))
