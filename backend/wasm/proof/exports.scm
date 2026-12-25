# The exports, the memory and the table of the module
(define-library (backend wasm proof exports)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) at up pth)
		(only (model wasm wasm32 example vec) w32ex-vecSeq)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-nset)
		(only (model wasm wasm32 example hi_program) hi-exports)
		(backend wasm proof valtac)
		(prefix (only (backend wasm proof imports) F) backend/wasm/proof/imports:))
	(export F export-sets)
	(begin
		(define F (unit "backend/wasm/proof/exports"))
		(import-unit F backend/wasm/proof/imports:F)
		(define (tr a b) `(mEqTrd ,a ,b))
		(define zero '(xSetN pZeroNat))
		(define memory (cadr (car hi-exports)))
		(define start (cadr (cadr hi-exports)))
		(define export-sets (list (car hi-exports) (w32ex-pairs start zero (w32ex-nset 3))))

		(theorem F bwv_pairAt ((A B class) (i x set)) #"(xSet A /\ xSet B) /\ bytes_at (seq_cons A (seq_cons B mz)) i x -> (i = mz /\ x = A) \/ (i = u1 /\ x = B)"
			(let ((empty '(La1i (w32ex_vecOf (! seq_emptySeq seq_univ)))))
				`(Lmpd (Lsyl (!! bwv_consBack j) (iand (iand (Lsyl anl anl) (Lsyl w32ex_vecOf (sylc ws_consSeq (Lsyl ws_univ (Lsyl anr anl)) (La1i (! seq_emptySeq seq_univ))))) anr)) (eord
					(exp (orld anr))
					(exp (Lmpd anr (Lsyl (!! opsElim j (exp (Lmpd (Lsyl (!! bwv_consBack k) (iand (iand (Lsyl ,(pth 'anl 'anr) anl) ,empty) (Lsyl anr anr))) (eord
						(exp (orrd (iand ,(tr (pth 'anl 'anr 'anl) `(mEqTrd (Lsyl Tsuceq (Lsyl anl anr)) (La1i (Teqcom Tb10)))) (Lsyl anr anr))))
						(exp (Lmpd anr (La1i (!! eex k (Lsyl (ax_mp bytes_emptyAt absurd) anr)))))))))
							anl)))))))
		(define at-pair `(iand (La1i (iani ,(car export-sets) ,(cadr export-sets))) Lid))
		(theorem F bwv_expAt ((i x set)) #"bytes_at bwd_exports i x -> (i = mz /\ x = w32_export wp1_memory u2 mz) \/ (i = u1 /\ x = w32_export wp1_start mz wb_3)" `(Lsyl bwv_pairAt ,at-pair))
		# the only entry with the name of entry N
		(define (only-one n)
			(let ((here `(exp ,(tr `(opsSym ,(pth 'anl 'anr 'anl 'anl)) '(Lsyl anl anr)))) (x (pth 'anl 'anr 'anl 'anr)) (y '(Lsyl anr anr)))
				`(Lmpd (Lsyl (bi1i (!! bwv_hasIs k x)) Lid) (!! opsElim k (!! opsElim x (exp (Lmpd (Lsyl bwv_expAt (Lsyl anr anr)) (eord
					,(if (= n 0) here `(exp (xTag ,memory ,start hi_distinct ,y ,x)))
					,(if (= n 0) `(exp (xTag ,memory ,start hi_distinct ,x ,y)) here)))))))))
		(theorem F bwv_onlyMemory ((B H D class)) "w32_hasAt bwd_exports B (w32_export wp1_memory H D) -> B = mz" (only-one 0))
		(theorem F bwv_onlyStart ((B H D class)) "w32_hasAt bwd_exports B (w32_export wp1_start H D) -> B = u1" (only-one 1))
		(define lim "(w32_limits u10 u10000)")
		(theorem F bwv_memoryIndex ((F T class)) (string-append "w32_exportIndexOk F T " lim " mz u2 mz")
			(with-dummies (v) `(iani w32ex_bitsZero (orl (orr (iani (iani mEqId mEqId) (xPairNe ,(w32ex-nset 16))))))))
		(theorem F bwv_3low () "paLT wb_3 u100000000" (proof (by lia)))
		(theorem F bwv_3bits() "yb_bits u20 wb_3" '(w32ex_bits32 bwv_3nat bwv_3low))
		(theorem F bwv_startIndex ((F T class) (bound v set)) (string-append "E. v w32_hasAt F wb_3 v -> w32_exportIndexOk F T " lim " mz mz wb_3")
			`(iand (La1i bwv_3bits) (orld (orld (orld (iand ,same Lid))))))
		(theorem F bwv_2few () "paLT (ms (ms mz)) u100000000" (proof (by lia)))
		(theorem F pub bwv_exportsAre ((F T class) (bound v set)) (string-append "E. v w32_hasAt F wb_3 v -> w32_exportsOk F T " lim " mz bwd_exports")
			(let ((one-of (λ (specs index only) `(exp ,(puts specs (λ (lf eqs)
					(lf '(and (and (= x (w32_export n k j)) (w32_exportIndexOk V V V V k j)) (all b (all h (all d (imp (w32_hasAt V b (w32_export n h d)) (= b V))))))
						`(iand (iand (Lsyl anr anr) ,index) (!! iald b (!! iald h (!! iald d (exp ,(tr `(Lsyl ,only anr) '(opsSym (Lsyl (Lsyl anl anr) anl)))))))))))))))
				`(iand (La1i (w32ex_listOf ,(w32ex-vecSeq export-sets) (w32ex_bits32 (pSuccNat (pSuccNat pZeroNat)) bwv_2few))) (!! iald i (!! iald x (exp (Lmpd (Lsyl bwv_expAt anr) (eord
					,(one-of `((n (La1i ,memory)) (k (La1i ,(w32ex-nset 2))) (j (La1i ,zero))) '(La1i bwv_memoryIndex) 'bwv_onlyMemory)
					,(one-of `((n (La1i ,start)) (k (La1i ,zero)) (j (La1i ,(w32ex-nset 3)))) `(Lsyl (!! bwv_startIndex v) ,(pth 'anl 'anl)) 'bwv_onlyStart)))))))))
		(theorem F pub bwv_expMemory () "w32_hasAt bwd_exports mz (w32_export wp1_memory u2 mz)"
			`(ax_mp (iani ,(car export-sets) (w32ex_vecOf ,(w32ex-vecSeq (cdr export-sets)))) bwv_hasHead))
		(theorem F pub bwv_expStart () "w32_hasAt bwd_exports u1 (w32_export wp1_start mz wb_3)"
			`(ax_mp tru (mpbird ,(rw '((o . (La1i Tb10))) '(w32_hasAt V o V) #f)
				(La1i (ax_mp (iani (iani ,(car export-sets) (w32ex_vecOf ,(w32ex-vecSeq (cdr export-sets)))) (ax_mp (iani ,(cadr export-sets) (w32ex_vecOf (! seq_emptySeq seq_univ))) bwv_hasHead)) bwv_hasNext)))))

		# -- The table of N entries, and the memory

		(define F (congr-lemmas F '((w32_limits 2 #f))))
		(theorem F bwv_lowMost () #"~ paLT u10000 u10 /\ ~ paLT u10000 u10000" (proof (by lia)))
		(theorem F pub bwv_limitsOk () "w32_limitsOk u10 u10000" `(iani (iani (iani ,(lia-nat 16) ,(lia-nat 65536)) (ax_mp bwv_lowMost anl)) (ax_mp bwv_lowMost anr)))
		(theorem F pub bwv_resources ((N class)) (string-append #"pNat N /\ paLT N u100000000 -> w32_resourcesOk (w32_some N) " lim)
			`(iand
				(orrd ,(puts '((n (Lsyl ws_natSet anl))) (λ (lf eqs) (lf '(and (= V (w32_some n)) (yb_bits V n)) `(iand ,same (sylc w32ex_bits32 anl anr))))))
				(orrd ,(puts `((l (La1i ,(w32ex-nset 16))) (h (La1i ,(w32ex-nset 65536)))) (λ (lf eqs) (lf '(and (= V (w32_limits l h)) (w32_limitsOk l h)) `(iand ,same (La1i bwv_limitsOk))))))))
))
