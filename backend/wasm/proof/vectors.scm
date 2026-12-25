# The types and the elements of the module
(define-library (backend wasm proof vectors)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) at up pth)
		(only (model wasm wasm32 example hi_program) hi-types)
		(backend wasm proof valtac)
		(prefix (only (backend wasm proof modules) F) backend/wasm/proof/modules:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/vectors"))
		(import-unit F backend/wasm/proof/modules:F)
		(define io-set (car hi-types))
		(define exit-set (cadr hi-types))

		# -- Vectors with all values in V

		(define all-in "A. i A. x (bytes_at S i x -> x ec. V)")
		(def F bwv_every ((S V class) (dummy i x set)) wff all-in)
		(theorem F bwv_everyIs ((S V class) (bound i x set)) (string-append "bwv_every S V <-> " all-in) 'biid)
		(theorem F pub bwv_everyNo ((V class)) "bwv_every mz V" '(mpbir (!! bwv_everyIs i x) (!! ax_gen i (!! ax_gen x (ax_mp bytes_emptyAt absurd)))))
		(theorem F pub bwv_everyGet ((S V class) (i x set)) #"bwv_every S V /\ bytes_at S i x -> x ec. V"
			`(Lmpd anr (sylc (!! bwv_spec h (imeqd (Lsyl bwv_edge (iand ,same (iand ,same Lid))) (Lsyl seq_elCong (bi1i mSetEq)))) (La1i xSetS)
				(sylc (!! bwv_spec j (!! aleqd h (imeq1d (Lsyl bwv_edge (iand ,same (iand Lid ,same)))))) (La1i xSetS) (Lsyl (bi1i (!! bwv_everyIs j h)) anl)))))
		(theorem F pub bwv_everyOne ((X S V class)) #"((xSet X /\ w32_vec S) /\ X e. V) /\ bwv_every S V -> bwv_every (seq_cons X S) V"
			`(Lsyl (bi2i (!! bwv_everyIs i g)) (!! iald i (!! iald g (exp (Lmpd (Lsyl (!! bwv_consBack j) (iand ,(pth 'anl 'anl 'anl) anr)) (eord
				(exp (mpbird (Lsyl bwv_elEq (Lsyl anr anr)) ,(pth 'anl 'anl 'anl 'anr)))
				(exp (Lmpd anr (Lsyl (!! opsElim j (exp (Lsyl bwv_everyGet (iand anl (Lsyl anr anr))))) ,(pth 'anl 'anl 'anr)))))))))))

		# -- The types for functions with up to M parameters

		(def F bwv_tail ((M class) (dummy i y set)) class #"relationClass i y (word_below (ms M) i /\ y = w32_sig (seq_rep u40 i) mz)")
		(define (rel-at eq) `(!! relationAt x y (exp (aneqd (aneqd (Lsyl bFin anl) (Lsyl word_ltCongL (Lsyl (bi2i mSetEq) anl))) (Teqeqd (Lsyl (bi2i mSetEq) anr) ,eq)))))
		(define x-is '((x . (Lsyl (bi2i mSetEq) anl))))
		(theorem F bwv_tailAt ((M class) (i b set)) #"bytes_at (bwv_tail M) i b <-> word_below (ms M) i /\ b = w32_sig (seq_rep u40 i) mz" (rel-at (rw x-is '(w32_sig (seq_rep V x) Z) #t)))
		(theorem F bwv_repSigSet ((K class)) "pNat K -> xSet (w32_sig (seq_rep u40 K) mz)" (uses '((p bwd_repSet)) '(xSet (w32_sig p Z)) '(xSetP xSetS (xSetN pZeroNat))))
		(theorem F pub bwv_tailSeq ((M class)) "pNat M -> seq_of (bwv_tail M) (ms M) seq_univ"
			'(Lsyl (!! bwv_fnSeq i b c t bwv_tailAt bwv_tailAt (Lsyl bwv_repSigSet (Lsyl indNatCv anl)) (!! bytes_cleanRel i b)) pSuccNat))
		(theorem F bwv_ltNext ((M K class)) #"(pNat M /\ pNat K) /\ ~ paLT M K -> paLT K (ms M)" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_natLow ((N K class)) #"(pNat N /\ pNat K) /\ (paLT N u1000 /\ paLT K (ms N)) -> paLT K u10000" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F pub bwv_tailHas ((M K class)) #"pNat M /\ (pNat K /\ ~ paLT M K) -> w32_hasAt (bwv_tail M) K (w32_sig (seq_rep u40 K) mz)"
			(let ((k (pth 'anr 'anl)))
				`(Lsyl (bi2i (!! bwv_hasIs i x)) ,(puts `((i (Lsyl ws_natSet ,k)) (x (Lsyl bwv_repSigSet ,k))) (λ (lf eqs)
					`(iand (iand ,(at 2 1) ,(at 2 2)) (Lsyl (bi2i bwv_tailAt)
						(iand (iand (Lsyl bwv_finOf ,(lf '(pNat i) k)) ,(lf '(paLT i V) `(Lsyl bwv_ltNext (iand (iand anl ,k) ,(pth 'anr 'anr))))) ,(lf '(= x (w32_sig (seq_rep V i) Z)) same)))))))))
		(theorem F bwv_okAt ((b set) (bound v set)) "b ec. {v | w32_sigOk v} <-> w32_sigOk b" '(!! mBeta v (Lsyl congr_w32_sigOk (bi2i mSetEq))))
		(theorem F bwv_okIn ((X class) (bound v set)) "xSet X -> w32_sigOk X -> X e. {v | w32_sigOk v}" '(!! sx_abI v w congr_w32_sigOk))
		(theorem F bwv_tailOk ((M class) (bound v set)) #"pNat M /\ paLT M u1000 -> bwv_every (bwv_tail M) {v | w32_sigOk v}"
			`(Lsyl (bi2i (!! bwv_everyIs i b)) (!! iald i (!! iald b (exp (Lsyl (bi2i (!! bwv_okAt v))
				,(let* ((e '(Lsyl (bi1i bwv_tailAt) anr)) (k `(Lsyl indNatCv (Lsyl ,(pth 'anl 'anl) ,e))))
					`(mpbird (Lsyl congr_w32_sigOk (Lsyl anr ,e)) (Lsyl bwv_repSig (iand ,k (Lsyl bwv_natLow (iand (iand (Lsyl anl anl) ,k) (iand (Lsyl anr anl) (Lsyl ,(pth 'anl 'anr) ,e)))))))))))))
			)
		(theorem F bwv_restSeq ((M class)) "pNat M -> seq_of (seq_cons wp1_exitSig (bwv_tail M)) (ms (ms M)) seq_univ" `(sylc ws_consSeq (La1i (ws_univ ,exit-set)) bwv_tailSeq))
		# the names in `bwd_types`
		(define (named p) (with-dummies (i0 y0) p))
		(theorem F pub bwv_typesSeq((M class)) "pNat M -> seq_of (bwd_types M) (ms (ms (ms M))) seq_univ" (named `(sylc ws_consSeq (La1i (ws_univ ,io-set)) bwv_restSeq)))
		(theorem F bwv_typesFew ((M class)) #"pNat M /\ paLT M u1000 -> paLT (ms (ms (ms M))) u100000000" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_nat3 ((M class)) "pNat M -> pNat (ms (ms (ms M)))" '(Lsyl pSuccNat (Lsyl pSuccNat pSuccNat)))
		(theorem F pub bwv_typesList ((M class)) #"pNat M /\ paLT M u1000 -> w32_list (bwd_types M)"
			'(sylc w32ex_listOf (Lsyl bwv_typesSeq anl) (sylc w32ex_bits32 (Lsyl bwv_nat3 anl) bwv_typesFew)))
		(define tail-vec '(Lsyl w32ex_vecOf bwv_tailSeq))
		(define rest-vec '(Lsyl w32ex_vecOf bwv_restSeq))
		(theorem F pub bwv_typesOf ((M class)) #"pNat M /\ paLT M u1000 -> bwv_typesOk (bwd_types M)"
			`(Lsyl (bi2i (!! bwv_typesIs i v)) (!! iald i (!! iald v (exp (Lsyl (bi1i (!! bwv_okAt q)) (Lsyl bwv_everyGet (iand (Lsyl
				(Lsyl bwv_everyOne (iand (iand (iand (La1i ,io-set) (Lsyl ,rest-vec anl)) (La1i (ax_mp hi_ioOk (ax_mp ,io-set (!! bwv_okIn q)))))
					(Lsyl bwv_everyOne (iand (iand (iand (La1i ,exit-set) (Lsyl ,tail-vec anl)) (La1i (ax_mp hi_exitOk (ax_mp ,exit-set (!! bwv_okIn q))))) (!! bwv_tailOk q))))) anl) anr))))))))
		(theorem F pub bwv_typesIo ((M class)) "pNat M -> w32_hasAt (bwd_types M) mz wp1_ioSig" (named `(Lsyl bwv_hasHead (iand (La1i ,io-set) ,rest-vec))))
		(theorem F pub bwv_typesExit ((M class)) "pNat M -> w32_hasAt (bwd_types M) u1 wp1_exitSig"
			(named `(mpbird ,(rw '((o . (La1i Tb10))) '(w32_hasAt V o V) #f) (Lsyl bwv_hasNext (iand (iand (La1i ,io-set) ,rest-vec) (Lsyl bwv_hasHead (iand (La1i ,exit-set) ,tail-vec)))))))
		(theorem F bwv_twoMore ((K class)) "pNat K -> pAdd u2 K = ms (ms K)" (proof (by lia)))
		(theorem F pub bwv_typesHas ((M K class)) #"pNat M /\ (pNat K /\ ~ paLT M K) -> w32_hasAt (bwd_types M) (pAdd u2 K) (w32_sig (seq_rep u40 K) mz)"
			(named `(mpbird ,(rw `((o . (Lsyl bwv_twoMore ,(pth 'anr 'anl)))) '(w32_hasAt V o V) #f)
				(Lsyl bwv_hasNext (iand (iand (La1i ,io-set) (Lsyl ,rest-vec anl)) (Lsyl bwv_hasNext (iand (iand (La1i ,exit-set) (Lsyl ,tail-vec anl)) bwv_tailHas)))))))

		# -- The elements: the N functions behind the imports

		(def F bwv_refs ((N class) (dummy i y set)) class #"relationClass i y (word_below N i /\ y = w32_some (pAdd wb_3 i))")
		(define F (congr-lemmas F '((w32_some 1 #f))))
		(theorem F bwv_refsAt ((N class) (i b set)) #"bytes_at (bwv_refs N) i b <-> word_below N i /\ b = w32_some (pAdd wb_3 i)" (rel-at (rw x-is '(w32_some (pAdd V x)) #t)))
		(theorem F bwv_someSet ((A class)) "xSet A -> xSet (w32_some A)" (uses '((a Lid)) '(xSet (w32_some a)) '(xSetP (xSetN pZeroNat) xSetS)))
		(theorem F pub bwv_refsSeq ((N class)) "pNat N -> seq_of (bwv_refs N) N seq_univ"
			'(!! bwv_fnSeq i b c t bwv_refsAt bwv_refsAt (Lsyl bwv_someSet (La1i bwd_addSet)) (!! bytes_cleanRel i b)))
))
