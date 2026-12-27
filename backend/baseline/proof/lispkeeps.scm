# The lifts of `frame`, `apply` and `bind`, apart from `lispsplits` as all 6 rows would need more than 8 GB
(define-library (backend baseline proof lispkeeps)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof lisprows) named-lifts asks below few any)
		(prefix (only (backend baseline proof lisprows) F) backend/baseline/proof/lisprows:)
		(prefix (only (backend baseline proof captures) F) backend/baseline/proof/captures:)
		(prefix (only (backend baseline proof frame-row) F) backend/baseline/proof/frame-row:)
		(prefix (only (backend baseline proof apply-row) F) backend/baseline/proof/apply-row:)
		(prefix (only (backend baseline proof bind-row) F) backend/baseline/proof/bind-row:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/lispkeeps"))
		(import-unit F backend/baseline/proof/lisprows:F)
		(import-unit F backend/baseline/proof/captures:F)
		(import-unit F backend/baseline/proof/frame-row:F)
		(import-unit F backend/baseline/proof/apply-row:F)
		(import-unit F backend/baseline/proof/bind-row:F)
		(define str string-append)
		(define naming '(("Fn" . hFn) ("Nn" . hNn) ("Bv" . hBv) ("Cv" . hCv) ("Dv" . hDv) ("Vv" . hVv)))
		(define ending '(("Fn" . hFn) ("An" . hAn) ("Bv" . hBv) ("Cv" . hCv) ("Dv" . hDv) ("Vv" . hVv)))
		(define naming-sets '(hM hA hIs hXt hFn hNn hBv hCv hDv hVv hLv))
		(define ending-sets '(hM hA hIs hXt hNn hFn hAn hBv hCv hDv hVv hLv))
		(define some-type (cons any (num (offset "blc_any-type"))))
		(define slots (number-text (expt 2 27)))
		(define n-low (below "Nn" few))
		(define b-low (below "Bv" "Nn"))
		(define c-low (below "Cv" "Nn"))
		(define more "(pAdd u1 Nn) (blr_lispTyped Xt (pAdd u2 Nn) blc_any_type)")
		(define (splits js names) (str "blr_splitsOff Lo M A Un " js " " names " Bc Sh Be Lv"))
		(define (saved op fields text) (str #"((blr_saves X Vv Nn /\ blr_keeps Kp Vv X) /\ " (asks op fields "E" text) ")"))
		(define words-text #"(pNat Vv /\ pNat Nn) /\ pAdd Vv Nn = E")
		(define frames "(blr_frameItems Nn Bv Vv Kp Lv Xt Is)")
		(define applies "(blr_applyItems Nn Bv Cv Vv Kp Lv Xt Is)")
		(define binds "(blr_bindItems Nn Bv Cv Lv Xt Is)")
		(define (on . steps) (apply pth (cons 'Lid steps)))
		# that the words are those that the row keeps and the names, from the path to the number of the former
		(define (words-at . of-v) (list words-text `(iand (iand ,(apply on of-v) ,(on 'anr 'anl 'anl 'anl 'anr 'anl)) ,(on 'anr 'anl 'anr))))
		(define F (named-lifts F
			(list
				(list "Frame" "op-frame" naming "E"
					(str "(((" (below "Vv" slots) #" /\ " n-low #") /\ paLT mz Nn) /\ pAdd Vv Nn = E) /\ " (saved "op-frame" naming (splits frames more)))
					frames some-type
					(str "(pAdd (Tb1 (Tb1 u8)) (pAdd (pAdd (pMul (Tb0 (Tb0 (Tb0 (Tb1 u2)))) Vv) (pAdd (Tb1 (Tb0 (Tb1 u1))) (pMul (Tb1 (Tb1 (Tb0 (Tb1 u2)))) Nn))) "
						"(Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))))))")
					(words-at 'anr 'anl 'anl 'anl 'anl 'anl)
					'blr_frame `(,@naming-sets hKp) '(anl anl anl anr))
				(list "Apply" "op-apply" ending "E"
					(str "((((" b-low #" /\ " c-low #") /\ " (below "Vv" slots) #") /\ " n-low #") /\ paLT mz Nn) /\ pAdd Vv Nn = E) /\ " (saved "op-apply" ending (splits applies "Nn Xt")))
					applies #false
					(str "(pAdd (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 u1))))) (pAdd (pAdd (pMul (Tb0 (Tb0 (Tb0 (Tb1 u2)))) Vv) (pAdd (Tb1 (Tb0 (Tb1 u1))) (pMul (Tb0 (Tb0 (Tb1 (Tb1 u2)))) Nn))) "
						"(Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u4))))))))")
					(words-at 'anr 'anl 'anl 'anl 'anl 'anr 'anl)
					'blr_apply `(,@ending-sets hKp) '(anl anl anl anr))
				(list "Bind" "op-bind" naming "Nn"
					(str "((" b-low #" /\ " c-low #") /\ " n-low #") /\ (blr_zeros X /\ " (asks "op-bind" naming "Nn" (splits binds more)) ")")
					binds some-type "(pAdd (Tb0 (Tb1 (Tb0 (Tb1 u2)))) (pAdd (pMul (Tb0 (Tb0 (Tb1 (Tb1 u2)))) Nn) (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2)))))))))" #false
					'blr_bind naming-sets '(anl anr)))))
	))
