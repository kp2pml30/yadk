# The lifts of the rows of rank 2 that split a block off with the names of theirs: `closure`, `group`, `lambda`, `frame`, `apply` and `bind`
(define-library (backend baseline proof lispsplits)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof lisprows) named-lifts asks below few any)
		(prefix (only (backend baseline proof lisprows) F) backend/baseline/proof/lisprows:)
		(prefix (only (backend baseline proof captures) F) backend/baseline/proof/captures:)
		(prefix (only (backend baseline proof group-row) F) backend/baseline/proof/group-row:)
		(prefix (only (backend baseline proof lambda-row) F) backend/baseline/proof/lambda-row:)
		(prefix (only (backend baseline proof frame-row) F) backend/baseline/proof/frame-row:)
		(prefix (only (backend baseline proof apply-row) F) backend/baseline/proof/apply-row:)
		(prefix (only (backend baseline proof bind-row) F) backend/baseline/proof/bind-row:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/lispsplits"))
		(import-unit F backend/baseline/proof/lisprows:F)
		(import-unit F backend/baseline/proof/captures:F)
		(import-unit F backend/baseline/proof/group-row:F)
		(import-unit F backend/baseline/proof/lambda-row:F)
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
		(define (groups js names from to) (str "blr_splitsGroup Lo M A Un " js " " names " Bc Sh Be Lv " from " " to))
		(define (filled op fields text) (str #"(blr_zeros X /\ " (asks op fields "Nn" text) ")"))
		(define (saved op fields text) (str #"((blr_saves X Vv Nn /\ blr_keeps Kp Vv X) /\ " (asks op fields "E" text) ")"))
		(define words-text #"(pNat Vv /\ pNat Nn) /\ pAdd Vv Nn = E")
		(define closures "(blr_closureItems Nn Bv Cv Vv Lv Xt Is)")
		(define group-items "(blr_groupItems Nn Bv Vv Lv Xt Is)")
		(define lambdas "(blr_lambdaItems Nn Bv Cv Dv Vv Lv Xt Is)")
		(define frames "(blr_frameItems Nn Bv Vv Kp Lv Xt Is)")
		(define applies "(blr_applyItems Nn Bv Cv Vv Kp Lv Xt Is)")
		(define binds "(blr_bindItems Nn Bv Cv Lv Xt Is)")
		(define (on . steps) (apply pth (cons 'Lid steps)))
		# that the words are those that the row keeps and the names, from the path to the number of the former
		(define (words-at . of-v) (list words-text `(iand (iand ,(apply on of-v) ,(on 'anr 'anl 'anl 'anl 'anr 'anl)) ,(on 'anr 'anl 'anr))))
		(define F (named-lifts F
			(list
				(list "Closure" "op-closure" naming "Nn"
					(str "((" c-low #" /\ " n-low #") /\ " (below "Vv" "u10000000") #") /\ " (filled "op-closure" naming (splits closures more)))
					closures some-type "(pAdd (Tb1 (Tb0 (Tb0 (Tb1 u2)))) (pAdd (pMul (Tb0 (Tb0 (Tb1 (Tb1 u2)))) Nn) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u1))))))))))" #false
					'blr_closure naming-sets '(anl anl anr))
				(list "Group" "op-group" naming "Nn"
					(str "((" b-low #" /\ " n-low #") /\ " (below "Vv" slots) #") /\ " (filled "op-group" naming (groups group-items more "u1" "(pAdd u1 Vv)")))
					group-items some-type "(pAdd (Tb1 (Tb0 (Tb0 (Tb1 u2)))) (pAdd (pMul (Tb0 (Tb0 (Tb1 (Tb1 u2)))) Nn) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))))))" #false
					'blr_group naming-sets '(anl anl anr))
				(list "Lambda" "op-lambda" ending "Nn"
					(str "((((" c-low #" /\ " n-low #") /\ " (below "Vv" "u10000000") #") /\ " (below "Dv" "u10000000000") #") /\ pAdd Cv u1 = Nn) /\ "
						(filled "op-lambda" ending (str #"((mem_raw_loadRel M (pAdd A blf_lambda) u8 Dv /\ mem_raw_loadRel M (pAdd A blf_lambda_end) u8 Le) /\ " (groups lambdas "Nn Xt" "(pAdd u1 Dv)" "Le") ")")))
					lambdas #false "(pAdd (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 u1))))) (pAdd (pMul (Tb0 (Tb1 (Tb1 (Tb1 u2)))) Nn) (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1))))))))))" #false
					'blr_lambda ending-sets '(anl anl anl anl anr))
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
					(str "((" b-low #" /\ " c-low #") /\ " n-low #") /\ " (filled "op-bind" naming (splits binds more)))
					binds some-type "(pAdd (Tb0 (Tb1 (Tb0 (Tb1 u2)))) (pAdd (pMul (Tb0 (Tb0 (Tb1 (Tb1 u2)))) Nn) (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2)))))))))" #false
					'blr_bind naming-sets '(anl anr)))))
	))
