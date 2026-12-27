# The lifts of `closure`, `group` and `lambda`, which split a block off with the names of theirs, as `frame`, `apply` and `bind` in `lispkeeps`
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
		(prefix (only (backend baseline proof lambda-row) F) backend/baseline/proof/lambda-row:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/lispsplits"))
		(import-unit F backend/baseline/proof/lisprows:F)
		(import-unit F backend/baseline/proof/captures:F)
		(import-unit F backend/baseline/proof/group-row:F)
		(import-unit F backend/baseline/proof/lambda-row:F)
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
		(define closures "(blr_closureItems Nn Bv Cv Vv Lv Xt Is)")
		(define group-items "(blr_groupItems Nn Bv Vv Lv Xt Is)")
		(define lambdas "(blr_lambdaItems Nn Bv Cv Dv Vv Lv Xt Is)")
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
					'blr_lambda ending-sets '(anl anl anl anl anr)))))
	))
