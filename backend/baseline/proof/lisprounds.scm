# The lifts of the rows of rank 2 that work through a list: `fill`, `load-names`, `outwards` and `put-words`, each with a word left and without one
(define-library (backend baseline proof lisprounds)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof lisprows) row-lift whole-of below ends)
		(prefix (only (backend baseline proof lisprows) F) backend/baseline/proof/lisprows:)
		(prefix (only (backend baseline proof rounds) F) backend/baseline/proof/rounds:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/lisprounds"))
		(import-unit F backend/baseline/proof/lisprows:F)
		(import-unit F backend/baseline/proof/rounds:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define zero (cons "mz" (num 0)))
		(define grows "(blr_lispGrows A)")
		(define loop #"(bls_order A B C O S /\ blr_loStays A B C S Nb Lo)")
		(define (put op . xs) (str "(blt_with (blt_put " op (foldr (λ (x r) (str " " x r)) ")" xs) " mz mz)"))
		(define (again op . xs) (str "(blt_with (blt_put blc_op_" op (foldr (λ (x r) (str " " x r)) ")" xs) " Kn (blt_later X))"))
		(define (items xs) (foldr (λ (x r) (str "(pr " x " " r ")")) "Is" xs))

		# the 2 lifts NAME, that the row's theorem ROW with SETS has for its item in the state LIMITS: with a word left what more it asks for, MORE, its items and steps, and
		# without one these
		(define (round F name op fields limits row sets more turn turn-steps end end-steps)
			(let* ((called (λ (s) (string->symbol (str "bpl_" s name)))) (block (str "row-" (list->string (cdr (cdr (cdr (string->list op)))))))
					(steps (λ (F s nat count text) (add-theorem F (called s) (if (string=? count "mz") '() '((Kn class)))
						(str "pNat " nat " -> (pNat " text #" /\ ~ paLT (pAdd (pMul u80 " count ") u400) " text ")") '(:steps (by lia)))))
					(recounts (λ (count js) (str "blr_recounts Lo Un " (whole-of op fields count) " " js)))
					(before (str "(" limits #" /\ " loop #") /\ ")) (lift (λ (sets) `(Lsyl (,row hM hA hB hC hO hG hZ hIs hY hUn ,@sets) anl)))
					(nat (apply on (if (string=? more "pNat Kn") '(anr anl) '(anr anl anl))))
					(F (steps (steps F "stepsTurn" "Kn" "(ms Kn)" turn-steps) "stepsEnd" "mz" "mz" end-steps))
					(F (row-lift F (called "turn") op fields "(ms Kn)" block grows '() (str before "(" more #" /\ " (recounts "(ms Kn)" turn) ")") turn "Y" turn-steps
						`(exp (Lsyl ,(called "stepsTurn") (Lsyl ,nat anl))) `(Lmpd anr ,(fst (lift sets))))))
				(row-lift F (called "end") op fields "mz" block grows '() (str before (recounts "mz" end)) end "Y" end-steps
					`(La1i ,(called "stepsEnd")) `(Lmpd anr ,(snd (lift (map (λ (h) (if (memq h '(hKn hWv)) (num 0) h)) sets)))))))

		(define many "u10000000000")
		(define few-steps "(Tb1 u4)")
		(define at-name (str #"(bls_isName Dv /\ " (below "Vv" many) ")"))
		(define naming `(,zero ,zero ,zero ,zero ("Dv" . hDv) ("Vv" . hVv)))
		(define F
			(round F "Fill" "op-fill" naming at-name 'blz_fillRow '(hKn hWv hDv hVv) #"(pNat Kn /\ (pr mz Wv e. X /\ bls_isName Wv))"
				(items (list (put "blc_any_const" "u40" "Dv" "mz" "mz" "mz" "Vv") (put "blc_op_set" "mz" "mz" "u1" "Dv" "(pAdd (Tb1 u1) Wv)" "mz")
					(again "fill" "mz" "mz" "mz" "mz" "Dv" "(pAdd u1 Vv)")))
				"(Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 u2))))))" "Is" few-steps))
		(define F
			(round F "LoadNames" "op-load-names" naming at-name 'blz_loadRow '(hKn hDv hVv) "pNat Kn"
				(items (list (put "blc_any_const" "u40" "Dv" "mz" "mz" "mz" "Vv") (put "blc_op_get" "mz" "(pAdd (Tb1 u1) Vv)" "u1" "Dv" "mz" "mz")
					(again "load_names" "mz" "mz" "mz" "mz" "Dv" "(pAdd u1 Vv)")))
				"(Tb1 (Tb1 (Tb1 u10)))" "Is" few-steps))
		(define F
			(round F "Outwards" "op-outwards" `(,zero ("An" . hAn) ("Bv" . hBv) ("Cv" . hCv) ("Dv" . hDv) ,zero)
				(str #"((bls_isName An /\ (bls_isName Bv /\ bls_isName Dv)) /\ " (below "Cv" many) ")") 'blz_outRow '(hKn hAn hBv hCv hDv) "pNat Kn"
				(items (list (put "blc_any_const" "u40" "Dv" "mz" "mz" "mz" "mz") (put "blc_op_get" "mz" "An" "Bv" "Dv" "mz" "mz") (again "outwards" "mz" "An" "An" "Cv" "Dv" "mz")))
				"(Tb0 (Tb0 (Tb0 (Tb1 u8))))"
				(items (list (put "blc_any_const" "u40" "Dv" "mz" "mz" "mz" "(pAdd u1 Cv)") (put "blc_op_get" "mz" "An" "Bv" "Dv" "mz" "mz")))
				"(Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u2)))))"))
		(define F
			(round F "PutWords" "op-put-words" `(,zero ,zero ,zero ,zero ,zero ("Vv" . hVv)) (below "Vv" many) 'blz_storeRow '(hKn hWv hVv)
				#"(pNat Kn /\ (pr mz Wv e. X /\ yb_bits u40 Wv))"
				(items (list (put "blc_any_const" "u40" "(Tb1 u1)" "mz" "mz" "mz" "Vv") (put "blc_any_const" "u40" "u4" "mz" "mz" "mz" "Wv")
					(put "blc_op_put_octets" "u8" "mz" "u1" "(Tb1 u1)" "u4" "mz") (again "put_words" "mz" "mz" "mz" "mz" "mz" "(pAdd u8 Vv)")))
				"(Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u2))))))" "Is" few-steps))
	))
