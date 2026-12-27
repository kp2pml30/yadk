# The lifts of the rows of rank 2 that stay in their block: `constant`, `variable`, `is-false`, `lisp-branch` and `return`
(define-library (backend baseline proof lispnames)
	(import (owl toplevel)
		(core file)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof lisprows) named-lifts asks below few any)
		(prefix (only (backend baseline proof lisprows) F) backend/baseline/proof/lisprows:)
		(prefix (only (backend baseline proof constant-row) F) backend/baseline/proof/constant-row:)
		(prefix (only (backend baseline proof variable-row) F) backend/baseline/proof/variable-row:)
		(prefix (only (backend baseline proof falses) F) backend/baseline/proof/falses:)
		(prefix (only (backend baseline proof ends-row) F) backend/baseline/proof/ends-row:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/lispnames"))
		(import-unit F backend/baseline/proof/lisprows:F)
		(import-unit F backend/baseline/proof/constant-row:F)
		(import-unit F backend/baseline/proof/variable-row:F)
		(import-unit F backend/baseline/proof/falses:F)
		(import-unit F backend/baseline/proof/ends-row:F)
		(define str string-append)
		(define (put op . xs) (str "(blt_with (blt_put " op (foldr (λ (x r) (str " " x r)) ")" xs) " mz mz)"))
		(define (items xs) (foldr (λ (x r) (str "(pr " x " " r ")")) "Is" xs))
		(define (free k x) (str "(pAdd " (number-text k) " " x ")"))
		(define slots (number-text (expt 2 27)))
		(define naming '(("Fn" . hFn) ("Nn" . hNn) ("Bv" . hBv) ("Cv" . hCv) ("Dv" . hDv) ("Vv" . hVv)))
		(define ending '(("Fn" . hFn) ("An" . hAn) ("Bv" . hBv) ("Cv" . hCv) ("Dv" . hDv) ("Vv" . hVv)))
		(define naming-sets '(hM hA hIs hXt hNn hBv hCv hVv hBc hFn hDv))
		(define ending-sets '(hM hA hIs hXt hNn hBv hCv hBc hFn hAn hDv hVv))
		(define some-type (cons any (num (offset "blc_any-type"))))
		(define b-low (below "Bv" "Nn"))
		(define n-low (below "Nn" few))
		(define more-names "(pAdd u1 Nn)")
		(define (more-types w) (str "(blr_lispTyped Xt (pAdd u2 Nn) " w ")"))
		(define (names js n x) (str "blr_namesOn Lo M A Un " js " " n " " x " Bc"))

		(define constants (items (list (put "blc_any_const" "u40" (free 4 "Nn") "mz" "mz" "mz" "Bv") (put "blc_op_get" "mz" (free 3 "Nn") "u2" (free 4 "Nn") "mz" "mz"))))
		(define outwards (str "(pr (blt_with (blt_put blc_op_outwards mz " (free 3 "Nn") " " (free 3 "Bv") " Cv " (free 4 "Nn") " mz) E X) Is)"))
		(define falses
			(items (list (put "blc_any_const" "u40" (free 4 "Nn") "mz" "mz" "mz" "mz") (put "blc_op_get_octets" "u8" (free 5 "Nn") (free 3 "Bv") (free 4 "Nn") "mz" "mz")
				(put "blc_any_const" "u40" (free 4 "Nn") "mz" "mz" "mz" (number-text 13)) (put "blc_any_eq" "mz" (free 3 "Nn") (free 5 "Nn") (free 4 "Nn") "mz" "mz"))))
		(define branches (items (list (put "blc_any_branch" "mz" "mz" (free 3 "Bv") "mz" "mz" "mz"))))
		(define returns
			(str "(pr (blt_with (blt_put blc_any_jump mz mz " (number-text 26) " mz mz mz) " (number-text 3)
				" (blr_lispTyped (blr_lispTyped (blr_lispTyped mz mz " (free 3 "Cv") ") u1 " (free 3 "Bv") ") u2 u2)) Is)"))
		(define F (named-lifts F
			(list
				(list "Constant" "op-constant" naming "E"
					(str "(" n-low #" /\ pNat Bv) /\ " (asks "op-constant" naming "E" (str (names constants more-names (more-types any)) #" /\ (mem_raw_loadRel M (pAdd A blf_slots) u8 Sl /\ paLT Bv Sl)")))
					constants some-type "(Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))" #false 'blr_constant naming-sets '(anl anl))
				(list "Variable" "op-variable" naming "E"
					(str "((" n-low #" /\ (" b-low #" /\ " (below "Cv" slots) #")) /\ blr_zeros X) /\ " (asks "op-variable" naming "E" (names outwards more-names (more-types any))))
					outwards some-type "(pAdd (Tb1 (Tb1 (Tb1 u2))) (pAdd (pMul (Tb0 (Tb0 (Tb1 (Tb1 u2)))) E) (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u2)))))))" #false
					'blr_variable '(hM hA hIs hXt hNn hBv hCv hVv hBc hE hX hFn hDv) '(anl anl anl))
				(list "IsFalse" "op-is-false" naming "E"
					(str "(" n-low #" /\ " b-low #") /\ " (asks "op-is-false" naming "E" (names falses more-names (more-types "u1"))))
					falses (cons "u1" (num 1)) "(Tb0 (Tb1 (Tb1 (Tb1 u8))))" #false 'blr_isFalse naming-sets '(anl anl))
				(list "LispBranch" "op-lisp-branch" ending "E"
					(str "(" n-low #" /\ " b-low #") /\ " (asks "op-lisp-branch" ending "E" (names branches "Nn" "Xt")))
					branches #false "(Tb0 (Tb1 (Tb1 (Tb1 u2))))" #false 'blr_branchRow ending-sets '(anl anl))
				(list "Return" "op-return" ending "E"
					(str "(" n-low #" /\ (" b-low #" /\ " (below "Cv" "Nn") #")) /\ " (asks "op-return" ending "E" (names returns "Nn" "Xt")))
					returns #false "(Tb0 (Tb1 (Tb0 (Tb0 (Tb1 u2)))))" #false 'blr_return ending-sets '(anl anl)))))
	))
