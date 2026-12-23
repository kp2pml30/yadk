(define-library (model wasm wasm32 example hi_command)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example small) w32ex-up w32ex-at w32ex-puts w32ex-ands w32ex-all w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport)
		(only (model wasm wasm32 example program) w32ex-programEq)
		(only (model wasm wasm32 example hi_program) hi-lt hi-lookup hi-types hi-exports hi-fields hi-imports hi-name hi-writeName hi-exitName hi-def hi-request)
		(prefix (only (model wasm wasm32 example hi_valid) F) hi_valid:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/hi_command"))
		(import-unit F hi_valid:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define two (w32ex-nset 2))
		(define zero (w32ex-refl 'mz))
		(define module (w32ex-refl 'hi_module))
		(define xs (w32ex-refl 'hi_exports))
		(define start (cadr (cadr hi-exports)))
		(define request (w32ex-pairs z two z))
		(theorem F pub hi_resolve () #"w32_resolveRequest hi_exports wp1_request (w32_request u2 mz)"
			(let ((n (w32ex-at 4 1)) (a (w32ex-at 4 2)) (i (w32ex-at 4 3)))
				`(orr @ ax_mp tru ,(w32ex-puts `((n ,start) (a ,z) (i ,two) (j ,one))
					(w32ex-ands `(opsSym ,(w32ex-pairEq zero n a))
						(w32ex-transport 'congr_w32_hasAt (hi-lookup hi-exports 1) xs 'anr (w32ex-pairEq n zero i))
						`(opsSym ,(w32ex-pairEq zero i a)))))))

		# Peel the import tag and type index before comparing the two opaque names.
		(theorem F hi_identify ((a b j set) (N I class) (n #"xSet N") (i #"xSet I"))
			#"w32_import a b j = w32_import wp1_module N I -> j = I /\ (a = wp1_module /\ b = N)"
			(let* ((ab '(xSetP xSetS xSetS)) (mn `(xSetP ,hi-name n))
					(rest `(Lsyl anr (xInjD ,z (xSetP xSetS ,ab) ,z (xSetP i ,mn) Lid)))
					(parts `(xInjD xSetS ,ab i ,mn ,rest)))
				`(iand (Lsyl anl ,parts) (xInjD xSetS xSetS ,hi-name n (Lsyl anr ,parts)))))
		(define (offered i)
			(let* ((set (w32ex-pairs hi-name (if (= i 0) hi-writeName hi-exitName) (list-ref hi-types i)))
					(eq '(Lsyl Teqeq1 (bi2i mSetEq))))
				`(ax_mp tru @ !! xPut o ,set @ iand anr @ Lsyl (bi2i (!! mBeta v (oreqd (oreqd ,eq ,eq) ,eq)))
					,(if (= i 0) '(orld (orrd anr)) '(orrd anr)))))
		(theorem F hi_writeOffered () #"w32_offer wp1_module wp1_write wp1_ioSig e. wp1_offers" (offered 0))
		(theorem F hi_exitOffered () #"w32_offer wp1_module wp1_exit wp1_exitSig e. wp1_offers" (offered 1))
		(define (import-identity i hit)
			(let* ((name (if (= i 0) hi-writeName hi-exitName))
					(id `(Lsyl (hi_identify ,name ,(w32ex-nset i)) (mEqTrd (opsSym (Lsyl anlr (Lsyl anr anll))) ,hit)))
					(names `(Lsyl anr ,id)))
				`(!! xPut v ,(list-ref hi-types i)
					,(w32ex-ands
						(w32ex-transport 'congr_w32_hasAt (hi-lookup hi-types i) (w32ex-up 4) `(Lsyl anl (Lsyl ,id anl)) 'anr)
						(w32ex-transport 'congr_w32_sigOk (if (= i 0) 'hi_ioOk 'hi_exitOk) 'anr)
						`(sylc xElL (opsSym ,(w32ex-pairEq `(Lsyl anl (Lsyl ,names anl)) `(Lsyl anr (Lsyl ,names anl)) 'anr))
							(La1i ,(if (= i 0) 'hi_writeOffered 'hi_exitOffered)))))))
		# Discharge both imports by cases on the appended prefix. A definition cannot be an import.
		(theorem F hi_offerAt ((Y class) (i a b j set) (bound v set))
			#"Y = hi_types -> w32_hasAt hi_functions i (w32_import a b j) -> E. v (w32_hasAt Y j v /\ w32_sigOk v /\ w32_offer a b v e. wp1_offers)"
			`(!! opsElim k @ !! opsElim u @ exp @ !! bytes_catCases l anrr
				(!! bytes_catCases h anr
					,(import-identity 0 '(Lsyl anr (Lsyl (bi1i bytes_oneAt) anr)))
					,(import-identity 1 `(Lsyl anr (Lsyl (bi1i bytes_oneAt) (mpbid (La1i (seq_edgeCong (w32ex_consOne ,(cadr hi-imports)))) anrl)))))
				(xTag ,z ,one (xLtNe pZeroNat ,(hi-lt 0 1)) (Lsyl anlr anlr) (Lsyl anr (Lsyl (bi1i bytes_oneAt) anrl)))))
		(theorem F pub hi_linked () #"w32_linked hi_module wp1_offers"
			`(ax_mp tru ,(w32ex-puts hi-fields
				`(iand ,(w32ex-programEq 9) ,(w32ex-all '(i a b j)
					`(exp @ Lmpd (mpbid (Lsyl congr_w32_hasAt (iand ,(w32ex-at 10 2) (La1i (iani mEqId mEqId)))) anr)
						(Lsyl (!! hi_offerAt v) ,(w32ex-at 10 1))))))))
		(theorem F pub hi_requestOk () #"w32_requestOk hi_module wp1_request"
			(let ((i (w32ex-at 15 11)) (a (w32ex-at 15 12)) (v (w32ex-at 15 13)) (p (w32ex-at 15 14)))
				`(ax_mp tru ,(w32ex-puts (append hi-fields `((r ,request)))
					(w32ex-ands (w32ex-programEq 10)
						(w32ex-transport 'congr_w32_resolveRequest 'hi_resolve (w32ex-at 10 8) (w32ex-refl 'wp1_request) 'anr)
						`(orrd ,(w32ex-puts `((i ,two) (a ,z) (v ,hi-def) (p ,z) (w ,z))
							(w32ex-ands
								`(mEqTrd ,(w32ex-at 15 10) (opsSym ,(w32ex-pairEq zero i a)))
								(w32ex-transport 'congr_w32_funcAt 'hi_start module i v (w32ex-pairEq p 'anr))
								(w32ex-transport 'congr_w32_typed 'w32ex_emptyTyped a p)))))))))
		(theorem F pub hi_command () #"wasip1_command hi_module"
			(let ((x (w32ex-at 13 8)) (i (w32ex-at 13 12)))
				`(iani (iani (iani hi_valid hi_linked) hi_requestOk) @ ax_mp tru
					,(w32ex-puts (append hi-fields `((k ,z) (j ,one) (i ,two) (v ,hi-def)))
						(w32ex-ands (w32ex-programEq 13)
							`(mpbird (noteqd (Lsyl Teqeq1 ,(w32ex-at 13 4))) (La1i (xPairNe ,one)))
							(w32ex-transport 'congr_w32_hasAt (hi-lookup hi-exports 0) x (w32ex-at 13 10)
								(w32ex-refl '(w32_export wp1_memory u2 mz)))
							(w32ex-transport 'congr_w32_hasAt (hi-lookup hi-exports 1) x (w32ex-at 13 11)
								(w32ex-pairEq (w32ex-refl 'wp1_start) zero i))
							(w32ex-transport 'congr_w32_funcAt 'hi_start module i 'anr (w32ex-refl '(w32_sig mz mz))))))))
		(theorem F pub hi_initial () #"w32_boot wp1_request mz e. wasip1_starts hi_module"
			`(ax_mp tru @ !! xPut s ,(w32ex-pairs two hi-request z) @ iand anr @ Lsyl
				(bi2i (!! mBeta q @ aneq1d @ !! exeqd t @ aneq1d @ Lsyl Teqeq2 (bi2i mSetEq))) @ iand
				(!! xPut t ,(w32ex-pairs two hi-request z) @ iand (mEqTrd anr (opsSym anlr)) @ Lsyl (bi2i (!! mBeta v @ aneq1d @ aneq1d @ aneq1d @ Lsyl Teqeq1 (bi2i mSetEq)))
					,(w32ex-ands 'anr '(La1i hi_valid) '(La1i hi_linked) '(La1i hi_requestOk)))
				(La1i hi_command)))))
