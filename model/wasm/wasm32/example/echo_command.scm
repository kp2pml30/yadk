(define-library (model wasm wasm32 example echo_command)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example small) w32ex-up w32ex-at w32ex-puts w32ex-ands w32ex-all w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport)
		(only (model wasm wasm32 example program) w32ex-programEq)
		(only (model wasm wasm32 example hi_program) hi-lt hi-lookup hi-request hi-name hi-writeName hi-exitName)
		(only (model wasm wasm32 example echo_program) echo-types echo-exports echo-fields echo-imports echo-readName echo-def)
		(prefix (only (model wasm wasm32 example echo_valid) F) echo_valid:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/echo_command"))
		(import-unit F echo_valid:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define two (w32ex-nset 2))
		(define three (w32ex-nset 3))
		(define zero (w32ex-refl 'mz))
		(define module (w32ex-refl 'echo_module))
		(define xs (w32ex-refl 'echo_exports))
		(define start (cadr (cadr echo-exports)))
		(define request (w32ex-pairs z three z))
		(theorem F pub echo_resolve () #"w32_resolveRequest echo_exports wp1_request (w32_request (Tb1 u1) mz)"
			(let ((n (w32ex-at 4 1)) (a (w32ex-at 4 2)) (i (w32ex-at 4 3)))
				`(orr @ ax_mp tru ,(w32ex-puts `((n ,start) (a ,z) (i ,three) (j ,one))
					(w32ex-ands `(opsSym ,(w32ex-pairEq zero n a))
						(w32ex-transport 'congr_w32_hasAt (hi-lookup echo-exports 1) xs 'anr (w32ex-pairEq n zero i))
						`(opsSym ,(w32ex-pairEq zero i a)))))))

		(theorem F echo_readOffered () #"w32_offer wp1_module wp1_read wp1_ioSig e. wp1_offers"
			(let ((set (w32ex-pairs hi-name echo-readName (list-ref echo-types 2))) (eq '(Lsyl Teqeq1 (bi2i mSetEq))))
				`(ax_mp tru @ !! xPut o ,set @ iand anr @ Lsyl (bi2i (!! mBeta v (oreqd (oreqd ,eq ,eq) ,eq)))
					(orld (orld anr)))))
		(define (import-identity i hit)
			(let* ((name (list-ref (list hi-writeName hi-exitName echo-readName) i))
					(up (if (= i 0) 'anll '(Lsyl anl anll)))
					(id `(Lsyl (hi_identify ,name ,(w32ex-nset i)) (mEqTrd (opsSym (Lsyl anlr (Lsyl anr ,up))) ,hit)))
					(names `(Lsyl anr ,id)))
				`(!! xPut v ,(list-ref echo-types i)
					,(w32ex-ands
						(w32ex-transport 'congr_w32_hasAt (hi-lookup echo-types i) (w32ex-up (if (= i 0) 4 5)) `(Lsyl anl (Lsyl ,id anl)) 'anr)
						(w32ex-transport 'congr_w32_sigOk (if (= i 1) 'hi_exitOk 'hi_ioOk) 'anr)
						`(sylc xElL (opsSym ,(w32ex-pairEq `(Lsyl anl (Lsyl ,names anl)) `(Lsyl anr (Lsyl ,names anl)) 'anr))
							(La1i ,(list-ref '(hi_writeOffered hi_exitOffered echo_readOffered) i)))))))
		# Discharge all three imports by cases on the appended prefix. A definition cannot be an import.
		(theorem F echo_offerAt ((Y class) (i a b j set) (bound v set))
			#"Y = echo_types -> w32_hasAt echo_functions i (w32_import a b j) -> E. v (w32_hasAt Y j v /\ w32_sigOk v /\ w32_offer a b v e. wp1_offers)"
			`(!! opsElim k @ !! opsElim u @ exp @ !! bytes_catCases l anrr
				(!! bytes_catCases h anr
					,(import-identity 0 '(Lsyl anr (Lsyl (bi1i bytes_oneAt) anr)))
					(!! bytes_catCases g anrl
						,(import-identity 1 '(Lsyl anr (Lsyl (bi1i bytes_oneAt) anr)))
						,(import-identity 2 `(Lsyl anr (Lsyl (bi1i bytes_oneAt)
							(mpbid (La1i (seq_edgeCong (w32ex_consOne ,(list-ref echo-imports 2)))) anrl))))))
				(xTag ,z ,one (xLtNe pZeroNat ,(hi-lt 0 1)) (Lsyl anlr anlr) (Lsyl anr (Lsyl (bi1i bytes_oneAt) anrl)))))
		(theorem F pub echo_linked () #"w32_linked echo_module wp1_offers"
			`(ax_mp tru ,(w32ex-puts echo-fields
				`(iand ,(w32ex-programEq 9) ,(w32ex-all '(i a b j)
					`(exp @ Lmpd (mpbid (Lsyl congr_w32_hasAt (iand ,(w32ex-at 10 2) (La1i (iani mEqId mEqId)))) anr)
						(Lsyl (!! echo_offerAt v) ,(w32ex-at 10 1))))))))
		(theorem F pub echo_requestOk () #"w32_requestOk echo_module wp1_request"
			(let ((i (w32ex-at 15 11)) (a (w32ex-at 15 12)) (v (w32ex-at 15 13)) (p (w32ex-at 15 14)))
				`(ax_mp tru ,(w32ex-puts (append echo-fields `((r ,request)))
					(w32ex-ands (w32ex-programEq 10)
						(w32ex-transport 'congr_w32_resolveRequest 'echo_resolve (w32ex-at 10 8) (w32ex-refl 'wp1_request) 'anr)
						`(orrd ,(w32ex-puts `((i ,three) (a ,z) (v ,echo-def) (p ,z) (w ,z))
							(w32ex-ands
								`(mEqTrd ,(w32ex-at 15 10) (opsSym ,(w32ex-pairEq zero i a)))
								(w32ex-transport 'congr_w32_funcAt 'echo_start module i v (w32ex-pairEq p 'anr))
								(w32ex-transport 'congr_w32_typed 'w32ex_emptyTyped a p)))))))))
		(theorem F pub echo_command () #"wasip1_command echo_module"
			(let ((x (w32ex-at 13 8)) (i (w32ex-at 13 12)))
				`(iani (iani (iani echo_valid echo_linked) echo_requestOk) @ ax_mp tru
					,(w32ex-puts (append echo-fields `((k ,z) (j ,one) (i ,three) (v ,echo-def)))
						(w32ex-ands (w32ex-programEq 13)
							`(mpbird (noteqd (Lsyl Teqeq1 ,(w32ex-at 13 4))) (La1i (xPairNe ,one)))
							(w32ex-transport 'congr_w32_hasAt (hi-lookup echo-exports 0) x (w32ex-at 13 10)
								(w32ex-refl '(w32_export wp1_memory u2 mz)))
							(w32ex-transport 'congr_w32_hasAt (hi-lookup echo-exports 1) x (w32ex-at 13 11)
								(w32ex-pairEq (w32ex-refl 'wp1_start) zero i))
							(w32ex-transport 'congr_w32_funcAt 'echo_start module i 'anr (w32ex-refl '(w32_sig mz mz))))))))
		(theorem F pub echo_initial () #"w32_boot wp1_request mz e. wasip1_starts echo_module"
			`(ax_mp tru @ !! xPut s ,(w32ex-pairs two hi-request z) @ iand anr @ Lsyl
				(bi2i (!! mBeta q @ aneq1d @ !! exeqd t @ aneq1d @ Lsyl Teqeq2 (bi2i mSetEq))) @ iand
				(!! xPut t ,(w32ex-pairs two hi-request z) @ iand (mEqTrd anr (opsSym anlr)) @ Lsyl (bi2i (!! mBeta v @ aneq1d @ aneq1d @ aneq1d @ Lsyl Teqeq1 (bi2i mSetEq)))
					,(w32ex-ands 'anr '(La1i echo_valid) '(La1i echo_linked) '(La1i echo_requestOk)))
				(La1i echo_command)))))
