(define-library (model wasm wasm32 example echo_valid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example small) w32ex-up w32ex-at w32ex-puts w32ex-ands w32ex-all w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq w32ex-vecAt w32ex-nat)
		(only (model wasm wasm32 example body) w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport w32ex-equal)
		(only (model wasm wasm32 example program) w32ex-programEq)
		(only (model wasm wasm32 example hi_program) hi-lookup hi-name hi-writeName hi-exitName hi-unary hi-bits)
		(only (model wasm wasm32 example echo_program) echo-types echo-code echo-exports echo-fields echo-imports echo-readName echo-def echo-image)
		(prefix (only (model wasm wasm32 example echo_cert) F) echo_cert:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/echo_valid"))
		(import-unit F echo_cert:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define two (w32ex-nset 2))
		(define three (w32ex-nset 3))
		(define zero (w32ex-refl 'mz))
		(define types (w32ex-refl 'echo_types))
		(define module (w32ex-refl 'echo_module))
		(define functions (w32ex-refl 'echo_functions))
		(define (bounded xs)
			`(w32ex_listOf ,(w32ex-vecSeq xs)
				(mpbir (xBits (iani (! mEqId u20) ,(hi-unary (length xs)))) ,(hi-bits (length xs)))))
		(define (at n) (w32ex-at 9 n))
		(define (check xs prove)
			(let ((s (w32ex-vecSeq xs)))
				`(Lmpd (Lsyl anl (seq_bound ,s))
					,(fold (lambda (rest i)
						(let ((b `(Lmpd anr (Lsyl (w32ex_atUnique ,s ,(w32ex-vecAt xs i)) anl))))
							`(w32ex_caseStep ,(w32ex-nat i) (exp ,(prove i b)) ,rest)))
						'(La1i (absurd bytes_noZeroIndex)) (iota 0 1 (length xs))))))
		(theorem F echo_typesOk ((Y class) (bound i v set)) #"Y = echo_types -> A. i A. v (bytes_at Y i v -> w32_sigOk v)"
			`(!! iald i @ !! iald v @ exp @ Lsyl
				,(check echo-types (lambda (i b) (w32ex-transport 'congr_w32_sigOk
					(list-ref '(hi_ioOk hi_exitOk hi_ioOk w32ex_emptySig) i) b)))
				(mpbid (Lsyl seq_edgeCong anl) anr)))
		(define (import-check i b)
			(let ((j (w32ex-at 4 3)))
				(w32ex-puts `((m ,hi-name) (n ,(list-ref (list hi-writeName hi-exitName echo-readName) i)) (j ,(w32ex-nset i)) (y ,(list-ref echo-types i)))
					(w32ex-ands `(mEqTrd (Lsyl ,b ,(w32ex-up 4)) (opsSym ,(w32ex-pairEq zero j (w32ex-at 4 1) (w32ex-at 4 2))))
						(w32ex-transport 'xBits (hi-bits i) (w32ex-refl 'u20) j)
						(w32ex-transport 'congr_w32_hasAt (hi-lookup echo-types i) types j 'anr)))))
		(theorem F echo_funcs () #"w32_funcsOk echo_module echo_types echo_functions"
			(let* ((ctx (w32ex-up 5)) (j (w32ex-at 5 1)) (p (w32ex-at 5 2)) (r (w32ex-at 5 3))
					(hit `(Lsyl anr @ Lsyl (bi1i bytes_oneAt) @ mpbid (Lsyl seq_edgeCong (Lsyl anlr ,ctx)) (Lsyl anr ,ctx))))
				`(ax_mp tru ,(w32ex-puts `((a (ws_seqSet ,(w32ex-vecSeq echo-imports))) (b (xOneSet ,echo-def)))
					(w32ex-ands '(opsSym (sylc ws_appEq anlr anr))
						(w32ex-transport 'congr_w32_list (bounded echo-imports) 'anlr)
						(w32ex-transport 'congr_w32_list `(w32ex_listOf (w32ex_oneSeq ,echo-def) w32ex_bitsOne) 'anr)
						(w32ex-all '(i f) `(exp @ Lsyl ,(check echo-imports import-check) (mpbid (Lsyl seq_edgeCong anllr) anr)))
						(w32ex-all '(i f) `(exp ,(w32ex-puts `((j ,three) (p ,z) (r ,z) (l ,z) (c (ws_seqSet ,(w32ex-vecSeq echo-code))))
							(w32ex-ands
								`(mEqTrd ,hit (opsSym ,(w32ex-pairEq (w32ex-refl 'u1) j 'anlr 'anr)))
								(w32ex-transport 'xBits (hi-bits 3) (w32ex-refl 'u20) j)
								(w32ex-transport 'congr_w32_hasAt (hi-lookup echo-types 3) types j (w32ex-pairEq p r))
								(w32ex-transport 'congr_w32_bodyOk 'echo_body module p r 'anlr 'anr))))))))))

		(theorem F echo_data () #"w32_dataOk (w32_limits u1 u1) (bytes_one (w32_segment mz echo_image))"
			`(iani (iani (w32ex_listOf (w32ex_oneSeq (xSetP ,z ,echo-image)) w32ex_bitsOne) (orr (xPairNe ,one))) @
				!! ax_gen i @ !! ax_gen s @ !! xPut a ,z @ !! xPut p ,echo-image
				,(w32ex-ands
					'(mEqTrd (Lsyl anr (Lsyl (bi1i bytes_oneAt) anll)) (opsSym (sylc xPairEq anlr anr)))
					(w32ex-transport 'xBits 'w32ex_bitsZero (w32ex-refl 'u20) 'anlr)
					'(mpbird (Lsyl seq_lenCong (mEqTrd (Lsyl ws_lenEq anr) (La1i (ws_lenOf echo_imageSeq))))
						(mpbird (Lsyl seq_ofCong anr) (La1i echo_imageSeq)))
					(w32ex-transport 'xBits (hi-bits 8) (w32ex-refl 'u20)
						'(mEqTrd (Lsyl ws_lenEq anr) (La1i (ws_lenOf echo_imageSeq)))))))
		(theorem F echo_memoryIndex () #"w32_exportIndexOk echo_functions mz (w32_limits u1 u1) mz u2 mz"
			(with-dummies (v) `(iani w32ex_bitsZero (orl (orr (iani (iani mEqId mEqId) (xPairNe ,one)))))))
		(theorem F echo_startIndex () #"w32_exportIndexOk echo_functions mz (w32_limits u1 u1) mz mz (Tb1 u1)"
			`(iani ,(hi-bits 3) @ orl @ orl @ orl @ iani mEqId @ ax_mp tru @ !! xPut v ,echo-def
				,(w32ex-transport 'congr_w32_hasAt 'echo_defAt functions (w32ex-refl '(Tb1 u1)) 'anr)))

		(theorem F echo_tailHit ((i v set)) #"bytes_at (seq_cons (w32_export wp1_start mz (Tb1 u1)) mz) i v -> i = mz /\ v = w32_export wp1_start mz (Tb1 u1)"
			`(Lsyl (bi1i bytes_oneAt) (bi1i (seq_edgeCong (w32ex_consOne ,(cadr echo-exports))))))
		# Re-run the two-entry lookup on a competing export; the other name cannot match.
		(define mem (cadr (car echo-exports)))
		(define start (cadr (cadr echo-exports)))
		(define (same-name i)
			(let ((same (if (= i 0) mem start)) (other (if (= i 0) start mem)))
				`(!! eex k @ !! eex v @ !! bytes_catCases j anr
					,(if (= i 0) '(mEqTrd (opsSym (Lsyl anll anl)) (Lsyl anl (Lsyl (bi1i bytes_oneAt) anr)))
						`(xTag ,other ,same hi_distinct (Lsyl anr (Lsyl (bi1i bytes_oneAt) anr)) (Lsyl anlr anl)))
					,(if (= i 0) `(xTag ,same ,other hi_distinct (Lsyl anlr anl) (Lsyl anr (Lsyl echo_tailHit anrl)))
						'(mEqTrd (opsSym (Lsyl anll anl)) (mEqTrd (opsSym anrr)
							(mEqTrd (Lsyl Taddeq2 (Lsyl anl (Lsyl echo_tailHit anrl))) (La1i (Teqtr (Tadd0 (pSuccNat pZeroNat)) (Teqcom Tb10))))))))))
		(theorem F echo_memUnique ((B H D class)) #"w32_hasAt echo_exports B (w32_export wp1_memory H D) -> B = mz" (same-name 0))
		(theorem F echo_startUnique ((B H D class)) #"w32_hasAt echo_exports B (w32_export wp1_start H D) -> B = u1" (same-name 1))
		(define (export-check i x)
			(let ((n (w32ex-at 3 1)) (k (w32ex-at 3 2)) (j 'anr))
				(w32ex-puts `((n ,(if (= i 0) mem start)) (k ,(if (= i 0) two z)) (j ,(if (= i 0) z three)))
					(w32ex-ands `(mEqTrd (Lsyl ,x ,(w32ex-up 3)) (opsSym ,(w32ex-pairEq n k j)))
						(w32ex-transport 'congr_w32_exportIndexOk (if (= i 0) 'echo_memoryIndex 'echo_startIndex)
							functions zero (w32ex-refl '(w32_limits u1 u1)) zero k j)
						(w32ex-all '(b h d) `(exp @ mEqTrd
							(Lsyl ,(if (= i 0) 'echo_memUnique 'echo_startUnique) @ mpbid
								,(w32ex-equal 'congr_w32_hasAt (w32ex-refl 'echo_exports) (w32ex-refl 'b)
									(w32ex-pairEq (w32ex-at 4 1) (w32ex-refl 'h) (w32ex-refl 'd))) anr)
							(opsSym (mEqTrd ,(w32ex-at 4 0) (La1i ,(hi-unary i))))))))))
		(theorem F echo_exportsOk () #"w32_exportsOk echo_functions mz (w32_limits u1 u1) mz echo_exports"
			`(iani ,(bounded echo-exports) @ !! ax_gen i @ !! ax_gen x ,(check echo-exports export-check)))
		(theorem F pub echo_valid () #"wasm32_valid echo_module"
			(with-dummies (ii ff)
				`(ax_mp tru ,(w32ex-puts echo-fields
					(w32ex-ands (w32ex-programEq 9)
						(w32ex-transport 'congr_w32_list (bounded echo-types) (at 1))
						`(Lsyl (!! echo_typesOk i val) ,(at 1))
						(w32ex-transport 'congr_w32_funcsOk 'echo_funcs module (at 1) (at 2))
						(w32ex-transport 'congr_w32_resourcesOk '(w32ex_memoryResource hi_limitOk) (at 3) (at 4))
						`(Lsyl w32ex_emptyGlobals ,(at 5)) `(Lsyl w32ex_emptyElems ,(at 6))
						(w32ex-transport 'congr_w32_dataOk 'echo_data (at 4) (at 7))
						(w32ex-transport 'congr_w32_exportsOk 'echo_exportsOk (at 2) (at 3) (at 4) (at 5) (at 8))
						`(orld ,(at 9)))))))))
