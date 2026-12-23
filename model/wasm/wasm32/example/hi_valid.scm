(define-library (model wasm wasm32 example hi_valid)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (logic word lia) lia-nat lia-add lia-mul)
		(only (model wasm wasm32 example small) w32ex-up w32ex-at w32ex-puts w32ex-ands w32ex-all w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq w32ex-vecAt w32ex-lt w32ex-nat)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport w32ex-equal)
		(only (model wasm wasm32 example program) w32ex-resultSet w32ex-programEq)
		(only (model wasm wasm32 example hi_program) hi-suc hi-unary hi-lt hi-bits hi-lookup hi-types hi-functions hi-code hi-exports hi-fields hi-imports hi-name hi-writeName hi-exitName hi-io hi-def hi-image hi-text hi-request)
		(prefix (only (model wasm wasm32 example hi_cert) F) hi_cert:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/hi_valid"))
		(import-unit F hi_cert:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define two (w32ex-nset 2))
		(define zero (w32ex-refl 'mz))
		(define F (congr-lemmas F '((w32_exportsOk 5 #t) (w32_dataOk 2 #t))))
		(define types (w32ex-refl 'hi_types))
		(define module (w32ex-refl 'hi_module))
		(define functions (w32ex-refl 'hi_functions))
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
		(theorem F hi_typesOk ((Y class) (bound i v set)) #"Y = hi_types -> A. i A. v (bytes_at Y i v -> w32_sigOk v)"
			`(!! iald i @ !! iald v @ exp @ Lsyl
				,(check hi-types (lambda (i b) (w32ex-transport 'congr_w32_sigOk
					(list-ref '(hi_ioOk hi_exitOk w32ex_emptySig) i) b)))
				(mpbid (Lsyl seq_edgeCong anl) anr)))
		(define (import-check i b)
			(let ((j (w32ex-at 4 3)))
				(w32ex-puts `((m ,hi-name) (n ,(if (= i 0) hi-writeName hi-exitName)) (j ,(w32ex-nset i)) (y ,(list-ref hi-types i)))
					(w32ex-ands `(mEqTrd (Lsyl ,b ,(w32ex-up 4)) (opsSym ,(w32ex-pairEq zero j (w32ex-at 4 1) (w32ex-at 4 2))))
						(w32ex-transport 'xBits (hi-bits i) (w32ex-refl 'u20) j)
						(w32ex-transport 'congr_w32_hasAt (hi-lookup hi-types i) types j 'anr)))))
		(theorem F hi_funcs () #"w32_funcsOk hi_module hi_types hi_functions"
			(let* ((ctx (w32ex-up 5)) (j (w32ex-at 5 1)) (p (w32ex-at 5 2)) (r (w32ex-at 5 3))
					(hit `(Lsyl anr @ Lsyl (bi1i bytes_oneAt) @ mpbid (Lsyl seq_edgeCong (Lsyl anlr ,ctx)) (Lsyl anr ,ctx))))
				`(ax_mp tru ,(w32ex-puts `((a (ws_seqSet ,(w32ex-vecSeq hi-imports))) (b (xOneSet ,hi-def)))
					(w32ex-ands '(opsSym (sylc ws_appEq anlr anr))
						(w32ex-transport 'congr_w32_list (bounded hi-imports) 'anlr)
						(w32ex-transport 'congr_w32_list `(w32ex_listOf (w32ex_oneSeq ,hi-def) w32ex_bitsOne) 'anr)
						(w32ex-all '(i f) `(exp @ Lsyl ,(check hi-imports import-check) (mpbid (Lsyl seq_edgeCong anllr) anr)))
						(w32ex-all '(i f) `(exp ,(w32ex-puts `((j ,two) (p ,z) (r ,z) (l ,z) (c (ws_seqSet ,(w32ex-vecSeq hi-code))))
							(w32ex-ands
								`(mEqTrd ,hit (opsSym ,(w32ex-pairEq (w32ex-refl 'u1) j 'anlr 'anr)))
								(w32ex-transport 'xBits (hi-bits 2) (w32ex-refl 'u20) j)
								(w32ex-transport 'congr_w32_hasAt (hi-lookup hi-types 2) types j (w32ex-pairEq p r))
								(w32ex-transport 'congr_w32_bodyOk 'hi_body module p r 'anlr 'anr))))))))))

		(theorem F pub hi_limitOk () #"w32_limitsOk u1 u1"
			`(iani (iani (iani ,(lia-nat 1) ,(lia-nat 1)) (ordIrrefl ,(lia-nat 1)))
				(mt (ordTrans ,(lia-nat 1) ,(hi-lt 1 65536)) (ordIrrefl ,(lia-nat 1)))))
		(theorem F hi_data () #"w32_dataOk (w32_limits u1 u1) (bytes_one (w32_segment mz hi_image))"
			`(iani (iani (w32ex_listOf (w32ex_oneSeq (xSetP ,z ,hi-image)) w32ex_bitsOne) (orr (xPairNe ,one))) @
				!! ax_gen i @ !! ax_gen s @ !! xPut a ,z @ !! xPut p ,hi-image
				,(w32ex-ands
					'(mEqTrd (Lsyl anr (Lsyl (bi1i bytes_oneAt) anll)) (opsSym (sylc xPairEq anlr anr)))
					(w32ex-transport 'xBits 'w32ex_bitsZero (w32ex-refl 'u20) 'anlr)
					'(mpbird (Lsyl seq_lenCong (mEqTrd (Lsyl ws_lenEq anr) (La1i (ws_lenOf hi_imageSeq))))
						(mpbird (Lsyl seq_ofCong anr) (La1i hi_imageSeq)))
					(w32ex-transport 'xBits (hi-bits 11) (w32ex-refl 'u20)
						'(mEqTrd (Lsyl ws_lenEq anr) (La1i (ws_lenOf hi_imageSeq)))))))
		(theorem F hi_memoryIndex () #"w32_exportIndexOk hi_functions mz (w32_limits u1 u1) mz u2 mz"
			(with-dummies (v) `(iani w32ex_bitsZero (orl (orr (iani (iani mEqId mEqId) (xPairNe ,one)))))))
		(theorem F hi_startIndex () #"w32_exportIndexOk hi_functions mz (w32_limits u1 u1) mz mz u2"
			`(iani ,(hi-bits 2) @ orl @ orl @ orl @ iani mEqId @ ax_mp tru @ !! xPut v ,hi-def
				,(w32ex-transport 'congr_w32_hasAt 'hi_defAt functions (w32ex-refl 'u2) 'anr)))

		(theorem F hi_tailHit ((i v set)) #"bytes_at (seq_cons (w32_export wp1_start mz u2) mz) i v -> i = mz /\ v = w32_export wp1_start mz u2"
			`(Lsyl (bi1i bytes_oneAt) (bi1i (seq_edgeCong (w32ex_consOne ,(cadr hi-exports))))))
		# Re-run the two-entry lookup on a competing export; the other name cannot match.
		(define mem (cadr (car hi-exports)))
		(define start (cadr (cadr hi-exports)))
		(define (same-name i)
			(let ((same (if (= i 0) mem start)) (other (if (= i 0) start mem)))
				`(!! eex k @ !! eex v @ !! bytes_catCases j anr
					,(if (= i 0) '(mEqTrd (opsSym (Lsyl anll anl)) (Lsyl anl (Lsyl (bi1i bytes_oneAt) anr)))
						`(xTag ,other ,same hi_distinct (Lsyl anr (Lsyl (bi1i bytes_oneAt) anr)) (Lsyl anlr anl)))
					,(if (= i 0) `(xTag ,same ,other hi_distinct (Lsyl anlr anl) (Lsyl anr (Lsyl hi_tailHit anrl)))
						'(mEqTrd (opsSym (Lsyl anll anl)) (mEqTrd (opsSym anrr)
							(mEqTrd (Lsyl Taddeq2 (Lsyl anl (Lsyl hi_tailHit anrl))) (La1i (Teqtr (Tadd0 (pSuccNat pZeroNat)) (Teqcom Tb10))))))))))
		(theorem F hi_memUnique ((B H D class)) #"w32_hasAt hi_exports B (w32_export wp1_memory H D) -> B = mz" (same-name 0))
		(theorem F hi_startUnique ((B H D class)) #"w32_hasAt hi_exports B (w32_export wp1_start H D) -> B = u1" (same-name 1))
		(define (export-check i x)
			(let ((n (w32ex-at 3 1)) (k (w32ex-at 3 2)) (j 'anr))
				(w32ex-puts `((n ,(if (= i 0) mem start)) (k ,(if (= i 0) two z)) (j ,(if (= i 0) z two)))
					(w32ex-ands `(mEqTrd (Lsyl ,x ,(w32ex-up 3)) (opsSym ,(w32ex-pairEq n k j)))
						(w32ex-transport 'congr_w32_exportIndexOk (if (= i 0) 'hi_memoryIndex 'hi_startIndex)
							functions zero (w32ex-refl '(w32_limits u1 u1)) zero k j)
						(w32ex-all '(b h d) `(exp @ mEqTrd
							(Lsyl ,(if (= i 0) 'hi_memUnique 'hi_startUnique) @ mpbid
								,(w32ex-equal 'congr_w32_hasAt (w32ex-refl 'hi_exports) (w32ex-refl 'b)
									(w32ex-pairEq (w32ex-at 4 1) (w32ex-refl 'h) (w32ex-refl 'd))) anr)
							(opsSym (mEqTrd ,(w32ex-at 4 0) (La1i ,(hi-unary i))))))))))
		(theorem F hi_exportsOk () #"w32_exportsOk hi_functions mz (w32_limits u1 u1) mz hi_exports"
			`(iani ,(bounded hi-exports) @ !! ax_gen i @ !! ax_gen x ,(check hi-exports export-check)))
		(theorem F pub hi_valid () #"wasm32_valid hi_module"
			(with-dummies (ii ff)
				`(ax_mp tru ,(w32ex-puts hi-fields
					(w32ex-ands (w32ex-programEq 9)
						(w32ex-transport 'congr_w32_list (bounded hi-types) (at 1))
						`(Lsyl (!! hi_typesOk i val) ,(at 1))
						(w32ex-transport 'congr_w32_funcsOk 'hi_funcs module (at 1) (at 2))
						(w32ex-transport 'congr_w32_resourcesOk '(w32ex_memoryResource hi_limitOk) (at 3) (at 4))
						`(Lsyl w32ex_emptyGlobals ,(at 5)) `(Lsyl w32ex_emptyElems ,(at 6))
						(w32ex-transport 'congr_w32_dataOk 'hi_data (at 4) (at 7))
						(w32ex-transport 'congr_w32_exportsOk 'hi_exportsOk (at 2) (at 3) (at 4) (at 5) (at 8))
						`(orld ,(at 9)))))))))
