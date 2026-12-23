(define-library (model wasm wasm32 example echo_program)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat lia-add)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq w32ex-nat)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport)
		(only (model wasm wasm32 example program) w32ex-programEq)
		(only (model wasm wasm32 example hi_program) hi-lookup hi-unary hi-lt hi-code hi-types hi-exports hi-name hi-writeName hi-exitName hi-io hi-imports)
		(prefix (only (model wasm wasm32 example hi) F) hi:))
	(export F echo-code echo-types echo-imports echo-def echo-functions echo-exports echo-fields echo-image echo-byte echo-readName echo-else echo-if echo-load)
	(begin
		(define F (unit "model/wasm/wasm32/example/echo_program"))
		(import-unit F hi:F)
		(def F echo_image () class #"bytes_cat (mem_raw_le u4 u8) u4 (mem_raw_le u4 u1)")
		(def F echo_before () class #"seq_write hi_page mz echo_image u8")
		(def F echo_byte () class #"bytes_one (Tb1 u20)")
		(def F echo_scatter () class #"seq_write echo_before u8 echo_byte u1")
		(def F echo_full () class #"seq_write echo_scatter u10 (mem_raw_le u4 u1) u4")
		(def F echo_empty () class #"seq_write echo_before u10 (mem_raw_le u4 mz) u4")
		(def F echo_after () class #"seq_write echo_full u10 (mem_raw_le u4 u1) u4")
		(def F echo_else () class #"seq_cons (w32_const u20 mz) hi_exitCode")
		(def F echo_if () class #"w32_if (w32_sig mz mz) hi_code echo_else")
		(def F echo_test () class #"seq_cons (w32_load u20 u4 mz u10 mz) (seq_cons echo_if mz)")
		(def F echo_code () class #"seq_cons (w32_const u20 mz) (seq_cons (w32_const u20 mz) (seq_cons (w32_const u20 u1) (seq_cons (w32_const u20 u10) (seq_cons (w32_call u2) echo_test))))")
		(def F echo_types () class #"seq_cons wp1_ioSig (seq_cons wp1_exitSig (seq_cons wp1_ioSig (seq_cons (w32_sig mz mz) mz)))")
		(def F echo_imports () class #"seq_cons (w32_import wp1_module wp1_write mz) (seq_cons (w32_import wp1_module wp1_exit u1) (seq_cons (w32_import wp1_module wp1_read u2) mz))")
		(def F echo_functions () class #"w32_cat echo_imports (bytes_one (w32_defined (Tb1 u1) mz echo_code))")
		(def F echo_exports () class #"seq_cons (w32_export wp1_memory u2 mz) (seq_cons (w32_export wp1_start mz (Tb1 u1)) mz)")
		(def F echo_module () class #"w32_module echo_types echo_functions mz (w32_limits u1 u1) mz mz (bytes_one (w32_segment mz echo_image)) echo_exports mz")
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define two (w32ex-nset 2))
		(define (vs sets) `(ws_seqSet ,(w32ex-vecSeq sets)))
		(define (name xs) (vs (map w32ex-nset xs)))
		(define three (w32ex-nset 3))
		(define echo-readName (name '(102 100 95 114 101 97 100)))
		(define echo-exports (list (car hi-exports) (w32ex-pairs (cadr (cadr hi-exports)) z three)))
		(define (octet n)
			`(ax_mp tru @ !! opsUseNat x (La1i ,(lia-nat n)) @ Lsyl (bi2i (!! df_clel x)) @
				Lsyl (!! iex x) @ iand anrr @ Lsyl (bi2i seq_octetsAt) @ iand anrl
				(mpbird (Lsyl word_ltCongL anrr) (La1i ,(hi-lt n 256)))))
		(theorem F pub echo_imageSeq () #"seq_of echo_image u8 seq_octets"
			`(mpbi (seq_lenCong ,(lia-add 4 4)) (seq_catSeq (hi_le ,(lia-nat 8)) (hi_le ,(lia-nat 1)))))
		(theorem F pub echo_byteSeq () #"seq_of echo_byte u1 seq_octets"
			`(mpbi (seq_ofCong (w32ex_consOne ,(w32ex-nset 65)))
				(mpbi (seq_lenCong ,(hi-unary 1)) (ws_consSeq ,(octet 65) (! seq_emptySeq seq_octets)))))
		(define echo-image '(ws_seqSet echo_imageSeq))
		(define echo-byte '(ws_seqSet echo_byteSeq))
		(define (literal n) (w32ex-pairs z z (w32ex-nset 32) (w32ex-nset n)))
		(define (call n) (w32ex-pairs (w32ex-nset 4) z (w32ex-nset n)))
		(define echo-else (list (literal 0) (call 1)))
		(define echo-if (w32ex-pairs two (w32ex-nset 4) (w32ex-pairs z z) (vs hi-code) (vs echo-else)))
		(define echo-load (w32ex-pairs one z (w32ex-nset 32) (w32ex-nset 4) z (w32ex-nset 16) z))
		(define echo-code (append (map literal '(0 0 1 16)) (list (call 2) echo-load echo-if)))
		(define echo-types (append (take hi-types 2) (list hi-io (list-ref hi-types 2))))
		(define echo-def (w32ex-pairs one three z (vs echo-code)))
		(define echo-imports (append hi-imports (list (w32ex-pairs z two hi-name echo-readName))))
		(define echo-functions `(ws_appSeq ,(w32ex-vecSeq echo-imports) (w32ex_oneSeq ,echo-def)))
		(define echo-fields
			`((y ,(vs echo-types)) (f (ws_seqSet ,echo-functions)) (t ,z) (m (xSetP ,one ,one)) (g ,z) (e ,z)
				(d (xOneSet (xSetP ,z ,echo-image))) (x ,(vs echo-exports)) (s ,z)))

		(theorem F echo_defAt () #"w32_hasAt echo_functions (Tb1 u1) (w32_defined (Tb1 u1) mz echo_code)"
			`(ax_mp tru @ !! xPut i ,three @ !! xPut b ,echo-def @ iand (iand anlr anr) @
				!! opsUse j (La1i ,z) @ sylc bytes_catAtR (Lsyl (bi2i bytes_oneAt) (iand anr anlr))
				(mEqTrd (Lsyl Taddeq2 anr) (mEqTrd (La1i (Taddeq1 (w32ex_lenOf ,(w32ex-vecSeq echo-imports))))
					(mEqTrd (La1i (Teqtr (Tadd0 ,(w32ex-nat 3)) ,(hi-unary 3))) (opsSym (Lsyl anlr anl)))))))
		(theorem F echo_lookup ((I A Y class) (i #"xSet I") (a #"w32_hasAt echo_functions I A")
				(t #"w32_funcType A I") (y #"w32_hasAt echo_types I Y")) #"w32_funcAt echo_module I A Y"
			`(ax_mp tru ,(w32ex-puts (append echo-fields '((j i)))
				`(iand ,(w32ex-programEq 10) ,(w32ex-ands
					(w32ex-transport 'congr_w32_hasAt 'a (w32ex-at 10 2) (w32ex-refl 'I) (w32ex-refl 'A))
					(w32ex-transport 'congr_w32_funcType 't (w32ex-refl 'A) 'anr)
					(w32ex-transport 'congr_w32_hasAt 'y (w32ex-at 10 1) 'anr (w32ex-refl 'Y)))))))
		(define (lookup i n)
			`(echo_lookup ,(w32ex-nset i) (hi_catAt ,(hi-lookup echo-imports i)) (hi_importType ,n) ,(hi-lookup echo-types i)))
		(theorem F pub echo_fd () #"w32_funcAt echo_module mz (w32_import wp1_module wp1_write mz) wp1_ioSig"
			(lookup 0 hi-writeName))
		(theorem F pub echo_exit () #"w32_funcAt echo_module u1 (w32_import wp1_module wp1_exit u1) wp1_exitSig"
			(lookup 1 hi-exitName))
		(theorem F pub echo_read () #"w32_funcAt echo_module u2 (w32_import wp1_module wp1_read u2) wp1_ioSig"
			(lookup 2 echo-readName))
		(theorem F echo_definedType () #"w32_funcType (w32_defined (Tb1 u1) mz echo_code) (Tb1 u1)"
			(with-dummies (m n) `(orr @ ax_mp tru @ !! xPut l ,z @ !! xPut c ,(vs echo-code) @ opsSym
				,(w32ex-pairEq (w32ex-refl 'u1) (w32ex-refl '(Tb1 u1)) 'anlr 'anr))))
		(theorem F pub echo_start () #"w32_funcAt echo_module (Tb1 u1) (w32_defined (Tb1 u1) mz echo_code) (w32_sig mz mz)"
			`(echo_lookup ,three echo_defAt echo_definedType ,(hi-lookup echo-types 3)))
		(theorem F pub echo_limits () #"w32_memLimits echo_module u1 u1"
			(let ((eq (lambda (i) (if (= i 4) (w32ex-refl '(w32_limits u1 u1)) (w32ex-at 8 (if (< i 4) i (- i 1)))))))
				`(ax_mp tru ,(w32ex-puts (filter (lambda (w) (not (eq? (car w) 'm))) echo-fields)
					`(opsSym ,(apply w32ex-pairEq (map eq (iota 1 1 10))))))))))
