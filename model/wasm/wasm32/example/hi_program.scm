(define-library (model wasm wasm32 example hi_program)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (logic word lia) lia-nat lia-add lia-mul)
		(only (model wasm wasm32 example small) w32ex-up w32ex-at w32ex-puts w32ex-ands w32ex-all w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq w32ex-vecAt w32ex-lt w32ex-nat)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport w32ex-equal)
		(only (model wasm wasm32 example program) w32ex-resultSet w32ex-programEq)
		(prefix (only (model wasm wasm32 wasip1) F) model/wasm/wasm32/wasip1:)
		(prefix (only (model wasm wasm32 example execute) F) model/wasm/wasm32/example/execute:)
		(prefix (only (model wasm wasm32 example hi_vectors) F) model/wasm/wasm32/example/hi_vectors:))
	(export F hi-suc hi-unary hi-lt hi-bits hi-lookup hi-types hi-functions hi-code hi-exports hi-fields hi-imports hi-name hi-writeName hi-exitName hi-io hi-def hi-image hi-text hi-request)
	(begin
		(define F (unit "model/wasm/wasm32/example/hi_program"))
		(import-unit F model/wasm/wasm32/wasip1:F)
		(import-unit F model/wasm/wasm32/example/execute:F)
		(import-unit F model/wasm/wasm32/example/hi_vectors:F)

		# The three output octets: ASCII h, i, LF.
		(def F hi_text () class
			#"seq_cons (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) (seq_cons (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) (seq_cons (Tb0 (Tb1 u2)) mz))")
		# The sole active segment: one little-endian (pointer=8,length=3) iovec and its payload.
		(def F hi_image () class #"bytes_cat (mem_raw_le u4 u8) u4 (bytes_cat (mem_raw_le u4 (Tb1 u1)) u4 hi_text)")
		# The single page before data initialization.
		(def F hi_page () class #"seq_rep mz u10000")
		# The 11-byte segment installed at zero.
		(def F hi_before () class #"seq_write hi_page mz hi_image (Tb1 (Tb1 u2))")
		# The successful write stores the count at aligned offset 16.
		(def F hi_after () class #"seq_write hi_before u10 (mem_raw_le u4 (Tb1 u1)) u4")
		# Consume the success errno as proc_exit's status, without a normal return.
		(def F hi_exitCode () class #"seq_cons (w32_call u1) mz")
		# Call fd_write and then proc_exit.
		(def F hi_calls () class #"seq_cons (w32_call mz) hi_exitCode")
		# Supply fd=1, iovs=0, iovs_len=1 and nwritten=16.
		(def F hi_code () class
			#"seq_cons (w32_const u20 u1) (seq_cons (w32_const u20 mz) (seq_cons (w32_const u20 u1) (seq_cons (w32_const u20 u10) hi_calls)))")
		# Type indices agree with function indices.
		(def F hi_types () class #"seq_cons wp1_ioSig (seq_cons wp1_exitSig (seq_cons (w32_sig mz mz) mz))")
		# The two imports in declaration order.
		(def F hi_imports () class
			#"seq_cons (w32_import wp1_module wp1_write mz) (seq_cons (w32_import wp1_module wp1_exit u1) mz)")
		# The two imports and the only definition, with no extra locals.
		(def F hi_functions () class #"w32_cat hi_imports (bytes_one (w32_defined u2 mz hi_code))")
		# Memory 0 and the command entry point at function index 2.
		(def F hi_exports () class
			#"seq_cons (w32_export wp1_memory u2 mz) (seq_cons (w32_export wp1_start mz u2) mz)")
		# One-page command with no table, globals, elements or core start function.
		(def F hi_module () class
			#"w32_module hi_types hi_functions mz (w32_limits u1 u1) mz mz (bytes_one (w32_segment mz hi_image)) hi_exports mz")
		# One successful full transfer on stdout.
		(def F hi_write () class #"linux_amd64_writeEvent u1 hi_text (Tb1 u1)")

		# Bridge unary indices produced by cons proofs to the binary Wasm literals.
		(define (hi-suc n)
			(cond ((= n 0) '(Teqcom Tb10))
				((even? n) `(Tsucb0 ,(lia-nat (quotient n 2))))
				(else `(Teqtr (Tsucb1 ,(lia-nat (quotient n 2))) (Tb0eq ,(hi-suc (quotient n 2)))))))
		(define (hi-unary n)
			(if (= n 0) '(! mEqId mz) `(Teqtr (Tsuceq ,(hi-unary (- n 1))) ,(hi-suc (- n 1)))))
		(define (hi-lt i j)
			(let ((k (- j (+ i 1))))
				`(gLt ,(lia-nat k) (Teqtr (Taddeq1 ,(hi-suc i)) ,(lia-add (+ i 1) k)))))
		(define (hi-bits n) `(w32ex_bits32 ,(lia-nat n) ,(hi-lt n 4294967296)))
		(define (hi-lookup sets n)
			`(mpbi (congr_w32_hasAt (iani mEqId (iani ,(hi-unary n) mEqId))) ,(w32ex-vecAt sets n)))
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define two (w32ex-nset 2))
		(define (vs sets) `(ws_seqSet ,(w32ex-vecSeq sets)))
		(define (name xs) (vs (map w32ex-nset xs)))
		(define hi-name (name '(119 97 115 105 95 115 110 97 112 115 104 111 116 95 112 114 101 118 105 101 119 49)))
		(define hi-writeName (name '(102 100 95 119 114 105 116 101)))
		(define hi-exitName (name '(112 114 111 99 95 101 120 105 116)))
		(define mem '(109 101 109 111 114 121))
		(define start '(95 115 116 97 114 116))
		(define hi-request (w32ex-pairs z (name start) z))
		(define hi-exports (list (w32ex-pairs (name mem) two z) (w32ex-pairs (name start) z two)))
		(define (head xs) `(ws_atCons0 ,(w32ex-nset (car xs)) ,(w32ex-vecSeq (map w32ex-nset (cdr xs)))))
		(theorem F pub hi_distinct () #"~ wp1_memory = wp1_start"
			`(mt (mEqTrd (La1i (Teqcom ,(head start))) (mEqTrd (opsSym (Lsyl (Lcom12 ws_atEq mEqId) Lid))
				(La1i ,(head mem)))) (xLtNe ,(lia-nat 95) ,(hi-lt 95 109))))

		(define (octet n)
			`(ax_mp tru @ !! opsUseNat x (La1i ,(lia-nat n)) @ Lsyl (bi2i (!! df_clel x)) @
				Lsyl (!! iex x) @ iand anrr @ Lsyl (bi2i seq_octetsAt) @ iand anrl
				(mpbird (Lsyl word_ltCongL anrr) (La1i ,(hi-lt n 256)))))
		(theorem F pub hi_textSeq () #"seq_of hi_text (Tb1 u1) seq_octets"
			`(mpbi (seq_lenCong ,(hi-unary 3))
				(ws_consSeq ,(octet 104) (ws_consSeq ,(octet 105) (ws_consSeq ,(octet 10) (! seq_emptySeq seq_octets))))))
		(theorem F hi_le ((X class) (n #"pNat X")) #"seq_of (mem_raw_le u4 X) u4 seq_octets"
			`(ax_mp tru @ !! opsUseNat y (La1i n) @ Lsyl (bi1i seq_bytes) @ Lsyl xLeSeq @
				iand (iand (La1i ,(lia-nat 4)) anrl) anrr))
		(theorem F hi_tailSeq () #"seq_of (bytes_cat (mem_raw_le u4 (Tb1 u1)) u4 hi_text) (Tb1 (Tb1 u1)) seq_octets"
			`(mpbi (seq_lenCong ,(lia-add 4 3)) (seq_catSeq (hi_le ,(lia-nat 3)) hi_textSeq)))
		(theorem F pub hi_imageSeq () #"seq_of hi_image (Tb1 (Tb1 u2)) seq_octets"
			`(mpbi (seq_lenCong ,(lia-add 4 7)) (seq_catSeq (hi_le ,(lia-nat 8)) hi_tailSeq)))
		(define hi-image '(ws_seqSet hi_imageSeq))
		(define hi-text '(ws_seqSet hi_textSeq))
		(define (literal n) (w32ex-pairs z z (w32ex-nset 32) (w32ex-nset n)))
		(define (call n) (w32ex-pairs (w32ex-nset 4) z (w32ex-nset n)))
		(define hi-code (append (map literal '(1 0 1 16)) (map call '(0 1))))
		(define hi-io (w32ex-pairs '(ws_seqSet hi_paramSeq) w32ex-resultSet))
		(define hi-types (list hi-io (w32ex-pairs w32ex-resultSet z) (w32ex-pairs z z)))
		(define hi-def (w32ex-pairs one two z (vs hi-code)))
		(define hi-imports (list (w32ex-pairs z z hi-name hi-writeName) (w32ex-pairs z one hi-name hi-exitName)))
		(define hi-functions `(ws_appSeq ,(w32ex-vecSeq hi-imports) (w32ex_oneSeq ,hi-def)))
		(define hi-fields
			`((y ,(vs hi-types)) (f (ws_seqSet ,hi-functions)) (t ,z) (m (xSetP ,one ,one)) (g ,z) (e ,z)
				(d (xOneSet (xSetP ,z ,hi-image))) (x ,(vs hi-exports)) (s ,z)))

		(theorem F hi_catAt ((A B I X class)) #"w32_hasAt A I X -> w32_hasAt (w32_cat A B) I X"
			'(!! eximi i @ !! eximi b @ iand anl (Lsyl (bi2i (!! bytes_catAt j)) (orld anr))))
		(theorem F hi_defAt () #"w32_hasAt hi_functions u2 (w32_defined u2 mz hi_code)"
			`(ax_mp tru @ !! xPut i ,two @ !! xPut b ,hi-def @ iand (iand anlr anr) @
				!! opsUse j (La1i ,z) @ sylc bytes_catAtR (Lsyl (bi2i bytes_oneAt) (iand anr anlr))
				(mEqTrd (Lsyl Taddeq2 anr) (mEqTrd (La1i (Taddeq1 (w32ex_lenOf ,(w32ex-vecSeq hi-imports))))
					(mEqTrd (La1i (Teqtr (Tadd0 ,(w32ex-nat 2)) ,(hi-unary 2))) (opsSym (Lsyl anlr anl)))))))
		(theorem F hi_lookup ((I A Y class) (i #"xSet I") (a #"w32_hasAt hi_functions I A")
				(t #"w32_funcType A I") (y #"w32_hasAt hi_types I Y")) #"w32_funcAt hi_module I A Y"
			`(ax_mp tru ,(w32ex-puts (append hi-fields '((j i)))
				`(iand ,(w32ex-programEq 10) ,(w32ex-ands
					(w32ex-transport 'congr_w32_hasAt 'a (w32ex-at 10 2) (w32ex-refl 'I) (w32ex-refl 'A))
					(w32ex-transport 'congr_w32_funcType 't (w32ex-refl 'A) 'anr)
					(w32ex-transport 'congr_w32_hasAt 'y (w32ex-at 10 1) 'anr (w32ex-refl 'Y)))))))
		(theorem F hi_importType ((I N class) (n #"xSet N")) #"w32_funcType (w32_import wp1_module N I) I"
			(with-dummies (l c) `(orl @ ax_mp tru @ !! xPut m ,hi-name @ !! xPut f n @ opsSym
				,(w32ex-pairEq (w32ex-refl 'mz) (w32ex-refl 'I) 'anlr 'anr))))
		(define (lookup i n)
			`(hi_lookup ,(w32ex-nset i) (hi_catAt ,(hi-lookup hi-imports i)) (hi_importType ,n) ,(hi-lookup hi-types i)))
		(theorem F pub hi_fd () #"w32_funcAt hi_module mz (w32_import wp1_module wp1_write mz) wp1_ioSig"
			(lookup 0 hi-writeName))
		(theorem F pub hi_exit () #"w32_funcAt hi_module u1 (w32_import wp1_module wp1_exit u1) wp1_exitSig"
			(lookup 1 hi-exitName))
		(theorem F hi_definedType () #"w32_funcType (w32_defined u2 mz hi_code) u2"
			(with-dummies (m n) `(orr @ ax_mp tru @ !! xPut l ,z @ !! xPut c ,(vs hi-code) @ opsSym
				,(w32ex-pairEq (w32ex-refl 'u1) (w32ex-refl 'u2) 'anlr 'anr))))
		(theorem F pub hi_start () #"w32_funcAt hi_module u2 (w32_defined u2 mz hi_code) (w32_sig mz mz)"
			`(hi_lookup ,two hi_defAt hi_definedType ,(hi-lookup hi-types 2)))
		(theorem F pub hi_limits () #"w32_memLimits hi_module u1 u1"
			(let ((eq (lambda (i) (if (= i 4) (w32ex-refl '(w32_limits u1 u1)) (w32ex-at 8 (if (< i 4) i (- i 1)))))))
				`(ax_mp tru ,(w32ex-puts (filter (lambda (w) (not (eq? (car w) 'm))) hi-fields)
					`(opsSym ,(apply w32ex-pairEq (map eq (iota 1 1 10))))))))))
