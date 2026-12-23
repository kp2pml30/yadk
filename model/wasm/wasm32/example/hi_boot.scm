(define-library (model wasm wasm32 example hi_boot)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example edge) w32ex-step)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (logic word lia) lia-nat lia-mul)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport w32ex-equal)
		(only (model wasm wasm32 example program) w32ex-programEq)
		(only (model wasm wasm32 example hi_program) hi-lt hi-code hi-fields hi-def hi-image hi-request)
		(prefix (only (model wasm wasm32 example hi_command) F) hi_command:)
		(prefix (only (model wasm wasm32 example hi_memory) F) hi_memory:))
	(export F hi-before hi-after hi-labels hi-return hi-store hi-frame hi-init hi-alloc hi-copy hi-ready hi-saved)
	(begin
		(define F (unit "model/wasm/wasm32/example/hi_boot"))
		(import-unit F hi_command:F)
		(import-unit F hi_memory:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define two (w32ex-nset 2))
		(define zero (w32ex-refl 'mz))
		(def F hi_allocated () class
			#"w32_boot wp1_request (w32_bootElems (w32_store hi_page mz mz) mz (bytes_one (w32_segment mz hi_image)))")
		(def F hi_copy () class
			#"w32_boot wp1_request (w32_bootData (w32_store hi_page mz mz) (bytes_one (w32_segment mz hi_image)))")
		(def F hi_ready () class #"w32_boot wp1_request (w32_bootData (w32_store hi_before mz mz) mz)")
		(def F hi_labels () class #"bytes_one (w32_funcLabel mz)")
		(def F hi_run ((B C V class)) class #"w32_run (w32_store B mz mz) C V mz hi_labels w32_afterRequest")
		(define hi-before '(ws_seqSet hi_beforeSeq))
		(define hi-after '(ws_seqSet hi_afterSeq))
		(define hi-labels `(xOneSet (xSetP ,one ,z)))
		(define hi-return (w32ex-pairs two z))
		(define (hi-store b) (w32ex-pairs b z z))
		(define (hi-frame b c v) (w32ex-pairs z (hi-store b) c v z hi-labels hi-return))
		(define (hi-saved k) (w32ex-pairs z k z z hi-labels hi-return))
		(define page '(ws_seqSet hi_pageSeq))
		(define data `(xOneSet (xSetP ,z ,hi-image)))
		(define hi-init (w32ex-pairs two hi-request z))
		(define hi-alloc (w32ex-pairs two hi-request z (hi-store page) z data))
		(define hi-copy (w32ex-pairs two hi-request one (hi-store page) data))
		(define hi-ready (w32ex-pairs two hi-request one (hi-store hi-before) z))
		(define module (w32ex-refl 'hi_module))
		(define query (w32ex-refl 'wp1_request))
		(define live `(xPairNe ,two))
		(define (idx i) (w32ex-at 11 i))
		(theorem F hi_pageSize () #"hi_page = seq_rep mz (pMul u1 u10000)"
			`(Teqcom (w32ex_repEq ,(lia-mul 1 65536))))
		(theorem F hi_alloc () #"w32_allocStore hi_module (w32_store hi_page mz mz)"
			(with-dummies (n)
				`(ax_mp tru ,(w32ex-puts (append hi-fields `((mem ,page) (r ,z)))
					(w32ex-ands (w32ex-programEq 11) `(opsSym ,(w32ex-pairEq 'anlr 'anr (idx 5)))
						`(orrd @ !! xPut l ,one @ !! xPut h ,one @ iand
							(iand (mEqTrd ,(w32ex-at 13 4) (opsSym (sylc xPairEq anlr anr)))
								,(w32ex-transport 'congr_w32_limitsOk 'hi_limitOk 'anlr 'anr))
							(mEqTrd (mEqTrd ,(w32ex-at 13 10) (La1i hi_pageSize)) (opsSym (Lsyl w32ex_repEq (Lsyl Tmuleq1 anlr)))))
						`(orld (iand ,(idx 3) anr)))))))
		(theorem F pub hi_allocate () #"w32_step hi_module wp1_host (w32_boot wp1_request mz) mz hi_allocated"
			(w32ex-step 8 live
				`(ax_mp tru @ !! xPut q ,hi-request @ !! xPut gs ,(hi-store page) @ orld @ orld
					,(w32ex-ands `(opsSym ,(w32ex-pairEq (w32ex-refl 'u2) 'anlr zero)) zero
						(w32ex-transport 'congr_w32_allocStore 'hi_alloc module 'anr)
						(w32ex-puts hi-fields `(iand (opsSym ,(apply w32ex-pairEq (map idx (iota 3 1 12))))
							(opsSym ,(w32ex-pairEq (w32ex-refl 'u2) (idx 1) zero (idx 2) (idx 8) (idx 9)))))))))
		(theorem F pub hi_advance () #"w32_step hi_module wp1_host hi_allocated mz hi_copy"
			(let ((q (w32ex-at 4 1)) (g (w32ex-at 4 2)))
				(with-dummies (y f t m v x a b i n c t2 v2)
					(w32ex-step 8 live
						`(ax_mp tru @ !! xPut q ,hi-request @ !! xPut gs ,(hi-store page) @ orld @ orrd
							@ !! xPut l ,z @ !! xPut d ,data @ iand
							(opsSym ,(w32ex-pairEq (w32ex-refl 'u2) q zero g 'anlr 'anr))
							(orld @ iand (iand anlr ,zero) (opsSym ,(w32ex-pairEq (w32ex-refl 'u2) q (w32ex-refl 'u1) g 'anr))))))))
		(define F (congr-lemmas F '((seq_write 4 #f) (w32_initSegment 5 #t))))
		(theorem F hi_segment () #"w32_initSegment hi_page (w32_segment mz hi_image) seq_octets mz hi_before"
			(let ((a (w32ex-at 3 1)) (p 'anlr) (n 'anr))
				`(ax_mp tru ,(w32ex-puts `((a ,z) (p ,hi-image) (n ,(w32ex-nset 11)))
					(w32ex-ands `(opsSym ,(w32ex-pairEq a p))
						(w32ex-transport 'xBits 'w32ex_bitsZero (w32ex-refl 'u20) a)
						'(mpbird (Lsyl seq_lenCong anr) (mpbird (Lsyl seq_ofCong anlr) (La1i hi_imageSeq)))
						'(La1i (mpbir (seq_lenCong (ws_lenOf hi_pageSeq)) hi_pageSeq))
						`(orld @ iand (iand
							(mpbird (noteqd (bitrd (La1i (word_ltCongL (ws_lenOf hi_pageSeq)))
								(Lsyl ordLtCongR (mEqTrd (Lsyl Taddeq1 ,a) (mEqTrd (Lsyl Taddeq2 anr) (La1i (Tadd01 ,(lia-nat 11))))))))
								(La1i (mt (ordTrans ,(lia-nat 11) ,(hi-lt 11 65536)) (ordIrrefl ,(lia-nat 11)))))
							,zero) (opsSym ,(w32ex-equal 'congr_seq_write (w32ex-refl 'hi_page) a p n))))))))
		(theorem F hi_dataStep ()
			#"w32_bootDataStep hi_module wp1_request (w32_store hi_page mz mz) (bytes_one (w32_segment mz hi_image)) mz hi_ready"
			(let ((seg `(xSetP ,z ,hi-image)) (i (w32ex-at 7 4)))
				(with-dummies (y f m l k x a)
					`(orr @ ax_mp tru ,(w32ex-puts `((b ,page) (t ,z) (v ,z) (i ,seg) (n ,one) (h ,one) (c ,hi-before))
						(w32ex-ands
							`(opsSym ,(w32ex-pairEq (w32ex-at 7 1) (w32ex-at 7 2) (w32ex-at 7 3)))
							(w32ex-transport 'congr_w32_memLimits 'hi_limits module (w32ex-at 7 5) 'anlr)
							(w32ex-transport 'congr_w32_hasAt `(w32ex_atZero ,seg)
								(w32ex-refl '(bytes_one (w32_segment mz hi_image))) zero i)
							(w32ex-transport 'congr_w32_initSegment 'hi_segment (w32ex-at 7 1) i (w32ex-refl 'seq_octets) zero 'anr)
							`(orld @ iand ,zero (opsSym ,(w32ex-pairEq (w32ex-refl 'u2) query (w32ex-refl 'u1)
								(w32ex-pairEq 'anr (w32ex-at 7 2) (w32ex-at 7 3)) `(La1i (w32ex_dropOne ,seg)))))))))))
		(define (data-step g d fact target)
			(w32ex-step 8 live
				`(ax_mp tru @ !! xPut q ,hi-request @ !! xPut gs ,g @ orrd @ !! xPut dt ,d @ iand
					(opsSym ,(w32ex-pairEq (w32ex-refl 'u2) (w32ex-at 3 1) (w32ex-refl 'u1) 'anlr 'anr))
					,(w32ex-transport 'congr_w32_bootDataStep fact module (w32ex-at 3 1) 'anlr 'anr zero (w32ex-refl target)))))
		(theorem F pub hi_install () #"w32_step hi_module wp1_host hi_copy mz hi_ready"
			(with-dummies (y f1 t1 m v l x a) (data-step (hi-store page) data 'hi_dataStep 'hi_ready)))

		(define (at n) (w32ex-at 6 n))
		(define code `(ws_seqSet ,(w32ex-vecSeq hi-code)))
		(define store (w32ex-refl '(w32_store hi_before mz mz)))
		(define target (w32ex-refl '(hi_run hi_before hi_code mz)))
		(theorem F hi_entry () #"w32_enterFunc hi_module u2 mz (w32_store hi_before mz mz) w32_afterRequest (hi_run hi_before hi_code mz)"
			(with-dummies (m n)
				`(ax_mp tru ,(w32ex-puts `((f ,hi-def) (p ,z) (w ,z) (j ,two))
					(w32ex-ands
						(w32ex-transport 'congr_w32_funcAt 'hi_start module (w32ex-refl 'u2)
							(w32ex-at 4 1) (w32ex-pairEq (w32ex-at 4 2) 'anlr))
						(w32ex-transport 'congr_w32_typed 'w32ex_emptyTyped zero (w32ex-at 4 2))
						`(orld @ !! xPut l ,z @ !! xPut c ,code @ iand
							(mEqTrd ,(at 1) (opsSym ,(w32ex-equal 'congr_w32_defined (at 4) 'anlr 'anr)))
							(opsSym ,(w32ex-equal 'congr_w32_run store 'anr zero
								'(mEqTrd (sylc ws_appEq (La1i (! mEqId mz)) (mEqTrd (Lsyl congr_w32_zeros anlr) (La1i w32ex_zeros)))
									(La1i (ws_appEmptyL (! seq_emptySeq seq_univ))))
								`(Lsyl seq_oneCong (Lsyl congr_w32_funcLabel ,(at 3))) (w32ex-refl 'w32_afterRequest)))))))))
		(theorem F hi_invoke () #"w32_invoke hi_module u2 mz (w32_store hi_before mz mz) w32_afterRequest u1 (hi_run hi_before hi_code mz)"
			(with-dummies (i y)
				`(iani (orr mEqId) @ ax_mp tru @ !! xPut s ,(hi-frame hi-before code z) @ iand
					,(w32ex-transport 'congr_w32_enterFunc 'hi_entry module (w32ex-refl 'u2) zero store (w32ex-refl 'w32_afterRequest) 'anr)
					(orld (opsSym anr)))))
		(theorem F hi_bootInvoke () #"w32_bootInvoke hi_module hi_exports mz wp1_request (w32_store hi_before mz mz) (hi_run hi_before hi_code mz)"
			(with-dummies (f)
				`(ax_mp tru @ !! xPut r ,(w32ex-pairs z two z) @ iand
					,(w32ex-transport 'congr_w32_resolveRequest 'hi_resolve (w32ex-refl 'hi_exports) query 'anr)
					(orrd @ iand ,zero @ orrd @ !! xPut i ,two @ !! xPut a ,z @ iand
						(mEqTrd ,(w32ex-at 3 1) (opsSym ,(w32ex-pairEq zero 'anlr 'anr)))
						,(w32ex-transport 'congr_w32_invoke 'hi_invoke module 'anlr 'anr store (w32ex-refl 'w32_afterRequest)
							(w32ex-refl 'u1) target)))))
		(theorem F hi_dataEntry () #"w32_bootDataStep hi_module wp1_request (w32_store hi_before mz mz) mz mz (hi_run hi_before hi_code mz)"
			(with-dummies (b i n h c)
				`(orl @ ax_mp tru ,(w32ex-puts hi-fields
					(w32ex-ands zero zero (w32ex-programEq 9)
						(w32ex-transport 'congr_w32_bootInvoke 'hi_bootInvoke module (w32ex-at 9 8) 'anr query store target))))))
		(theorem F pub hi_enter () #"w32_step hi_module wp1_host hi_ready mz (hi_run hi_before hi_code mz)"
			(with-dummies (y f1 t1 m v l x a)
				(data-step (hi-store hi-before) z 'hi_dataEntry '(hi_run hi_before hi_code mz))))))
