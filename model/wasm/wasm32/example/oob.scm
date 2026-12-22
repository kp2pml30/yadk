(define-library (model wasm wasm32 example oob)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat lia-add)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-refl w32ex-transport w32ex-equal w32ex-nset)
		(only (model wasm wasm32 example edge) w32ex-labelsSet w32ex-runSet w32ex-step)
		(only (model wasm wasm32 example execute) w32ex-fetchWits w32ex-fetchEq)
		(only (model wasm wasm32 example load) w32ex-load-seq)
		(prefix (only (model wasm wasm32 example execute) F) execute:)
		(prefix (only (model wasm wasm32 example load) F) load:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/oob"))
		(import-unit F execute:F)
		(import-unit F load:F)
		(def F w32ex_oob () class #"w32ex_single w32ex_loadCode mz")
		(def F local w32ex_addr () class #"seq_cons (w32_val u20 mz) mz")
		(def F local w32ex_oobAt () class #"w32ex_run (w32_store mz mz mz) (seq_cons (w32_load u20 u4 mz mz mz) mz) w32ex_addr")
		(define F (congr-lemmas F '((w32_fits 3 #t) (w32_loadRun 5 #t))))
		(define z w32ex-zero-set)
		(define zero (w32ex-refl 'mz))
		(define two (w32ex-nset 2))
		(define four (w32ex-nset 4))
		(define t (w32ex-nset 32))
		(define val (w32ex-pairs t z))
		(define addr `(ws_seqSet (w32ex_consSeq ,val (! seq_emptySeq seq_univ))))
		(define store (w32ex-pairs z z z))
		(define ret (w32ex-pairs two z))
		(define load (w32ex-pairs (w32ex-nset 1) z t four z z z))
		(define tail `(w32ex_consSeq ,load (! seq_emptySeq seq_univ)))
		(define code `(ws_seqSet ,w32ex-load-seq))
		(define at-load (w32ex-runSet store `(ws_seqSet ,tail) addr))
		(theorem F w32ex_zeroLimits () #"w32_limitsOk mz mz"
			`(iani (iani (iani pZeroNat pZeroNat) (ordIrrefl pZeroNat)) (ordZeroLeast ,(lia-nat 65536))))
		(theorem F w32ex_oobMem () #"w32_memLimits w32ex_oob mz mz" `(w32ex_memory ,code))
		(theorem F w32ex_oobBody () #"w32_bodyOk w32ex_oob mz (bytes_one u20) mz w32ex_loadCode"
			'(w32ex_loadBody w32ex_oobMem w32ex_zeroLimits))
		(theorem F pub w32ex_oobValid () #"wasm32_valid w32ex_oob"
			`(w32ex_singleValid ,code w32ex_zeroLimits w32ex_oobBody))
		(theorem F w32ex_oobReached () #"w32ex_here w32ex_oob w32ex_oobAt"
			`(w32ex_silent ,(w32ex-runSet store code z) ,at-load
				(w32ex_ready ,code w32ex_zeroLimits ,z
					(Teqcom (mEqTr (w32ex_repEq (Tmul01 ,(lia-nat 65536))) ws_repZero)) w32ex_oobBody)
				(w32ex_const ,store ,tail (! seq_emptySeq seq_univ) ,z ,w32ex-labelsSet ,ret w32ex_bitsZero)))

		# At address + offset = 0, four bytes exceed the empty byte vector.
		(theorem F w32ex_noFit () #"~ w32_fits mz mz u4"
			`(mt (Lsyl anr anr) @ ax_mp
				(mpbir (word_ltCongL ws_lenEmpty) @ mpbir (ordLtCongR (Tadd01 ,(lia-nat 4)))
					(gLt ,(lia-nat 3) (Teqtr (Taddeq1 (Teqcom Tb10)) ,(lia-add 1 3)))) (bi1i notnot)))
		(theorem F w32ex_addrAt () #"w32_numAt w32ex_addr mz u20 mz"
			`(iani (iani (orl mEqId) w32ex_bitsZero) (w32ex_consHead ,val (! seq_emptySeq seq_univ))))
		(theorem F w32ex_oobRun () #"w32_loadRun (w32_load u20 u4 mz mz mz) mz w32ex_addr w32_trapEvent mz"
			(let ((n (w32ex-at 7 1)) (k (w32ex-at 7 2)) (s (w32ex-at 7 3)) (o (w32ex-at 7 4)))
				(with-dummies (zz)
					`(ax_mp tru ,(w32ex-puts `((n ,t) (k ,four) (s ,z) (o ,z) (a ,z) (x ,z) (d ,z))
						(w32ex-ands
							`(opsSym ,(w32ex-equal 'congr_w32_load n k s o (w32ex-at 7 5)))
							(w32ex-transport 'congr_w32_loadWidth 'i32_loadWidth n k s)
							`(mpbird (Lsyl xBits (iand (La1i (! mEqId u20)) ,o)) (La1i w32ex_bitsZero))
							(w32ex-transport 'congr_w32_numAt 'w32ex_addrAt (w32ex-refl 'w32ex_addr) zero (w32ex-refl 'u20) 'anlr)
							`(mEqTrd anr (opsSym (mEqTrd (sylc pAddEq anlr ,o) (La1i (Tadd01 pZeroNat)))))
							`(orrd @ iand (mpbird (noteqd ,(w32ex-equal 'congr_w32_fits zero 'anr k)) (La1i w32ex_noFit))
								,(w32ex-refl 'w32_trapEvent))))))))
		(theorem F w32ex_emptyBytes ((M class)) #"M = mz -> bytes_seq M (w32_len M)"
			'(Lsyl (bi2i seq_bytes) @ mpbird (Lsyl seq_lenCong (mEqTrd ws_lenEq (La1i ws_lenEmpty)))
				(mpbird (Lsyl seq_ofCong Lid) (La1i (! seq_emptySeq seq_octets)))))
		(theorem F w32ex_oobStep () #"w32_step w32ex_oob mz w32ex_oobAt w32_trapEvent mz"
			(let* ((idx (lambda (j) (w32ex-at 14 j))) (m (idx 8)) (a (idx 9)) (h (idx 10))
					(ws (w32ex-fetchWits load store z addr z w32ex-labelsSet ret)))
				(with-dummies (p)
					(w32ex-step 2 `(xPairNe ,z)
						`(ax_mp tru ,(w32ex-puts (append ws `((m ,z) (a ,z) (h ,z) (j ,z) (q ,z) (c ,z) (w ,z)))
							(w32ex-ands
								(w32ex-fetchEq 14 'w32ex_oobAt load '(! seq_emptySeq seq_univ))
								`(mEqTrd ,(idx 2) (opsSym ,(w32ex-pairEq m (idx 11) (idx 12))))
								(w32ex-transport 'congr_w32_memLimits 'w32ex_oobMem (w32ex-refl 'w32ex_oob) a h)
								(w32ex-transport 'congr_w32_limitsOk 'w32ex_zeroLimits a h)
								`(Lsyl w32ex_emptyBytes ,m)
								`(orld @ orld @ orld @ orld @ orld @ iand (mEqTrd anlr (opsSym ,m))
									,(w32ex-transport 'congr_w32_loadRun 'w32ex_oobRun (idx 1) m (idx 4) (w32ex-refl 'w32_trapEvent) 'anr))
								'(orrd (La1i (iani mEqId mEqId))))))))))
		(theorem F pub w32ex_oobTrace () #"pr w32_trapEvent mz e. wasm32_traces w32ex_oob mz mz w32ex_query"
			`(w32ex_finish ,at-load ,ret (xPairNe ,two) w32ex_oobReached w32ex_oobStep))))
