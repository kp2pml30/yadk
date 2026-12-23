(define-library (model wasm wasm32 example add)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat lia-add)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-refl w32ex-transport w32ex-equal w32ex-nset)
		(only (model wasm wasm32 example edge) w32ex-labelsSet w32ex-step)
		(only (model wasm wasm32 example execute) w32ex-fetchWits w32ex-fetchEq)
		(prefix (only (model wasm wasm32 example sum) F) sum:)
		(prefix (only (model wasm wasm32 example execute) F) execute:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/add"))
		(import-unit F sum:F)
		(import-unit F execute:F)
		(def F w32ex_operands () class #"seq_cons (w32_val u20 u1) (seq_cons (w32_val u20 u1) (seq_cons (w32_val u20 mz) mz))")
		(def F w32ex_sum () class #"seq_cons (w32_val u20 u2) (seq_cons (w32_val u20 mz) mz)")
		(define F (congr-lemmas F '((w32_evalBinary 5 #t))))
		(define z w32ex-zero-set)
		(define zero (w32ex-refl 'mz))
		(define one (w32ex-nset 1))
		(define two (w32ex-nset 2))
		(define t (w32ex-nset 32))
		(define val `(xSetP ,t ,one))
		(define addr `(w32ex_consSeq (xSetP ,t ,z) (! seq_emptySeq seq_univ)))
		(define tail `(w32ex_consSeq ,val ,addr))
		# Specialize the two-pop index argument used by extended/multi/unit to the u2 immediate.
		(theorem F w32ex_dropTwoI ((X Y K N class) (hy #"ws_isSet Y"))
			#"seq_of K N seq_univ -> seq_drop (seq_cons X (seq_cons Y K)) (ms (ms mz)) = K"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				'(opsSym @ ws_extR Lid (La1i bytes_cleanRel) @ !! iald i @ !! iald b @ seq_guardIff
					(exp @ Lsyl anl @ Lsyl anl @ sylc seq_bound anl anr) (La1i @ Lsyl anl (bi1i seq_dropAt))
					(exp @ !! opsUse m (La1i successorExists) @ !! opsUse n (La1i successorExists) @ bicomd @
						bitrd
						(sylc seq_dropIndex (Lsyl anlr anl)
							(mEqTrd (DaddS1 (La1i (pSuccNat pZeroNat)) (Lsyl indNatCv (Lsyl anlr anl))) @
								mEqTrd (Tsuceqd (Dadd11 (Lsyl indNatCv (Lsyl anlr anl)))) @ mEqTrd
								(Tsuceqd (opsSym (Lsyl mSuccBridge anlr))) (opsSym (Lsyl mSuccBridge anr)))) @
						bitrd
						(Lmpd (Lsyl mSuccBridge anr) @ sylc ws_consTail (Lsyl (ws_consSeq (ws_univ hy)) an3l)
							(sylc finiteStep (Lsyl anlr anl) anlr))
						(Lmpd (Lsyl mSuccBridge anlr) @ sylc ws_consTail an3l (Lsyl anlr anl))))))
		(theorem F pub w32ex_dropTwo ((X Y K N class) (hy #"xSet Y") (hk #"seq_of K N seq_univ"))
			#"seq_drop (seq_cons X (seq_cons Y K)) u2 = K"
			'(mEqTr (w32ex_dropEq mEqId (mEqTr (Teqcom w32ex_msOne) (Tsuceq Tb10))) (w32ex_dropTwoI hy hk)))
		(theorem F pub w32ex_second ((X Y K N class) (hy #"xSet Y") (hk #"seq_of K N seq_univ"))
			#"w32_hasAt (seq_cons X (seq_cons Y K)) u1 Y"
			'(mpbir (congr_w32_hasAt (iani mEqId (iani Tb10 mEqId)))
				(w32ex_consTail (w32ex_consSeq hy hk) (w32ex_consHead hy hk))))
		(theorem F w32ex_notDiv () #"~ w32_op_add = w32_op_div_s" (proof (by lia)))
		(theorem F w32ex_oneNe () #"~ u1 = mz" (proof (by lia)))
		(theorem F w32ex_noTrap () #"~ w32_intTrap w32_op_add u20 u1 u1"
			'(mpbir notor (iani (mt anr w32ex_oneNe) (mt anll w32ex_notDiv))))
		(theorem F w32ex_onePlusOne () #"w32_evalBinary w32_op_add u20 u1 u1 u2"
			`(iani w32ex_noTrap ,(fold (lambda (p i) `(orl ,p))
				`(iani mEqId (mpbir (word_remCongT ,(lia-add 1 1))
					(word_remSmall word_powNat ,(lia-nat 2) (ax_mp w32ex_bitsTwo anrr)))) (iota 0 1 7))))
		(theorem F w32ex_addTop () #"w32_numAt w32ex_operands mz u20 u1"
			`(iani (iani (orl mEqId) w32ex_bitsOne) (w32ex_consHead ,val ,tail)))
		(theorem F w32ex_addNext () #"w32_numAt w32ex_operands u1 u20 u1"
			`(iani (iani (orl mEqId) w32ex_bitsOne) (w32ex_second ,val ,addr)))
		(theorem F w32ex_addResult () #"w32_numResult (w32_binop w32_op_add u20) w32ex_operands u2 u20 u2"
			(let ((n (w32ex-at 4 1)) (x (w32ex-at 4 2)) (v (w32ex-refl 'w32ex_operands)))
				`(iani (iani (orl mEqId) w32ex_bitsTwo) @ orr @ iani mEqId @ ax_mp tru
					,(w32ex-puts `((n ,t) (x ,one) (y ,one) (o ,z))
						(w32ex-ands
							(w32ex-transport 'congr_w32_numAt 'w32ex_addTop v zero n 'anlr)
							(w32ex-transport 'congr_w32_numAt 'w32ex_addNext v (w32ex-refl 'u1) n x)
							`(orld @ iand (opsSym ,(w32ex-equal 'congr_w32_binop 'anr n)) @ iand (opsSym ,n)
								,(w32ex-transport 'congr_w32_evalBinary 'w32ex_onePlusOne 'anr n x 'anlr (w32ex-refl 'u2))))))))
		(theorem F pub w32ex_add ((M G K N class) (sg #"xSet G") (sk #"seq_of K N seq_univ"))
			#"w32_step M mz (w32ex_run G (seq_cons (w32_binop w32_op_add u20) K) w32ex_operands) mz (w32ex_run G K w32ex_sum)"
			(let* ((ins (w32ex-pairs z two z t)) (ret `(xSetP ,two ,z)) (v `(ws_seqSet (w32ex_consSeq ,val ,tail)))
					(ws (w32ex-fetchWits ins 'sg '(ws_seqSet sk) v z w32ex-labelsSet ret)) (idx (lambda (j) (w32ex-at 10 j))))
				(with-dummies (o x y)
					(w32ex-step 1 `(xPairNe ,z)
						`(ax_mp tru ,(w32ex-puts ws
							`(iand ,(w32ex-fetchEq 7 '(w32ex_run G (seq_cons (w32_binop w32_op_add u20) K) w32ex_operands) ins 'sk)
								(orld @ !! xPut c ,two @ !! xPut n ,t @ !! xPut z ,two
									,(w32ex-ands
										(w32ex-transport 'congr_w32_numResult 'w32ex_addResult (idx 1) (idx 4) (idx 8) 'anlr 'anr)
										zero `(opsSym ,(w32ex-equal 'congr_w32_run (idx 2) (idx 3)
											(w32ex-equal 'congr_seq_cons (w32ex-pairEq 'anlr 'anr)
												`(mEqTrd ,(w32ex-equal 'congr_seq_drop (idx 4) (idx 8)) (La1i (w32ex_dropTwo ,val ,addr))))
											(idx 5) (idx 6) (idx 7))))))))))))))
