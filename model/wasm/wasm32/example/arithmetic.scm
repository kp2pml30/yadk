(define-library (model wasm wasm32 example arithmetic)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(only (model wasm wasm32 example body) w32ex-pairEq w32ex-refl w32ex-equal w32ex-transport w32ex-nset)
		(prefix (only (model wasm wasm32 example stack) F) stack:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/arithmetic"))
		(import-unit F stack:F)
		(define F (congr-lemmas F '((w32_storeInt 4 #f) (w32_accessWidth 2 #t) (w32_binop 2 #f))))
		(define t (w32ex-nset 32))
		(define z w32ex-zero-set)
		(theorem F w32ex_addRange () #"~ paLT w32_op_rotr w32_op_add" (proof (by lia)))
		(theorem F w32ex_addNum () #"w32_numEffect (w32_binop w32_op_add u20) w32ex_two (bytes_one u20)"
			(with-dummies (x)
				`(orr @ ax_mp tru @ !! xPut t ,t @ iand (orld anr) @ orrd @ !! xPut o ,z
					(iand (mpbird (Lsyl bNatCong anr) (La1i pZeroNat)) @ orrd @ iand
						(mEqTrd (La1i w32ex_twoRep) (opsSym (Lsyl w32ex_repX anlr)))
						(orld ,(w32ex-ands
							`(opsSym ,(w32ex-equal 'congr_w32_binop 'anr 'anlr))
							'(mpbird (noteqd (Lsyl ordLtCongR anr)) (La1i w32ex_addRange))
							'(opsSym (Lsyl seq_oneCong anlr))))))))
		(theorem F pub w32ex_addEffect ((M L B class))
			#"w32_effect M L B (w32_binop w32_op_add u20) w32ex_two (bytes_one u20)"
			(with-dummies (d) '(iani (iani w32ex_twoStack w32ex_i32Stack) (orl (orl (orl (orl w32ex_addNum)))))))
		(theorem F w32ex_access () #"w32_accessWidth u20 u4" '(ax_mp i32_loadWidth anl))
		(theorem F w32ex_storeMem ((M A H class) (mem #"w32_memLimits M A H") (ok #"w32_limitsOk A H"))
			#"w32_memEffect M (w32_storeInt u20 u4 mz mz) w32ex_two mz"
			(let* ((n (w32ex-at 4 1)) (k (w32ex-at 4 2)) (o 'anlr) (a 'anr)
					(bits (lambda (x) (w32ex-transport 'xBits 'w32ex_bitsZero (w32ex-refl 'u20) x))))
				(with-dummies (s)
					`(iani
						(ax_mp tru ,(w32ex-puts '((l (xSetN (ax_mp ok (Lsyl anl anll)))) (h (xSetN (ax_mp ok (Lsyl anr anll)))))
							`(iand ,(w32ex-transport 'congr_w32_memLimits 'mem (w32ex-refl 'M) 'anlr 'anr)
								,(w32ex-transport 'congr_w32_limitsOk 'ok 'anlr 'anr))))
						(orr @ ax_mp tru ,(w32ex-puts `((t ,t) (k ,(w32ex-nset 4)) (o ,z) (a ,z))
							(w32ex-ands (bits o) (bits a)
								`(mtd (La1i i32_align) (bi1d (bitrd (Lsyl word_ltCongL ,k) (Lsyl ordLtCongR (Lsyl i32_powEq ,a)))))
								`(orrd ,(w32ex-ands
									`(opsSym ,(w32ex-equal 'congr_w32_storeInt n k o a))
									(w32ex-transport 'congr_w32_accessWidth 'w32ex_access n k)
									`(opsSym (Lsyl seq_consCongX ,n)) (w32ex-refl 'mz))))))))))
		(theorem F pub w32ex_storeEffect ((M L B A H class) (mem #"w32_memLimits M A H") (ok #"w32_limitsOk A H"))
			#"w32_effect M L B (w32_storeInt u20 u4 mz mz) w32ex_two mz"
			(with-dummies (d) '(iani (iani w32ex_twoStack w32ex_emptyStack) (orl (orl (orl (orr (w32ex_storeMem mem ok))))))))))
