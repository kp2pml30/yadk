(define-library (model wasm wasm32 example i32)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat lia-add)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example small) w32ex-at w32ex-puts w32ex-ands w32ex-zero-set)
		(prefix (only (model wasm wasm32 example cert) F) cert:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/i32"))
		(import-unit F cert:F)
		(define F (congr-lemmas F '((w32_const 2 #f) (w32_load 5 #f)
			(w32_loadWidth 3 #t) (w32_memLimits 3 #t) (w32_limitsOk 2 #t))))

		(define (sym p) `(opsSym ,p))
		(define (refl c) `(La1i (! mEqId ,c)))
		(define (cong lemma . eqs)
			`(Lsyl ,lemma ,(foldr (lambda (e p) (if p `(iand ,e ,p) e)) #f eqs)))
		(define (transport lemma fact . eqs) `(mpbird ,(apply cong (cons lemma eqs)) ,fact))
		(define (left-or n p) (if (= n 0) p (left-or (- n 1) `(ax_mp ,p orl))))
		(define (left-ord n p) (if (= n 0) p (left-ord (- n 1) `(orld ,p))))
		(define i32-set `(xSetN ,(lia-nat 32)))
		(define (i32-seq member)
			`(ax_mp ,i32-set @ !! opsUse x Lid @ mpbird (Lsyl seq_lenCong (La1i Tb10)) @
				mpbid (Lsyl seq_ofCong (Lsyl seq_oneCong anr)) @ Lsyl seq_oneSeq ,member))
		(define width-beta '(oreqd (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) Lid)) (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) Lid))))

		(theorem F i32_len () #"w32_len (bytes_one u20) = u1"
			`(w32ex_lenOf (w32ex_oneSeq ,i32-set)))
		(theorem F i32_lenBits () #"yb_bits u20 (w32_len (bytes_one u20))"
			'(mpbir (xBits (iani (! mEqId u20) i32_len)) w32ex_bitsOne))
		(theorem F pub w32ex_i32Stack () #"w32_stack (bytes_one u20)"
			`(iani (mpbir (seq_lenCong i32_len) ,(i32-seq
				`(mpbird (La1i (!! mBeta t (oreqd (Lsyl Teqeq1 (Lsyl (bi2i mSetEq) Lid)) ,width-beta)))
					(orrd (orld anr))))) i32_lenBits))
		(theorem F pub w32ex_i32Widths () #"w32_widths (bytes_one u20)"
			`(iani (mpbir (seq_lenCong i32_len) ,(i32-seq
				`(mpbird (La1i (!! mBeta t ,width-beta)) (orld anr)))) i32_lenBits))
		(theorem F i32_emptyStack () #"w32_stack mz"
			'(iani (mpbir (seq_lenCong (ws_lenOf (! seq_emptySeq seq_univ))) (! seq_emptySeq (cab t (or (wceq t mz) (w32_width t)))))
				(mpbir (xBits (iani (! mEqId u20) (ws_lenOf (! seq_emptySeq seq_univ)))) w32ex_bitsZero)))

		(theorem F i32_constNum ((X class) (h #"yb_bits u20 X")) #"w32_numEffect (w32_const u20 X) mz (bytes_one u20)"
			(with-dummies (o)
				`(ax_mp (ax_mp tru ,(w32ex-puts `((t ,i32-set))
					`(iand (orld anr) ,(left-ord 2
						(w32ex-ands
							(w32ex-puts '((x (xSetN (ax_mp h (Lsyl anl anr)))))
								`(iand ,(cong 'congr_w32_const (sym 'anlr) (sym 'anr))
									(mpbird (Lsyl xBits (iand anlr anr)) (La1i h))))
							(refl 'mz) '(opsSym (Lsyl seq_oneCong anr))))))) orr)))
		(theorem F pub w32ex_constEffect ((M L B X class) (h #"yb_bits u20 X"))
			#"w32_effect M L B (w32_const u20 X) mz (bytes_one u20)"
			(with-dummies (d)
				`(iani (iani i32_emptyStack w32ex_i32Stack) ,(left-or 4 '(i32_constNum h)))))

		(theorem F i32_powEq ((A B class)) #"A = B -> pow2 A = pow2 B"
			'(! word_powIdx u2 A B))
		(theorem F i32_align () #"~ paLT u4 (pow2 mz)"
			`(mt (bi1i (ordLtCongR (Teqtr (word_powZero ,(lia-nat 2)) (Teqcom Tb10))))
				(mt (ax_mp (gLt ,(lia-nat 2)
						(Teqtr (Taddeq1 (Tsucb1 pZeroNat)) (Teqtr (Taddeq1 (Tb0eq (Teqcom Tb10))) ,(lia-add 2 2))))
					(Lcom12 (ax_mp ,(lia-nat 4) ordTrans))) (ordIrrefl ,(lia-nat 4)))))
		(theorem F i32_loadWidth () #"w32_loadWidth u20 u4 mz"
			'(iani (iani (orl (! mEqId u20)) (orl (orr (! mEqId u4)))) (orl (! mEqId mz))))
		(theorem F i32_loadMem ((M A H class) (mem #"w32_memLimits M A H") (ok #"w32_limitsOk A H"))
			#"w32_memEffect M (w32_load u20 u4 mz mz mz) (bytes_one u20) (bytes_one u20)"
			(let* ((l (w32ex-at 2 1)) (h (w32ex-at 2 2))
					(t (w32ex-at 4 1)) (k (w32ex-at 4 2)) (o (w32ex-at 4 3)) (a (w32ex-at 4 4))
					(under (lambda (p) `(Lsyl ,p anl))))
				`(iani
					(ax_mp tru ,(w32ex-puts '((l (xSetN (ax_mp ok (Lsyl anl anll)))) (h (xSetN (ax_mp ok (Lsyl anr anll)))))
						`(iand ,(transport 'congr_w32_memLimits '(La1i mem) (refl 'M) l h)
							,(transport 'congr_w32_limitsOk '(La1i ok) l h))))
					(ax_mp (ax_mp tru ,(w32ex-puts `((t ,i32-set) (k (xSetN ,(lia-nat 4))) (o ,w32ex-zero-set) (a ,w32ex-zero-set))
						(w32ex-ands
							`(mpbird (Lsyl xBits (iand ,(refl 'u20) ,o)) (La1i w32ex_bitsZero))
							`(mpbird (Lsyl xBits (iand ,(refl 'u20) ,a)) (La1i w32ex_bitsZero))
							`(mtd (La1i i32_align) (bi1d (bitrd (Lsyl word_ltCongL ,k) (Lsyl ordLtCongR (Lsyl i32_powEq ,a)))))
							`(orld ,(w32ex-ands
								(w32ex-puts `((s ,w32ex-zero-set))
									`(iand ,(cong 'congr_w32_load (sym (under t)) (sym (under k)) (sym 'anr) (sym (under o)) (sym (under a)))
										,(transport 'congr_w32_loadWidth '(La1i i32_loadWidth) (under t) (under k) 'anr)))
								(refl '(bytes_one u20)) `(opsSym (Lsyl seq_oneCong ,t))))))) orr))))
		(theorem F pub w32ex_loadEffect ((M L B A H class) (mem #"w32_memLimits M A H") (ok #"w32_limitsOk A H"))
			#"w32_effect M L B (w32_load u20 u4 mz mz mz) (bytes_one u20) (bytes_one u20)"
			(with-dummies (d)
				`(iani (iani w32ex_i32Stack w32ex_i32Stack) ,(left-or 3 '(ax_mp (i32_loadMem mem ok) orr)))))))
