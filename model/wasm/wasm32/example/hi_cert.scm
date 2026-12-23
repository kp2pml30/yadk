(define-library (model wasm wasm32 example hi_cert)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model wasm wasm32 example cert) w32ex-rows)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (logic word lia) lia-nat lia-add lia-mul)
		(only (model wasm wasm32 example small) w32ex-up w32ex-at w32ex-puts w32ex-ands w32ex-all w32ex-zero-set)
		(only (model wasm wasm32 example vec) w32ex-vecSeq w32ex-vecAt w32ex-lt w32ex-nat)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-pairEq w32ex-nset w32ex-refl w32ex-transport w32ex-equal)
		(only (model wasm wasm32 example program) w32ex-resultSet w32ex-programEq)
		(only (model wasm wasm32 example hi_program) hi-suc hi-unary hi-lt hi-bits hi-lookup hi-types hi-functions hi-code hi-exports hi-fields hi-imports hi-name hi-writeName hi-exitName hi-io hi-def hi-image hi-text hi-request)
		(prefix (only (model wasm wasm32 example hi_program) F) hi_program:))
	(export F)
	(begin
		(define F (unit "model/wasm/wasm32/example/hi_cert"))
		(import-unit F hi_program:F)
		(define z w32ex-zero-set)
		(define one (w32ex-nset 1))
		(define two (w32ex-nset 2))
		(define zero (w32ex-refl 'mz))
		(define t (w32ex-nset 32))
		(define (sig p r a b)
			`(ax_mp tru @ !! xPut p ,p @ !! xPut r ,r @ iand
				(iand (opsSym (sylc xPairEq anlr anr)) ,(w32ex-transport 'congr_w32_widths a 'anlr))
				,(w32ex-transport 'congr_w32_widths b 'anr)))
		(theorem F pub hi_ioOk () #"w32_sigOk wp1_ioSig"
			(sig '(ws_seqSet hi_paramSeq) w32ex-resultSet 'hi_paramWidths 'w32ex_i32Widths))
		(theorem F pub hi_exitOk () #"w32_sigOk wp1_exitSig"
			(sig w32ex-resultSet z 'w32ex_i32Widths 'w32ex_emptyWidths))
		(theorem F hi_revNil () #"w32_rev mz = mz"
			'(mEqTr (ws_revEqN mEqId ws_lenEmpty) @ mEqTr
				(Teqcom @ ws_takeAll @ seq_revSeq (! seq_emptySeq seq_univ)) ws_takeZero))

		# Four pushes grow a top-first i32 stack. Each call consumes its whole input.
		(theorem F hi_typeMember ((bound t set)) #"u20 e. {t | t = mz \/ w32_width t}"
			(let ((eq '(Lsyl Teqeq1 (bi2i mSetEq))))
				`(ax_mp ,t @ !! eximi x @ iand Lid @ mpbird (La1i (!! mBeta t (oreqd ,eq (oreqd ,eq ,eq)))) (orrd (orld Lid)))))
		(theorem F hi_grow ((S N class) (s #"w32_stack S") (l #"w32_len S = N") (b #"yb_bits u20 (ms N)"))
			#"w32_stack (seq_cons u20 S)"
			(let* ((seq '(ws_consSeq (!! hi_typeMember t) (mpbi (seq_lenCong l) (ax_mp s anl))))
					(len `(ws_lenOf ,seq)))
				`(iani (mpbir (seq_lenCong ,len) ,seq) (mpbir (xBits (iani (! mEqId u20) ,len)) b))))
		(define (seq n)
			(cond ((= n 0) '(! seq_emptySeq seq_univ)) ((= n 1) `(w32ex_oneSeq ,t))
				(else `(mpbi (seq_lenCong ,(hi-suc (- n 1))) (w32ex_consSeq ,t ,(seq (- n 1)))))))
		(define (stack n)
			(cond ((= n 0) 'w32ex_emptyStack) ((= n 1) 'w32ex_i32Stack)
				(else `(hi_grow ,(stack (- n 1)) (ws_lenOf ,(seq (- n 1)))
					(mpbir (xBits (iani (! mEqId u20) ,(hi-suc (- n 1)))) ,(hi-bits n))))))
		(theorem F hi_popNone ((S class) (s #"w32_stack S") (v #"w32_vec S")) #"w32_pop S mz S"
			`(ax_mp tru @ !! xPut p ,z @ iand
				(iand (mpbird (Lsyl w32ex_subLeft anr) (La1i (w32ex_subRefl w32ex_emptyStack))) (La1i s))
				(opsSym (mEqTrd (sylc ws_appEq anr (La1i mEqId)) (La1i (ws_appEmptyL v))))))
		(theorem F hi_pushOne ((S class)) #"w32_cat (bytes_one u20) S = seq_cons u20 S"
			'(ws_catEq mEqId (mEqTr i32_len Tb10) mEqId))
		(theorem F hi_callEffect ((M L B I A P R N U class) (i #"xSet I") (a #"xSet A") (p #"xSet P") (r #"xSet R")
				(bit #"yb_bits u20 I") (sig #"w32_sigOk (w32_sig P R)") (fn #"w32_funcAt M I A (w32_sig P R)")
				(n #"w32_stack N") (u #"w32_stack U") (pn #"w32_rev P = N") (ru #"w32_rev R = U"))
			#"w32_effect M L B (w32_call I) N U"
			(let ((j (w32ex-at 3 1)) (p (w32ex-at 3 2)) (r 'anr))
				(with-dummies (d size)
					`(iani (iani n u) @ orl @ orr @ ax_mp tru ,(w32ex-puts '((j i) (p p) (r r))
						(w32ex-ands
							(w32ex-transport 'xBits 'bit (w32ex-refl 'u20) j)
							(w32ex-transport 'congr_w32_sigOk 'sig (w32ex-pairEq p r))
							`(opsSym (mEqTrd (Lsyl ws_revEq ,r) (La1i ru)))
							`(orld @ iand (iand (orld (iand (opsSym ,(w32ex-pairEq (w32ex-refl 'u4) zero j)) (La1i mEqId)))
								(!! xPut f a ,(w32ex-transport 'congr_w32_funcAt 'fn (w32ex-refl 'M) (w32ex-at 4 1) 'anr
									(w32ex-pairEq (w32ex-at 4 2) (w32ex-at 4 3)))))
								(opsSym (mEqTrd (Lsyl ws_revEq ,p) (La1i pn))))))))))
		(theorem F hi_bodyI ((W K class) (v #"w32_vec W") (k #"pNat K")
				(root #"w32_hasAt W K (w32_jdg (bytes_one mz) hi_code mz mz)") (rows #"w32ex_rows hi_module mz mz W"))
			#"w32_bodyOk hi_module mz mz mz hi_code"
			(let* ((w (w32ex-at 3 1)) (r (w32ex-at 3 2)) (l 'anr) (ri (w32ex-at 4 2)))
				(with-dummies (j) `(iani (iani (iani w32ex_emptyWidths w32ex_emptyWidths) w32ex_emptyWidths) @ ax_mp tru
					,(w32ex-puts `((w (ws_seqSet v)) (r ,z) (l ,z))
						(w32ex-ands
							`(mEqTrd ,r (La1i (Teqcom hi_revNil)))
							`(mEqTrd ,l (La1i (Teqcom (ws_appEmptyR (! seq_emptySeq seq_univ)))))
							(w32ex-transport 'w32ex_vecEq 'v w)
							`(!! xPut i (xSetN k)
								,(w32ex-transport 'congr_w32_hasAt 'root (w32ex-at 4 1) 'anr
									(w32ex-equal 'congr_w32_jdg (w32ex-equal 'congr_bytes_one ri)
										(w32ex-refl 'hi_code) zero ri)))
							(w32ex-transport 'congr_w32ex_rows 'rows (w32ex-refl 'hi_module) l r w)))))))

		# End row first, then the six suffixes in reverse execution order.
		(def F local hi_rows () class
			#"seq_cons (w32_jdg (bytes_one mz) mz mz mz) (seq_cons (w32_jdg (bytes_one mz) hi_exitCode (bytes_one u20) mz) (seq_cons (w32_jdg (bytes_one mz) hi_calls (seq_cons u20 (seq_cons u20 (seq_cons u20 (bytes_one u20)))) mz) (seq_cons (w32_jdg (bytes_one mz) (seq_cons (w32_const u20 u10) hi_calls) (seq_cons u20 (seq_cons u20 (bytes_one u20))) mz) (seq_cons (w32_jdg (bytes_one mz) (seq_cons (w32_const u20 u1) (seq_cons (w32_const u20 u10) hi_calls)) (seq_cons u20 (bytes_one u20)) mz) (seq_cons (w32_jdg (bytes_one mz) (seq_cons (w32_const u20 mz) (seq_cons (w32_const u20 u1) (seq_cons (w32_const u20 u10) hi_calls))) (bytes_one u20) mz) (seq_cons (w32_jdg (bytes_one mz) hi_code mz mz) mz))))))")
		(define depths '(0 1 4 3 2 1 0))
		(define labels `(xOneSet ,z))
		(define bv `(w32ex_vecOf (w32ex_oneSeq ,z)))
		(define (suffix i) (drop hi-code (- 6 i)))
		(define (ss n) `(ws_seqSet ,(seq n)))
		(define indices (iota 0 1 7))
		(define rows (map (lambda (i) (w32ex-pairs labels `(ws_seqSet ,(w32ex-vecSeq (suffix i)))
			(ss (list-ref depths i)) z)) indices))
		(define table (w32ex-vecSeq rows))
		(define (rowAt i) (w32ex-vecAt rows i))
		(define (prior i cat)
			`(w32ex_next (w32ex_dropCons ,(w32ex-vecSeq (suffix (- i 1)))) ,cat
				(w32ex_priorI ,(w32ex-nat (- i 1)) ,(w32ex-lt (- i 1) i) ,(rowAt (- i 1)))))
		(define (effect i)
			(cond ((= i 1) `(hi_callEffect ,one ,(cadr hi-imports) ,w32ex-resultSet ,z w32ex_bitsOne hi_exitOk hi_exit
					w32ex_i32Stack w32ex_emptyStack (w32ex_revOne ,t) hi_revNil))
				((= i 2) `(hi_callEffect ,z ,(car hi-imports) (ws_seqSet hi_paramSeq) ,w32ex-resultSet w32ex_bitsZero hi_ioOk hi_fd
					,(stack 4) w32ex_i32Stack hi_paramRev (w32ex_revOne ,t)))
				(else `(w32ex_constEffect ,(hi-bits (list-ref '(16 1 0 1) (- i 3)))))))
		(define (row i)
			(if (= i 0) `(w32ex_endRow ,bv w32ex_emptyStack)
				(let* ((n (list-ref depths i)) (k (suffix i)) (call? (< i 3)) (out (if (= i 1) 0 1))
						(v `(w32ex_vecOf ,(seq n))))
					`(w32ex_effectRow ,bv (w32ex_vecOf ,(w32ex-vecSeq k)) ,(stack n) w32ex_emptyStack
						,(car k) ,(w32ex-vecAt k 0) ,(effect i) ,(ss (if call? n 0)) ,(ss out) ,(ss (if call? 0 n))
						,(if call? `(w32ex_popAll ,v ,(stack n)) `(hi_popNone ,(stack n) ,v))
						,(prior i (if (or call? (= n 0)) `(ws_appEmptyR ,(seq out)) 'hi_pushOne))))))
		(theorem F hi_checks ((i j set)) #"bytes_at hi_rows i j -> w32_rowOk hi_module mz mz hi_rows i j"
			(w32ex-rows table (map rowAt indices) (map row indices)))
		(theorem F pub hi_body () #"w32_bodyOk hi_module mz mz mz hi_code"
			`(! hi_bodyI hi_rows (ms (ms (ms (ms (ms (ms mz)))))) (w32ex_vecOf ,table) ,(w32ex-nat 6) ,(rowAt 6)
				(!! ax_gen i @ !! ax_gen j hi_checks)))))
