# The first 10 constants are those that the runtime reads, and their symbols are own words of the reader
(define-library (frontend lisp reader proof firsts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push letters) number)
		(only (frontend lisp reader proof owns) letters turned)
		(prefix (only (frontend lisp reader proof names) F) frontend/lisp/reader/proof/names:)
		(prefix (only (frontend lisp reader proof grows) F) frontend/lisp/reader/proof/grows:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/firsts"))
		(import-unit F frontend/lisp/reader/proof/names:F)
		(import-unit F frontend/lisp/reader/proof/grows:F)
		(define (cat a k) (string->symbol (str a k)))
		(define (backwards s) (reverse (string->list s)))
		(define (letters-set l) (tset (letters l)))

		# -- The symbols
		(define (symbol-of w not-bool own)
			`(Lsyl (lrnOwnSymbol ,(letters-set (backwards w))) (iand ,own
				(Lsyl (lrnNamedPut ,(letters-set (string->list w))) (La1i (iani ,not-bool (iani ,(turned (backwards w) '()) mEqId)))))))
		(theorem F pub lrc_symbolOk ((Y class)) "lrc_knows Y -> lrn_symbol Y (Tb1 (Tb1 u1)) ln_ok" (symbol-of "Ok" 'lrcPlain7 (fst (fst 'anr))))
		(theorem F pub lrc_symbolErr ((Y class)) "lrc_knows Y -> lrn_symbol Y u8 ln_err" (symbol-of "Err" 'lrcPlain8 (snd (fst 'anr))))
		(theorem F pub lrc_symbolIo ((Y class)) "lrc_knows Y -> lrn_symbol Y (Tb1 u4) ln_io" (symbol-of "io" 'lrcPlain9 (snd 'anr)))
		(define bools #"(L = lrn_true /\ D = lp_true) \/ (L = lrn_false /\ D = lm_false)")
		(theorem F lrcNamedAll ((L D class) (bound b set))
			(str "(" bools #") \/ ((~ L = lrn_true /\ ~ L = lrn_false) /\ E. b (lrn_onto L lm_nil b /\ D = lp_sym b)) -> lrn_named L D") 'Lid)
		(theorem F lrcNamedBool ((L D class)) (str bools " -> lrn_named L D") '(Lsyl (!! lrcNamedAll b1) (orld Lid)))
		(define hashes (fst (snd 'Lid)))
		(theorem F pub lrc_symbolTrue ((Y class)) "lrn_owns Y -> lrn_symbol Y (Tb1 (Tb1 u4)) lp_true"
			`(Lsyl (lrnOwnSymbol ,(letters-set (backwards "#t"))) (iand ,(fst (snd (snd (fst hashes)))) (Lsyl lrcNamedBool (orld (La1i (iani mEqId mEqId)))))))
		(theorem F pub lrc_symbolFalse ((Y class)) "lrn_owns Y -> lrn_symbol Y (Tb1 (Tb0 (Tb1 u2))) lm_false"
			`(Lsyl (lrnOwnSymbol ,(letters-set (backwards "#f"))) (iand ,(fst (fst (snd hashes))) (Lsyl lrcNamedBool (orrd (La1i (iani mEqId mEqId)))))))

		# -- The constants, each with its slot
		(define (name s) (cons 10 (letters (string->list s))))
		(define nil '(0 . 0))
		(define (pair-of a b) (cons 2 (cons a b)))
		(define firsts
			(list (cons "ln_ok" (name "Ok")) (cons "lm_nil" nil) (cons "(lm_pair lm_nil lm_nil)" (pair-of nil nil))
				(cons "(lm_pair ln_ok (lm_pair lm_nil lm_nil))" (pair-of (name "Ok") (pair-of nil nil))) (cons "ln_err" (name "Err")) (cons "ln_io" (name "io"))
				(cons "(lm_pair ln_io lm_nil)" (pair-of (name "io") nil)) (cons "(lm_pair ln_err (lm_pair ln_io lm_nil))" (pair-of (name "Err") (pair-of (name "io") nil)))
				(cons "lp_true" '(7 . 0)) (cons "lm_false" '(1 . 0))))
		(define many (length firsts))
		(define (data k) (list-ref firsts k))
		# the first K of them
		(define (up-to k) (if (= k 0) "mz" (str "(lrc_plus " (up-to (- k 1)) " " (number (- k 1)) " " (car (data (- k 1))) ")")))
		(theorem F lrcNoneUnder ((x set)) "~ paLT x mz"
			`(ax_mp (Lsyl ordZeroLeast (Lsyl lzUnderNat (iand (La1i ,(nat 0)) lzUnderNext))) inot))
		(theorem F lrcRowNone0 () "blv_row mz mz mz"
			'(ax_mp (iani (!! ax_gen i (!! ax_gen w (sylc absurd (La1i lnNot0) Lid))) (!! ax_gen k (sylc absurd (La1i lrcNoneUnder) Lid))) lrcRowPut))
		(theorem F lrcRowPlusC ((L N M X Y class)) #"N = M /\ X = Y -> (blv_row (lrc_plus L N X) mz (ms N) <-> blv_row (lrc_plus L M Y) mz (ms M))" (proof (by congr)))
		(theorem F lrcRowNumC ((L N M class)) "N = M -> (blv_row L mz N <-> blv_row L mz M)" (proof (by congr)))
		(theorem F lrcRowPlusOf ((L N M X class) (hn #"xSet N") (hx #"xSet X") (hm "ms N = M") (hf #"pNat N") (h "blv_row L mz N")) "blv_row (lrc_plus L N X) mz M"
			`(ax_mp (ax_mp tru (!! opsUse n (La1i hn) (!! opsUse x (La1i hx) (mpbid (Lsyl lrcRowPlusC (iand ,(at 2 1) ,(at 2 2)))
				(Lsyl lrc_rowMore (iand (mpbird (Lsyl lrcRowNumC ,(at 2 1)) (La1i h)) (mpbird (Lsyl lgNatC ,(at 2 1)) (La1i hf))))))))
				(bi1i (ax_mp hm lrcRowNumC))))
		(define F (add-theorem F 'lrcFirstRow0 '() "blv_row mz mz mz" 'lrcRowNone0))
		(define F
			(fold
				(λ (u k)
					(add-theorem u (cat "lrcFirstRow" (+ k 1)) '() (str "blv_row " (up-to (+ k 1)) " mz " (number (+ k 1)))
						`(lrcRowPlusOf ,(num-set k) ,(tset (cdr (data k))) ,(suc k) ,(nat k) ,(cat "lrcFirstRow" k))))
				F (iota 0 1 many)))
		(def F lrc_firsts () class
			(flat "lrc_plus (lrc_plus (lrc_plus (lrc_plus (lrc_plus (lrc_plus (lrc_plus (lrc_plus (lrc_plus (lrc_plus mz mz ln_ok) u1 lm_nil) u2 (lm_pair lm_nil lm_nil))
				(Tb1 u1) (lm_pair ln_ok (lm_pair lm_nil lm_nil))) u4 ln_err) (Tb1 u2) ln_io) (Tb0 (Tb1 u1)) (lm_pair ln_io lm_nil))
				(Tb1 (Tb1 u1)) (lm_pair ln_err (lm_pair ln_io lm_nil))) u8 lp_true) (Tb1 u4) lm_false"))
		(theorem F lrcLessPlus ((L N X class)) "lrc_less L (lrc_plus L N X)"
			`(!! ax_gen s (!! ax_gen y (Lsyl (bi2i (lnAddAt ,(tset '(s . y)))) (orld Lid)))))
		(theorem F pub lrc_firstsRow () (str "blv_row lrc_firsts mz " (number many)) (cat "lrcFirstRow" many))
		(define F
			(fold
				(λ (u k)
					(let ((sets (list (num-set k) (tset (cdr (data k))))))
						(let loop ((u u) (j (+ k 1)) (p `(lrc_plusIn ,@sets)))
							(let ((u (add-theorem u (string->symbol (str "lrcFirst" k "x" j)) '() (str "pr " (number k) " " (car (data k)) " e. " (up-to j)) p)))
								(if (= j many) u
									(loop u (+ j 1) `(ax_mp (iani lrcLessPlus,(string->symbol (str "lrcFirst" k "x" j))) (lrcLessAll ,@sets))))))))
				F (iota 0 1 many)))
		(define (first k) (string->symbol (str "lrcFirst" k "x" many)))
		(theorem F pub lrc_firstsSlots () "lz_slotsOf lrc_firsts"
			`(iani (iani ,(first 0) ,(first 1)) (iani ,(first 3) (iani ,(first 7) (iani ,(first 8) ,(first 9))))))
))
