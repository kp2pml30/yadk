(define-library (model wasm wasm32 example small)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat lia-add lia-mul)
		(prefix (only (model wasm wasm32 example missing) F) model/wasm/wasm32/example/missing:)
		(prefix (only (logic word pow) F) logic/word/pow:)
		(prefix (only (model wasm core list) F) model/wasm/core/list:))
	(export F w32ex-up w32ex-at w32ex-puts w32ex-ands w32ex-all w32ex-zero-set)
	(begin
		(define F (unit "model/wasm/wasm32/example/small"))
		(import-unit F model/wasm/wasm32/example/missing:F)
		(import-unit F logic/word/pow:F)
		(import-unit F model/wasm/core/list:F)

		(define (fst p) `(Lsyl anl ,p))
		(define (snd p) `(Lsyl anr ,p))
		(define (w32ex-up n) (if (= n 0) 'Lid (fst (w32ex-up (- n 1)))))
		(define (w32ex-at depth index) (snd (w32ex-up (- depth index))))
		# `w32ex-puts` introduces witnesses left to right. The innermost proof has
		# one additional equality assumption per witness, in the same order.
		(define (w32ex-puts witnesses proof)
			(foldr (lambda (w p) `(!! xPut ,(car w) ,(cadr w) ,p)) proof witnesses))
		(define (w32ex-ands p . ps) (fold (lambda (a b) `(iand ,a ,b)) p ps))
		# A universal conclusion proved under the existing antecedent.
		(define (w32ex-all names p) (foldr (lambda (n q) `(!! iald ,n ,q)) p names))
		(define w32ex-zero-set '(xSetN pZeroNat))

		(theorem F w32ex_powOne () #"word_pow u2 u1 = u2"
			`(Teqtr (word_powIdx Tb10)
				(Teqtr (word_powSucc ,(lia-nat 2) pZeroNat)
					(Teqtr (Tmuleq1 (Teqtr (word_powZero ,(lia-nat 2)) (Teqcom Tb10))) ,(lia-mul 1 2)))))
		# Repeated squaring, with closed binary numeral proofs for the products.
		(theorem F pub w32ex_pow32 () #"pow2 u20 = u100000000"
			(fold (lambda (p n)
				(let ((k (expt 2 n)))
					`(Teqtr (word_powAdd ,(lia-nat 2) ,(lia-nat n) ,(lia-nat n))
						(Teqtr (Tmuleq1 ,p) (Teqtr (Tmuleq2 ,p) ,(lia-mul k k))))))
				'w32ex_powOne '(1 2 4 8 16)))

		(theorem F w32ex_pos32 () #"paLT mz u20"
			`(gLt ,(lia-nat 31) (Teqtr (Taddeq1 (Teqcom Tb10)) ,(lia-add 1 31))))
		(theorem F w32ex_lt32and64 () #"paLT u20 u40"
			`(gLt ,(lia-nat 31) (Teqtr (Taddeq1 (Tsucb0 ,(lia-nat 16))) ,(lia-add 33 31))))
		(theorem F pub w32ex_bits32 ((N class)) #"pNat N -> paLT N u100000000 -> yb_bits u20 N"
			`(exp @ iand (La1i (iani (iani ,(lia-nat 32) w32ex_pos32)
				(mt (ordTrans ,(lia-nat 32) w32ex_lt32and64) (ordIrrefl ,(lia-nat 32)))))
				(iand anl (mpbird (La1i (ordLtCongR w32ex_pow32)) anr))))

		(theorem F pub w32ex_lenOf ((S N V class)) #"seq_of S N V -> w32_len S = N" 'ws_lenOf)
		(theorem F pub w32ex_listOf ((S N class)) #"seq_of S N seq_univ -> yb_bits u20 N -> w32_list S"
			'(exp @ iand (mpbird (Lsyl seq_lenCong (Lsyl w32ex_lenOf anl)) anl)
				(mpbird (Lsyl xBits (iand (La1i (! mEqId u20)) (Lsyl w32ex_lenOf anl))) anr)))
		(theorem F pub w32ex_oneSeq ((X class)) #"xSet X -> seq_of (bytes_one X) u1 seq_univ"
			'(!! opsUse x Lid @ mpbird (Lsyl seq_lenCong (La1i Tb10)) @
				mpbid (Lsyl seq_ofCong (Lsyl seq_oneCong anr)) (La1i (seq_oneSeq seq_univAt))))
		(theorem F pub w32ex_atZero ((X class) (h #"xSet X")) #"w32_hasAt (bytes_one X) mz X"
			`(ax_mp tru @ !! xPut i ,w32ex-zero-set @ !! xPut x h @
				iand (iand anlr anr) (Lsyl (bi2i bytes_oneAt) (iand anlr anr))))
		(theorem F pub w32ex_bitsZero () #"yb_bits u20 mz"
			`(w32ex_bits32 pZeroNat (gLt ,(lia-nat 4294967295) (Teqtr (Taddeq1 (Teqcom Tb10)) ,(lia-add 1 4294967295)))))
		(theorem F pub w32ex_emptyList () #"w32_list mz"
			'(w32ex_listOf (! seq_emptySeq seq_univ) w32ex_bitsZero))
		(theorem F w32ex_emptyWidthSeq ((bound t set)) #"seq_of mz (w32_len mz) {t | w32_width t}"
			'(mpbir (seq_lenCong (w32ex_lenOf (! seq_emptySeq seq_univ))) (! seq_emptySeq (cab t (w32_width t)))))
		(theorem F pub w32ex_emptyWidths () #"w32_widths mz"
			'(iani (!! w32ex_emptyWidthSeq t)
				(mpbir (xBits (iani (! mEqId u20) (w32ex_lenOf (! seq_emptySeq seq_univ)))) w32ex_bitsZero)))
		(theorem F w32ex_widthsEq ((S T class) (bound t set)) #"S = T -> (seq_of S (w32_len S) {t | w32_width t} /\ yb_bits u20 (w32_len S) <-> seq_of T (w32_len T) {t | w32_width t} /\ yb_bits u20 (w32_len T))"
			'(aneqd (bitrd seq_ofCong (Lsyl seq_lenCong ws_lenEq))
				(Lsyl xBits (iand (La1i (! mEqId u20)) ws_lenEq))))
		(theorem F pub w32ex_emptySig () #"w32_sigOk (w32_sig mz mz)"
			`(ax_mp tru ,(w32ex-puts `((p ,w32ex-zero-set) (r ,w32ex-zero-set))
				'(iand (iand (opsSym (sylc xPairEq anlr anr))
					(mpbird (Lsyl (!! w32ex_widthsEq t) anlr) (La1i w32ex_emptyWidths)))
					(mpbird (Lsyl (!! w32ex_widthsEq t1) anr) (La1i w32ex_emptyWidths))))))

		(theorem F pub w32ex_bitsOne () #"yb_bits u20 u1"
			`(w32ex_bits32 ,(lia-nat 1) (gLt ,(lia-nat 4294967294)
				(Teqtr (Taddeq1 (Tsucb1 pZeroNat)) (Teqtr (Taddeq1 (Tb0eq (Teqcom Tb10))) ,(lia-add 2 4294967294))))))
		(theorem F pub w32ex_emptyListEq ((S class)) #"S = mz -> w32_list S"
			'(Lmpd (La1i w32ex_bitsZero) (Lsyl w32ex_listOf (mpbird (Lsyl seq_ofCong Lid) (La1i (! seq_emptySeq seq_univ))))))
		(theorem F pub w32ex_emptyAt ((S class) (i b set) (P wff)) #"S = mz -> bytes_at S i b -> P"
			'(exp @ sylc absurd (La1i bytes_emptyAt) (mpbid (Lsyl seq_edgeCong anl) anr)))
		(theorem F w32ex_emptyGlobalsD ((G class) (bound i g m v t x set)) #"G = mz -> w32_list G /\ A. i A. g (bytes_at G i g -> E. m E. v E. t E. x (g = w32_global m v /\ (m = mz \/ m = u1) /\ w32_valRel v t x))"
			`(iand w32ex_emptyListEq ,(w32ex-all '(i g) 'w32ex_emptyAt)))
		(theorem F pub w32ex_emptyGlobals ((G class)) #"G = mz -> w32_globalsOk G" '(!! w32ex_emptyGlobalsD i g m v t x))
		(theorem F w32ex_emptyElemsD ((T F E class) (bound i s a p j v set)) #"E = mz -> w32_list E /\ (E = mz \/ ~ T = mz) /\ A. i A. s (bytes_at E i s -> E. a E. p (s = w32_segment a p /\ yb_bits u20 a /\ w32_list p /\ A. j A. v (bytes_at p j v -> w32_elemOk F v)))"
			(w32ex-ands 'w32ex_emptyListEq '(Lsyl orl Lid) (w32ex-all '(i s) 'w32ex_emptyAt)))
		(theorem F pub w32ex_emptyElems ((T F E class)) #"E = mz -> w32_elemsOk T F E" '(!! w32ex_emptyElemsD i s a p j v))
		(theorem F w32ex_emptyDataD ((M D class) (bound i s a p set)) #"D = mz -> w32_list D /\ (D = mz \/ ~ M = mz) /\ A. i A. s (bytes_at D i s -> E. a E. p (s = w32_segment a p /\ yb_bits u20 a /\ seq_of p (w32_len p) seq_octets /\ yb_bits u20 (w32_len p)))"
			(w32ex-ands 'w32ex_emptyListEq '(Lsyl orl Lid) (w32ex-all '(i s) 'w32ex_emptyAt)))
		(theorem F pub w32ex_emptyData ((M D class)) #"D = mz -> w32_dataOk M D" '(!! w32ex_emptyDataD i s a p))
		(theorem F w32ex_emptyExportsD ((F T M G X class) (bound i x n k j b h d set)) #"X = mz -> w32_list X /\ A. i A. x (bytes_at X i x -> E. n E. k E. j (x = w32_export n k j /\ w32_exportIndexOk F T M G k j /\ A. b A. h A. d (w32_hasAt X b (w32_export n h d) -> b = i)))"
			`(iand w32ex_emptyListEq ,(w32ex-all '(i x) 'w32ex_emptyAt)))
		(theorem F pub w32ex_emptyExports ((F T M G X class)) #"X = mz -> w32_exportsOk F T M G X" '(!! w32ex_emptyExportsD i x n k j b h d))
		(theorem F w32ex_emptyRequestD ((X Q R class) (bound n a i j set)) #"Q = mz /\ R = mz -> ((Q = mz /\ R = mz) \/ E. n E. a E. i E. j (Q = w32_exportRequest n a /\ w32_hasAt X j (w32_export n mz i) /\ R = w32_request i a))"
			'(Lsyl orl Lid))
		(theorem F pub w32ex_emptyRequest ((X Q R class)) #"Q = mz /\ R = mz -> w32_resolveRequest X Q R" '(!! w32ex_emptyRequestD n a i j))))
