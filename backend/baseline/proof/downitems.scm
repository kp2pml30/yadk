# The items of rank 0 that the rows of rank 1 push, each as the instruction that the lowering has there
(define-library (backend baseline proof downitems)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend baseline proof made) from same with nest)
		(only (backend baseline proof terms) str V conj for-classes)
		(prefix (only (backend baseline proof made) F) backend/baseline/proof/made:)
		(prefix (only (backend baseline proof meant) F) backend/baseline/proof/meant:)
		(prefix (only (backend baseline proof terms) F) backend/baseline/proof/terms:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/downitems"))
		(import-unit F backend/baseline/proof/made:F)
		(import-unit F backend/baseline/proof/meant:F)
		(import-unit F backend/baseline/proof/terms:F)
		(define z (num 0))
		(define nat 'sxd_natvSet)

		# --The numbers of an item, by others that they are equal to
		(theorem F blq_itemC ((K I M O N0 N1 A0 A1 B0 B1 C0 C1 V0 V1 W0 W1 class))
			(str #"((N0 = N1 /\ A0 = A1) /\ (B0 = B1 /\ C0 = C1)) /\ (V0 = V1 /\ W0 = W1) -> "
				"(blt_let K (blt_put I N0 A0 B0 C0 mz V0) M O W0 <-> blt_let K (blt_put I N1 A1 B1 C1 mz V1) M O W1)")
			(proof (by congr)))
		(theorem F blq_actC ((I O N0 N1 B0 B1 C0 C1 class))
			#"N0 = N1 /\ (B0 = B1 /\ C0 = C1) -> (blt_do (blt_put I N0 mz B0 C0 mz mz) O <-> blt_do (blt_put I N1 mz B1 C1 mz mz) O)" (proof (by congr)))
		(theorem F blq_widthC ((M N class)) "M = N -> (blt_isWidth M <-> blt_isWidth N)" (proof (by congr)))
		(theorem F blq_sizeC ((M N class)) "M = N -> (blt_isSize M <-> blt_isSize N)" (proof (by congr)))
		(theorem F blq_octetsC ((M N class)) "M = N -> pMul u8 M = pMul u8 N" (proof (by congr)))
		(theorem F blq_inC ((K A B M N class)) #"A = B /\ M = N -> (pr A M e. K <-> pr B N e. K)" (proof (by congr)))
		(define (code-text t) (str "(sx_isList sxt_BTy " t #" /\ O = sx_bCode " t " Y)"))
		(theorem F blq_codeC ((O Y class) (s t set)) (str "t = s -> (" (code-text "t") " <-> " (code-text "s") ")") (proof (by congr)))
		(theorem F blq_codeIs ((O Y class) (s set) (bound t set)) (str (code-text "s") " -> E. t " (code-text "t")) `(!! xPut t ,V (mpbird (Lsyl blq_codeC anr) anl)))

		# --Each item: a name or a number has the value A, and behind all there is `l`, which is 0
		(define (name x a) (str "(blt_isName " x #" /\ natv " x " = " a ")"))
		(define (number x a) (str "(sx_isNat " x #" /\ natv " x " = " a ")"))
		(define word-mem "pr B u40 e. Kw")
		(define (fact i n) (apply from (cons 1 (append (map (λ (_) 'anr) (iota 0 1 i)) (if (= i (- n 1)) '() '(anl))))))
		(define (add-item F name params names facts said body)
			(for-classes F name params names (str (conj facts) " -> " said)
				(named (with 'l '(Lsyl ble_natvOf (La1i pZeroNat)) (apply body (map (λ (i) (fact i (length facts))) (iota 0 1 (length facts))))))))
		(define zero 'anr)
		(define (is p) `(iand ,(fst p) ,same))
		(define (let-by lemma sets eqs m rest) `(mpbid (Lsyl blq_itemC ,eqs) (Lsyl (,lemma ,@sets) (iand (iand ,same ,(fst m)) ,rest))))
		(define (eqs n a b c v w) `(iand (iand (iand ,n ,a) (iand ,b ,c)) (iand ,v ,w)))
		(define word-width `(La1i (ax_mp (iani ,(bkM-nat 64) (iani ,(bkM-lt 0 64) (ordIrrefl ,(bkM-nat 64)))) ble_widthIs)))
		(define (width-of n p) `(mpbird (Lsyl blq_widthC ,(snd n)) ,p))
		(define (mem-of y n p) `(mpbird (Lsyl blq_inC (iand ,(snd y) ,(snd n))) ,p))

		(define F (add-item F 'blq_itemConst '(Kw A Nw Vw) '(m n k) (list (name "m" "A") (number "n" "Nw") (number "k" "Vw") "blt_isWidth Nw")
			"blt_let Kw (blt_put blc_op_const Nw A mz mz mz Vw) m (sx_bConst n k) Nw"
			(λ (m n k w)
				(let-by 'ble_letNone (list (num 1) nat z z z nat) (eqs (snd n) (snd m) same same (snd k) (snd n)) m
					`(Lsyl ble_noneIs (iand (iand ,(is n) ,(fst k)) (orld (iand ,same (iand (iand ,(width-of n w) ,same) (iand ,same ,same))))))))))
		(define F (add-item F 'blq_itemAddr '(Kw A B) '(m k) (list (name "m" "A") (number "k" "B"))
			"blt_let Kw (blt_put blc_op_addr mz A B mz mz mz) m (sx_bAddr k) mz"
			(λ (m k)
				(let-by 'ble_letNone (list (num 2) z nat z z z) (eqs same (snd m) (snd k) same same same) m
					`(Lsyl ble_noneIs (iand (iand ,zero ,(fst k)) (orrd (iand ,same (iand ,same (iand ,same ,same))))))))))

		# with 1 operand, by the clause IDX of `blt_unary`; N and K prove what the 2 numbers are
		(define (unary op idx n-set v-set eqs m y n k clause)
			(let-by 'ble_letUnary (list (num op) n-set nat z z v-set) eqs m
				`(iand ,(is y) (Lsyl (!! ble_unaryIs t8) (iand (iand ,n ,k) ,(nest idx 10 `(iand ,same ,clause)))))))
		(define F (add-item F 'blq_itemZext '(Kw A B) '(m y n) (list (name "m" "A") (name "y" "B") (number "n" "u40"))
			"blt_let Kw (blt_put blc_op_zext u40 A B mz mz mz) m (sx_bZext n y) u40"
			(λ (m y n) (unary 7 0 nat z (eqs (snd n) (snd m) (snd y) same same (snd n)) m y (is n) zero `(iand ,(width-of n word-width) (iand ,same ,same))))))
		(define F (add-item F 'blq_itemShl '(Kw A B Vw) '(m y n k) (list (name "m" "A") (name "y" "B") (number "n" "u40") (number "k" "Vw") word-mem)
			"blt_let Kw (blt_put blc_op_shl u40 A B mz mz Vw) m (sx_bShl n k y) u40"
			(λ (m y n k w) (unary 9 2 nat nat (eqs (snd n) (snd m) (snd y) same (snd k) (snd n)) m y (is n) (is k)
				`(iand (iand ,(width-of n word-width) ,(mem-of y n w)) (iand ,same ,same))))))
		(define F (add-item F 'blq_itemWord '(Kw A B) '(m y) (list (name "m" "A") (name "y" "B"))
			"blt_let Kw (blt_put blc_op_to_word mz A B mz mz mz) m (sx_bWord y) u40"
			(λ (m y) (unary 11 6 z z (eqs same (snd m) (snd y) same same same) m y zero zero `(iand ,same ,same)))))
		(define F (add-item F 'blq_itemCode '(Kw A B) '(m y s) (list (name "m" "A") (name "y" "B") "sx_isList sxt_BTy s")
			"blt_let Kw (blt_put blt_opCode mz A B mz mz mz) m (sx_bCode s y) mz"
			(λ (m y s) (unary 12 7 z z (eqs same (snd m) (snd y) same same same) m y zero zero `(iand (Lsyl (!! blq_codeIs t8) (iand ,s ,same)) ,same)))))
		(define F (add-item F 'blq_itemLoad '(Kw A B Nw) '(m y n) (list (name "m" "A") (name "y" "B") (number "n" "Nw") "blt_isSize Nw")
			"blt_let Kw (blt_put blc_op_load Nw A B mz mz mz) m (sx_bLoad y n) (pMul u8 Nw)"
			(λ (m y n w) (unary 13 8 nat z (eqs (snd n) (snd m) (snd y) same same `(Lsyl blq_octetsC ,(snd n))) m y (is n) zero
				`(iand (mpbird (Lsyl blq_sizeC ,(snd n)) ,w) (iand ,same ,same))))))

		# with 2 operands of 64 bits
		(define (add-binary F lemma op idx op-text form)
			(add-item F lemma '(Kw A B Cw) '(m y x n) (list (name "m" "A") (name "y" "B") (name "x" "Cw") (number "n" "u40") word-mem)
				(str "blt_let Kw (blt_put " op-text " u40 A B Cw mz mz) m (" form " n y x) u40")
				(λ (m y x n w)
					(let-by 'ble_letBinary (list (num op) nat nat nat z z) (eqs (snd n) (snd m) (snd y) (snd x) same (snd n)) m
						`(iand ,(is y) (iand ,(is x) (Lsyl ble_binaryIs (iand ,(is n)
							,(nest idx 9 `(iand ,same (iand (iand ,(width-of n word-width) ,(mem-of y n w)) (iand ,same ,same))))))))))))
		(define F (add-binary F 'blq_itemAdd 3 0 "blc_op_add" "sx_bAdd"))
		(define F (add-binary F 'blq_itemSub 4 1 "blc_op_sub" "sx_bSub"))

		(define F (add-item F 'blq_itemStore '(B Cw Nw) '(y x n) (list (name "y" "B") (name "x" "Cw") (number "n" "Nw") "blt_isSize Nw")
			"blt_do (blt_put blc_op_store Nw mz B Cw mz mz) (sx_bStore y n x)"
			(λ (y x n w)
				`(mpbid (Lsyl blq_actC (iand ,(snd n) (iand ,(snd y) ,(snd x))))
					(Lsyl (ble_doIs ,(num 14) ,nat ,z ,z ,z) (iand (iand (iand ,same (iand ,(fst y) ,(fst x))) ,(is n))
						(orld (iand ,same (iand (mpbird (Lsyl blq_sizeC ,(snd n)) ,w) ,same)))))))))
	))
