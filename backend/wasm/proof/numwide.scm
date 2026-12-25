# The numeric instructions of the ops of 32 and 64 bits: what WASM evaluates is what the op gives, and that is 1 result
(define-library (backend wasm proof numwide)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) up at pth)
		(only (bootstrap sx lib context) tr mp* sym)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof sarnum) F) backend/wasm/proof/sarnum:)
		(prefix (backend wasm proof nums) backend/wasm/proof/nums:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/numwide"))
		(import-unit F backend/wasm/proof/nums:F)
		(import-unit F backend/wasm/proof/sarnum:F)
		(define evaluated backend/wasm/proof/nums:evaluated)
		(define compared backend/wasm/proof/nums:compared)
		(define no-trap backend/wasm/proof/nums:no-trap)
		(define only-zero backend/wasm/proof/nums:only-zero)
		(define dis-n backend/wasm/proof/nums:dis-n)
		(define with-names backend/wasm/proof/nums:with-names)
		(define t-and '(Tb1 (ms u2))) (define t-or 'u8) (define t-xor '(ms u8))
		(define t-shl '(Tb0 (ms u4))) (define t-shr '(Tb0 (Tb0 (ms u2)))) (define t-sar '(Tb1 (ms u4)))
		(define t-divs '(ms u2)) (define t-rems '(ms u4)) (define t-lts 'u2)
		(define (st . xs) (apply string-append xs))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(foldr (λ (x e) `(!! eex ,x ,e)) `(Lcom12 (exp ,body)) xs))))
		(define (split p l r) `(Lmpd ,p (eorda ,l ,r)))

		# -- The bits

		(theorem F bwd_bitIs ((X I class) (bound q set)) "w32_bitSet X I <-> yb_bit X I" '(!! exeqi q anass))
		(theorem F bwd_pick1 ((A B C P Q R wff) (a "A") (b "~ B") (c "~ C")) #"A /\ P \/ B /\ Q \/ C /\ R <-> P"
			'(bitr (ax_mp (mt anl c) bior2) (bitr (ax_mp (mt anl b) bior2) (ax_mp a bian1))))
		(theorem F bwd_pick2 ((A B C P Q R wff) (a "~ A") (b "B") (c "~ C")) #"A /\ P \/ B /\ Q \/ C /\ R <-> Q"
			'(bitr (ax_mp (mt anl c) bior2) (bitr (ax_mp (mt anl a) bior1) (ax_mp b bian1))))
		(theorem F bwd_pick3 ((A B C P Q R wff) (a "~ A") (b "~ B") (c "C")) #"A /\ P \/ B /\ Q \/ C /\ R <-> R"
			'(bitr (oreq1i (ax_mp (mt anl a) bior1)) (bitr (ax_mp (mt anl b) bior1) (ax_mp c bian1))))
		(define bit '(La1i (!! bwd_bitIs q)))
		(define (bitwise tag pick both)
			`(ax_mp tru (bitrd (La1i (ax_mp ,tag bian1)) (!! aleqd i (imeq2d (bieqd ,bit (bitrd (La1i ,pick) ,both)))))))
		(theorem F bwd_andIs ((N X Y Z class) (bound i q set)) "w32_evalBitwise w32_op_and N X Y Z <-> abp_isAnd N X Y Z"
			(bitwise '(orl (orl mEqId)) `(bwd_pick1 mEqId ,(tag-ne t-and t-or) ,(tag-ne t-and t-xor)) `(aneqd ,bit ,bit)))
		(theorem F bwd_orIs ((N X Y Z class) (bound i q set)) "w32_evalBitwise w32_op_or N X Y Z <-> abp_isOr N X Y Z"
			(bitwise '(orl (orr mEqId)) `(bwd_pick2 ,(tag-ne t-or t-and) mEqId ,(tag-ne t-or t-xor)) `(bitrd (oreq1d ,bit) (oreq2d ,bit))))
		(theorem F bwd_xorIs ((N X Y Z class) (bound i q set)) "w32_evalBitwise w32_op_xor N X Y Z <-> abp_isXor N X Y Z"
			(bitwise '(orr mEqId) `(bwd_pick3 ,(tag-ne t-xor t-and) ,(tag-ne t-xor t-or) mEqId) `(noteqd (bieqd ,bit ,bit))))
		(define (forward iff) `(mpbid (La1i (!! ,iff i q)) anr))
		(theorem F bwd_evalAnd ((N X Y W class)) "w32_evalBinary w32_op_and N X Y W -> abp_isAnd N X Y W" (evaluated t-and (forward 'bwd_andIs)))
		(theorem F bwd_evalOr ((N X Y W class)) "w32_evalBinary w32_op_or N X Y W -> abp_isOr N X Y W" (evaluated t-or (forward 'bwd_orIs)))
		(theorem F bwd_evalXor ((N X Y W class)) "w32_evalBinary w32_op_xor N X Y W -> abp_isXor N X Y W" (evaluated t-xor (forward 'bwd_xorIs)))

		# -- A numeric instruction in the context G = the operands /\ (the bits of Z /\ what the op says of Z)

		(theorem F bwd_widthNat ((N class)) "w32_width N -> pNat N" '(eori (mpbird bNatCong (La1i bwd_nat20)) (mpbird bNatCong (La1i bwd_nat40))))
		(define width-nat '(La1i (ax_mp w bwd_widthNat)))
		(define m-set '(xSetN (ax_mp w bwd_widthNat)))
		(define z-bits (pth 'anr 'anl))
		(define said (pth 'anr 'anr))
		(define (old p) `(Lsyl ,p anl))
		(define both-bits `(iand ,z-bits ,(old z-bits)))
		# TRAP that G has no trap at the operands themselves, EV the disjunct, ONE that 2 results are the same
		(define (instruction t trap nt ev one)
			(with-names 'bwd_numBinAt (set-of t) m-set 'w nt 'anl z-bits `(iand ,trap ,ev) one))
		(define (free t) `(La1i ,(no-trap t)))
		(define (bits-ins t iff eval one)
			(instruction t (free t) (free t) (dis-n 1 `(orrd (mpbird (La1i (!! ,iff i q)) ,said))) (mp* one both-bits `(Lsyl ,eval ,said) (old said))))
		(theorem F pub bwd_numAnd ((N V X Y Z class) (w "w32_width N"))
			#"bwd_twoAt N V X Y /\ (yb_bits N Z /\ abp_isAnd N X Y Z) -> bwd_num (w32_binop w32_op_and N) V u2 N Z" (bits-ins t-and 'bwd_andIs 'bwd_evalAnd 'abp_andOne))
		(theorem F pub bwd_numOr ((N V X Y Z class) (w "w32_width N"))
			#"bwd_twoAt N V X Y /\ (yb_bits N Z /\ abp_isOr N X Y Z) -> bwd_num (w32_binop w32_op_or N) V u2 N Z" (bits-ins t-or 'bwd_orIs 'bwd_evalOr 'abp_orOne))
		(theorem F pub bwd_numXor ((N V X Y Z class) (w "w32_width N"))
			#"bwd_twoAt N V X Y /\ (yb_bits N Z /\ abp_isXor N X Y Z) -> bwd_num (w32_binop w32_op_xor N) V u2 N Z" (bits-ins t-xor 'bwd_xorIs 'bwd_evalXor 'abp_xorOne))

		# -- The shifts

		# the context after the count is (G /\ ((k /\ its rest) /\ the result)) /\ (h /\ k + h = N)
		(define (shift-ins t disjunct eval one)
			(let* ((c (λ path `(Lsyl ,(apply pth path) anl))) (k (λ path (apply c (append '(anr) path)))))
				(instruction t (free t) (free t)
					`(orrd (!! opsUse k ,said (!! opsUse h (Lsyl (!! bwd_countRest h) (iand ,(pth 'anr 'anl 'anl) (Lsyl anl ,(pth 'anr 'anl 'anr))))
						(Lsyl (!! iex k) (Lsyl (!! iex h) (iand (iand (iand (iand ,(k 'anl 'anl) ,(k 'anl 'anr)) (Lsyl anl anr)) (Lsyl anr anr))
							,(disjunct `(iand ,same ,(k 'anr)))))))))
					(mp* one both-bits `(Lsyl (!! ,eval k) ,said) (old said)))))
		(theorem F pub bwd_numShlBy ((N V X Y Z class) (w "w32_width N"))
			#"bwd_twoAt N V X Y /\ (yb_bits N Z /\ abp_isShl N X Y Z) -> bwd_num (w32_binop w32_op_shl N) V u2 N Z"
			(shift-ins t-shl (λ (p) (dis-n 4 p)) 'bwd_evalShl 'abp_shlOne))
		(theorem F pub bwd_numLshrBy ((N V X Y Z class) (w "w32_width N"))
			#"bwd_twoAt N V X Y /\ (yb_bits N Z /\ abp_isLshr N X Y Z) -> bwd_num (w32_binop w32_op_shr_u N) V u2 N Z"
			(shift-ins t-shr (λ (p) (dis-n 3 `(orrd ,p))) 'bwd_evalShr 'abp_lshrOne))
		(def F bwd_isSar ((N X Y Z class) (dummy k set)) wff #"E. k ((pNat k /\ paRem Y N k) /\ bwd_sarAs N k X Z)")
		# the case of the shift has the count k1 and the bits h1 that stay at 'anl 'anr
		(theorem F bwd_sarAsEx ((N K H X Z class) (bound q set))
			#"(pNat H /\ pAdd K H = N) /\ E. q (word_div X (pow2 K) q /\ w32_signExtend H N q Z) -> bwd_sarAs N K X Z" (ex '(q) 'bwd_sarAsI))
		(theorem F bwd_evalSar ((N X Y W class) (bound k j set)) "w32_evalBinary w32_op_shr_s N X Y W -> bwd_isSar N X Y W"
			(evaluated t-sar
				(let ((count (λ path (apply pth (append '(anl anr) path)))))
					`(!! xPut k ,V (iand
						(iand (mpbird (Lsyl bNatCong anr) (Lsyl ,(count 'anl 'anl 'anl) anl)) (mpbird (Lsyl bwd_remEq ,(eqs same same 'anr)) (Lsyl ,(count 'anl 'anl 'anr) anl)))
						(mpbird (Lsyl congr_bwd_sarAs ,(eqs same 'anr same same))
							(Lsyl (Lsyl (!! bwd_sarAsEx j) (iand (iand ,(count 'anl 'anr) ,(count 'anr)) ,rest)) anl)))))))
		(theorem F bwd_isSarOne ((N X Y Z U class) (bound k l set)) "pNat N -> bwd_isSar N X Y Z -> bwd_isSar N X Y U -> Z = U"
			(let* ((a (λ path `(Lsyl ,(apply pth path) anlr))) (b (λ path (apply pth (cons 'anr path))))
					(kl (mp* 'word_remUnique (up 4) (a 'anl 'anl) (b 'anl 'anl) (a 'anl 'anr) (b 'anl 'anr))))
				`(exp (exp (!! opsUse k anlr (!! opsUse l (Lsyl anr anl)
					,(mp* 'bwd_sarAsOne (a 'anl 'anl) (a 'anr) `(mpbird (Lsyl congr_bwd_sarAs ,(eqs same kl same same)) ,(b 'anr)))))))))
		(theorem F pub bwd_numSar ((N V X Y Z class) (w "w32_width N"))
			#"bwd_twoAt N V X Y /\ (yb_bits N Z /\ bwd_isSar N X Y Z) -> bwd_num (w32_binop w32_op_shr_s N) V u2 N Z"
			(let* ((k (λ path `(Lsyl ,(apply pth path) ,(at 2 1)))))
				(instruction t-sar (free t-sar) (free t-sar)
					`(orrd (!! opsUse k ,said ,(cases-ex (pth 'anr 'anr) '(h q)
						`(Lsyl (!! iex k) (Lsyl (!! iex h) (iand (iand (iand (iand ,(k 'anl 'anl) ,(k 'anl 'anr)) ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr))
							,(dis-n 2 `(orrd (iand ,same (Lsyl (!! iex q) (Lsyl anr anr)))))))))))
					(mp* '(!! bwd_isSarOne k l) width-nat `(Lsyl (!! bwd_evalSar k j) ,said) (old said)))))
		(theorem F bwd_sarOf ((N X Y Z class) (bound k set)) #"(yb_bits N X /\ yb_bits N Z) /\ abp_isAshr N X Y Z -> bwd_isSar N X Y Z"
			`(!! opsUse k anr (Lsyl (!! iex k) (iand (Lsyl anl anr)
				(Lsyl bwd_sarAsOf (iand (iand ,(pth 'anr 'anl 'anl) (Lsyl anl ,(pth 'anr 'anl 'anr))) (iand (Lsyl anl anl) (Lsyl anr anr))))))))
		(theorem F pub bwd_numAshrBy ((N V X Y Z class) (w "w32_width N"))
			#"bwd_twoAt N V X Y /\ (yb_bits N Z /\ abp_isAshr N X Y Z) -> bwd_num (w32_binop w32_op_shr_s N) V u2 N Z"
			`(Lsyl (bwd_numSar w) (iand anl (iand ,z-bits (Lsyl (!! bwd_sarOf k) (iand (iand ,(pth 'anl 'anr 'anr 'anl 'anr) ,z-bits) ,said))))))

		# -- The divisions with signs

		(theorem F bwd_magIs ((N X A class)) "w32_magnitude N X A <-> yb_abs N X A" '(ax_mp tru (aneq2d (La1i orcomb))))
		(define (signed inner) `(ax_mp tru (!! exeqd c (!! exeqd d (!! exeqd v (aneqd (aneq1d (aneqd (La1i bwd_magIs) (La1i bwd_magIs))) ,inner))))))
		(define (chosen drop s t sign)
			`(bitrd (La1i (ax_mp (mt (Lsyl anl anl) ,(tag-ne s t)) ,drop)) (bitrd (La1i anass) (bitrd (La1i (ax_mp mEqId bian1)) (aneq2d (La1i ,sign))))))
		(theorem F bwd_quosIs ((N X Y Z class) (bound c d v set)) "w32_evalSignedDiv w32_op_div_s N X Y Z <-> yb_quos N X Y Z"
			(signed (chosen 'bior2 t-divs t-rems '(oreq1i (aneq1i notnot)))))
		(theorem F bwd_restsIs ((N X Y Z class) (bound c d v set)) "w32_evalSignedDiv w32_op_rem_s N X Y Z <-> yb_rests N X Y Z"
			(signed (chosen 'bior1 t-rems t-divs 'orcomb)))
		(theorem F bwd_evalDivs ((N X Y W class)) "w32_evalBinary w32_op_div_s N X Y W -> yb_quos N X Y W"
			(evaluated t-divs '(mpbid (La1i (!! bwd_quosIs c d v)) anr)))
		(theorem F bwd_evalRems ((N X Y W class)) "w32_evalBinary w32_op_rem_s N X Y W -> yb_rests N X Y W"
			(evaluated t-rems '(mpbid (La1i (!! bwd_restsIs c d v)) anr)))
		# a divisor is not 0
		(theorem F bwd_twiceNone ((Y class)) "Y = mz -> pAdd Y Y = mz" (tr '(sylc pAddEq Lid Lid) '(Dadd01 (La1i pZeroNat))))
		(theorem F bwd_absNone ((N Y D class)) #"(pNat N /\ Y = mz) /\ yb_abs N Y D -> D = mz"
			(split '(Lsyl anr anr)
				(tr '(Lsyl anr anr) (pth 'anl 'anl 'anr))
				`(sylc absurd (Lsyl anl anr) (mpbird (Lsyl word_ltCongL (Lsyl bwd_twiceNone ,(pth 'anl 'anl 'anr))) (Lsyl abpT_pwPos ,(pth 'anl 'anl 'anl))))))
		(define (not-none nz) `(inotda ,(cases-ex '(Lsyl anr anl) '(c d v)
			`(sylc absurd ,nz (Lsyl bwd_absNone (iand (iand (Lsyl ,(pth 'anl 'anl) anl) (Lsyl anr anl)) ,(pth 'anr 'anl 'anl 'anr)))))))
		(theorem F bwd_quosNz ((N X Y Z class) (bound r set)) #"pNat N /\ yb_quos N X Y Z -> ~ Y = mz" (not-none `(Lsyl (!! bwd_divNz r) ,(pth 'anr 'anr 'anl))))
		(theorem F bwd_restsNz ((N X Y Z class)) #"pNat N /\ yb_rests N X Y Z -> ~ Y = mz"
			(not-none `(Lsyl bwd_ltNz (iand ,(pth 'anr 'anl 'anr) (Lsyl anl ,(pth 'anr 'anr 'anl))))))
		(theorem F bwd_divsFree ((N X Y class)) #"~ Y = mz /\ ~ yb_overflows N X Y -> ~ w32_intTrap w32_op_div_s N X Y"
			`(inotda ,(split 'anr `(sylc absurd ,(pth 'anl 'anl 'anl) (Lsyl anr anr))
				`(sylc absurd ,(pth 'anl 'anl 'anr) (iand ,(pth 'anr 'anl 'anr) (Lsyl anr anr))))))
		(theorem F bwd_remsFree ((N X Y class)) "~ Y = mz -> ~ w32_intTrap w32_op_rem_s N X Y" (only-zero t-rems))
		(define (nat-at p) `(Lsyl ,(pth 'anl 'anr 'anr 'anl) ,p))
		(define nats `(iand ,(old (nat-at (pth 'anl 'anr 'anr))) ,(old (nat-at (pth 'anl 'anr 'anl)))))
		(define (divided t trap iff eval one)
			(let ((is (λ (side) `(Lsyl bwd_numAtOne (iand ,(old (pth 'anl 'anl)) (iand ,(pth 'anr side) ,(old (pth 'anl 'anr side))))))))
				(instruction t trap
					`(mpbird (noteqd (Lsyl congr_w32_intTrap ,(eqs same `(Lsyl anl ,(is 'anl)) `(Lsyl anr ,(is 'anr)) `(Lsyl anr ,(is 'anl))))) ,(old trap))
					(dis-n 2 `(orrd (mpbird (La1i (!! ,iff c d v)) (Lsyl anr ,said))))
					(mp* one `(iand ,nats ,both-bits) `(iand ,(old `(Lsyl anl ,said)) (Lsyl ,eval ,said)) (old said)))))
		(theorem F pub bwd_numDivs ((N V X Y Z class) (w "w32_width N"))
			#"bwd_twoAt N V X Y /\ (yb_bits N Z /\ abp_isDivs N X Y Z) -> bwd_num (w32_binop w32_op_div_s N) V u2 N Z"
			(divided t-divs `(Lsyl bwd_divsFree (iand (Lsyl (!! bwd_quosNz r) (iand ,width-nat (Lsyl anr ,said))) (Lsyl anl ,said))) 'bwd_quosIs 'bwd_evalDivs 'abp_divsOne))
		(theorem F pub bwd_numRems ((N V X Y Z class) (w "w32_width N"))
			#"bwd_twoAt N V X Y /\ (yb_bits N Z /\ abp_isRems N X Y Z) -> bwd_num (w32_binop w32_op_rem_s N) V u2 N Z"
			(divided t-rems `(Lsyl bwd_remsFree (Lsyl bwd_restsNz (iand ,width-nat (Lsyl anr ,said)))) 'bwd_restsIs 'bwd_evalRems 'abp_remsOne))

		# -- The comparison with signs

		(theorem F bwd_ltsIs ((N X Y Z class)) "abp_isLts N X Y Z -> w32_numBool (w32_signedLT N X Y) Z" 'Lid)
		(theorem F bwd_evalLts ((N X Y W class)) "w32_evalRel w32_op_lt_s N X Y W -> w32_numBool (w32_signedLT N X Y) W" (compared t-lts rest))
		(theorem F pub bwd_numLts ((N V X Y Z class) (w "w32_width N")) #"bwd_twoAt N V X Y /\ abp_isLts N X Y Z -> bwd_num (w32_relop w32_op_lt_s N) V u2 u20 Z"
			(with-names 'bwd_numRelAt (set-of t-lts) m-set 'anl '(Lsyl bwd_boolBits (Lsyl bwd_ltsIs anr)) (dis-n 6 `(orrd (iand ,same (Lsyl bwd_ltsIs anr))))
				`(Lsyl bwd_boolOne (iand (Lsyl bwd_evalLts ,said) (Lsyl bwd_ltsIs ,(pth 'anl 'anr))))))
))
