# The ops of 2 operands whose result is masked to the width of the op
(define-library (backend wasm proof alus)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (model wasm wasm32 example hi_program) hi-lt)
		(only (backend object proof tac) at up pth named)
		(only (backend object proof eval) equation)
		(only (bootstrap sx lib context) mp*)
		(backend wasm proof tac)
		(only (backend object proof tac) same)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend wasm proof locals) F) backend/wasm/proof/locals:)
		(prefix (only (backend wasm proof lows) F) backend/wasm/proof/lows:)
		(prefix (only (backend amd64-baseline proof invop) F) backend/amd64-baseline/proof/invop:)
		(prefix (only (backend amd64-baseline proof opstate) F) backend/amd64-baseline/proof/opstate:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/alus"))
		(import-unit F backend/wasm/proof/locals:F)
		(import-unit F backend/wasm/proof/lows:F)
		(import-unit F backend/amd64-baseline/proof/invop:F)
		(import-unit F backend/amd64-baseline/proof/opstate:F)

		(define next-by #"A. t A. w (V = pr t w -> bwd_does M F X B K mz (w32_put L (natv A) (w32_val u40 w)) R)")
		(def F bwd_next ((M F X B K L R A V class) (dummy t w set)) wff next-by)
		(def F bwd_opHere ((L A D H O Z class)) wff
			#"((sx_isNat A /\ paLT (natv A) u1000) /\ bwd_locals L H) /\ ((sx_isList sxt_Bind D /\ abl_widths D H) /\ ab_fits_op O Z D = sx_True)")
		(define ok-by #"bwd_opHere L A D H O Z /\ (yb_op P W (sxd_op O) H G v n e /\ bwd_next M F X B K L R A v) -> bwd_does M F X B (bw_op A O K) mz L R")
		(def F bwd_opOk ((M F X B K L R A D H O Z P W G class) (dummy v n e set)) wff (string-append "A. v A. n A. e (" ok-by ")"))

		(define (curried f . ps) (fold (λ (f p) `(Lmpd ,p ,f)) `(Lsyl ,f ,(car ps)) (cdr ps)))
		(define wide '(La1i (orr mEqId)))
		(define nil '(La1i bwd_vecNil))
		(theorem F bwd_wordBits ((X class)) "x_word X -> yb_bits u40 X"
			`(iand (La1i (iani (iani ,(lia-nat 64) ,(hi-lt 0 64)) (ordIrrefl ,(lia-nat 64)))) (iand anl (mpbird (Lsyl ordLtCongR (La1i bwd_pow64)) anr))))
		(theorem F bwd_bitsWord ((N X class) (bound d set)) "yb_bits N X -> yb_bits u40 X" '(Lsyl bwd_wordBits (!! abl_bitsWord d)))
		(theorem F bwd_wordOf ((U class) (bound q set)) #"pNat U -> E. q (yb_bits u40 q /\ paRem U (pow2 u40) q)"
			`(Lmpd ,(curried 'word_remTotal '(La1i word_powNat) `(La1i (mpbir (ordLtCongR bwd_pow64) ,(hi-lt 0 (expt 2 64)))) 'Lid) (!! eximd q (exp
				(iand (Lsyl bwd_wordBits (iand (Lsyl bNatCv (Lsyl anl anr)) (mpbid (Lsyl ordLtCongR (La1i bwd_pow64)) (Lsyl anl (Lsyl anr anr))))) (Lsyl anr anr))))))
		(theorem F bwd_remLow ((U R N S class) (bound d q1 q2 q3 q4 r set))
			#"(yb_bits u40 R /\ yb_bits N S) /\ (paRem U (pow2 u40) R /\ paRem U (pow2 N) S) -> paRem R (pow2 N) S"
			(lets ((size (pth 'anl 'anr 'anl)) (nN (pth size 'anl 'anl)) (nd '(Lsyl indNatCv (Lsyl anl anr))) (nn `(Lsyl ,nN anl)))
				`(!! opsUse d ,(curried 'abp_cmpGe '(La1i bwd_nat40) nN (pth size 'anr))
					(!! bwd_remRem q1 q2 q3 q4 r (iand (Lsyl ,(pth 'anl 'anl 'anr 'anl) anl) (Lsyl ,(pth 'anl 'anr 'anr 'anl) anl))
						(iand (iand ,nd ,nn) (mEqTrd (Daddcom ,nd ,nn) (Lsyl anr anr))) (Lsyl ,(pth 'anr 'anl) anl) (Lsyl ,(pth 'anr 'anr) anl)))))

		(theorem F bwd_nextS ((M F X B K L R A V class) (bound t w set)) (string-append "bwd_next M F X B K L R A V -> V = pr t w -> " "bwd_does M F X B K mz (w32_put L (natv A) (w32_val u40 w)) R")
			'(Lsyl (!! eal w) (!! eal t)))
		(theorem F bwd_nextAt ((M F X B K L R A V T class) (bound w set))
			#"(bwd_next M F X B K L R A V /\ ws_isSet T) /\ V = pr T w -> bwd_does M F X B K mz (w32_put L (natv A) (w32_val u40 w)) R"
			`(!! opsUse t ,(pth 'anl 'anr) ,(curried '(!! bwd_nextS t w) (pth (up 1) 'anl 'anl) `(mEqTrd (Lsyl anr anl) (sylc xPairEq (opsSym anr) ,same)))))

		# -- The code of such an op

		(define (one v x) `(Lsyl bwd_pushVec (iand ,v (iand ,wide ,x))))
		(define (operands x y) `(iand ,(one (one nil x) y) (iand (Lsyl bwd_numTop (iand ,(one nil x) (iand ,wide ,y))) (Lsyl bwd_numNext (iand ,nil (iand ,wide ,x))))))
		(theorem F bwd_aluDoes ((M F X B K L R A H N I O Y C U T Q S class))
			(string-append #"(((sx_isNat A /\ paLT (natv A) u1000) /\ bwd_locals L H) /\ (((sx_isWIns I /\ bwd_ins I = O) /\ (sx_isNat Y /\ sx_isNat C)) /\ "
				#"(w32_numAt L (natv Y) u40 U /\ w32_numAt L (natv C) u40 T))) /\ (bwd_num O (seq_cons (w32_val u40 T) (seq_cons (w32_val u40 U) mz)) u2 u40 Q /\ "
				#"(((sx_isNat N /\ (paLT mz (natv N) /\ ~ paLT u40 (natv N))) /\ ((yb_bits u40 Q /\ yb_bits u40 S) /\ paRem Q (pow2 (natv N)) S)) /\ "
				"bwd_does M F X B K mz (w32_put L (natv A) (w32_val u40 S)) R)) -> bwd_does M F X B (bw_alu I N Y C A K) mz L R")
			(lets ((name (pth 'anl 'anl)) (code (pth 'anl 'anr 'anl)) (first-at (pth 'anl 'anr 'anr 'anl)) (second-at (pth 'anl 'anr 'anr 'anr))
					(bits (λ (p) (pth p 'anl 'anr))) (u (bits first-at)) (t (bits second-at)) (mask (pth 'anr 'anr 'anl)))
				`(Lsyl bwd_doesGet (iand (iand ,(pth code 'anr 'anl) ,first-at) (iand ,nil
					(Lsyl bwd_doesGet (iand (iand ,(pth code 'anr 'anr) ,second-at) (iand ,(one nil u)
						(Lsyl bwd_doesNum (iand ,(pth code 'anl) (iand (iand ,(one (one nil u) t) ,(pth 'anr 'anl))
							(iand (iand ,nil (Lsyl bwd_popTwo (iand ,nil ,u)))
								(Lsyl bwd_doesMask (iand ,mask (iand ,nil
									(Lsyl bwd_doesName (iand (iand ,(pth name 'anl) (iand ,(pth name 'anr) ,(pth mask 'anr 'anl 'anr))) (iand ,nil ,(pth 'anr 'anr 'anr)))))))))))))))))))

		# -- Each op

		(generate F (λ (env mutation)
			(map (λ (row) (equation env (list (car row) `(A K ,@(cdr (cadr row))) '() (list 'bw_op 'A (cadr row) 'K)) 'bw_alu 'bw_cmp 'bw_shift 'bw_get 'bw_set 'bw_const 'bw_mask 'bw_low 'bw_io 'bw_grow))
				'((bwd_codeAdd (sx_bAdd I Y C)) (bwd_codeSub (sx_bSub I Y C)) (bwd_codeMul (sx_bMul I Y C))
					(bwd_codeDivu (sx_bDivu Y C)) (bwd_codeRemu (sx_bRemu Y C))))))
		(theorem F bwd_opOf ((P L A B H M W O J class)) #"A = B -> (yb_op P L A H M W O J <-> yb_op P L B H M W O J)" (proof (by congr)))
		(theorem F bwd_widthC ((W N class)) #"W = N -> ((pNat W /\ paLT mz W) /\ ~ paLT u40 W <-> (pNat N /\ paLT mz N) /\ ~ paLT u40 N)" (proof (by congr)))
		(theorem F bwd_powOf ((W N X S class)) "W = N -> (paRem X (pow2 W) S <-> paRem X (pow2 N) S)" (proof (by congr)))
		(define (stmt op) (string-append #"(sx_isNat I /\ (sx_isNat Y /\ sx_isNat C)) /\ (bwd_opHere L A D H (" op #") Z /\ (yb_op P W (sxd_op (" op ")) H G v n e /\\ bwd_next M F X B K L R A v)) -> "
			"bwd_does M F X B (bw_op A (" op ") K) mz L R"))
		(define bv-set '(La1i (xSetP (xSetN pZeroNat) xSetS)))
		(theorem F bwd_placed ((L A D H O Z Y class) (w a set)) #"(bwd_opHere L A D H O Z /\ sx_isNat Y) /\ yb_at H (natv Y) (yb_bv w) a -> w32_numAt L (natv Y) u40 a"
			`(Lsyl bwd_localAt (iand (iand ,(pth 'anl 'anl 'anl 'anr) (iand (Lsyl ws_natSet (Lsyl natvNat (Lsyl anr anl))) (iand ,bv-set (La1i xSetS)))) anr)))
		(theorem F bwd_operands ((X Y class)) #"yb_bits u40 X /\ yb_bits u40 Y -> bwd_two (seq_cons (w32_val u40 Y) (seq_cons (w32_val u40 X) mz)) X Y"
			(operands 'anl 'anr))
		# J leaves Q, whose low bits are the result of the op
		(theorem F bwd_aluIs ((M F X B K L R A D H O Z I Y C J N V Q class) (w a b set) (bound d s set))
			(string-append #"((bwd_opHere L A D H O Z /\ (sx_isNat I /\ (sx_isNat Y /\ sx_isNat C))) /\ ((sx_isWIns J /\ bwd_ins J = N) /\ ab_as I D Y = sx_True)) /\ "
				#"((bwd_next M F X B K L R A V /\ (V = pr (yb_bv w) s /\ (yb_bits w s /\ (yb_at H (natv Y) (yb_bv w) a /\ yb_at H (natv C) (yb_bv w) b)))) /\ "
				#"((yb_bits u40 Q /\ paRem Q (pow2 w) s) /\ bwd_num N (seq_cons (w32_val u40 b) (seq_cons (w32_val u40 a) mz)) u2 u40 Q)) -> "
				"bwd_does M F X B (bw_alu J I Y C A K) mz L R")
			(lets ((at-op (pth 'anl 'anl 'anl)) (nI (pth 'anl 'anl 'anr 'anl)) (nY (pth 'anl 'anl 'anr 'anr 'anl)) (nC (pth 'anl 'anl 'anr 'anr 'anr)) (now (pth 'anr 'anl))
					(ya (pth now 'anr 'anr 'anr 'anl)) (bits (pth now 'anr 'anr 'anl)) (q (pth 'anr 'anr 'anl))
					(old (λ (p) `(Lsyl ,p anl))))
				`(Lmpd (Lsyl abl_widthIs (iand (iand (iand ,nI ,nY) ,(pth at-op 'anr 'anl)) (iand ,(pth 'anl 'anr 'anr) ,ya))) (exp
					(Lmpd (mpbid (Lsyl bwd_widthC anr) ,(old (pth bits 'anl))) (exp
						(Lsyl bwd_aluDoes (iand
							(iand ,(old (old (pth at-op 'anl))) (iand (iand ,(old (old (pth 'anl 'anr 'anl))) ,(old (old (pth 'anl 'anl 'anr 'anr))))
								(iand ,(old (old `(Lsyl bwd_placed (iand (iand ,at-op ,nY) ,ya)))) ,(old (old `(Lsyl bwd_placed (iand (iand ,at-op ,nC) ,(pth now 'anr 'anr 'anr 'anr))))))))
							(iand ,(old (old (pth 'anr 'anr 'anr)))
								(iand (iand (iand ,(old (old nI)) (iand (Lsyl anr (Lsyl anl anr)) (Lsyl anr anr)))
										(iand (iand ,(old (old (pth q 'anl))) ,(old (old `(Lsyl (!! bwd_bitsWord d) ,bits)))) (mpbid (Lsyl bwd_powOf (Lsyl anr anl)) ,(old (old (pth q 'anr))))))
									,(old (old `(Lsyl bwd_nextAt (iand (iand ,(pth now 'anl) ,bv-set) ,(pth now 'anr 'anl)))))))))))))))
		# The same for a J that leaves the result itself
		(define c64 "(sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))")
		(theorem F bwd_wide64 ((S class))
			(string-append "yb_bits u40 S -> (sx_isNat " c64 #" /\ (paLT mz (natv " c64 #") /\ ~ paLT u40 (natv " c64 #"))) /\ ((yb_bits u40 S /\ yb_bits u40 S) /\ paRem S (pow2 (natv " c64 ")) S)")
			`(iand (iand (La1i ,(sxb-isnat 64)) (iand (mpbird (Lsyl ordLtCongR ,(sxb-natv 64)) (La1i ,(hi-lt 0 64)))
						(mpbird (noteqd (Lsyl ordLtCongR ,(sxb-natv 64))) (La1i (ordIrrefl ,(lia-nat 64))))))
				(iand (iand Lid Lid) (mpbird (Lsyl bwd_powOf ,(sxb-natv 64)),(mp* 'word_remSmall '(La1i word_powNat) '(Lsyl anl anr) '(Lsyl anr anr))))))
		(theorem F bwd_wideIs ((M F X B K L R A D H O Z Y C J N V class) (w a b set) (bound s set))
			(string-append #"((bwd_opHere L A D H O Z /\ (sx_isNat Y /\ sx_isNat C)) /\ (sx_isWIns J /\ bwd_ins J = N)) /\ "
				#"((bwd_next M F X B K L R A V /\ (V = pr (yb_bv w) s /\ (yb_at H (natv Y) (yb_bv w) a /\ yb_at H (natv C) (yb_bv w) b))) /\ "
				#"(yb_bits u40 s /\ bwd_num N (seq_cons (w32_val u40 b) (seq_cons (w32_val u40 a) mz)) u2 u40 s)) -> "
				"bwd_does M F X B (bw_alu J " c64 " Y C A K) mz L R")
			(lets ((at-op (pth 'anl 'anl 'anl)) (now (pth 'anr 'anl)) (place (λ (n y) `(Lsyl bwd_placed (iand (iand ,at-op ,(pth 'anl 'anl 'anr n)) ,(pth now 'anr 'anr y))))))
				`(Lsyl bwd_aluDoes (iand
					(iand ,(pth at-op 'anl) (iand (iand ,(pth 'anl 'anr) ,(pth 'anl 'anl 'anr)) (iand ,(place 'anl 'anl) ,(place 'anr 'anr))))
					(iand ,(pth 'anr 'anr 'anr) (iand (Lsyl bwd_wide64 ,(pth 'anr 'anr 'anl))
						(Lsyl bwd_nextAt (iand (iand ,(pth now 'anl) ,bv-set) ,(pth now 'anr 'anl)))))))))

		(theorem F bwd_wordDiff ((a b set) (bound n q set)) #"yb_bits u40 a /\ yb_bits u40 b -> E. q (yb_bits u40 q /\ paRem (pAdd q b) (pow2 u40) a)"
			(let ((below (λ (p) `(iand (sylc (!! natSet n) ,(pth p 'anr 'anl) ,same) ,(pth p 'anr 'anr)))) (q (pth 'anr 'anl 'anl 'anr)))
				`(Lmpd ,(curried '(!! word_subTotal q) '(La1i word_powNat) (below 'anl) (below 'anr)) (!! eximd q (exp
					(iand (Lsyl bwd_wordBits (iand (Lsyl indNatCv ,(pth q 'anl)) (mpbid (Lsyl ordLtCongR (La1i bwd_pow64)) ,(pth q 'anr))))
						(mpbid (Lsyl word_remCongT (Daddcom ,(pth 'anl 'anr 'anr 'anl) (Lsyl indNatCv ,(pth q 'anl)))) (Lsyl anr anr))))))))
		(theorem F bwd_subLow ((Q A B N S class) (bound d q1 q2 q3 q4 r u v set))
			#"((yb_bits u40 Q /\ yb_bits N S) /\ (pNat A /\ pNat B)) /\ (paRem (pAdd Q B) (pow2 u40) A /\ paRem (pAdd S B) (pow2 N) A) -> paRem Q (pow2 N) S"
			(lets ((size (pth 'anl 'anl 'anr 'anl)) (nN (pth size 'anl 'anl)) (nd '(Lsyl indNatCv (Lsyl anl anr))) (nn `(Lsyl ,nN anl)))
				`(!! opsUse d ,(curried 'abp_cmpGe '(La1i bwd_nat40) nN (pth size 'anr))
					(!! bwd_lowSub q1 q2 q3 q4 r u v
						(iand (iand (Lsyl ,(pth 'anl 'anl 'anl 'anr 'anl) anl) (Lsyl ,(pth 'anl 'anl 'anr 'anr 'anl) anl)) (Lsyl ,(pth 'anl 'anr) anl))
						(iand (iand ,nd ,nn) (mEqTrd (Daddcom ,nd ,nn) (Lsyl anr anr))) (Lsyl ,(pth 'anl 'anl 'anr 'anr 'anr) anl)
						(Lsyl ,(pth 'anr 'anl) anl) (Lsyl ,(pth 'anr 'anr) anl)))))

		# INVERT gives the operands a and b and the result s of w bits. INS leaves by RULE a word q: LEFT proves that there is one,
		# LOW that its low bits are s
		(define (total rule) `(Lsyl (!! bwd_wordOf q) (sylc ,rule ,(pth 'anr 'anl 'anr 'anl) ,(pth 'anr 'anr 'anr 'anl))))
		(define (total-low bits ab rems) `(Lsyl (!! bwd_remLow d q1 q2 q3 q4 r) (iand ,bits ,rems)))
		(define (diff-low bits ab rems) `(Lsyl (!! bwd_subLow d q1 q2 q3 q4 r r1 r2) (iand (iand ,bits ,ab) ,rems)))
		(define (alu-proof invert decode fits code ins rule left low)
			(lets ((nats 'anl) (nY (pth 'anl 'anr 'anl)) (nC (pth 'anl 'anr 'anr)) (at-op (pth 'anr 'anl)) (old (λ (p) `(Lsyl ,p anl)))
					(inv `(Lsyl (!! ,invert w a b s) (iand (iand (Lsyl natvNat ,nY) (Lsyl natvNat ,nC)) (mpbid (Lsyl bwd_opOf (La1i ,decode)) ,(pth 'anr 'anr 'anl)))))
					(as `(Lsyl anl ,(mp* 'abs_boolT (mp* 'ab_asTy (pth 'anl 'anl) (pth at-op 'anr 'anl 'anl) nY) `(mEqTrd (opsSym (La1i ,fits)) ,(pth at-op 'anr 'anr)))))
					(ats (pth 'anr 'anr 'anl 'anr)) (bits (λ (n side) `(Lsyl (Lsyl anr anl) (Lsyl bwd_placed (iand (iand ,(old at-op) ,(old n)) ,(pth ats side)))))))
				`(Lmpd (Lsyl anr ,inv) ,(foldr (λ (x p) `(!! opsElim ,x ,p))
					# the context gets the bits of the operands, then `q`
					`(exp (Lmpd (iand ,(bits nY 'anl) ,(bits nC 'anr)) (exp
						(!! opsUse q ,left
							(mpbird (Lsyl bwd_doesC (La1i ,code)) (Lsyl (!! bwd_aluIs d s) (iand
								,(old (old (old `(iand (iand ,at-op ,nats) (iand (La1i (iani ,(car ins) ,(cdr ins))) ,as)))))
								(iand ,(old (old `(iand ,(old (pth 'anr 'anr 'anr)) (iand ,(pth 'anr 'anl) ,(pth 'anr 'anr 'anl)))))
									(iand (iand (Lsyl anl anr) ,(low `(iand (Lsyl anl anr) ,(old (old (pth 'anr 'anr 'anl 'anl))))
											`(iand ,(old (pth 'anr 'anl 'anr 'anl)) ,(old (pth 'anr 'anr 'anr 'anl)))
											`(iand (Lsyl anr anr) ,(old (old (pth 'anr 'anr 'anr))))))
										(Lsyl ,rule (iand ,(old '(Lsyl bwd_operands anr)) anr)))))))))))
					'(w a b s)))))
		(define (each op) (string-append #"sx_isNat I /\ (sx_isNat Y /\ sx_isNat C) -> bwd_opOk M F X B K L R A D H (" op ") Z P W G"))
		(define (all-of thm) (named `(!! iald v (!! iald n (!! iald e (exp ,thm))))))
		(theorem F bwd_addOk ((M F X B K L R A D H Z P W G I Y C class) (v n e set)) (stmt "sx_bAdd I Y C")
			(alu-proof 'abl_invAdd 'sxd_opAdd 'abs_fopAdd 'bwd_codeAdd '(sx_isWIns_wAdd . bwv_iwAdd) 'bwd_numAdd (total 'pAddNat) total-low))
		(theorem F pub bwd_opAdd ((M F X B K L R A D H Z P W G I Y C class)) (each "sx_bAdd I Y C") (all-of 'bwd_addOk))
		(theorem F bwd_subOk ((M F X B K L R A D H Z P W G I Y C class) (v n e set)) (stmt "sx_bSub I Y C")
			(alu-proof 'abl_invSub 'sxd_opSub 'abs_fopSub 'bwd_codeSub '(sx_isWIns_wSub . bwv_iwSub) 'bwd_numSub '(Lsyl (!! bwd_wordDiff n1 q) anr) diff-low))
		(theorem F pub bwd_opSub ((M F X B K L R A D H Z P W G I Y C class)) (each "sx_bSub I Y C") (all-of 'bwd_subOk))
		(theorem F bwd_mulOk ((M F X B K L R A D H Z P W G I Y C class) (v n e set)) (stmt "sx_bMul I Y C")
			(alu-proof 'abl_invMul 'sxd_opMul 'abs_fopMul 'bwd_codeMul '(sx_isWIns_wMul . bwv_iwMul) 'bwd_numMul (total 'pMulNat) total-low))
		(theorem F pub bwd_opMul ((M F X B K L R A D H Z P W G I Y C class)) (each "sx_bMul I Y C") (all-of 'bwd_mulOk))

		# INS leaves by RULE the result itself
		(define (wide-stmt op) (string-append #"(sx_isNat Y /\ sx_isNat C) /\ (bwd_opHere L A D H (" op #") Z /\ (yb_op P W (sxd_op (" op ")) H G v n e /\\ bwd_next M F X B K L R A v)) -> "
			"bwd_does M F X B (bw_op A (" op ") K) mz L R"))
		(define (wide-proof invert decode code ins rule)
			(lets ((nats 'anl) (at-op (pth 'anr 'anl)) (old (λ (p) `(Lsyl ,p anl)))
					(inv `(Lsyl (!! ,invert w a b s) (iand (iand (Lsyl natvNat (Lsyl anl anl)) (Lsyl natvNat (Lsyl anr anl))) (mpbid (Lsyl bwd_opOf (La1i ,decode)) ,(pth 'anr 'anr 'anl)))))
					(ats (pth 'anr 'anr 'anl 'anr)) (bits (λ (n side) `(Lsyl (Lsyl anr anl) (Lsyl bwd_placed (iand (iand ,(old at-op) ,(pth 'anl 'anl n)) ,(pth ats side)))))))
				`(Lmpd (Lsyl anr ,inv) ,(foldr (λ (x p) `(!! opsElim ,x ,p))
					`(exp (Lmpd (iand (iand ,(bits 'anl 'anl) ,(bits 'anr 'anr)) (Lsyl (!! bwd_bitsWord d) ,(pth 'anr 'anr 'anl 'anl))) (exp
						(mpbird (Lsyl bwd_doesC (La1i ,code)) (Lsyl (!! bwd_wideIs s) (iand
							,(old (old `(iand (iand ,at-op ,nats) (La1i (iani ,(car ins) ,(cdr ins))))))
							(iand ,(old `(iand ,(old (pth 'anr 'anr 'anr)) (iand ,(pth 'anr 'anl) ,ats)))
								(iand (Lsyl anr anr) (Lsyl ,rule (iand (Lsyl bwd_operands (Lsyl anl anr)) (iand (Lsyl anr anr) ,(old (pth 'anr 'anr 'anr)))))))))))))
					'(w a b s)))))
		(define (wide-each op) (string-append #"sx_isNat Y /\ sx_isNat C -> bwd_opOk M F X B K L R A D H (" op ") Z P W G"))
		(theorem F bwd_divuOk ((M F X B K L R A D H Z P W G Y C class) (v n e set)) (wide-stmt "sx_bDivu Y C")
			(wide-proof 'abl_invDivu 'sxd_opDivu 'bwd_codeDivu '(sx_isWIns_wDivu . bwv_iwDivu) 'bwd_numDivu))
		(theorem F pub bwd_opDivu ((M F X B K L R A D H Z P W G Y C class)) (wide-each "sx_bDivu Y C") (all-of 'bwd_divuOk))
		(theorem F bwd_remuOk ((M F X B K L R A D H Z P W G Y C class) (v n e set)) (wide-stmt "sx_bRemu Y C")
			(wide-proof 'abl_invRemu 'sxd_opRemu 'bwd_codeRemu '(sx_isWIns_wRemu . bwv_iwRemu) 'bwd_numRemu))
		(theorem F pub bwd_opRemu ((M F X B K L R A D H Z P W G Y C class)) (wide-each "sx_bRemu Y C") (all-of 'bwd_remuOk))
	))
