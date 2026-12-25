# The ops that take a constant or a name to a name, and the comparisons
(define-library (backend wasm proof moves)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth named same)
		(only (backend object proof eval) equation)
		(only (logic word lia) lia-nat)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof alus) F) backend/wasm/proof/alus:))
	(export F stmt each all-of inverted-op)
	(begin
		(define F (unit "backend/wasm/proof/moves"))
		(import-unit F backend/wasm/proof/alus:F)

		(define wide '(La1i (orr mEqId)))
		(define nil '(La1i bwd_vecNil))
		(define any '(La1i xSetS))
		(define bv-set '(La1i (xSetP (xSetN pZeroNat) xSetS)))
		(define (old p) `(Lsyl ,p anl))
		(define does-set "bwd_does M F X B K mz (w32_put L (natv A) (w32_val u40 ")
		(theorem F bwd_doesL ((M F X B K L R A S T class)) (string-append "S = T -> (" does-set "S)) R <-> " does-set "T)) R)") (proof (by congr)))
		(theorem F bwd_nextIs ((M F X B K L R A V T S class) (bound s set))
			(string-append #"(bwd_next M F X B K L R A V /\ (ws_isSet T /\ ws_isSet S)) /\ V = pr T S -> " does-set "S)) R")
			`(!! opsUse s ,(pth 'anl 'anr 'anr) (mpbid (Lsyl bwd_doesL anr) (Lsyl (!! bwd_nextAt s)
				(iand (iand ,(old (pth 'anl 'anl)) ,(old (pth 'anl 'anr 'anl))) (mEqTrd (Lsyl anr anl) (sylc xPairEq ,same (opsSym anr))))))))
		# the end of the code of an op: the name gets S, the value of the type T
		(define here #"(bwd_opHere L A D H O Z /\ bwd_next M F X B K L R A V) /\ ((V = pr T S /\ (ws_isSet T /\ ws_isSet S)) /\ yb_bits u40 S)")
		(theorem F bwd_nameIs ((M F X B K L R A D H O Z V T S class)) (string-append here " -> bwd_does M F X B (bw_set A K) (seq_cons (w32_val u40 S) mz) L R")
			(named `(Lsyl bwd_doesName (iand (iand ,(pth 'anl 'anl 'anl 'anl) (iand ,(pth 'anl 'anl 'anl 'anr) (Lsyl anr anr)))
				(iand ,nil (Lsyl bwd_nextIs (iand (iand ,(pth 'anl 'anr) ,(pth 'anr 'anl 'anr)) ,(pth 'anr 'anl 'anl))))))))
		(theorem F bwd_constIs ((M F X B K L R A D H O Z V T C class))
			#"((bwd_opHere L A D H O Z /\ bwd_next M F X B K L R A V) /\ ((V = pr T (natv C) /\ (ws_isSet T /\ ws_isSet (natv C))) /\ yb_bits u40 (natv C))) /\ sx_isNat C -> bwd_does M F X B (bw_const C (bw_set A K)) mz L R"
			`(Lsyl bwd_doesConst (iand (iand anr ,(pth 'anl 'anr 'anr)) (iand ,nil ,(old 'bwd_nameIs)))))
		(theorem F bwd_moveIs ((M F X B K L R A D H O Z V T S Y class))
			(string-append "(" here #") /\ (sx_isNat Y /\ w32_numAt L (natv Y) u40 S) -> bwd_does M F X B (bw_get Y (bw_set A K)) mz L R")
			`(Lsyl bwd_doesGet (iand anr (iand ,nil ,(old 'bwd_nameIs)))))
		(theorem F bwd_truncIs ((M F X B K L R A D H O Z V T S Y N U class))
			(string-append "(" here #") /\ ((sx_isNat Y /\ w32_numAt L (natv Y) u40 U) /\ ((sx_isNat N /\ yb_bits (natv N) S) /\ paRem U (pow2 (natv N)) S)) -> "
				"bwd_does M F X B (bw_get Y (bw_mask N (bw_set A K))) mz L R")
			(lets ((at-y (pth 'anr 'anl)) (n (pth 'anr 'anr 'anl)) (size `(Lsyl anl ,(pth n 'anr))))
				`(Lsyl bwd_doesGet (iand ,at-y (iand ,nil (Lsyl bwd_doesMask (iand
					(iand (iand ,(pth n 'anl) (iand ,(pth size 'anl 'anr) (Lsyl anr ,size))) (iand (iand ,(pth at-y 'anr 'anl 'anr) ,(pth 'anl 'anr 'anr)) ,(pth 'anr 'anr 'anr)))
					(iand ,nil ,(old 'bwd_nameIs)))))))))

		# J leaves the 32-bit s, which is extended
		(theorem F bwd_cmpIs ((M F X B K L R A D H O Z Y C J N V T S class) (w a b set))
			(string-append "((" here #") /\ ((sx_isNat Y /\ sx_isNat C) /\ (sx_isWIns J /\ bwd_ins J = N))) /\ "
				#"((yb_at H (natv Y) (yb_bv w) a /\ yb_at H (natv C) (yb_bv w) b) /\ (yb_bits u20 S /\ bwd_num N (seq_cons (w32_val u40 b) (seq_cons (w32_val u40 a) mz)) u2 u20 S)) -> "
				"bwd_does M F X B (bw_cmp J Y C A K) mz L R")
			(lets ((nats (pth 'anl 'anr 'anl)) (place (λ (n) `(Lsyl bwd_placed (iand (iand ,(pth 'anl 'anl 'anl 'anl) (Lsyl ,n ,nats)) ,(pth 'anr 'anl n)))))
					(bits (λ (n) (pth (place n) 'anl 'anr))) (s (pth 'anr 'anr 'anl)) (half '(La1i (orl mEqId)))
					(push (λ (v w x) `(Lsyl bwd_pushVec (iand ,v (iand ,w ,x))))) (one (push nil wide (bits 'anl))))
				`(Lsyl bwd_doesGet (iand (iand (Lsyl anl ,nats) ,(place 'anl)) (iand ,nil
					(Lsyl bwd_doesGet (iand (iand (Lsyl anr ,nats) ,(place 'anr)) (iand ,one
						(Lsyl bwd_doesNum (iand ,(pth 'anl 'anr 'anr) (iand (iand ,(push one wide (bits 'anr)) ,(pth 'anr 'anr 'anr))
							(iand (iand ,nil (Lsyl bwd_popTwo (iand ,nil ,(bits 'anl))))
								(Lsyl bwd_doesNum (iand (La1i (iani sx_isWIns_wExtend bwv_iwExtend))
									(iand (iand ,(push nil half s) (Lsyl bwd_numExtend (iand ,(push nil half s) (Lsyl bwd_numTop (iand ,nil (iand ,half ,s))))))
										(iand (iand ,nil (La1i (ax_mp (! seq_emptySeq seq_univ) w32ex_dropCons)))
											,(old (old 'bwd_nameIs))))))))))))))))))

		# -- Each op

		(generate F (λ (env mutation)
			(map (λ (row) (equation env (list (car row) `(A K ,@(cdr (cadr row))) '() (list 'bw_op 'A (cadr row) 'K)) 'bw_alu 'bw_cmp 'bw_shift 'bw_get 'bw_set 'bw_const 'bw_mask 'bw_low 'bw_io 'bw_grow 'nat_add))
				'((bwd_codeConst (sx_bConst I C)) (bwd_codeAddr (sx_bAddr I)) (bwd_codeZext (sx_bZext I Y)) (bwd_codeWord (sx_bWord Y)) (bwd_codeCode (sx_bCode I Y))
					(bwd_codeTrunc (sx_bTrunc I Y)) (bwd_codeEq (sx_bEq Y C)) (bwd_codeLtu (sx_bLtu Y C))))))
		(define (stmt types op words) (string-append types #" /\ (bwd_opHere L A D H (" op #") Z /\ (yb_op P " words " (sxd_op (" op ")) H G v n e /\\ bwd_next M F X B K L R A v)) -> "
			"bwd_does M F X B (bw_op A (" op ") K) mz L R"))
		(define (each types op words) (string-append types " -> bwd_opOk M F X B K L R A D H (" op ") Z P " words " G"))
		(define (all-of thm) (named `(!! iald v (!! iald n (!! iald e (exp ,thm))))))
		(define here-next (old `(iand ,(pth 'anr 'anl) ,(pth 'anr 'anr 'anr))))
		(define (nat . path) `(Lsyl natvNat ,(apply pth (cons 'anl path))))
		# INVERT gives the EXS, by numbers NATS, in whose context MAIN proves the goal; INNER are bound inside
		(define (inverted-op invert decode exs nats main inner)
			(named `(Lmpd (Lsyl anr (Lsyl (!! ,invert ,@(append exs inner)) (iand ,nats (mpbid (Lsyl bwd_opOf (La1i ,decode)) ,(pth 'anr 'anr 'anl)))))
				,(foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,main) exs))))
		# the same where MAIN proves the goal for the code
		(define (op-proof invert decode code exs nats main . inner)
			(inverted-op invert decode exs nats `(mpbird (Lsyl bwd_doesC (La1i ,code)) ,main) inner))
		(define (placed n type y) `(Lsyl bwd_localAt (iand (iand ,(old (pth 'anr 'anl 'anl 'anr)) (iand (Lsyl ws_natSet (Lsyl natvNat ,(old n))) (iand ,type ,any))) ,y)))
		(define (value is type) `(iand ,is (iand ,type ,any)))
		# the value of the name N, which is there by AT, to the next one
		(define (move n is type at) `(Lsyl bwd_moveIs (iand (iand ,here-next (iand ,(value is type) ,(pth at 'anl 'anr))) (iand ,(old n) ,at))))

		(define two-nats #"(sx_isNat I /\ sx_isNat Y)")
		(define both `(iand ,(nat 'anl) ,(nat 'anr)))
		(define natv-type '(La1i (xSetP (xSetN pZeroNat) sxd_natvSet)))
		(define (code-type s) `(La1i (xSetP (xSetN ,(lia-nat 1)) ,s)))
		(theorem F bwd_constOk ((M F X B K L R A D H Z P W G I C class) (v n e set)) (stmt #"(sx_isNat I /\ sx_isNat C)" "sx_bConst I C" "W")
			(op-proof 'abl_invConst 'sxd_opConst 'bwd_codeConst '() both
				`(Lsyl bwd_constIs (iand (iand ,here-next (iand (iand (Lsyl anr anr) (iand ,natv-type (La1i sxd_natvSet))) (Lsyl (!! bwd_bitsWord d) (Lsyl anl anr))))
					,(old '(Lsyl anr anl))))))
		(theorem F pub bwd_opConst ((M F X B K L R A D H Z P W G I C class)) (each #"sx_isNat I /\ sx_isNat C" "sx_bConst I C" "W") (all-of 'bwd_constOk))

		(theorem F bwd_wordsC ((P A B C D class) (bound k set))
			#"A = C /\ B = D -> ((E. k pr A k e. sxd_prog P) /\ B = pAdd wb_3 A <-> (E. k pr C k e. sxd_prog P) /\ D = pAdd wb_3 C)" (proof (by congr)))
		(theorem F bwd_wordsEdge ((P class) (y w set)) #"iterEdge y w (bwd_words P) -> w = pAdd wb_3 y"
			(named '(Lsyl anr (bi1i (relationAt (exp (Lsyl bwd_wordsC (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr)))))))))
		(theorem F bwd_pairIn ((A B W S class)) #"A = B -> (pr A W e. S <-> pr B W e. S)" (proof (by congr)))
		(theorem F bwd_wordIs ((P Y class) (w set)) #"ws_isSet Y /\ pr Y w e. bwd_words P -> w = pAdd wb_3 Y"
			(named `(!! opsUse y anl (mEqTrd (Lsyl bwd_wordsEdge (Lsyl (bi2i xEdge) (mpbird (Lsyl bwd_pairIn anr) (Lsyl anr anl)))) (Lsyl Taddeq2 anr)))))
		(define addr-types #"(sx_isNat I /\ yb_bits u40 (pAdd wb_3 (natv I)))")
		(theorem F bwd_addrOk ((M F X B K L R A D H Z P Q G I class) (v n e set)) (stmt addr-types "sx_bAddr I" "(bwd_words Q)")
			(op-proof 'abl_invAddr 'sxd_opAddr 'bwd_codeAddr '(t k w) (nat 'anl)
				(lets ((nI (old '(Lsyl anl anl))) (three `(La1i ,(sxb-isnat 3)))
						(sum `(mEqTrd (sylc sxa_addV ,three ,nI) (Lsyl Taddeq1 ,(sxb-natv 3))))
						(is `(mEqTrd (Lsyl bwd_wordIs (iand (Lsyl ws_natSet (Lsyl natvNat ,nI)) ,(pth 'anr 'anl 'anr))) (opsSym ,sum))))
					`(Lsyl bwd_constIs (iand
						(iand ,here-next (iand (iand (mEqTrd (Lsyl anr anr) (sylc xPairEq ,same ,is)) (iand ,(code-type 'xSetS) (La1i sxd_natvSet)))
							(mpbird (Lsyl xBits (iand ,same ,sum)) ,(old '(Lsyl anr anl)))))
						(sylc nat_addTy ,three ,nI))))))
		(theorem F pub bwd_opAddr ((M F X B K L R A D H Z P Q G I class)) (each #"sx_isNat I /\ yb_bits u40 (pAdd wb_3 (natv I))" "sx_bAddr I" "(bwd_words Q)") (all-of 'bwd_addrOk))

		(theorem F bwd_zextOk ((M F X B K L R A D H Z P W G I Y class) (v n e set)) (stmt two-nats "sx_bZext I Y" "W")
			(op-proof 'abl_invZext 'sxd_opZext 'bwd_codeZext '(w s) both
				(move '(Lsyl anr anl) '(Lsyl anl anr) natv-type (placed '(Lsyl anr anl) bv-set (pth 'anr 'anr 'anl 'anr)))))
		(theorem F pub bwd_opZext ((M F X B K L R A D H Z P W G I Y class)) (each #"sx_isNat I /\ sx_isNat Y" "sx_bZext I Y" "W") (all-of 'bwd_zextOk))
		(theorem F bwd_wordOk ((M F X B K L R A D H Z P W G Y class) (v n e set)) (stmt "sx_isNat Y" "sx_bWord Y" "W")
			(op-proof 'abl_invWord 'sxd_opWord 'bwd_codeWord '(t w) '(Lsyl natvNat anl)
				(move 'anl '(Lsyl anr anr) '(La1i (xSetP (xSetN pZeroNat) (xSetN bwd_nat40))) (placed 'anl (code-type 'xSetS) '(Lsyl anl anr)))))
		(theorem F pub bwd_opWord ((M F X B K L R A D H Z P W G Y class)) (each "sx_isNat Y" "sx_bWord Y" "W") (all-of 'bwd_wordOk))
		(theorem F bwd_typesSet ((S class)) "xSet (sxd_from1 (sxd_ty S))" '(ax_mp (ax_mp sxd_trSet Lid) sxd_from1Set))
		(theorem F bwd_codeOk((M F X B K L R A D H Z P W G I Y class) (v n e set)) (stmt "sx_isNat Y" "sx_bCode I Y" "W")
			(op-proof 'abl_invCode 'sxd_opCode 'bwd_codeCode '(w) '(iand (La1i bwd_typesSet) (Lsyl natvNat anl))
				(move 'anl (pth 'anr 'anr 'anr) (code-type 'bwd_typesSet) (placed 'anl '(La1i (xSetP (xSetN pZeroNat) (xSetN bwd_nat40))) '(Lsyl anl anr))) 'k))
		(theorem F pub bwd_opCode ((M F X B K L R A D H Z P W G I Y class)) (each "sx_isNat Y" "sx_bCode I Y" "W") (all-of 'bwd_codeOk))
		(theorem F bwd_truncOk ((M F X B K L R A D H Z P W G I Y class) (v n e set)) (stmt two-nats "sx_bTrunc I Y" "W")
			(op-proof 'abl_invTrunc 'sxd_opTrunc 'bwd_codeTrunc '(w a s) both
				(let ((bits (pth 'anr 'anr 'anl 'anl)))
					`(Lsyl bwd_truncIs (iand (iand ,here-next (iand ,(value '(Lsyl anl anr) natv-type) (Lsyl (!! bwd_bitsWord d) ,bits)))
						(iand (iand ,(old '(Lsyl anr anl)) ,(placed '(Lsyl anr anl) bv-set (pth 'anr 'anr 'anl 'anr)))
							(iand (iand ,(old '(Lsyl anl anl)) ,bits) ,(pth 'anr 'anr 'anr 'anr))))))))
		(theorem F pub bwd_opTrunc ((M F X B K L R A D H Z P W G I Y class)) (each #"sx_isNat I /\ sx_isNat Y" "sx_bTrunc I Y" "W") (all-of 'bwd_truncOk))

		# RULE gives what INS leaves from the operands
		(define (cmp-proof invert decode code ins rule)
			(op-proof invert decode code '(w a b s) both
				(lets ((flag (pth 'anr 'anr 'anr)) (bits `(Lsyl bwd_boolBits ,flag))
						(of (λ (n) (pth (placed `(Lsyl ,n anl) bv-set (pth 'anr 'anr 'anl n)) 'anl 'anr))))
					`(Lsyl bwd_cmpIs (iand
						(iand (iand ,here-next (iand ,(value '(Lsyl anl anr) `(La1i (xSetP (xSetN pZeroNat) (xSetN ,(lia-nat 1))))) (Lsyl (!! bwd_bitsWord d) ,bits)))
							(iand ,(old 'anl) (La1i (iani ,(car ins) ,(cdr ins)))))
						(iand ,(pth 'anr 'anr 'anl) (iand ,bits (Lsyl ,rule (iand (Lsyl bwd_operands (iand ,(of 'anl) ,(of 'anr))) ,flag)))))))))
		(define two-names #"(sx_isNat Y /\ sx_isNat C)")
		(theorem F bwd_eqOk ((M F X B K L R A D H Z P W G Y C class) (v n e set)) (stmt two-names "sx_bEq Y C" "W")
			(cmp-proof 'abl_invEq 'sxd_opEq 'bwd_codeEq '(sx_isWIns_wEq . bwv_iwEq) 'bwd_numEq))
		(theorem F pub bwd_opEq ((M F X B K L R A D H Z P W G Y C class)) (each #"sx_isNat Y /\ sx_isNat C" "sx_bEq Y C" "W") (all-of 'bwd_eqOk))
		(theorem F bwd_ltuOk ((M F X B K L R A D H Z P W G Y C class) (v n e set)) (stmt two-names "sx_bLtu Y C" "W")
			(cmp-proof 'abl_invLtu 'sxd_opLtu 'bwd_codeLtu '(sx_isWIns_wLtu . bwv_iwLtu) 'bwd_numLtu))
		(theorem F pub bwd_opLtu ((M F X B K L R A D H Z P W G Y C class)) (each #"sx_isNat Y /\ sx_isNat C" "sx_bLtu Y C" "W") (all-of 'bwd_ltuOk))
	))
