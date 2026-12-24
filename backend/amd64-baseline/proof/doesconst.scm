# What the moves of a number to a register do, wherever they lie
(define-library (backend amd64-baseline proof doesconst)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat add mul lt)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (backend amd64-baseline proof does) c-i c-p c-sets c-code raw)
		(prefix (only (backend amd64-baseline proof goconst) F) backend/amd64-baseline/proof/goconst:)
		(prefix (only (backend amd64-baseline proof movesort) F) backend/amd64-baseline/proof/movesort:))
	(export F octet rest nat-p branch down)
	(begin
		(define F (unit "backend/amd64-baseline/proof/doesconst"))
		(import-unit F backend/amd64-baseline/proof/goconst:F)
		(import-unit F backend/amd64-baseline/proof/movesort:F)
		(define same '(La1i mEqId))
		(define (ands ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		(define (cg f . ps) `(Lsyl ,f ,(ands ps)))
		(define (n k) `(La1i ,(nat k)))
		(define (is k) `(La1i ,(sxb-isnat k)))

		# -- 4 octets that hold a number

		(def F abl_fourI ((L I D class) (dummy n l set)) wff
			#"E. n (((sx_isNat n /\ paLT (natv n) u100000000) /\ natv n = D) /\ (I = sx_iQuad n \/ E. l (I = sx_iLab l /\ ab_quad_at L l = ab_quad n)))")
		(theorem F abl_fourCg ((L A D N M class) (bound l set))
			#"N = M -> ((((sx_isNat N /\ paLT (natv N) u100000000) /\ natv N = D) /\ (A = sx_iQuad N \/ E. l (A = sx_iLab l /\ ab_quad_at L l = ab_quad N))) <-> (((sx_isNat M /\ paLT (natv M) u100000000) /\ natv M = D) /\ (A = sx_iQuad M \/ E. l (A = sx_iLab l /\ ab_quad_at L l = ab_quad M))))"
			'(:steps (by congr)))
		(theorem F pub abl_fourQuad ((L N class)) #"sx_isNat N /\ paLT (natv N) u100000000 -> abl_fourI L (sx_iQuad N) (natv N)"
			`(!! abl_put n (Lsyl sx_indSet anl) (mpbird (Lsyl (!! abl_fourCg l) anr) (iand (iand anl ,same) (orld ,same)))))
		(theorem F pub abl_fourLab ((L M N class))
			#"ws_isSet M /\ ((sx_isNat N /\ paLT (natv N) u100000000) /\ ab_quad_at L M = ab_quad N) -> abl_fourI L (sx_iLab M) (natv N)"
			`(!! abl_put n (Lsyl sx_indSet ,(pth 'anr 'anl 'anl)) (mpbird (Lsyl (!! abl_fourCg l) anr) (iand (iand ,(pth 'anl 'anr 'anl) ,same)
				(orrd (!! abl_put l ,(pth 'anl 'anl) (iand (Lsyl sx_iLab_eq ,(sym 'anr)) ,(tr `(sylc ab_quad_atEq ,same anr) (pth 'anl 'anl 'anr 'anr)))))))))
		(theorem F pub abl_fourText ((V E A D J L T I K class))
			#"((pNat I /\ pNat K) /\ (sx_isList abs_ins (sx_Cons A J) /\ (ws_isSet L /\ ws_isSet T))) /\ (abl_fourI L A D /\ abl_text V E (ab_puts (sx_Cons A J) L T) I K) -> (cpu_four V (x_addr I) K /\ cpu_d4 V (x_addr I) K = D) /\ (sx_isList abs_ins J /\ abl_text V E (ab_puts J L T) I (pAdd K u4))"
			(let* ((g (λ path `(Lsyl ,(apply pth path) anl))) (inv `(Lsyl abs_oxInv ,(g 'anl 'anr 'anl))) (sL (g 'anl 'anr 'anr 'anl)) (sT (g 'anl 'anr 'anr 'anr))
					(size (pth 'anr 'anl 'anl)) (quad `(Lsyl abs_insQuad ,(fst size)))
					(same-enc `(Lmpd ,(pth 'anr 'anr) (eord (exp ,(mp* 'ab_encEq 'anr same same))
						(exp (Lsyl (!! eex l ,(tr (mp* 'ab_encEq 'anl same same) '(Lsyl abs_oxLabQ anr))) anr)))))
					(same-puts (tr (mp* 'abs_oxPutsC (fst inv) (snd inv) sL sT) same-enc (sym (mp* 'abs_oxPutsC quad (snd inv) sL sT))))
					(four `(Lsyl abl_quad4 (iand (iand ,(g 'anl 'anl) (iand (sylc sx_isList_Cons ,quad ,(snd inv)) (iand ,sL ,sT)))
						(iand ,size (mpbid (Lsyl abl_textEq ,same-puts) ,(g 'anr 'anr)))))))
				`(Lmpd ,(pth 'anr 'anl) (Lcom12 (!! eex n (Lcom12 (exp
					(iand (iand ,(fst (fst four)) ,(tr (snd (fst four)) (pth 'anr 'anl 'anr))) ,(snd four)))))))))

		# -- MOV r32, imm32

		(theorem F abl_lowOp ((R class)) #"sx_isNat R -> natv (bl_low_o R) = pAdd x_movRax (abl_lo R)"
			(tr `(sylc sxa_addV ,(is 184) (sylc nat_lowTy Lid ,(is 3))) `(sylc pAddEq ,(sxb-natv 184) ,same)))
		# octet K at p from its place, V tells its number
		(define (octet k ob v) `(mpbird ,(cg 'congr_a64_at same c-p same (sym v)) ,(mp* 'abs_a64 c-i (n k) ob)))
		# after K octets, a number by NK, the rest at p + K is TEXT; TO is where the process is, by the lemma of the instruction
		(define (rest nk text to does)
			`(mpbid (Lsyl abl_goEq (iand ,to (iand ,same ,same)))
				(Lmpd (iand (iand ,(pth 'anl 'anr 'anl 'anl) (Lsyl ,(fst text) anl)) (iand (iand ,(pth 'anl 'anr 'anr 'anl) ,nk) (Lsyl ,(snd text) anl)))
					(Lsyl abl_doesOn ,does))))
		(define nat-p `(Lsyl ,(snd c-code) anl))
		(define (low-does high?)
			(let* ((k (if high? 2 1)) (num '(Lsyl (Lsyl anl hr) anl)) (parts `(Lsyl abl_numParts ,num)) (low (snd (fst parts)))
					(hi `(Lsyl (Lsyl ,(if high? 'abl_hiOne 'abl_hiZ) (iand (Lsyl anl hr) lt)) anl))
					(gpr (tr (snd parts) `(sylc pAddEq ,(tr `(sylc pMulEq ,same ,hi) `(La1i ,(mul 8 (if high? 1 0)))) ,same)))
					(reg (if high? gpr (tr gpr `(Dadd01 ,(fst low)))))
					(rw (raw (if high? 'abl_raw2 'abl_raw1))) (op `(Lsyl abl_lowOp (Lsyl anl ,num)))
					(octets (if high? `(iand ,(octet 0 (fst (fst rw)) (sxb-natv 65)) ,(octet 1 (snd (fst rw)) op)) (octet 0 (fst rw) op)))
					(four `(Lsyl abl_fourText (iand (iand (iand ,c-i ,(n k)) (iand ,(fst (snd rw)) ,c-sets)) (iand (Lsyl (Lsyl anr hr) anl) ,(snd (snd rw)))))))
				`(!! abl_doesI i p (!! ,(if high? 'abl_goHigh 'abl_goLow) s ,c-code
					(iand (iand ,low ,octets) (iand (mpbird ,(cg 'congr_cpu_four same c-p same) ,(fst (fst four))) ,(tr (cg 'congr_cpu_d4 same c-p same) (snd (fst four)))))
					,(rest `(sylc pAddNat ,(n k) ,(n 4)) (snd four) (sym `(Daddass ,nat-p ,(n k) ,(n 4)))
						`(Lsyl hx (iand (Lsyl anl anl) (mpbird ,(cg 'congr_x_movEffect same same `(Lsyl ,reg anl) same) anr))))))))
		(theorem F abl_doLow8 ((G wff) (N X V E L T R I J D class) (r k set) (bound s set) (hr #"G -> abl_num R /\ abl_fourI L I D")
				(lt #"G -> nat_lt R (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))) = sx_True") (hx #"G /\ x_movEffect r s (natv R) D -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (ab_raw (sx_Cons (bl_low_o R) sx_Nil) (sx_Cons I J)) r k"
			(low-does #f))
		(theorem F abl_doLow16 ((G wff) (N X V E L T R I J D class) (r k set) (bound s set) (hr #"G -> abl_num R /\ abl_fourI L I D")
				(lt #"G -> ~ nat_lt R (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))) = sx_True") (hx #"G /\ x_movEffect r s (natv R) D -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (ab_raw (sx_Cons (sx_B1 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))) (sx_Cons (bl_low_o R) sx_Nil)) (sx_Cons I J)) r k"
			(low-does #t))
		(define (branch if-lemma eq do) `(exp (mpbird (Lsyl abl_doesOf ,(eq `(Lsyl ,if-lemma anr))) ,do)))
		(define down '(Lsyl hx (iand (Lsyl anl anl) anr)))
		(theorem F pub abl_doLow ((G wff) (N X V E L T R I J D class) (r k set) (bound s set) (hr #"G -> abl_num R /\ abl_fourI L I D")
				(hx #"G /\ x_movEffect r s (natv R) D -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_low R I J) r k"
			(let ((raw-eq (λ (p) `(sylc ab_rawEq ,p ,same))))
				`(casesd ,(branch 'ws_ifT raw-eq `(!! abl_doLow8 s (Lsyl hr anl) anr ,down)) ,(branch 'ws_ifF raw-eq `(!! abl_doLow16 s (Lsyl hr anl) anr ,down)))))

		# -- MOV r64, imm64

		(theorem F abl_immAt ((W P Q class)) #"P = Q -> (x_fetchImm W P <-> x_fetchImm W Q)" '(:steps (by congr)))
		(theorem F abl_doWord ((G wff) (N X V E L T R C J class) (r k set) (bound s set) (hr #"G -> abl_num R /\ (sx_isNat C /\ paLT (natv C) word_mod64)")
				(hx #"G /\ x_movEffect r s (natv R) (natv C) -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (ab_raw (sx_Cons (bl_rex sx_Z R) (sx_Cons (bl_low_o R) sx_Nil)) (sx_Cons (sx_iQuad C) (sx_Cons (sx_iQuad (nat_shr C (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) J))) r k"
			(let* ((h (λ path `(Lsyl (Lsyl ,(apply pth path) hr) anl))) (num (h 'anl)) (parts `(Lsyl abl_numParts ,num)) (rw (raw 'abl_raw2))
					(zero `(Lsyl abl_hiZ (iand (La1i (ax_mp abl_numLit anl)) (mpbird (sylc sxa_ltV ,(is 0) ,(is 8))
						(mpbird (sylc abs_oxLtCg ,(sxb-natv 0) ,(sxb-natv 8)) (La1i ,(lt 0 8)))))))
					(rex (tr `(Lsyl abl_rexV (iand (La1i (ax_mp abl_numLit anl)) ,num)) `(Lsyl abl_rexCg (iand ,zero ,same))))
					(op `(Lsyl abl_lowOp (Lsyl anl ,num)))
					(k6 `(sylc pAddNat ,(n 2) ,(n 4))) (k10 `(sylc pAddNat ,k6 ,(n 4)))
					(quad (λ (nk text) `(Lsyl abl_quadObs (iand (iand (iand ,c-i ,nk) (iand ,(fst text) ,c-sets)) ,(snd text)))))
					(q1 (quad (n 2) (snd rw))) (q2 (quad k6 (snd q1)))
					(num6 (λ (j) (tr `(sylc pAddEq (La1i ,(add 2 4)) ,same) `(La1i ,(add 6 j)))))
					# octet J of the quad Q, in octet K
					(at-p (λ (q nk j k-is) (let ((ob `(Lsyl ,(list-ref (list (pth 'anl 'anl 'anl) (pth 'anl 'anl 'anr) (pth 'anl 'anr 'anl) (pth 'anl 'anr 'anr)) j) ,q)))
						`(mpbird ,(cg 'congr_a64_at same c-p (sym k-is) same) ,(mp* 'abs_a64 c-i (if (= j 0) nk `(sylc pAddNat ,nk ,(n j))) ob)))))
					(octs (append
						(map (λ (j) (at-p q1 (n 2) j (if (= j 0) same `(La1i ,(add 2 j))))) '(0 1 2 3))
						(map (λ (j) (at-p q2 k6 j (if (= j 0) `(La1i ,(add 2 4)) (num6 j)))) '(0 1 2 3))))
					(fetches (map fst octs)) (values (map snd octs))
					(all (λ (ps) (fold (λ (acc p) `(iand ,acc ,p)) (car ps) (cdr ps))))
					(imm (tr (foldr (λ (v acc) (if acc (cg 'congr_x_digit v acc) v)) #f values) (mp* 'abs_oxImm (h 'anr 'anl) (h 'anr 'anr)))))
				`(!! abl_doesI i p (!! abl_goWord s ,c-code
					(iand (iand ,(fst parts) (iand ,(octet 0 (fst (fst rw)) rex) ,(octet 1 (snd (fst rw)) op)))
						(iand (iand ,(all (take fetches 4)) ,(all (drop fetches 4))) (mpbird (Lsyl bNatCong ,imm) (Lsyl natvNat ,(h 'anr 'anl)))))
					,(rest k10 (snd q2) `(sylc pAddEq ,same ,(num6 4))
						`(Lsyl hx (iand (Lsyl anl anl) (mpbird ,(cg 'congr_x_movEffect same same `(Lsyl ,(snd parts) anl) (sym `(Lsyl ,imm anl))) anr))))))))
		(theorem F pub abl_doConst ((G wff) (N X V E L T R C J class) (r k set) (bound s set) (hr #"G -> abl_num R /\ (sx_isNat C /\ paLT (natv C) word_mod64)")
				(hx #"G /\ x_movEffect r s (natv R) (natv C) -> abl_does N X V E L T J s k"))
			#"G -> abl_does N X V E L T (bl_const R C J) r k"
			(let ((nC `(Lsyl (Lsyl ,(pth 'anr 'anl) hr) anl)))
				`(casesd
					,(branch 'ws_ifT self `(!! abl_doLow s (iand (Lsyl (Lsyl anl hr) anl) (Lsyl abl_fourQuad (iand ,nC
						(mpbid (Lsyl ordLtCongR ,(sxb-natv #x100000000)) (mpbid (sylc sxa_ltV ,nC ,(is #x100000000)) anr))))) ,down))
					,(branch 'ws_ifF self `(!! abl_doWord s (Lsyl hr anl) ,down)))))))
