# The numbers in LEB128 of module.scm. Shifts by A bits and then by 7 are 1 shift by A + 7
(define-library (backend wasm proof file leb)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core form) assert-text)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode bridge) sxb-lit sxb-isnat sxb-natv)
		(only (logic word lia) lia-nat lia-add lia-mul)
		(only (backend object proof tac) up at same)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (backend wasm proof export module) F) backend/wasm/proof/export/module:)
		(prefix (only (backend amd64-bootstrap proof sx head) F) backend/amd64-bootstrap/proof/sx/head:)
		(prefix (only (backend wasm proof file rules) F) backend/wasm/proof/file/rules:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/file/leb"))
		(import-unit F backend/wasm/proof/file/rules:F)
		(import-unit F backend/wasm/proof/export/module:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/head:F)
		(import-unit F logic/word/lia:F)

		(define (str . xs) (foldr string-append "" (map (λ (x) (cond ((number? x) (number->string x)) ((symbol? x) (symbol->string x)) (else x))) xs)))
		(define (sym-of . xs) (string->symbol (apply str xs)))
		(define (num n) (cond ((= n 0) "mz") ((even? n) (str "(Tb0 " (num (quotient n 2)) ")")) (else (str "(Tb1 " (num (quotient n 2)) ")"))))
		(define (lit n) (str "(" (sxb-lit n) ")"))
		(define (exp2 k) (expt 2 k))
		(define (add-theorem u name binders stmt proof)
			(put u 'decls (cons (list 'theorem name 'local (assert-text "theorem" name binders stmt) (cons proof binders)) (get u 'decls '()))))
		(define (lia cert) `(:steps (by lia :cert ,cert)))
		(define (nn k) `(La1i ,(sxb-isnat k)))

		# -- Shifts

		(theorem F bwn_eq ((A B class)) #"(pNat A /\ pNat B) /\ (~ paLT A B /\ ~ paLT B A) -> A = B"
			'(Lmpd (sylc sxn_tri (Lsyl anr anl) (Lsyl anl anl)) (eord (eord (exp anr) (exp (sylc absurd (Lsyl anl anlr) anr))) (exp (sylc absurd (Lsyl anr anlr) anr)))))
		(define (low x k) (str "(natv (nat_low " x " " (lit k) "))"))
		(define (shr x k) (str "(natv (nat_shr " x " " (lit k) "))"))
		(define (shift-nats x) (list `(Lsyl natvNat (sylc nat_shrTy ,(car x) ,(cadr x))) `(Lsyl natvNat (sylc nat_lowTy ,(car x) ,(cadr x)))))
		(define F
			(fold
				(λ (u a)
					(lets ((d (exp2 a)) (c (* 128 d)) (b (+ a 7)) (vars '((T V Q L W R X class)))
							(facts (str "(((pNat T /\\ pNat V) /\\ (pNat Q /\\ pNat L)) /\\ (pNat W /\\ pNat R)) /\\ ((pAdd (pMul T " (num c) ") V = X /\\ pAdd (pMul Q "
								(num 128) ") L = W) /\\ pAdd (pMul W " (num d) ") R = X)"))
							(both (λ (x k) `(iand (Lsyl natvNat (sylc nat_shrTy ,x ,(nn k))) (Lsyl natvNat (sylc nat_lowTy ,x ,(nn k))))))
							(p (λ (k) (sym-of "abs_lowP" k))) (lt (λ (k) (sym-of "abs_lowLt" k)))
							(w `(sylc nat_shrTy Lid ,(nn a)))
							(all `(iand (iand (iand ,(both 'Lid b) ,(both w 7)) ,(both 'Lid a)) (iand (iand (Lsyl ,(p b) Lid) (Lsyl ,(p 7) ,w)) (Lsyl ,(p a) Lid))))
							(u (add-theorem u (sym-of "bwn_up" a) vars (str facts " /\\ paLT T Q -> ~ paLT V " (num c)) (lia `((3 ,c) (1 ,d) (2 1) (0 -1)))))
							(u (add-theorem u (sym-of "bwn_dn" a) vars (str facts " /\\ (paLT Q T /\\ paLT L " (num 128) ") -> ~ paLT R " (num d))
								(lia `((0 1) (1 ,(- 0 d)) (2 -1) (3 ,c) (4 ,d))))))
						# the next 7 bits of a number shifted by A
						(add-theorem u (sym-of "bwn_shr" a) '((X class))
							(str "sx_isNat X -> pAdd (pMul " (shr "X" b) " u80) " (low (str "(nat_shr X " (lit a) ")") 7) " = " (shr "X" a))
							`(mEqTrd
								(sylc pAddEq (sylc pMulEq
										(Lsyl bwn_eq (iand (iand (Lsyl natvNat (sylc nat_shrTy Lid ,(nn b))) (Lsyl natvNat (sylc nat_shrTy ,w ,(nn 7))))
											(iand (mt2d (Lsyl ,(lt b) Lid) (exp (Lsyl ,(sym-of "bwn_up" a) (iand (Lsyl ,all anl) anr))))
												(mt2d (Lsyl ,(lt a) Lid) (exp (Lsyl ,(sym-of "bwn_dn" a) (iand (Lsyl ,all anl) (iand anr (Lsyl (Lsyl ,(lt 7) ,w) anl))))))))) ,same) ,same)
								(Lsyl ,(p 7) ,w)))))
				F '(7 14 21 28)))
		# (NAME K T): a number below T * 2^K shifted by K is below T
		(define F
			(fold
				(λ (u spec)
					(lets ((name (car spec)) (k (cadr spec)) (t (caddr spec)) (d (exp2 k)))
						(lets ((u (add-theorem u (sym-of name "_") '((T V X class))
									(str "(pNat T /\\ pNat V) /\\ pAdd (pMul T " (num d) ") V = X /\\ ~ paLT T " (num t) " -> ~ paLT X " (num (* t d))) (lia `((0 1) (1 ,d))))))
							(add-theorem u name '((X class)) (str "sx_isNat X -> paLT (natv X) " (num (* t d)) " -> paLT " (shr "X" k) " " (num t))
								`(con4d (exp (Lsyl ,(sym-of name "_")
									(iand (Lsyl (iand (iand (Lsyl natvNat (sylc nat_shrTy Lid ,(nn k))) (Lsyl natvNat (sylc nat_lowTy Lid ,(nn k)))) ,(sym-of "abs_lowP" k)) anl) anr))))))))
				F '((bwn_top32 28 16) (bwn_top31 28 8) (bwn_topLocal 7 32) (bwn_hi64 28 68719476736) (bwn_top36 35 2))))

		# -- Octets

		(theorem F bwn_byte ((H L class)) #"sx_isNat H /\ sx_isList sxt_Nat L -> wb_byte (sxd_bytes (sx_Cons H L)) (natv H) (sxd_bytes L)"
			`(!! opsUse n (Lsyl (!! sxd_bytesSeq n) anr) (mpbird (Lsyl congr_wb_byte (iand (Lsyl (sylc sxd_bytesCons anl anr) anl) (iand ,same ,same)))
				(Lsyl bwr_byte (iand (La1i sxd_natvSet) anr)))))
		(theorem F bwn_more ((X M L B class)) #"((pNat X /\ pNat M) /\ pNat L) /\ (pAdd (pMul M u80) L = X /\ B = pAdd u80 L) -> pAdd X u80 = pAdd (pMul u80 M) B /\ ~ paLT B u80"
			(proof (by lia :cert (((0 -1) (1 -1)) ((1 -1))))))
		(theorem F bwn_nz ((J class)) #"pNat J -> pNat (pAdd J wb_7) /\ ~ pAdd J wb_7 = mz" (proof (by lia)))
		(define low7 `(sylc nat_lowTy hx ,(nn 7)))
		# 1 octet with more to come
		(theorem F bwn_7 ((G wff) (S J X M P R class)(hs #"G -> xSet S") (hj #"pNat J /\ ~ J = mz") (hp #"G -> xSet P") (hx #"G -> sx_isNat X")
				(hr #"G -> sx_isList sxt_Nat R") (hm #"G -> sx_isNat M")
				(v #"G -> pAdd (pMul (natv M) u80) (natv (nat_low X (sx_B1 (sx_B1 (sx_B1 sx_Z))))) = natv X")
				(r #"G -> wb_ind wb_lebRule (pr (pr S J) (pr (sxd_bytes R) (pr (natv M) P)))"))
			#"G -> wb_ind wb_lebRule (pr (pr S (pAdd J wb_7)) (pr (sxd_bytes (bw_7 X R)) (pr (natv X) P)))"
			(let ((all `(Lsyl bwn_more (iand (iand (iand (Lsyl natvNat hx) (Lsyl natvNat hm)) (Lsyl natvNat ,low7))
						(iand v (mEqTrd (sylc sxa_addV ,(nn 128) ,low7) (sylc pAddEq ,(sxb-natv 128) ,same)))))))
				`(bwr_lebMore hs (La1i (ax_mp (ax_mp hj anl) (Lsyl anl bwn_nz))) (La1i sxd_spSet) (Lsyl natvNat hx) hp (La1i sxd_natvSet) (La1i sxd_spSet)
					(La1i hj) (La1i sxd_natvSet) ,same (Lsyl bwn_byte (iand (sylc nat_addTy ,(nn 128) ,low7) hr)) (Lsyl anr ,all) r (Lsyl anl ,all))))
		(theorem F bwn_end ((G wff) (S N X H R class)(hs #"G -> xSet S") (hn #"pNat N") (hx #"G -> pNat X") (hh #"G -> sx_isNat H")
				(hr #"G -> sx_isList sxt_Nat R") (l #"G -> wb_lebLast S N (natv H) X"))
			#"G -> wb_ind wb_lebRule (pr (pr S N) (pr (sxd_bytes (sx_Cons H R)) (pr X (sxd_bytes R))))"
			'(bwr_lebLast hs (La1i hn) (La1i sxd_spSet) hx (La1i sxd_spSet) (La1i sxd_natvSet) (Lsyl bwn_byte (iand hh hr)) l))
		(theorem F bwn_28 ((G wff) (S J N X P R class)(e #"pAdd (pAdd (pAdd (pAdd J wb_7) wb_7) wb_7) wb_7 = N") (hs #"G -> xSet S")
				(hj #"pNat J /\ ~ J = mz") (hp #"G -> xSet P") (hx #"G -> sx_isNat X") (hr #"G -> sx_isList sxt_Nat R")
				(r#"G -> wb_ind wb_lebRule (pr (pr S J) (pr (sxd_bytes R) (pr (natv (nat_shr X (sx_B0 (sx_B0 (sx_B1 (sx_B1 (sx_B1 sx_Z))))))) P)))"))
			#"G -> wb_ind wb_lebRule (pr (pr S N) (pr (sxd_bytes (bw_28 X R)) (pr (natv X) P)))"
			(lets ((j0 'hj) (up7 (λ (j) `(ax_mp (ax_mp ,j anl) bwn_nz))) (j1 (up7 j0)) (j2 (up7 j1)) (j3 (up7 j2)) (sh (λ (k) `(sylc nat_shrTy hx ,(nn k)))))
				(lets ((r3 `(sylc bw_7Ty ,(sh 21) hr)) (r2 `(sylc bw_7Ty ,(sh 14) ,r3)) (r1 `(sylc bw_7Ty ,(sh 7) ,r2))
						(go (λ (j x r m v rest) `(bwn_7 hs ,j hp ,x ,r ,m ,v ,rest))))
					`(mpbid (Lsyl sx_indCong (sylc xPairEq (sylc xPairEq ,same (La1i e)) ,same))
						,(go j3 'hx r1 (sh 7) '(Lsyl abs_lowP7 hx)
							(go j2 (sh 7) r2 (sh 14) '(Lsyl bwn_shr7 hx)
								(go j1 (sh 14) r3 (sh 21) '(Lsyl bwn_shr14 hx)
									(go j0 (sh 21) 'hr (sh 28) '(Lsyl bwn_shr21 hx) 'r))))))))

		# -- The last octet. `(pow N)` proves `pow2 N` of literals
		(define (pow n)
			(cond
				((= n 0) `(word_powZero ,(lia-nat 2)))
				((= n 1) 'w32ex_powOne)
				(else
					(lets ((a (quotient n 2)) (b (- n a)))
						`(Teqtr (word_powIdx (Teqcom ,(lia-add a b))) (Teqtr (word_powAdd ,(lia-nat 2) ,(lia-nat a) ,(lia-nat b))
							(Teqtr (Tmuleq1 ,(pow a)) (Teqtr (Tmuleq2 ,(pow b)) ,(lia-mul (exp2 a) (exp2 b))))))))))
		(define (below-pow n h) `(mpbird (La1i (ordLtCongR ,(pow n))) ,h))
		(theorem F bwn_lastU ((G wff) (N B X class) (h #"G -> paLT B u80") (p #"G -> paLT B (pow2 N)") (e #"G -> X = B")) #"G -> wb_lebLast mz N B X"
			(with-dummies (j) `(iand h (orld (iand ,same (iand p e))))))
		(theorem F bwn_lastS ((G wff) (N K B X class) (hk #"pNat K") (n #"ms K = N") (h #"G -> paLT B u80")
				(c #"G -> (paLT B u40 /\ paLT B (pow2 K)) /\ X = B \/ (~ paLT B u40 /\ ~ paLT (pAdd B (pow2 K)) u80) /\ pAdd X u80 = pAdd (pow2 N) B"))
			#"G -> wb_lebLast u1 N B X"
			`(iand h (orrd (iand ,same (!! xPut j (ax_mp hk bwr_natSet) (iand
				(iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) (La1i hk))) (mEqTrd (Lsyl Tsuceq anr) (La1i n)))
				(mpbird (oreqd (aneqd (aneqd biidd (Lsyl ordLtCongR (Lsyl xPow anr))) biidd)
						(aneqd (aneqd biidd (noteqd (Lsyl word_ltCongL (Taddeq2d (Lsyl xPow anr))))) biidd)) (Lsyl c anl))))))))
		(theorem F bwn_lt16 ((B class)) #"pNat B /\ paLT B (Tb0 (Tb0 (Tb0 (Tb0 u1)))) -> paLT B u80 /\ paLT B (Tb0 (Tb0 (Tb0 (Tb0 u100000000))))" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F bwn_lt8 ((B class)) #"pNat B /\ paLT B u8 -> paLT B u80 /\ paLT B u40" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F bwn_lt32 ((B class)) #"pNat B /\ paLT B u20 -> paLT B u80 /\ paLT B (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 u100)))))))))))))))))" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F bwn_4nz () #"pNat (Tb0 (Tb0 u1)) /\ ~ Tb0 (Tb0 u1) = mz" (proof (by lia)))
		(theorem F bwn_36nz () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u1))))) /\ ~ Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u1)))) = mz" (proof (by lia)))
		(theorem F bwn_8nz () #"pNat u8 /\ ~ u8 = mz" (proof (by lia)))
		(theorem F bwn_1nz () #"pNat u1 /\ ~ u1 = mz" (proof (by lia)))
		(theorem F bwn_25nz () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 u1)))) /\ ~ Tb1 (Tb0 (Tb0 (Tb1 u1))) = mz" (proof (by lia)))

		(theorem F bwn_e4 () #"pAdd (pAdd (pAdd (pAdd (Tb0 (Tb0 u1)) wb_7) wb_7) wb_7) wb_7 = u20" (proof (by lia)))
		(theorem F bwn_e36 () #"pAdd (pAdd (pAdd (pAdd (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u1))))) wb_7) wb_7) wb_7) wb_7 = u40" (proof (by lia)))
		(theorem F bwn_e8 () #"pAdd (pAdd (pAdd (pAdd u8 wb_7) wb_7) wb_7) wb_7 = Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u1))))" (proof (by lia)))
		(theorem F bwn_e1 () #"pAdd u1 wb_7 = u8" (proof (by lia)))
		(theorem F bwn_e25 () #"pAdd (Tb1 (Tb0 (Tb0 (Tb1 u1)))) wb_7 = u20" (proof (by lia)))
		(theorem F bwn_s3 () #"ms (Tb1 u1) = Tb0 (Tb0 u1)" (proof (by lia)))

		(define zero-set '(La1i (xSetN pZeroNat)))
		(define one-set `(La1i (xSetN ,(lia-nat 1))))
		(define x-nat '(Lsyl anl anl))
		(define (part k) `(sylc nat_shrTy ,x-nat ,(nn k)))
		(define rest-is '(sylc sx_isList_Cons (Lsyl sx_isNat_el (sylc nat_shrTy (Lsyl anl anl) ,(nn 28))) anr))
		# bw_32 as a number of N = 28 + J bits, signed by S, from a proof that its last octet is one
		(define (n32 e nz s-set last)
			`(bwn_28 ,e ,s-set ,nz (La1i sxd_spSet) ,x-nat (sylc sx_isList_Cons (Lsyl sx_isNat_el ,(part 28)) anr)
				(bwn_end ,s-set (ax_mp ,nz anl) (Lsyl natvNat ,(part 28)) ,(part 28) anr ,last)))
		(define top `(iand (Lsyl natvNat ,(part 28)) (Lsyl (imp bwn_top32) anl)))
		(theorem F bwn_u32 ((X R class)) #"(sx_isNat X /\ paLT (natv X) u100000000) /\ sx_isList sxt_Nat R -> wb_u u20 (sxd_bytes (bw_32 X R)) (natv X) (sxd_bytes R)"
			(n32 'bwn_e4 'bwn_4nz zero-set `(bwn_lastU (Lsyl anl (Lsyl bwn_lt16 ,top)) ,(below-pow 4 '(Lsyl (imp bwn_top32) anl)) ,same)))
		(theorem F bwn_u64 ((X R class)) #"(sx_isNat X /\ paLT (natv X) u100000000) /\ sx_isList sxt_Nat R -> wb_u u40 (sxd_bytes (bw_32 X R)) (natv X) (sxd_bytes R)"
			(n32 'bwn_e36 'bwn_36nz zero-set `(bwn_lastU (Lsyl anl (Lsyl bwn_lt16 ,top)) ,(below-pow 36 `(Lsyl anr (Lsyl bwn_lt16 ,top))) ,same)))
		(theorem F bwn_i32 ((X R class)) #"(sx_isNat X /\ paLT (natv X) u80000000) /\ sx_isList sxt_Nat R -> wb_i u20 (sxd_bytes (bw_32 X R)) (natv X) (sxd_bytes R)"
			(let* ((t '(Lsyl (imp bwn_top31) anl)) (b `(Lsyl bwn_lt8 (iand (Lsyl natvNat ,(part 28)) ,t))))
				(n32 'bwn_e4 'bwn_4nz one-set `(bwn_lastS ,(lia-nat 3) bwn_s3 (Lsyl anl ,b) (orld (iand (iand (Lsyl anr ,b) ,(below-pow 3 t)) ,same))))))
		(theorem F bwn_local ((X R class)) #"(sx_isNat X /\ paLT (natv X) u1000) /\ sx_isList sxt_Nat R -> wb_u u20 (sxd_bytes (bw_local X R)) (natv X) (sxd_bytes R)"
			(let ((b `(Lsyl bwn_lt32 (iand (Lsyl natvNat ,(part 7)) (Lsyl (imp bwn_topLocal) anl)))))
				`(mpbid (Lsyl sx_indCong (sylc xPairEq (sylc xPairEq ,same (La1i bwn_e25)) ,same))
					(bwn_7 ,zero-set bwn_25nz (La1i sxd_spSet) ,x-nat (sylc sx_isList_Cons (Lsyl sx_isNat_el ,(part 7)) anr) ,(part 7) (Lsyl abs_lowP7 ,x-nat)
						(bwn_end ,zero-set (ax_mp bwn_25nz anl) (Lsyl natvNat ,(part 7)) ,(part 7) anr
							(bwn_lastU (Lsyl anl ,b) ,(below-pow 25 `(Lsyl anr ,b)) ,same))))))

		# the last octet of bw_64 repeats the sign bit T
		(theorem F bwn_headZ ((T class)) #"sx_isNat T /\ sx_head T = sym_Z -> T = sx_Z"
			(let ((no (λ (b) `(sylc absurd (mtbird (Lsyl Teqeq1 (Lsyl anl anr)) (La1i ,(sx-sym-ne b 'Z))) anlr))))
				`(Lmpd (Lsyl sx_isNatInv anl) (eord (eord (exp anr) (exp ,(no 'B0))) (exp ,(no 'B1))))))
		(theorem F bwn_oneBound ((T class)) #"(pNat T /\ paLT T (Tb0 u1)) /\ paLT mz T -> pNat u1 /\ (~ paLT T u1 /\ ~ paLT u1 T)" (proof (by lia :cert (#false (((1 1)) ((0 1)))))))
		(theorem F bwn_isOne ((T class)) #"(pNat T /\ ~ T = mz) /\ paLT T (Tb0 u1) -> T = u1"
			'(Lmpd (Lsyl sxn_zeroLe (Lsyl anl anl)) (eord (exp (sylc absurd (Lsyl anlr anl) (opsSym anr)))
				(exp (Lmpd (Lsyl bwn_oneBound (iand (iand (Lsyl (Lsyl anl anl) anl) (Lsyl anr anl)) anr))
					(exp (Lsyl bwn_eq (iand (iand (Lsyl (Lsyl anl anl) (Lsyl anl anl)) (Lsyl anl anr)) (Lsyl anr anr)))))))))
		(theorem F bwn_neg () #"((~ paLT (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))) u40 /\ paLT (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))) u80) /\ ~ paLT (pAdd (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))) (ms mz)) u80) /\ pAdd u1 u80 = pAdd u2 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))"
			(proof (by lia)))
		(theorem F bwn_zero () #"(paLT mz u80 /\ paLT mz u40) /\ paLT mz (ms mz)" (proof (by lia)))
		(define sign (str "ws_if (sx_head T = sym_Z) sx_Z " (lit 127)))
		(theorem F bwn_signTy ((T class)) (str "sx_isNat (" sign ")")
			`(cases (mpbird (Lsyl sx_indCong ws_ifT) (La1i sx_isNat_Z)) (mpbird (Lsyl sx_indCong ws_ifF) ,(nn 127))))
		(theorem F bwn_sign ((T class)) (str "sx_isNat T /\\ paLT (natv T) (Tb0 u1) -> wb_lebLast u1 u1 (natv (" sign ")) (natv T)")
			(let* ((hz '(Lsyl bwn_headZ (iand (Lsyl anl anl) anr))) (tz `(mEqTrd (Lsyl natvEq ,hz) (La1i natv_Z)))
					(bz `(mEqTrd (Lsyl natvEq (Lsyl ws_ifT anr)) (La1i natv_Z)))
					(bn `(mEqTrd (Lsyl natvEq (Lsyl ws_ifF anr)) ,(sxb-natv 127)))
					(nz '(sylc sxa_nvz (Lsyl anl anl) (mtd anr (exp (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode))))))
					(tn `(Lsyl bwn_isOne (iand (iand (Lsyl natvNat (Lsyl anl anl)) ,nz) (Lsyl anr anl))))
					(lt (λ (b p) `(mpbird (Lsyl word_ltCongL ,b) (La1i ,p)))))
				`(bwn_lastS pZeroNat (Teqcom Tb10)
					(casesd (exp ,(lt bz '(ax_mp (ax_mp bwn_zero anl) anl))) (exp ,(lt bn '(ax_mp (ax_mp (ax_mp bwn_neg anl) anl) anr))))
					(casesd
						(exp (orld (iand (iand ,(lt bz '(ax_mp (ax_mp bwn_zero anl) anr)) ,(below-pow 0 (lt bz '(ax_mp bwn_zero anr)))) (mEqTrd ,tz (opsSym ,bz)))))
						(exp (orrd (iand
							(iand (mtbird (Lsyl word_ltCongL ,bn) (La1i (ax_mp (ax_mp (ax_mp bwn_neg anl) anl) anl)))
								(mtbird (Lsyl word_ltCongL (sylc pAddEq ,bn (La1i ,(pow 0)))) (La1i (ax_mp (ax_mp bwn_neg anl) anr))))
							(mEqTrd (sylc pAddEq ,tn ,same) (mEqTrd (La1i (ax_mp bwn_neg anr)) (opsSym (sylc pAddEq (La1i ,(pow 1)) ,bn)))))))))))
		(theorem F bwn_i64 ((X R class)) #"(sx_isNat X /\ paLT (natv X) word_mod64) /\ sx_isList sxt_Nat R -> wb_i u40 (sxd_bytes (bw_64 X R)) (natv X) (sxd_bytes R)"
			(let* ((y (part 28)) (sh (λ (k) `(sylc nat_shrTy ,y ,(nn k)))) (r1 '(sylc sx_isList_Cons (La1i (ax_mp bwn_signTy sx_isNat_el)) anr))
					(r2 `(sylc bw_7Ty ,(sh 28) ,r1)) (r3 `(sylc bw_28Ty ,y ,r2)) (ps '(La1i sxd_spSet)))
				`(bwn_28 bwn_e36 ,one-set bwn_36nz ,ps ,x-nat ,r3
					(bwn_28 bwn_e8 ,one-set bwn_8nz ,ps ,y ,r2
						(mpbid (Lsyl sx_indCong (sylc xPairEq (sylc xPairEq ,same (La1i bwn_e1)) ,same))
							(bwn_7 ,one-set bwn_1nz ,ps ,(sh 28) ,r1 ,(sh 35) (Lsyl bwn_shr28 ,y)
								(bwn_end ,one-set ,(lia-nat 1) (Lsyl natvNat ,(sh 35)) (La1i bwn_signTy) anr
									(Lsyl bwn_sign (iand ,(sh 35) (sylc bwn_top36 ,y (Lsyl (imp bwn_hi64) anl)))))))))))))

