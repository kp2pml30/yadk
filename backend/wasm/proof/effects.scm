# The effects of the instructions of the backend
(define-library (backend wasm proof effects)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth num)
		(only (backend object proof eval) equation)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend wasm proof valtac)
		(only (backend amd64-bootstrap proof sx lits) nat suc add)
		(only (logic word lia) lia-nat lia-mul)
		(prefix (only (bootstrap sx-compiler decode nat pow) F) bootstrap/sx-compiler/decode/nat/pow:)
		(prefix (only (backend object proof bools) F) backend/object/proof/bools:)
		(only (backend wasm proof steps) stack-of)
		(prefix (only (backend wasm proof steps) F) backend/wasm/proof/steps:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/effects"))
		(import-unit F backend/wasm/proof/steps:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/pow:F)
		(import-unit F backend/object/proof/bools:F)
		(define (str . xs) (apply string-append xs))
		(define (sym-cat . xs) (string->symbol (apply string-append (map (λ (x) (if (symbol? x) (symbol->string x) x)) xs))))
		(define F (congr-lemmas F '((w32_binop 2 #f) (w32_relop 2 #f) (w32_unop 2 #f) (w32_storeInt 4 #f) (w32_accessWidth 2 #t)
			(w32_localGet 1 #f) (w32_localSet 1 #f) (w32_call 1 #f) (yb_bits 2 #t) (pow2 1 #f))))

		# -- The rules of the model for 1 instruction, on the vectors N and U

		# T in the context of the equations EQS, LAYERS over G, from P, a proof in G
		(define (leaf eqs layers t p) `(mpbird ,(rw eqs t #f) (Lsyl ,p ,(up layers))))
		(theorem F bwv_effNum ((M L B J N U class) (n "w32_stack N") (u "w32_stack U")) "w32_numEffect J N U -> w32_effect M L B J N U"
			(with-dummies (d) '(iand (La1i (iani n u)) (orld (orld (orld (orld Lid)))))))
		(theorem F bwv_effMem ((M L B J N U class) (n "w32_stack N") (u "w32_stack U")) "w32_memEffect M J N U -> w32_effect M L B J N U"
			(with-dummies (d) '(iand (La1i (iani n u)) (orld (orld (orld (orrd Lid)))))))
		(theorem F bwv_effVar ((M L B J N U class) (n "w32_stack N") (u "w32_stack U")) "w32_varEffect M L J N U -> w32_effect M L B J N U"
			(with-dummies (d) '(iand (La1i (iani n u)) (orld (orld (orrd Lid))))))
		(theorem F bwv_effCall ((M L B J N U class) (n "w32_stack N") (u "w32_stack U")) "w32_callEffect M J u1 N U -> w32_effect M L B J N U"
			(with-dummies (d) '(iand (La1i (iani n u)) (orld (orrd Lid)))))

		(theorem F bwv_numIs ((I N U class) (bound t x o set))
			#"w32_numEffect I N U <-> (I = w32_wrap /\ N = bytes_one u40 /\ U = bytes_one u20) \/ ((I = w32_extendI32 mz \/ I = w32_extendI32 u1) /\ N = bytes_one u20 /\ U = bytes_one u40) \/ E. t (w32_width t /\ ((E. x (I = w32_const t x /\ yb_bits t x) /\ N = mz /\ U = bytes_one t) \/ (E. x (I = w32_extendLow t x /\ w32_extendLowWidth t x) /\ N = bytes_one t /\ U = N) \/ E. o (pNat o /\ ((I = w32_unop o t /\ N = bytes_one t /\ (o = w32_op_eqz /\ U = bytes_one u20 \/ o = w32_op_clz /\ U = N \/ o = w32_op_ctz /\ U = N \/ o = w32_op_popcnt /\ U = N)) \/ (N = seq_rep t u2 /\ ((I = w32_binop o t /\ ~ paLT w32_op_rotr o /\ U = bytes_one t) \/ (I = w32_relop o t /\ ~ paLT w32_op_ge_u o /\ U = bytes_one u20)))))))"
			'biid)
		(define (num-by p) `(ax_mp tru (Lsyl (bi2i (!! bwv_numIs t x o)) ,p)))
		(theorem F bwv_numWrap ((N U class) (n "N = bytes_one u40") (u "U = bytes_one u20")) "w32_numEffect w32_wrap N U"
			(num-by '(orld (orld (iand (iand (La1i mEqId) (La1i n)) (La1i u))))))
		(theorem F bwv_numExtend ((N U class) (n "N = bytes_one u20") (u "U = bytes_one u40")) "w32_numEffect (w32_extendI32 mz) N U"
			(num-by '(orld (orrd (iand (iand (orld (La1i mEqId)) (La1i n)) (La1i u))))))
		(define t1 '((t . anr)))
		(define set-t '(La1i (ax_mp ht bwv_widthSet)))
		(theorem F bwv_numConst ((T X N U class) (ht "w32_width T") (hn "N = mz") (hu "U = bytes_one T")) "yb_bits T X -> w32_numEffect (w32_const T X) N U"
			`(Lsyl (bi2i (!! bwv_numIs t x o)) (orrd (!! bwv_put t ,set-t (iand ,(leaf t1 1 '(w32_width t) '(La1i ht)) (orld (orld (iand (iand
				(!! bwv_put x (Lsyl (Lsyl ws_natSet (Lsyl anl anr)) anl)
					,(leaf '((t . (Lsyl anr anl)) (x . anr)) 2 '(and (= I (w32_const t x)) (yb_bits t x)) `(iand ,same Lid)))
				(La1i hn)) ,(leaf t1 1 '(= U (bytes_one t)) '(La1i hu))))))))))
		(define to '((t . (Lsyl anr anl)) (o . anr)))
		# an operator O of the type T, by BODY in the context of t = T and o = O
		(define (operator body)
			(num-by `(orrd (!! bwv_put t ,set-t (iand ,(leaf t1 1 '(w32_width t) '(La1i ht)) (orrd (!! bwv_put o (La1i (ax_mp ho ws_natSet))
				(iand ,(leaf to 2 '(pNat o) '(La1i ho)) ,body))))))))
		(theorem F bwv_numBin ((T O N U class) (ht "w32_width T") (ho "pNat O") (hr "~ paLT w32_op_rotr O") (hn "N = seq_rep T u2") (hu "U = bytes_one T")) "w32_numEffect (w32_binop O T) N U"
			(operator `(orrd (iand ,(leaf to 2 '(= N (seq_rep t (u2))) '(La1i hn))
				(orld ,(leaf to 2 '(and (and (= I (w32_binop o t)) (not (paLT R o))) (= U (bytes_one t))) `(iand (iand ,same (La1i hr)) (La1i hu))))))))
		(theorem F bwv_numRel ((T O N U class) (ht "w32_width T") (ho "pNat O") (hr "~ paLT w32_op_ge_u O") (hn "N = seq_rep T u2") (hu "U = bytes_one u20")) "w32_numEffect (w32_relop O T) N U"
			(operator `(orrd (iand ,(leaf to 2 '(= N (seq_rep t (u2))) '(La1i hn))
				(orrd ,(leaf to 2 '(and (and (= I (w32_relop o t)) (not (paLT R o))) (= U V)) `(iand (iand ,same (La1i hr)) (La1i hu))))))))
		(theorem F bwv_numEqz ((T O N U class) (ht "w32_width T") (ho "pNat O") (hz "O = w32_op_eqz") (hn "N = bytes_one T") (hu "U = bytes_one u20")) "w32_numEffect (w32_unop O T) N U"
			(operator `(orld (iand ,(leaf to 2 '(and (= I (w32_unop o t)) (= N (bytes_one t))) `(iand ,same (La1i hn)))
				(orld (orld (orld ,(leaf to 2 '(and (= o Z) (= U V)) '(iand (La1i hz) (La1i hu))))))))))

		(define (mem-str m) (str "E. l E. h (w32_memLimits " m #" l h /\ w32_limitsOk l h)"))
		(theorem F bwv_memIs ((M I N U class) (bound l h t k s o a set))
			(str "w32_memEffect M I N U <-> " (mem-str "M") #" /\ ((I = w32_memorySize /\ N = mz /\ U = bytes_one u20) \/ (I = w32_memoryGrow /\ N = bytes_one u20 /\ U = N) \/ ((I = w32_memoryCopy \/ I = w32_memoryFill) /\ N = seq_rep u20 (ms u2) /\ U = mz) \/ E. t E. k E. o E. a (yb_bits u20 o /\ yb_bits u20 a /\ ~ paLT k (pow2 a) /\ ((E. s (I = w32_load t k s o a /\ w32_loadWidth t k s) /\ N = bytes_one u20 /\ U = bytes_one t) \/ (I = w32_storeInt t k o a /\ w32_accessWidth t k /\ N = seq_cons t (bytes_one u20) /\ U = mz))))")
			'biid)
		(theorem F bwv_memGrow ((M N U class) (bound l h set) (hn "N = bytes_one u20") (hu "U = N")) (str (mem-str "M") " -> w32_memEffect M w32_memoryGrow N U")
			`(Lsyl (bi2i (!! bwv_memIs l h t k s o a)) (iand Lid (orld (orld (orrd (iand (iand ,same (La1i hn)) (La1i hu))))))))
		(define t4 `((t . ,(at 4 1)) (k . ,(at 4 2)) (o . ,(at 4 3)) (a . ,(at 4 4))))
		(define z-set '(La1i (xSetN pZeroNat)))
		# an access of K octets at offset O, by BODY in the context of the 4 equations
		(define (access body)
			`(Lsyl (bi2i (!! bwv_memIs l h t k s o a)) (iand anl (orrd
				(!! bwv_put t ,set-t (!! bwv_put k (La1i (ax_mp hk ws_natSet)) (!! bwv_put o (Lsyl (Lsyl ws_natSet (Lsyl anl (Lsyl anr anr))) ,(up 2)) (!! bwv_put a ,z-set
					(iand ,(leaf t4 4 '(and (and (yb_bits W o) (yb_bits W a)) (not (paLT k (pow2 a)))) '(iand (iand anr (La1i w32ex_bitsZero)) (La1i hp))) ,body)))))))))
		(theorem F bwv_memLoad ((M T K O N U class) (bound l h set) (ht "w32_width T") (hk "pNat K") (hp "~ paLT K (pow2 mz)") (hw "w32_accessWidth T K") (hn "N = bytes_one u20") (hu "U = bytes_one T"))
			(str (mem-str "M") #" /\ yb_bits u20 O -> w32_memEffect M (w32_load T K mz O mz) N U")
			(access `(orld (iand (iand (!! bwv_put s ,z-set ,(leaf `((t . ,(at 5 1)) (k . ,(at 5 2)) (o . ,(at 5 3)) (a . ,(at 5 4)) (s . anr)) 5 '(and (= I (w32_load t k s o a)) (w32_loadWidth t k s))
					`(iand ,same (La1i (iani hw (orl (! mEqId mz)))))))
				(La1i hn)) ,(leaf t4 4 '(= U (bytes_one t)) '(La1i hu))))))
		(theorem F bwv_memStore ((M T K O N U class) (bound l h set) (ht "w32_width T") (hk "pNat K") (hp "~ paLT K (pow2 mz)") (hw "w32_accessWidth T K") (hn "N = seq_cons T (bytes_one u20)") (hu "U = mz"))
			(str (mem-str "M") #" /\ yb_bits u20 O -> w32_memEffect M (w32_storeInt T K O mz) N U")
			(access `(orrd ,(leaf t4 4 '(and (and (and (= I (w32_storeInt t k o a)) (w32_accessWidth t k)) (= N (seq_cons t V))) Z) `(iand (iand (iand ,same (La1i hw)) (La1i hn)) (La1i hu))))))

		(theorem F bwv_varIs ((M L I N U class) (bound t j m v x y f b h g e d s q set))
			#"w32_varEffect M L I N U <-> (I = w32_nop /\ N = mz /\ U = mz) \/ E. t ((t = mz \/ w32_width t) /\ ((I = w32_drop /\ N = bytes_one t /\ U = mz) \/ ((I = w32_select mz \/ w32_width t /\ I = w32_select (w32_some t)) /\ N = seq_cons u20 (seq_rep t u2) /\ U = bytes_one t))) \/ E. j E. t (yb_bits u20 j /\ w32_width t /\ ((w32_hasAt L j t /\ ((I = w32_localGet j /\ N = mz /\ U = bytes_one t) \/ (I = w32_localSet j /\ N = bytes_one t /\ U = mz) \/ (I = w32_localTee j /\ N = bytes_one t /\ U = N))) \/ E. y E. f E. b E. h E. g E. e E. d E. x E. s E. m E. v E. q (M = w32_module y f b h g e d x s /\ (m = mz \/ m = u1) /\ w32_hasAt g j (w32_global m v) /\ w32_valRel v t q /\ ((I = w32_globalGet j /\ N = mz /\ U = bytes_one t) \/ (I = w32_globalSet j /\ m = u1 /\ N = bytes_one t /\ U = mz)))))"
			'biid)
		(define jt '((j . (Lsyl anr anl)) (t . anr)))
		(define (local-var body)
			`(Lsyl (bi2i (!! bwv_varIs t j m v x y f b h g e d s q)) (orrd (!! bwv_put j (Lsyl ws_natSet (Lsyl anl (Lsyl anr anr))) (!! bwv_put t (La1i (ax_mp ht bwv_widthSet))
				(iand ,(leaf jt 2 '(and (yb_bits W j) (w32_width t)) '(iand anr (La1i ht))) (orld (iand ,(leaf jt 2 '(w32_hasAt L j t) 'anl) ,body))))))))
		(theorem F bwv_varGet ((M L I T N U class) (ht "w32_width T") (hn "N = mz") (hu "U = bytes_one T")) #"w32_hasAt L I T /\ yb_bits u20 I -> w32_varEffect M L (w32_localGet I) N U"
			(local-var `(orld (orld ,(leaf jt 2 '(and (and (= I (w32_localGet j)) Z) (= U (bytes_one t))) `(iand (iand ,same (La1i hn)) (La1i hu)))))))
		(theorem F bwv_varSet ((M L I T N U class) (ht "w32_width T") (hn "N = bytes_one T") (hu "U = mz")) #"w32_hasAt L I T /\ yb_bits u20 I -> w32_varEffect M L (w32_localSet I) N U"
			(local-var `(orld (orrd ,(leaf jt 2 '(and (and (= I (w32_localSet j)) (= N (bytes_one t))) Z) `(iand (iand ,same (La1i hn)) (La1i hu)))))))

		(theorem F bwv_callIs ((M I H N U class) (bound j p r f n set))
			#"w32_callEffect M I H N U <-> E. j E. p E. r (yb_bits u20 j /\ w32_sigOk (w32_sig p r) /\ U = w32_rev r /\ ((((I = w32_call j /\ H = u1) \/ (I = w32_returnCall j /\ H = mz)) /\ E. f w32_funcAt M j f (w32_sig p r) /\ N = w32_rev p) \/ (((I = w32_callIndirect j /\ H = u1) \/ (I = w32_returnCallIndirect j /\ H = mz)) /\ E. n (w32_tableSize M n /\ yb_bits u20 n) /\ w32_typeAt M j (w32_sig p r) /\ N = seq_cons u20 (w32_rev p))))"
			'biid)
		(theorem F bwv_funcEx ((M J I P Q R V class) (bound f set)) #"(J = I /\ (P = Q /\ R = V)) -> (E. f w32_funcAt M J f (w32_sig P R) <-> E. f w32_funcAt M I f (w32_sig Q V))"
			(rw '((j . anl) (p . (Lsyl anl anr)) (r . (Lsyl anr anr))) '(ex f (w32_funcAt M j f (w32_sig p r))) #f))
		(theorem F bwv_callRule ((M I P R N U class) (bound f set) (hp "xSet P") (hr "xSet R") (hy "w32_sigOk (w32_sig P R)") (hn "N = w32_rev P") (hu "U = w32_rev R"))
			#"E. f w32_funcAt M I f (w32_sig P R) /\ yb_bits u20 I -> w32_callEffect M (w32_call I) u1 N U"
			`(Lsyl (bi2i (!! bwv_callIs j p r f n)) ,(puts '((j (Lsyl ws_natSet (Lsyl anl (Lsyl anr anr)))) (p (La1i hp)) (r (La1i hr)))
				(λ (lf eqs)
					`(iand ,(lf '(and (and (yb_bits W j) (w32_sigOk (w32_sig p r))) (= U (w32_rev r))) '(iand (iand anr (La1i hy)) (La1i hu)))
						(orld (iand (iand (orld ,(lf '(and (= I (w32_call j)) V) `(iand ,same ,same)))
								(mpbird (Lsyl (!! bwv_funcEx f) (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (Lsyl anl ,(up 3))))
							,(lf '(= N (w32_rev p)) '(La1i hn)))))))))

		# -- The vectors of the effects

		(define w32 '(orl (! mEqId u20)))
		(define w64 '(orr (! mEqId u40)))
		(define s32 (num 32))
		(define s64 (num 64))
		(theorem F bwv_one32 () "seq_cons u20 mz = bytes_one u20" `(w32ex_consOne ,s32))
		(theorem F bwv_one64 () "seq_cons u40 mz = bytes_one u40" `(w32ex_consOne ,s64))
		(theorem F bwv_onePlus () "pAdd (ms mz) (ms mz) = u2" (proof (by lia)))
		(theorem F bwv_repN ((X N M class)) "N = M -> seq_rep X N = seq_rep X M" `(Lsyl congr_seq_rep (iand ,same Lid)))
		(theorem F bwv_twoOf ((X class) (x "xSet X")) "seq_cons X (seq_cons X mz) = seq_rep X u2"
			(let ((one '(pSuccNat pZeroNat)))
				`(mEqTr (ws_catEq (Teqcom sxb_repOne) (! mEqId (ms mz)) (mEqTr (w32ex_consOne x) (Teqcom sxb_repOne)))
					(mEqTr (ax_mp x (ax_mp ,one (ax_mp ,one sxb_repAdd))) (ax_mp bwv_onePlus bwv_repN)))))
		(define params-eq '(mEqTr (ax_mp (ax_mp (ax_mp bwv_one32 bwv_consEq) bwv_consEq) bwv_consEq) (Teqcom hi_paramRev)))
		(define one-eq `(mEqTr bwv_one32 (Teqcom (w32ex_revOne ,s32))))

		(theorem F bwv_rAdd () "~ paLT w32_op_rotr w32_op_add" (proof (by lia)))
		(theorem F bwv_rSub () "~ paLT w32_op_rotr w32_op_sub" (proof (by lia)))
		(theorem F bwv_rShl () "~ paLT w32_op_rotr w32_op_shl" (proof (by lia)))
		(theorem F bwv_rShr () "~ paLT w32_op_rotr w32_op_shr_u" (proof (by lia)))
		(theorem F bwv_rMul () "~ paLT w32_op_rotr w32_op_mul" (proof (by lia)))
		(theorem F bwv_rDivu () "~ paLT w32_op_rotr w32_op_div_u" (proof (by lia)))
		(theorem F bwv_rRemu () "~ paLT w32_op_rotr w32_op_rem_u" (proof (by lia)))
		(theorem F bwv_rEq () "~ paLT w32_op_ge_u w32_op_eq" (proof (by lia)))
		(theorem F bwv_rLtu () "~ paLT w32_op_ge_u w32_op_lt_u" (proof (by lia)))
		(theorem F bwv_powZero () "pow2 mz = u1" `(Teqtr (word_powZero ,(bkM-nat 2)) (Teqcom Tb10)))
		(theorem F bwv_l8 () "~ paLT u8 u1" (proof (by lia)))
		(theorem F bwv_l4 () "~ paLT u4 u1" (proof (by lia)))
		(theorem F bwv_l1 () "~ paLT u1 u1" (proof (by lia)))
		(define (aligned p) `(mpbir (noteqi (ax_mp bwv_powZero ordLtCongR)) ,p))

		# -- What the environment gives

		(def F bwv_env ((M L class) (dummy l h j f set)) wff
			(str "(" (mem-str "M") #" /\ A. j (pNat j -> paLT j u1000 -> w32_hasAt L j u40)) /\ ((E. f w32_funcAt M mz f wp1_ioSig /\ E. f w32_funcAt M u1 f wp1_ioSig) /\ E. f w32_funcAt M u2 f wp1_exitSig)"))
		(theorem F bwv_envIs ((M L class) (bound l h j f set))
			(str "bwv_env M L <-> (" (mem-str "M") #" /\ A. j (pNat j -> paLT j u1000 -> w32_hasAt L j u40)) /\ ((E. f w32_funcAt M mz f wp1_ioSig /\ E. f w32_funcAt M u1 f wp1_ioSig) /\ E. f w32_funcAt M u2 f wp1_exitSig)")
			'biid)
		(define env-is '(bi1i (!! bwv_envIs l h j f)))
		(theorem F bwv_envMem ((M L class) (bound l h set)) (str "bwv_env M L -> " (mem-str "M")) `(Lsyl ,(pth 'anl 'anl) ,env-is))
		(theorem F bwv_envLocal ((M L I class)) #"bwv_env M L /\ (pNat I /\ paLT I u1000) -> w32_hasAt L I u40"
			`(!! bwv_use j (Lsyl ws_natSet (Lsyl anl anr)) (mpbid ,(rw '((j . anr)) '(w32_hasAt L j V) #f)
				(Lmpd (mpbird (Lsyl word_ltCongL anr) ,(pth 'anl 'anr 'anr)) (Lmpd (mpbird (Lsyl bNatCong anr) ,(pth 'anl 'anr 'anl)) (Lsyl (!! eal j) (Lsyl ,(pth 'anl 'anr) (Lsyl ,env-is (Lsyl anl anl)))))))))
		(theorem F bwv_under2a ((X class)) #"pNat X /\ paLT X u2 -> paLT X (ms u1)" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_under1 ((X class)) #"pNat X /\ paLT X u1 -> paLT X (ms mz)" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_under2 ((X class)) #"pNat X /\ paLT X u2 -> X = mz \/ X = u1"
			'(Lmpd (Lmpd bwv_under2a (sylc rec_ltS anl (La1i tu1))) (eord
				(exp (orld (sylc ordLtOne (Lsyl anl anl) (Lsyl bwv_under1 (iand (Lsyl anl anl) anr))))) (exp (orrd anr)))))
		(theorem F bwv_envIo ((M L X class) (bound f set)) #"bwv_env M L /\ (pNat X /\ paLT X u2) -> E. f w32_funcAt M X f wp1_ioSig"
			(let ((fn (λ (s) `(Lsyl ,(pth 'anr 'anl s) (Lsyl ,env-is (Lsyl anl anl))))) (cg `(Lsyl (!! bwv_funcEx f) (iand anr (iand ,same ,same)))))
				`(Lmpd (Lsyl bwv_under2 anr) (eord (exp (mpbird ,cg ,(fn 'anl))) (exp (mpbird ,cg ,(fn 'anr)))))))
		(theorem F bwv_envExit ((M L X class) (bound f set)) #"bwv_env M L /\ X = u2 -> E. f w32_funcAt M X f wp1_exitSig"
			`(mpbird (Lsyl (!! bwv_funcEx f) (iand anr (iand ,same ,same))) (Lsyl ,(pth 'anr 'anr) (Lsyl ,env-is anl))))

		# -- The instructions as functions of the checker see them

		(define opaque '(bw_push bw_pop bw_if nat_lt nat_cmp nat_pow2 natv pAdd bwd_ld bwd_st
			w32_localGet w32_localSet w32_const w32_call w32_returnCall w32_returnCallIndirect w32_binop w32_relop w32_unop w32_wrap w32_extendI32 w32_memoryGrow))
		(theorem F w32_localGetEq ((A B class)) "A = B -> w32_localGet A = w32_localGet B" 'congr_w32_localGet)
		(theorem F w32_localSetEq ((A B class)) "A = B -> w32_localSet A = w32_localSet B" 'congr_w32_localSet)
		(theorem F w32_callEq ((A B class)) "A = B -> w32_call A = w32_call B" 'congr_w32_call)
		(theorem F w32_constEq ((A B C D class)) "A = B -> C = D -> w32_const A C = w32_const B D" '(exp congr_w32_const))
		(define F (congr-lemmas F '((bwd_ld 3 #f) (bwd_st 3 #f))))
		(theorem F bwd_ldEq ((A B C D E G class)) "A = B -> C = D -> E = G -> bwd_ld A C E = bwd_ld B D G" '(exp (exp (Lsyl congr_bwd_ld (iand anll (iand anlr anr))))))
		(theorem F bwd_stEq ((A B C D E G class)) "A = B -> C = D -> E = G -> bwd_st A C E = bwd_st B D G" '(exp (exp (Lsyl congr_bwd_st (iand anll (iand anlr anr))))))
		(define nullary '(wAdd wSub wShl wShr wMul wDivu wRemu wEq wLtu wEqz32 wWrap wExtend wLoad wLoad8 wStore wStore8 wGrow))
		(define unary '(wGet wSet wConst wConst32 wLoad32 wStore32 wCall wTail wTailInd))
		(define two-sx '(sx_B0 (sx_B1 (sx_Z))))
		(generate F (λ (env mutation)
			(let ((eqn (λ (row) (apply equation (cons env (cons row opaque))))) (ctor (λ (n) (sym-cat "sx_" n))))
				(append
					(map (λ (n) (eqn (list (sym-cat "bwv_i" n) '() '() (list 'bwd_ins (list (ctor n)))))) nullary)
					(map (λ (n) (eqn (list (sym-cat "bwv_e" n) '(S) '() (list 'bw_effect (list (ctor n)) 'S)))) nullary)
					(map (λ (n) (eqn (list (sym-cat "bwv_i" n) '(A) '() (list 'bwd_ins (list (ctor n) 'A))))) unary)
					(map (λ (n) (eqn (list (sym-cat "bwv_e" n) '(A S) '() (list 'bw_effect (list (ctor n) 'A) 'S)))) (remove (λ (n) (eq? n 'wCall)) unary))
					(map (λ (c) (eqn (list (sym-cat "bwv_eCall" c) '(A S) `((wceq (nat_cmp A ,two-sx) (,(sym-cat "sx_" c)))) '(bw_effect (sx_wCall A) S)))) '("Lt" "Eq" "Gt"))))))

		(def F local bwv_insOk ((M L B S X class)) wff #"(bwv_env M L /\ sx_isWStack S) -> bwv_go M L B (bwd_ins X) S (bw_effect X S)")
		(theorem F bwv_insOkEq ((M L B S X Y class)) "X = Y -> (bwv_insOk M L B S X <-> bwv_insOk M L B S Y)"
			(let ((r `(sylc bw_effectEq Lid ,same)))
				`(imeq2d (aneqd (imeq2d (Lsyl congr_bwv_low ,r)) (imeqd (aneq2d (Lsyl congr_bwv_on ,r))
					(aneq2d ,(rw `((J . bwd_insEq) (T . (Lsyl congr_bwv_vs ,r))) '(bwv_step M L B J V T) #f)))))))
		# the instruction N of the shape SH with the effect EFF, a proof in the context env /\ stack
		(define (plain n sh eff) `(Lsyl bwv_goEq (iand (La1i (iani ,(sym-cat "bwv_i" n) ,(sym-cat "bwv_e" n))) (Lsyl bwv_goOf (iand (Lsyl ,sh anr) ,eff)))))
		(define (calc effect n u) `(La1i (ax_mp ,effect (bwv_effNum ,(stack-of n) ,(stack-of u)))))
		(define (bin op range) (calc `(bwv_numBin ,w64 ,op ,range (bwv_twoOf ,s64) bwv_one64) '(64 64) '(64)))
		(define (rel op range) (calc `(bwv_numRel ,w64 ,op ,range (bwv_twoOf ,s64) bwv_one32) '(64 64) '(32)))
		(define (mem rule n u offset) `(Lsyl (bwv_effMem ,(stack-of n) ,(stack-of u)) (Lsyl ,rule ,(if offset `(iand (Lsyl (!! bwv_envMem l h) ,(car offset)) ,(cdr offset)) '(Lsyl (!! bwv_envMem l h) anl)))))
		(define zero-offset '(anl . (La1i w32ex_bitsZero)))
		(define s-insOk (λ (x) (str "bwv_insOk M L B S " x)))
		(define acc8 `(iani ,w64 (orr (iani (! mEqId u40) (! mEqId u8)))))
		(define (acc1 w) `(iani ,w (orl (orl (orl (! mEqId u1))))))
		(define acc4 `(iani ,w32 (orl (orr (! mEqId u4)))))
		(theorem F bwv_goAdd ((M L B S class)) (s-insOk "sx_wAdd") (plain 'wAdd 'bwv_shBin (bin 'pZeroNat 'bwv_rAdd)))
		(theorem F bwv_goSub ((M L B S class)) (s-insOk "sx_wSub") (plain 'wSub 'bwv_shBin (bin 'tu1 'bwv_rSub)))
		(theorem F bwv_goShl ((M L B S class)) (s-insOk "sx_wShl") (plain 'wShl 'bwv_shBin (bin '(gd0 (pSuccNat tu4)) 'bwv_rShl)))
		(theorem F bwv_goShr ((M L B S class)) (s-insOk "sx_wShr") (plain 'wShr 'bwv_shBin (bin '(gd0 (gd0 (pSuccNat tu2))) 'bwv_rShr)))
		(theorem F bwv_goMul ((M L B S class)) (s-insOk "sx_wMul") (plain 'wMul 'bwv_shBin (bin 'tu2 'bwv_rMul)))
		(theorem F bwv_goDivu ((M L B S class)) (s-insOk "sx_wDivu") (plain 'wDivu 'bwv_shBin (bin 'tu4 'bwv_rDivu)))
		(theorem F bwv_goRemu ((M L B S class)) (s-insOk "sx_wRemu") (plain 'wRemu 'bwv_shBin (bin '(gd0 (pSuccNat tu2)) 'bwv_rRemu)))
		(theorem F bwv_goEqs ((M L B S class)) (s-insOk "sx_wEq") (plain 'wEq 'bwv_shCmp (rel 'pZeroNat 'bwv_rEq)))
		(theorem F bwv_goLtu ((M L B S class)) (s-insOk "sx_wLtu") (plain 'wLtu 'bwv_shCmp (rel '(pSuccNat tu2) 'bwv_rLtu)))
		(theorem F bwv_goEqz ((M L B S class)) (s-insOk "sx_wEqz32")
			(plain 'wEqz32 'bwv_sh32 (calc `(bwv_numEqz ,w32 pZeroNat (! mEqId mz) bwv_one32 bwv_one32) '(32) '(32))))
		(theorem F bwv_goWrap ((M L B S class)) (s-insOk "sx_wWrap") (plain 'wWrap 'bwv_shWrap (calc '(bwv_numWrap bwv_one64 bwv_one32) '(64) '(32))))
		(theorem F bwv_goExtend ((M L B S class)) (s-insOk "sx_wExtend") (plain 'wExtend 'bwv_shExtend (calc '(bwv_numExtend bwv_one32 bwv_one64) '(32) '(64))))
		(define (load w k align acc u) `(!! bwv_memLoad l h ,w ,k ,(aligned align) ,acc bwv_one32 ,u))
		(define (store w k align acc n) `(!! bwv_memStore l h ,w ,k ,(aligned align) ,acc ,n (! mEqId mz)))
		(define pair-eq '(ax_mp bwv_one32 bwv_consEq))
		(theorem F bwv_goLoad ((M L B S class)) (s-insOk "sx_wLoad") (plain 'wLoad 'bwv_shExtend (mem (load w64 'tu8 'bwv_l8 acc8 'bwv_one64) '(32) '(64) zero-offset)))
		(theorem F bwv_goLoad8 ((M L B S class)) (s-insOk "sx_wLoad8") (plain 'wLoad8 'bwv_shExtend (mem (load w64 'tu1 'bwv_l1 (acc1 w64) 'bwv_one64) '(32) '(64) zero-offset)))
		(theorem F bwv_goStore ((M L B S class)) (s-insOk "sx_wStore") (plain 'wStore 'bwv_shStore (mem (store w64 'tu8 'bwv_l8 acc8 pair-eq) '(64 32) '() zero-offset)))
		(theorem F bwv_goStore8 ((M L B S class)) (s-insOk "sx_wStore8") (plain 'wStore8 'bwv_shStore (mem (store w64 'tu1 'bwv_l1 (acc1 w64) pair-eq) '(64 32) '() zero-offset)))
		(theorem F bwv_goGrow ((M L B S class)) (s-insOk "sx_wGrow") (plain 'wGrow 'bwv_sh32 (mem '(!! bwv_memGrow l h bwv_one32 (! mEqId _)) '(32) '(32) #f)))

		# -- With an argument, in the context isNat A /\ (env /\ stack), and where the check C holds

		(define c-env (pth 'anl 'anr 'anl))
		(define c-nat (pth 'anl 'anl))
		(define a-nat `(Lsyl natvNat ,c-nat))
		(theorem F bwv_ltOf ((A C N class) (c "sx_isNat C") (v "natv C = N")) #"sx_isNat A /\ nat_lt A C = sx_True -> paLT (natv A) N"
			'(mpbid (La1i (ax_mp v ordLtCongR)) (mpbid (sylc sxa_ltV anl (La1i c)) anr)))
		(define (natv-of n) `(ax_mp tru ,(sxb-natv n)))
		(define (under n) `(Lsyl (bwv_ltOf ,(sxb-isnat n) ,(natv-of n)) (iand ,c-nat anr)))
		(theorem F bwv_less12 ((X class)) #"pNat X /\ paLT X u1000 -> paLT X u100000000" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_less31 ((X class)) #"pNat X /\ paLT X u80000000 -> paLT X u100000000" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_less2 ((X class)) #"pNat X /\ ~ paLT u2 X -> paLT X u100000000" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_notAbove ((X class)) #"pNat X /\ paLT X u2 -> ~ paLT u2 X" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_notMore ((X class)) "X = u2 -> ~ paLT u2 X" '(mpbird (noteqd ordLtCongR) (La1i (ordIrrefl tu2))))
		(theorem F bwv_pos64 () "paLT mz u40" (proof (by lia)))
		(theorem F bwv_fits12 ((X class)) #"pNat X /\ paLT X u1000 -> yb_bits u20 X" '(sylc w32ex_bits32 anl bwv_less12))
		(theorem F bwv_fits31 ((X class)) #"pNat X /\ paLT X u80000000 -> yb_bits u20 X" '(sylc w32ex_bits32 anl bwv_less31))
		(theorem F bwv_width64 () #"(pNat u40 /\ paLT mz u40) /\ ~ paLT u40 u40" '(iani (iani tu40 bwv_pos64) (ordIrrefl tu40)))
		(define (guarded n sh limit eff)
			`(exp (Lsyl bwv_goEq (iand (La1i (iani ,(sym-cat "bwv_i" n) ,(sym-cat "bwv_e" n)))
				(Lsyl bwv_goIf (iand (iand (sylc nat_ltTy anl (La1i ,limit)) (Lsyl ,sh (Lsyl anr anr))) (exp ,eff)))))))
		(define (local12 rule n u) `(Lsyl (bwv_effVar ,(stack-of n) ,(stack-of u)) (Lsyl ,rule (iand (Lsyl bwv_envLocal (iand ,c-env (iand ,a-nat ,(under 4096)))) (Lsyl bwv_fits12 (iand ,a-nat ,(under 4096)))))))
		(define s-arg (λ (n) (str "sx_isNat A -> bwv_insOk M L B S (sx_" n " A)")))
		(theorem F bwv_goGet ((M L B S A class)) (s-arg "wGet")
			(guarded 'wGet 'bwv_shPush64 (sxb-isnat 4096) (local12 `(bwv_varGet ,w64 (! mEqId mz) bwv_one64) '() '(64))))
		(theorem F bwv_goSet ((M L B S A class)) (s-arg "wSet")
			(guarded 'wSet 'bwv_shPop64 (sxb-isnat 4096) (local12 `(bwv_varSet ,w64 bwv_one64 (! mEqId mz)) '(64) '())))
		# xs_pwF K 2^K
		(define (power k)
			(if (= k 0) 'xs_pwZ
				(let ((v (expt 2 (- k 1))))
					`(mpbi (bitr (xs_pwFC0 ,(suc (- k 1))) (xs_pwFC1 ,(add v v))) (ax_mp ,(power (- k 1)) (ax_mp ,(nat v) sxa_pwS))))))
		(theorem F bwv_dbl64 () "a64_pow2 u40 = word_mod64" `(ax_mp ,(power 64) (ax_mp ,(nat (expt 2 64)) sxa_pwV)))
		(theorem F bwv_mod64 () "pow2 u40 = word_mod64"
			`(Teqtr (word_powAdd ,(lia-nat 2) ,(lia-nat 32) ,(lia-nat 32)) (Teqtr (Tmuleq1 w32ex_pow32) (Teqtr (Tmuleq2 w32ex_pow32) ,(lia-mul (expt 2 32) (expt 2 32))))))
		(theorem F bwv_pow64 () "natv (nat_pow2 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z)))))))) = pow2 u40"
			`(mEqTr (ax_mp ,(sxb-isnat 64) sxa_pow2V) (mEqTr (ax_mp ,(natv-of 64) sxa_pow2Cong) (mEqTr bwv_dbl64 (Teqcom bwv_mod64)))))
		(define pow64-nat `(ax_mp ,(sxb-isnat 64) nat_pow2Ty))
		(theorem F bwv_goConst ((M L B S A class)) (s-arg "wConst")
			(guarded 'wConst 'bwv_shPush64 pow64-nat
				`(Lsyl (bwv_effNum ,(stack-of '()) ,(stack-of '(64))) (Lsyl (bwv_numConst ,w64 (! mEqId mz) bwv_one64)
					(iand (La1i bwv_width64) (iand ,a-nat (Lsyl (bwv_ltOf ,pow64-nat bwv_pow64) (iand ,c-nat anr))))))))
		(theorem F bwv_goConst32 ((M L B S A class)) (s-arg "wConst32")
			(guarded 'wConst32 'bwv_shPush32 (sxb-isnat (expt 2 31))
				`(Lsyl (bwv_effNum ,(stack-of '()) ,(stack-of '(32))) (Lsyl (bwv_numConst ,w32 (! mEqId mz) bwv_one32)
					(Lsyl bwv_fits31 (iand ,a-nat ,(under (expt 2 31))))))))
		(define bits32 `(sylc w32ex_bits32 ,a-nat ,(under (expt 2 32))))
		(theorem F bwv_goLoad32 ((M L B S A class)) (s-arg "wLoad32")
			(guarded 'wLoad32 'bwv_sh32 (sxb-isnat (expt 2 32)) (mem (load w32 'tu4 'bwv_l4 acc4 'bwv_one32) '(32) '(32) (cons c-env bits32))))
		(theorem F bwv_goStore32 ((M L B S A class)) (s-arg "wStore32")
			(guarded 'wStore32 'bwv_shStore32 (sxb-isnat (expt 2 32)) (mem (store w32 'tu4 'bwv_l4 acc4 pair-eq) '(32 32) '() (cons c-env bits32))))

		(theorem F bwv_goTail ((M L B S A class)) (s-arg "wTail") '(a1i (a1i (ax_mp (iani (iani (! mEqId _) bwv_ewTail) bwv_goNo) bwv_goEq))))
		(theorem F bwv_goTailInd ((M L B S A class)) (s-arg "wTailInd") '(a1i (a1i (ax_mp (iani (iani (! mEqId _) bwv_ewTailInd) bwv_goNo) bwv_goEq))))
		(theorem F bwv_fits2 ((X class)) #"pNat X /\ ~ paLT u2 X -> yb_bits u20 X" '(sylc w32ex_bits32 anl bwv_less2))
		(define one32-set `(ws_seqSet (w32ex_oneSeq ,s32)))
		(define cmp2 `(sylc sxa_cmpT ,c-nat (La1i ,(sxb-isnat 2))))
		(theorem F bwv_goCall ((M L B S A class)) (s-arg "wCall")
			(let ((case (λ (c sh eff) `(exp (Lsyl bwv_goEq (iand (iand (La1i bwv_iwCall) (Lsyl ,(sym-cat "bwv_eCall" c) anr)) ,(if sh `(Lsyl bwv_goOf (iand (Lsyl ,sh ,(pth 'anl 'anr 'anr)) ,eff)) '(La1i bwv_goNo)))))))
					(below `(mpbid (La1i (ax_mp ,(natv-of 2) ordLtCongR)) (Lmpd anr (Lsyl ,(pth 'anl 'anl) ,cmp2))))
					(same2 `(mEqTrd (Lmpd anr (Lsyl ,(pth 'anl 'anr) ,cmp2)) (La1i ,(natv-of 2)))))
				`(exp (sxa_ord3 (sylc nat_cmpTy anl (La1i ,(sxb-isnat 2)))
					,(case "Lt" 'bwv_shCall `(Lsyl (bwv_effCall ,(stack-of '(32 32 32 32)) ,(stack-of '(32)))
						(Lsyl (!! bwv_callRule f (ws_seqSet hi_paramSeq) ,one32-set hi_ioOk ,params-eq ,one-eq)
							(iand (Lsyl (!! bwv_envIo f) (iand ,c-env (iand ,a-nat ,below))) (Lsyl bwv_fits2 (iand ,a-nat (Lsyl bwv_notAbove (iand ,a-nat ,below))))))))
					,(case "Eq" 'bwv_shPop32 `(Lsyl (bwv_effCall ,(stack-of '(32)) ,(stack-of '()))
						(Lsyl (!! bwv_callRule f ,one32-set (xSetN pZeroNat) hi_exitOk ,one-eq (Teqcom bwv_revNil))
							(iand (Lsyl (!! bwv_envExit f) (iand ,c-env ,same2)) (Lsyl bwv_fits2 (iand ,a-nat (Lsyl bwv_notMore ,same2)))))))
					,(case "Gt" #f #f)))))

		(define in-of '(!! sx_abI w v bwv_insOkEq))
		(define (nul n p) `(ax_mp ,p (ax_mp ,(sym-cat "sx_" n "_set") ,in-of)))
		(define (una n p) `(sylc ,in-of (Lsyl ,(sym-cat "sx_" n "_set") sx_indSet) ,p))
		(theorem F pub bwv_insGo ((M L B X S class)) #"(bwv_env M L /\ sx_isWStack S) /\ sx_isWIns X -> bwv_go M L B (bwd_ins X) S (bw_effect X S)"
			`(Lmpd anl (Lsyl (Lsyl (!! sx_abE w v bwv_insOkEq) (!! sx_isWInsInd a
				,(nul 'wAdd 'bwv_goAdd) ,(nul 'wSub 'bwv_goSub) ,(nul 'wShl 'bwv_goShl) ,(nul 'wShr 'bwv_goShr)
				,(nul 'wMul 'bwv_goMul) ,(nul 'wDivu 'bwv_goDivu) ,(nul 'wRemu 'bwv_goRemu) ,(nul 'wEq 'bwv_goEqs) ,(nul 'wLtu 'bwv_goLtu)
				,(nul 'wEqz32 'bwv_goEqz) ,(nul 'wWrap 'bwv_goWrap) ,(nul 'wExtend 'bwv_goExtend) ,(nul 'wLoad 'bwv_goLoad) ,(nul 'wLoad8 'bwv_goLoad8)
				,(nul 'wStore 'bwv_goStore) ,(nul 'wStore8 'bwv_goStore8) ,(nul 'wGrow 'bwv_goGrow)
				,(una 'wGet 'bwv_goGet) ,(una 'wSet 'bwv_goSet) ,(una 'wConst 'bwv_goConst) ,(una 'wConst32 'bwv_goConst32) ,(una 'wLoad32 'bwv_goLoad32)
				,(una 'wStore32 'bwv_goStore32) ,(una 'wCall 'bwv_goCall) ,(una 'wTail 'bwv_goTail) ,(una 'wTailInd 'bwv_goTailInd))) anr)))
))
