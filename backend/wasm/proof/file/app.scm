# The octets of instructions, lines and code before a list, and the equations of the functions that write them
(define-library (backend wasm proof file app)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(only (backend object proof eval) equation)
		(only (backend object proof tac) up at same)
		(only (backend amd64-baseline proof tac) by-list ih)
		(only (backend wasm proof file fit) str sym-of add-theorem plain with-arg by-cases mps set sized list-sized)
		(prefix (only (backend wasm proof file fit) F) backend/wasm/proof/file/fit:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/file/app"))
		(import-unit F backend/wasm/proof/file/fit:F)
		(define (nn k) `(La1i ,(sxb-isnat k)))
		(define (tr p . l) (fold (λ (p q) `(mEqTrd ,p ,q)) p l))

		# a writer whose law is LAW at X, over octets of type L that become others by P; RS says that what is appended is a set
		(define (over law eq rs x l p) `(mEqTrd (Lsyl ,law (iand ,x (iand ,l ,rs))) (sylc ,eq ,same ,p)))
		(define (cons-over rs k l p) (over 'bwa_cons 'sx_Cons_eq rs (nn k) l p))

		# -- Instructions: the octet, and the numbers after it, A the number of the instruction
		(define w32 '(bwa_32 bw_32Eq bw_32Ty))
		(define zero `(,w32 ,(nn 0)))
		(define writers
			`((wAdd #x7C) (wSub #x7D) (wShl #x86) (wShr #x88) (wMul #x7E) (wDivu #x80) (wRemu #x82) (wEq #x51) (wLtu #x54) (wEqz32 #x45)
				(wWrap #xA7) (wExtend #xAD)
				(wAnd #x83) (wOr #x84) (wXor #x85) (wSar #x87) (wLts #x53) (wDivs #x7F) (wRems #x81)
				(wShl32 #x74) (wShr32 #x76) (wSar32 #x75) (wLts32 #x48) (wDivs32 #x6D) (wRems32 #x6F) (wLoad #x29 ,zero ,zero) (wLoad8 #x31 ,zero ,zero)
				(wStore #x37 ,zero ,zero) (wStore8 #x3C ,zero ,zero) (wGrow #x40 ,zero) (wGet #x20 ((bwa_local bw_localEq bw_localTy) anl)) (wSet #x21 ((bwa_local bw_localEq bw_localTy) anl))
				(wConst #x42 ((bwa_64 bw_64Eq bw_64Ty) anl)) (wConst32 #x41 (,w32 anl)) (wLoad32 #x28 ,zero (,w32 anl)) (wStore32 #x36 ,zero (,w32 anl)) (wCall #x10 (,w32 anl))
				(wTail #x12 (,w32 anl)) (wTailInd #x13 (,w32 (sylc nat_addTy ,(nn 2) anl)) ,zero)))
		(define F
			(fold
				(λ (u r)
					(lets ((c (car r)) (arg? (assq c with-arg)) (t (if arg? (str "(sx_" c " A)") (str "sx_" c))) (l (if arg? '(Lsyl anl anr) 'anl)) (rs (if arg? '(Lsyl anr anr) 'anr))
							(eq `(La1i ,(sym-of "bwi_b_" c)))
							# the type of the octets, and the proof
							(in (foldr
								(λ (w in) (cons `(sylc ,(caddr (car w)) ,(cadr w) ,(car in)) (over (car (car w)) (cadr (car w)) rs (cadr w) (car in) (cdr in))))
								(cons l same) (cddr r)))
							(goal (str "sx_isList sxt_Nat L /\\ ws_isSet R -> list_append (bw_ins " t " L) R = bw_ins " t " (list_append L R)"))
							(p (tr `(sylc list_appendEq ,eq ,same) (cons-over rs (cadr r) (car in) (cdr in)) `(opsSym ,eq))))
						(add-theorem u (sym-of "bwa_i_" c) (if arg? '((A L R class)) '((L R class))) (if arg? (str "sx_isNat A -> " goal) goal) (if arg? `(exp ,p) p))))
				F writers))
		(theorem F bwa_insC ((X Y L R class))
			#"X = Y -> ((sx_isList sxt_Nat L /\ ws_isSet R -> list_append (bw_ins X L) R = bw_ins X (list_append L R)) <-> (sx_isList sxt_Nat L /\ ws_isSet R -> list_append (bw_ins Y L) R = bw_ins Y (list_append L R)))"
			`(imeqd (La1i Lbiid) (Teqeqd (sylc list_appendEq (sylc bw_insEq Lid ,same) ,same) (sylc bw_insEq Lid ,same))))
		(theorem F bwa_ins ((I L R class)) #"sx_isWIns I -> sx_isList sxt_Nat L /\ ws_isSet R -> list_append (bw_ins I L) R = bw_ins I (list_append L R)" (by-cases 'bwa_insC "bwa_i_"))

		# -- The equations
		(define five '(sx_B1 (sx_B0 (sx_B1 (sx_Z)))))
		(define eleven '(sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_Z))))))
		(generate F (λ (env mutation)
			(let ((eq (λ (name vars f ctor extra)
						(equation env (list name vars `(,@(map (λ (x) (list 'ws_isSet x)) (append (cdr ctor) '(E R))) (sx_sized ,ctor) ,@extra) (list f ctor 'E 'R)) 'bw_ins (if (eq? f 'bw_lines) 'bw_code 'bw_lines) 'list_append))))
				(list (eq 'bwa_lnNil '(E R) 'bw_lines '(sx_Nil) '()) (eq 'bwa_lnCons '(I L E R) 'bw_lines '(sx_Cons I L) '())
					(eq 'bwa_cEnd '(E R) 'bw_code '(sx_wEnd) '()) (eq 'bwa_cThen '(I K E R) 'bw_code '(sx_wThen I K) '()) (eq 'bwa_cIf '(U V K E R) 'bw_code '(sx_wIf U V K) '())
					(eq 'bwa_cFork '(U V E R P Q) 'bw_code '(sx_wFork U V) `((wceq (bw_code U ,five (sx_Nil)) P) (wceq (bw_code V ,eleven (sx_Cons E R)) Q)))))))
		(define e '(Lsyl sx_indSet (Lsyl anl anr)))
		(define r '(Lsyl anr anr))
		(theorem F bwa_nilIs ((E R class)) #"sx_isNat E /\ ws_isSet R -> bw_lines sx_Nil E R = sx_Cons E R"
			(mps 'bwa_lnNil (set 'anl) 'anr `(La1i (ax_mp sx_isList_Nil ,list-sized))))
		(theorem F bwa_consIs ((I L E R class)) #"(sx_isWIns I /\ sx_isList sxt_WIns L) /\ (sx_isNat E /\ ws_isSet R) -> bw_lines (sx_Cons I L) E R = bw_ins I (bw_lines L E R)"
			(mps 'bwa_lnCons (set '(Lsyl anl anl)) (set '(Lsyl anr anl)) e r `(Lsyl ,list-sized (sylc sx_isList_Cons (Lsyl sx_isWIns_el (Lsyl anl anl)) (Lsyl anr anl)))))
		(theorem F bwa_endIs ((E R class)) #"sx_isNat E /\ ws_isSet R -> bw_code sx_wEnd E R = sx_Cons E R" (mps 'bwa_cEnd (set 'anl) 'anr (sized '(La1i sx_isWCode_wEnd))))
		(theorem F bwa_thenIs ((I K E R class)) #"(sx_isWIns I /\ sx_isWCode K) /\ (sx_isNat E /\ ws_isSet R) -> bw_code (sx_wThen I K) E R = bw_ins I (bw_code K E R)"
			(mps 'bwa_cThen (set '(Lsyl anl anl)) (set '(Lsyl anr anl)) e r (sized '(Lsyl (imp sx_isWCode_wThen) anl))))
		(define lines-ty '((u . (Lsyl anl (Lsyl anl anl))) (v . (Lsyl anr (Lsyl anl anl))) (k . (Lsyl anr anl))))
		(define (part x) (cdr (assq x lines-ty)))
		(theorem F bwa_ifIs ((U V K E R class))
			#"((sx_isList sxt_WIns U /\ sx_isList sxt_WIns V) /\ sx_isWCode K) /\ (sx_isNat E /\ ws_isSet R) -> bw_code (sx_wIf U V K) E R = sx_Cons (sx_B0 (sx_B0 (sx_B1 sx_Z))) (sx_Cons (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))) (bw_lines U (sx_B1 (sx_B0 (sx_B1 sx_Z))) (bw_lines V (sx_B1 (sx_B1 (sx_B0 (sx_B1 sx_Z)))) (bw_code K E R))))"
			(mps 'bwa_cIf (set (part 'u)) (set (part 'v)) (set (part 'k)) e r (sized `(sxn_syl3 sx_isWCode_wIf ,(part 'u) ,(part 'v) ,(part 'k)))))
		(theorem F bwa_forkRaw ((U V E R class))
			#"(sx_isWCode U /\ sx_isWCode V) /\ (sx_isNat E /\ ws_isSet R) -> bw_code (sx_wFork U V) E R = sx_Cons (sx_B0 (sx_B0 (sx_B1 sx_Z))) (sx_Cons (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))) (list_append (bw_code U (sx_B1 (sx_B0 (sx_B1 sx_Z))) sx_Nil) (bw_code V (sx_B1 (sx_B1 (sx_B0 (sx_B1 sx_Z)))) (sx_Cons E R))))"
			(mps 'bwa_cFork (set '(Lsyl anl anl)) (set '(Lsyl anr anl)) e r (sized '(Lsyl (imp sx_isWCode_wFork) anl)) same same))

		# -- Lines and code
		(theorem F bwa_linesC ((X Y E L R class)) #"X = Y -> (list_append (bw_lines X E L) R = bw_lines X E (list_append L R) <-> list_append (bw_lines Y E L) R = bw_lines Y E (list_append L R))"
			`(Teqeqd (sylc list_appendEq (sxn_syl3 bw_linesEq Lid ,same ,same) ,same) (sxn_syl3 bw_linesEq Lid ,same ,same)))
		(define app-set `(sylc list_appendSet (Lsyl sx_indSet (Lsyl anr anl)) anr))
		(theorem F bwa_lines ((X E L R class)) #"(sx_isNat E /\ sx_isList sxt_Nat L) /\ ws_isSet R -> sx_isList sxt_WIns X -> list_append (bw_lines X E L) R = bw_lines X E (list_append L R)"
			(lets ((g (up 3)) (i `(Lsyl sx_isWIns_elE (Lsyl sx_elOf ,(at 3 1)))) (types `(iand ,i ,(at 3 2))) (nat `(Lsyl (Lsyl anl anl) ,g)) (l `(Lsyl (Lsyl anr anl) ,g)) (rs `(Lsyl anr ,g)))
				(by-list 'bwa_linesC
					(tr `(sylc list_appendEq (Lsyl bwa_nilIs (iand (Lsyl anl anl) (Lsyl sx_indSet (Lsyl anr anl)))) ,same)
						'(Lsyl bwa_cons (iand (Lsyl anl anl) (iand (Lsyl anr anl) anr))) `(opsSym (Lsyl bwa_nilIs (iand (Lsyl anl anl) ,app-set))))
					(tr `(sylc list_appendEq (Lsyl bwa_consIs (iand ,types (iand ,nat (Lsyl sx_indSet ,l)))) ,same)
						`(Lmpd (iand (sxn_syl3 bw_linesTy ,(at 3 2) ,nat ,l) ,rs) (Lsyl bwa_ins ,i))
						`(sylc bw_insEq ,same ,(ih 'bwa_linesC 3))
						`(opsSym (Lsyl bwa_consIs (iand ,types (iand ,nat (Lsyl ,app-set ,g)))))))))
		(def F local bwa_codeOk ((C R class) (dummy e l set)) wff #"A. e A. l ((sx_isNat e /\ sx_isList sxt_Nat l) /\ ws_isSet R -> list_append (bw_code C e l) R = bw_code C e (list_append l R))")
		(theorem F bwa_codeIs ((C R class) (bound e l set)) #"bwa_codeOk C R <-> A. e A. l ((sx_isNat e /\ sx_isList sxt_Nat l) /\ ws_isSet R -> list_append (bw_code C e l) R = bw_code C e (list_append l R))" 'biid)
		(theorem F bwa_codeG ((C D E F L M R class))
			#"C = D /\ (E = F /\ L = M) -> (((sx_isNat E /\ sx_isList sxt_Nat L) /\ ws_isSet R -> list_append (bw_code C E L) R = bw_code C E (list_append L R)) <-> ((sx_isNat F /\ sx_isList sxt_Nat M) /\ ws_isSet R -> list_append (bw_code D F M) R = bw_code D F (list_append M R)))"
			(lets ((c 'anl) (e '(Lsyl anl anr)) (l '(Lsyl anr anr)))
				`(imeqd (aneqd (aneqd (Lsyl sx_indCong ,e) (Lsyl sx_indCong ,l)) (La1i Lbiid))
					(Teqeqd (sylc list_appendEq (sxn_syl3 bw_codeEq ,c ,e ,l) ,same) (sxn_syl3 bw_codeEq ,c ,e (sylc list_appendEq ,l ,same))))))
		(theorem F bwa_codeC ((X Y R class)) #"X = Y -> (bwa_codeOk X R <-> bwa_codeOk Y R)"
			`(bitr4g (!! bwa_codeIs e l) (!! bwa_codeIs e l) (!! aleqd e (!! aleqd l (Lsyl bwa_codeG (iand Lid (iand ,same ,same)))))))
		(theorem F bwa_codeAt ((C E L R class)) #"bwa_codeOk C R /\ ((sx_isNat E /\ sx_isList sxt_Nat L) /\ ws_isSet R) -> list_append (bw_code C E L) R = bw_code C E (list_append L R)"
			`(Lmpd anr (sylc (!! bwk_spec l (Lsyl bwa_codeG (iand ,same (iand ,same Lid)))) (Lsyl sx_indSet (Lsyl (Lsyl anr anl) anr))
				(sylc (!! bwk_spec e (!! aleqd l (Lsyl bwa_codeG (iand ,same (iand Lid ,same))))) (Lsyl sx_indSet (Lsyl (Lsyl anl anl) anr)) (Lsyl (bi1i (!! bwa_codeIs e l)) anl)))))
		# each form, at E and L, from bwa_codeOk of the codes in it: in the context (types /\ hypotheses) /\ ((E /\ L) /\ R)
		(define es '(Lsyl (Lsyl anl anl) anr))
		(define ls '(Lsyl (Lsyl anr anl) anr))
		(define rs '(Lsyl anr anr))
		(define tys '(Lsyl anl anl))
		(define (sides is) (lets ((e-r (λ (s) `(Lsyl ,is (iand ,tys (iand ,es ,s)))))) (cons `(sylc list_appendEq ,(e-r `(Lsyl sx_indSet ,ls)) ,same) `(opsSym ,(e-r `(sylc list_appendSet (Lsyl sx_indSet ,ls) ,rs))))))
		(define (code-ty c e l) `(sxn_syl3 bw_codeTy ,c ,e ,l))
		(define (lines-over x k l p) `(mEqTrd (Lmpd ,x (Lsyl bwa_lines (iand (iand ,(nn k) ,l) ,rs))) (sxn_syl3 bw_linesEq ,same ,same ,p)))
		(theorem F bwa_atEnd ((E L R class)) #"(sx_isNat E /\ sx_isList sxt_Nat L) /\ ws_isSet R -> list_append (bw_code sx_wEnd E L) R = bw_code sx_wEnd E (list_append L R)"
			(tr `(sylc list_appendEq (Lsyl bwa_endIs (iand (Lsyl anl anl) (Lsyl sx_indSet (Lsyl anr anl)))) ,same)
				'(Lsyl bwa_cons (iand (Lsyl anl anl) (iand (Lsyl anr anl) anr))) `(opsSym (Lsyl bwa_endIs (iand (Lsyl anl anl) ,app-set)))))
		(theorem F bwa_atThen ((I K E L R class)) #"((sx_isWIns I /\ sx_isWCode K) /\ bwa_codeOk K R) /\ ((sx_isNat E /\ sx_isList sxt_Nat L) /\ ws_isSet R) -> list_append (bw_code (sx_wThen I K) E L) R = bw_code (sx_wThen I K) E (list_append L R)"
			(lets ((s (sides 'bwa_thenIs)) (ty (code-ty `(Lsyl anr ,tys) es ls)))
				(tr (car s) `(Lmpd (iand ,ty ,rs) (Lsyl bwa_ins (Lsyl anl ,tys))) `(sylc bw_insEq ,same (Lsyl bwa_codeAt (iand (Lsyl anr anl) anr))) (cdr s))))
		(theorem F bwa_atIf ((U V K E L R class))
			#"(((sx_isList sxt_WIns U /\ sx_isList sxt_WIns V) /\ sx_isWCode K) /\ bwa_codeOk K R) /\ ((sx_isNat E /\ sx_isList sxt_Nat L) /\ ws_isSet R) -> list_append (bw_code (sx_wIf U V K) E L) R = bw_code (sx_wIf U V K) E (list_append L R)"
			(lets ((s (sides 'bwa_ifIs)) (u `(Lsyl (Lsyl anl anl) ,tys)) (v `(Lsyl (Lsyl anr anl) ,tys)) (k (code-ty `(Lsyl anr ,tys) es ls)) (l2 `(sxn_syl3 bw_linesTy ,v ,(nn 11) ,k))
					(l1 `(sxn_syl3 bw_linesTy ,u ,(nn 5) ,l2)) (c `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,(nn 64)) ,l1)))
				(tr (car s) (cons-over rs 4 c (cons-over rs 64 l1 (lines-over u 5 l2 (lines-over v 11 k '(Lsyl bwa_codeAt (iand (Lsyl anr anl) anr)))))) (cdr s))))
		(theorem F bwa_atFork ((U V E L R class))
			#"((sx_isWCode U /\ sx_isWCode V) /\ bwa_codeOk V R) /\ ((sx_isNat E /\ sx_isList sxt_Nat L) /\ ws_isSet R) -> list_append (bw_code (sx_wFork U V) E L) R = bw_code (sx_wFork U V) E (list_append L R)"
			(lets ((s (sides 'bwa_forkRaw)) (el `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,es) ,ls)) (p (code-ty `(Lsyl anl ,tys) (nn 5) '(La1i sx_isList_Nil))) (q (code-ty `(Lsyl anr ,tys) (nn 11) el))
					(pq `(sxn_syl3 list_appendTy ,p ,q (La1i sxt_NatSized))) (c `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,(nn 64)) ,pq)))
				(tr (car s)
					(cons-over rs 4 c (cons-over rs 64 pq (tr `(sxn_syl3 abs_appAss ,p ,q ,rs) `(sylc list_appendEq ,same
						,(tr `(Lsyl bwa_codeAt (iand (Lsyl anr anl) (iand (iand ,(nn 11) ,el) ,rs))) `(sxn_syl3 bw_codeEq ,same ,same (Lsyl bwa_cons (iand ,es (iand ,ls ,rs)))))))))
					(cdr s))))
		(theorem F bwa_codeAll ((C R class)) #"sx_isWCode C -> bwa_codeOk C R"
			(lets ((abI '(!! sx_abI w u bwa_codeC)) (hyp (λ (p) `(Lsyl (!! sx_abE w u bwa_codeC) (Lsyl sx_elOf ,p))))
					(all (λ (th ctx) `(Lsyl (bi2i (!! bwa_codeIs e l)) (!! iald e (!! iald l (exp (Lsyl ,th ,(if ctx `(iand (Lsyl ,ctx anl) anr) 'anr))))))))
					(sets (λ (n s) `(La1i ,(fold (λ (p _) `(ax_mp ws_setSet ,p)) s (iota 0 1 n))))))
				`(Lsyl (!! sx_abE w u bwa_codeC) (!! sx_isWCodeInd a b c
					(ax_mp (ax_mp tru ,(all 'bwa_atEnd #f)) (ax_mp sx_wEnd_set ,abI))
					(exp (exp (sylc ,abI ,(sets 2 'sx_wThen_set) ,(all 'bwa_atThen `(iand anl ,(hyp 'anr))))))
					(exp (exp (exp (sylc ,abI ,(sets 3 'sx_wIf_set) ,(all 'bwa_atIf `(iand anl ,(hyp 'anr)))))))
					(exp (exp (exp (sylc ,abI ,(sets 2 'sx_wFork_set) ,(all 'bwa_atFork `(iand (iand ,(up 3) ,(at 3 2)) ,(hyp 'anr)))))))))))
		(theorem F pub bwa_code ((C E L R class)) #"sx_isWCode C /\ ((sx_isNat E /\ sx_isList sxt_Nat L) /\ ws_isSet R) -> list_append (bw_code C E L) R = bw_code C E (list_append L R)"
			'(Lsyl bwa_codeAt (iand (Lsyl bwa_codeAll anl) anr)))
		(theorem F bwa_forkIs ((U V E R class))
			#"(sx_isWCode U /\ sx_isWCode V) /\ (sx_isNat E /\ ws_isSet R) -> bw_code (sx_wFork U V) E R = sx_Cons (sx_B0 (sx_B0 (sx_B1 sx_Z))) (sx_Cons (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))) (bw_code U (sx_B1 (sx_B0 (sx_B1 sx_Z))) (bw_code V (sx_B1 (sx_B1 (sx_B0 (sx_B1 sx_Z)))) (sx_Cons E R))))"
			(let ((x `(sxn_syl3 bw_codeSet (Lsyl sx_indSet (Lsyl anr anl)) (Lsyl sx_indSet ,(nn 11)) (sylc sx_Cons_set ,e ,r))))
				(tr 'bwa_forkRaw `(Lsyl bwa_consEq (Lsyl bwa_consEq
					,(tr `(Lsyl bwa_code (iand (Lsyl anl anl) (iand (iand ,(nn 5) (La1i sx_isList_Nil)) ,x))) `(sxn_syl3 bw_codeEq ,same ,same (Lsyl abs_appNilT ,x))))))))))
