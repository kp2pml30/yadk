# The backend's code and layout as equations that a run of the SX evaluator takes in place of the exported ones: code is
# made ahead of what follows it, so nothing is appended, and its length is a sum, without the code
(define-library (bootstrap sx-compiler fast code)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (backend amd64-bootstrap proof sx gind) refl h exps set-of no-t nat-len code-ty)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:)
		(prefix (only (backend amd64-bootstrap proof sx cat) F) backend/amd64-bootstrap/proof/sx/cat:)
		(prefix (only (backend amd64-bootstrap proof sx hlen) F) backend/amd64-bootstrap/proof/sx/hlen:)
		(prefix (only (backend amd64-bootstrap proof sx lay) F) backend/amd64-bootstrap/proof/sx/lay:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/fast/code"))
		(import-unit F logic/nat/peano/logic/cong:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/cat:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/hlen:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/lay:F)
		(def F sxf_code ((T L R class)) class #"list_append (ab_code T L) R")
		(def F sxf_size ((T class)) class #"list_len (ab_code T sx_noLabel)")
		(def F sxf_len ((I class)) class #"list_len (ab_puts I sx_noLabel sx_Nil)")
		(def F sxf_go ((B class)) class
			#"sx_Cons (sx_iRaw (sx_Cons (sx_B0 (sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B1 (sx_B1 sx_Z))))))) sx_Nil)) (sx_Cons (sx_iLab B) (ab_ret sx_Nil))")
		(define nil-t '(La1i sx_isList_Nil))
		(define nil-s '(La1i sx_Nil_set))
		(define (raw-t a) `(Lsyl sx_isIns_el (Lsyl sx_isIns_iRaw ,a)))
		(define (lits ns) (if (null? ns) nil-t `(sylc sx_isList_Cons (La1i (ax_mp ,(sxb-isnat (car ns)) sx_isNat_el)) ,(lits (cdr ns)))))
		(define (cons-t e l) `(sylc sx_isList_Cons ,e ,l))
		(define ret-t (cons-t (raw-t (lits '(195))) nil-t))
		(define (go-t b) (cons-t (raw-t (lits '(104))) (cons-t `(Lsyl sx_isIns_el (Lsyl sx_isIns_iLab ,b)) ret-t)))
		(define (puts-t i l r) (mp* 'ab_putsTy i l r))
		(define (app-s a b) `(sylc list_appendSet ,a ,b))
		(theorem F pub sxf_codeEq ((T L R T1 L1 R1 class)) #"T = T1 -> L = L1 -> R = R1 -> sxf_code T L R = sxf_code T1 L1 R1"
			(exps 3 `(sylc list_appendEq (sylc ab_codeEq ,(h 1 3) ,(h 2 3)) ,(h 3 3))))
		(theorem F pub sxf_codeSet ((T L R class)) #"sx_isBTerm T -> sx_isLabels L -> ws_isSet R -> ws_isSet (sxf_code T L R)"
			(exps 3 (app-s (set-of (code-ty (h 1 3) (h 2 3))) (h 3 3))))
		(theorem F pub sxf_sizeTy ((T class)) #"sx_isBTerm T -> sx_isNat (sxf_size T)" (nat-len (code-ty 'Lid no-t)))
		(theorem F pub sxf_putsSet((I L R class)) #"sx_isList sxt_Ins I -> sx_isLabels L -> ws_isSet R -> ws_isSet (ab_puts I L R)"
			(exps 3 (mp* 'ab_putsSet (set-of (h 1 3)) (set-of (h 2 3)) (h 3 3))))
		(theorem F pub sxf_goTy ((B class)) #"sx_isNat B -> sx_isList sxt_Ins (sxf_go B)" (go-t 'Lid))

		# --`ab_puts` by the first instruction
		(define (step ty l s) (mp* 'abs_putsStep `(Lsyl (ax_mp sxt_InsSized sx_isListSized) ,ty) (set-of ty) (set-of l) s))
		(define (ne a b) `(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne a b))))
		(define nil-if '(Lsyl ws_ifT (La1i sx_headNode)))
		(theorem F pub sxf_pNil ((L S class)) #"sx_isLabels L -> ws_isSet S -> ab_puts sx_Nil L S = S" (exps 2 
			(tr (mp* 'abs_putsStep '(La1i (ax_mp sx_isList_Nil (ax_mp sxt_InsSized sx_isListSized))) nil-s (set-of (h 1 2)) (h 2 2)) nil-if)))
		(define (p-cons i-t enc)
			(exps 4 (tr (step (cons-t `(Lsyl sx_isIns_el ,i-t) (h 2 4)) (h 3 4) (h 4 4)) `(Lsyl ws_ifF ,(ne 'Cons 'Nil))
				`(sxn_syl3 ab_encEq (La1i sx_arg1Node) ,refl (sxn_syl3 ab_putsEq (La1i sx_arg2Node) ,refl ,refl)) enc)))
		(theorem F pub sxf_pRaw ((A J L S class))
			#"sx_isList sxt_Nat A -> sx_isList sxt_Ins J -> sx_isLabels L -> ws_isSet S -> ab_puts (sx_Cons (sx_iRaw A) J) L S = list_append A (ab_puts J L S)"
			(p-cons `(Lsyl sx_isIns_iRaw ,(h 1 4)) (tr '(La1i (ax_mp sx_headNode ws_ifT)) `(sylc list_appendEq (La1i sx_arg1Node) ,refl))))
		(theorem F pub sxf_pQuad ((A J L S class))
			#"sx_isNat A -> sx_isList sxt_Ins J -> sx_isLabels L -> ws_isSet S -> ab_puts (sx_Cons (sx_iQuad A) J) L S = ab_quad_put (ab_quad A) (ab_puts J L S)"
			(p-cons `(Lsyl sx_isIns_iQuad ,(h 1 4))
				(tr `(Lsyl ws_ifF ,(ne 'iQuad 'iRaw)) '(La1i (ax_mp sx_headNode ws_ifT)) `(sylc ab_quad_putEq (Lsyl ab_quadEq (La1i sx_arg1Node)) ,refl))))
		(theorem F pub sxf_pLab ((A J L S class))
			#"sx_isNat A -> sx_isList sxt_Ins J -> sx_isLabels L -> ws_isSet S -> ab_puts (sx_Cons (sx_iLab A) J) L S = ab_quad_put (ab_quad_at L A) (ab_puts J L S)"
			(p-cons `(Lsyl sx_isIns_iLab ,(h 1 4))
				(tr `(Lsyl ws_ifF ,(ne 'iLab 'iRaw)) `(Lsyl ws_ifF ,(ne 'iLab 'iQuad)) `(sylc ab_quad_putEq (sylc ab_quad_atEq ,refl (La1i sx_arg1Node)) ,refl))))
		(theorem F pub sxf_quadPut ((A B C D S class)) #"ab_quad_put (sx_quad A B C D) S = sx_Cons A (sx_Cons B (sx_Cons C (sx_Cons D S)))"
			(let ((c (λ (n t) `(ax_mp ,t (ax_mp ,n sx_Cons_eq))))) (c 'sx_arg1Node (c 'sx_arg2Node (c 'sx_arg3Node (c 'sx_arg4Node 'mEqId))))))
		(theorem F pub sxf_app ((A B S class)) #"sx_isNat A -> sx_isList sxt_Nat B -> ws_isSet S -> list_append (sx_Cons A B) S = sx_Cons A (list_append B S)"
			(lets ((a (h 1 3)) (b (h 2 3)))
				(exps 3 `(Lsyl abs_appCons (iand (Lsyl (ax_mp sxt_NatSized sx_isListSized) ,(cons-t `(Lsyl sx_isNat_el ,a) b)) (iand ,(set-of a) (iand ,(set-of b) ,(h 3 3))))))))

		# --The code of a body
		(theorem F local sxf_cat ((I L C R class))
			#"sx_isList sxt_Ins I -> sx_isLabels L -> sx_isList sxt_Nat C -> ws_isSet R -> list_append (ab_puts I L C) R = ab_puts I L (list_append C R)"
			(lets ((i (h 1 4)) (l (h 2 4)) (c (h 3 4)) (r (h 4 4)))
				(exps 4 (tr `(sylc list_appendEq ,(mp* 'abs_putsApp i l (set-of c)) ,refl) (mp* 'abs_appAss (puts-t i l nil-t) c r)
					(sym (mp* 'abs_putsApp i l (app-s (set-of c) r)))))))
		(define (op-t x f) `(sylc ab_opTy ,x ,f))
		(theorem F pub sxf_codeLet ((X F K L R class))
			#"sx_isNat X -> sx_isBOp F -> sx_isBTerm K -> sx_isLabels L -> ws_isSet R -> sxf_code (sx_bLet X F K) L R = ab_puts (ab_op X F) L (sxf_code K L R)"
			(lets ((x (h 1 5)) (f (h 2 5)) (k (h 3 5)) (l (h 4 5)))
				(exps 5 (tr `(sylc list_appendEq (sylc abs_codeLet ,(mp* 'sx_isBTerm_bLet x f k) ,l) ,refl) (mp* 'sxf_cat (op-t x f) l (code-ty k l) (h 5 5))))))
		(theorem F pub sxf_codeDo ((F K L R class))
			#"sx_isBOp F -> sx_isBTerm K -> sx_isLabels L -> ws_isSet R -> sxf_code (sx_bDo F K) L R = ab_puts (ab_op sx_Z F) L (sxf_code K L R)"
			(lets ((f (h 1 4)) (k (h 2 4)) (l (h 3 4)))
				(exps 4 (tr `(sylc list_appendEq (sylc abs_codeDo ,(mp* 'sx_isBTerm_bDo f k) ,l) ,refl) (mp* 'sxf_cat (op-t '(La1i sx_isNat_Z) f) l (code-ty k l) (h 4 4))))))
		(define (branch-t c u l) `(sylc ab_branchTy ,c ,(nat-len (code-ty u l))))
		(define (codes-t u v l) `(sxn_syl3 list_appendTy ,(code-ty u l) ,(code-ty v l) (La1i sxt_NatSized)))
		(theorem F pub sxf_codeBranch ((C U V L R class))
			#"sx_isNat C -> sx_isBTerm U -> sx_isBTerm V -> sx_isLabels L -> ws_isSet R -> sxf_code (sx_bBranch C U V) L R = ab_puts (ab_branch C (sxf_size U)) L (sxf_code U L (sxf_code V L R))"
			(lets ((c (h 1 5)) (u (h 2 5)) (v (h 3 5)) (l (h 4 5)) (r (h 5 5)))
				(exps 5 (tr `(sylc list_appendEq (sylc abs_codeBranch ,(mp* 'sx_isBTerm_bBranch c u v) ,l) ,refl)
					(mp* 'sxf_cat (branch-t c u l) l (codes-t u v l) r)
					`(sxn_syl3 ab_putsEq (sylc ab_branchEq ,refl ,(mp* 'abs_codeLen u l no-t)) ,refl ,(mp* 'abs_appAss (code-ty u l) (code-ty v l) r))))))
		# an end has nothing after it
		(define (end n t th e l r)
			(exps n (tr `(sylc list_appendEq (sylc ,th ,t ,l) ,refl) (mp* 'sxf_cat `(Lsyl ab_endTy ,t) l nil-t r)
				`(sxn_syl3 ab_putsEq ,e ,refl (Lsyl abs_appNilT ,r)))))
		(theorem F pub sxf_codeJump ((B A L R class))
			#"sx_isNat B -> sx_isList sxt_Nat A -> sx_isLabels L -> ws_isSet R -> sxf_code (sx_bJump B A) L R = ab_puts (ab_moves A (sx_B1 sx_Z) (sxf_go B)) L R"
			(end 4 (mp* 'sx_isBTerm_bJump (h 1 4) (h 2 4)) 'abs_codeJump '(La1i abs_selJump) (h 3 4) (h 4 4)))
		(theorem F pub sxf_codeJumpInd ((V A L R class))
			#"sx_isNat V -> sx_isList sxt_Nat A -> sx_isLabels L -> ws_isSet R -> sxf_code (sx_bJumpInd V A) L R = ab_puts (ab_push V (ab_moves A (sx_B1 sx_Z) (ab_ret sx_Nil))) L R"
			(end 4 (mp* 'sx_isBTerm_bJumpInd (h 1 4) (h 2 4)) 'abs_codeJumpInd '(La1i abs_selJumpInd) (h 3 4) (h 4 4)))
		(theorem F pub sxf_codeExit ((C L R class))
			#"sx_isNat C -> sx_isLabels L -> ws_isSet R -> sxf_code (sx_bExit C) L R = ab_puts (ab_end (sx_bExit C)) L R"
			(end 3 `(Lsyl sx_isBTerm_bExit ,(h 1 3)) 'abs_codeExit refl (h 2 3) (h 3 3)))

		# --Its length: that of its first instructions, by a proof that these with the octets C after them are the code
		(theorem F local sxf_lenCat ((I C class))
			#"sx_isList sxt_Ins I -> sx_isList sxt_Nat C -> list_len (ab_puts I sx_noLabel C) = nat_add (sxf_len I) (list_len C)"
			(lets ((i (h 1 2)) (c (h 2 2)) (p (puts-t i no-t nil-t)))
				(exps 2 (mp* 'natvInj (nat-len (puts-t i no-t c)) `(sylc nat_addTy ,(nat-len p) ,(nat-len c))
					(tr `(Lsyl natvEq (Lsyl list_lenEq ,(mp* 'abs_putsApp i no-t (set-of c)))) `(sylc abs_lenAppV ,p ,c)
						(sym `(sylc sxa_addV ,(nat-len p) ,(nat-len c))))))))
		(theorem F pub sxf_sizeLet ((X F K class))
			#"sx_isNat X -> sx_isBOp F -> sx_isBTerm K -> sxf_size (sx_bLet X F K) = nat_add (sxf_len (ab_op X F)) (sxf_size K)"
			(lets ((x (h 1 3)) (f (h 2 3)) (k (h 3 3)))
				(exps 3 (tr `(Lsyl list_lenEq (sylc abs_codeLet ,(mp* 'sx_isBTerm_bLet x f k) ,no-t)) `(sylc sxf_lenCat ,(op-t x f) ,(code-ty k no-t))))))
		(theorem F pub sxf_sizeDo ((F K class))
			#"sx_isBOp F -> sx_isBTerm K -> sxf_size (sx_bDo F K) = nat_add (sxf_len (ab_op sx_Z F)) (sxf_size K)"
			(lets ((f (h 1 2)) (k (h 2 2)))
				(exps 2 (tr `(Lsyl list_lenEq (sylc abs_codeDo ,(mp* 'sx_isBTerm_bDo f k) ,no-t)) `(sylc sxf_lenCat ,(op-t '(La1i sx_isNat_Z) f) ,(code-ty k no-t))))))
		(theorem F pub sxf_sizeBranch ((C U V class))
			#"sx_isNat C -> sx_isBTerm U -> sx_isBTerm V -> sxf_size (sx_bBranch C U V) = nat_add (sx_B0 (sx_B1 (sx_B1 (sx_B1 sx_Z)))) (nat_add (sxf_size U) (sxf_size V))"
			(lets ((c (h 1 3)) (u (h 2 3)) (v (h 3 3)) (cu (code-ty u no-t)) (cv (code-ty v no-t)))
				(exps 3 (tr `(Lsyl list_lenEq (sylc abs_codeBranch ,(mp* 'sx_isBTerm_bBranch c u v) ,no-t))
					`(sylc sxf_lenCat ,(branch-t c u no-t) ,(codes-t u v no-t))
					`(sylc nat_addEq ,(mp* 'abs_brLen c (nat-len cu) no-t)
						,(mp* 'natvInj (nat-len (codes-t u v no-t)) `(sylc nat_addTy ,(nat-len cu) ,(nat-len cv))
							(tr `(sylc abs_lenAppV ,cu ,cv) (sym `(sylc sxa_addV ,(nat-len cu) ,(nat-len cv))))))))))
		# 12 octets for each argument of a jump
		(define one-t `(La1i ,(sxb-isnat 1)))
		(define len12 "(nat_mul (sx_B0 (sx_B0 (sx_B1 (sx_B1 sx_Z)))) (list_len A))")
		(theorem F local sxf_movesLen ((A E class))
			(string-append "sx_isList sxt_Nat A -> sx_isList sxt_Ins E -> sxf_len (ab_moves A (sx_B1 sx_Z) E) = nat_add " len12 " (sxf_len E)")
			(lets ((a (h 1 2)) (e (h 2 2)) (la (nat-len a)) (t12 `(La1i ,(sxb-isnat 12))) (m `(sylc nat_mulTy ,t12 ,la)) (le (nat-len (puts-t e no-t nil-t))))
				(exps 2 (mp* 'natvInj (nat-len (puts-t (mp* 'ab_movesTy a one-t e) no-t nil-t)) `(sylc nat_addTy ,m ,le)
					(tr (mp* '(!! abs_movesLen w u i e) a one-t e)
						(sym (tr `(sylc sxa_addV ,m ,le) `(sylc pAddEq ,(tr `(sylc sxa_mulV ,t12 ,la) `(sylc pMulEq ,(sxb-natv 12) ,refl)) ,refl))))))))
		(theorem F pub sxf_sizeJump ((B A class))
			(string-append "sx_isNat B -> sx_isList sxt_Nat A -> sxf_size (sx_bJump B A) = nat_add " len12 " (sxf_len (sxf_go B))")
			(exps 2 (tr `(Lsyl list_lenEq ,(tr `(sylc abs_codeJump ,(mp* 'sx_isBTerm_bJump (h 1 2) (h 2 2)) ,no-t) `(sxn_syl3 ab_putsEq (La1i abs_selJump) ,refl ,refl)))
				`(sylc sxf_movesLen ,(h 2 2) ,(go-t (h 1 2))))))
		(define six '(sxe_tb0Nat (sxe_tb1Nat (sxe_tb1Nat pZeroNat))))
		(theorem F local sxf_lenNil () #"natv (list_len (ab_puts sx_Nil sx_noLabel sx_Nil)) = mz"
			`(ax_mp tru ,(tr `(Lsyl natvEq (Lsyl list_lenEq (sylc sxf_pNil ,no-t ,nil-s))) '(Lsyl natvEq (La1i abs_lenNil)) '(La1i natv_Z))))
		(theorem F pub sxf_sizeJumpInd ((V A class))
			(string-append "sx_isNat V -> sx_isList sxt_Nat A -> sxf_size (sx_bJumpInd V A) = nat_add (sxf_len (ab_push V sx_Nil)) (nat_add " len12 " (sxf_len (ab_ret sx_Nil)))")
			(lets ((v (h 1 2)) (a (h 2 2)) (mv (mp* 'ab_movesTy a one-t ret-t)) (one (puts-t `(sylc ab_pushTy ,v ,nil-t) no-t nil-t)) (rest (puts-t mv no-t nil-t)))
				(exps 2 (tr `(Lsyl list_lenEq ,(tr `(sylc abs_codeJumpInd ,(mp* 'sx_isBTerm_bJumpInd v a) ,no-t) `(sxn_syl3 ab_putsEq (La1i abs_selJumpInd) ,refl ,refl)))
					(mp* 'natvInj (nat-len (puts-t `(sylc ab_pushTy ,v ,mv) no-t nil-t)) `(sylc nat_addTy ,(nat-len one) ,(nat-len rest))
						(tr `(sylc abs_mvPush ,v ,mv)
							(sym (tr `(sylc sxa_addV ,(nat-len one) ,(nat-len rest))
								`(sylc pAddEq ,(tr `(sylc abs_mvPush ,v ,nil-t) `(sylc pAddEq ,refl (La1i sxf_lenNil)) `(Dadd02 (La1i ,six))) ,refl)))))
					`(sylc nat_addEq ,refl (sylc sxf_movesLen ,a ,ret-t))))))
		(theorem F pub sxf_sizeExit ((C class)) #"sx_isNat C -> sxf_size (sx_bExit C) = sxf_len (ab_end (sx_bExit C))"
			`(Lsyl list_lenEq (sylc abs_codeExit (Lsyl sx_isBTerm_bExit Lid) ,no-t)))

		# --The blocks and their layout
		(theorem F pub sxf_blocksCons ((P T R L class))
			#"sx_isList sxt_BBlock (sx_Cons (sx_bBlock P T) R) -> sx_isLabels L -> ab_blocks (sx_Cons (sx_bBlock P T) R) L = sxf_code T L (ab_blocks R L)"
			'abs_blocksCons)
		(theorem F pub sxf_blocksSet ((B L class)) #"sx_isList sxt_BBlock B -> sx_isLabels L -> ws_isSet (ab_blocks B L)" `(exp ,(set-of '(sylc ab_blocksTy anl anr))))
		(theorem F pub sxf_layCons ((Y T R N P K class))
			#"sx_isList sxt_BBlock (sx_Cons (sx_bBlock Y T) R) -> sx_isNat N -> sx_isNat P -> sx_isLabels K -> ab_lay (sx_Cons (sx_bBlock Y T) R) N P K = ab_lay R (nat_inc N) (nat_add P (sxf_size T)) (ab_label K N (ab_quad P))"
			'abs_layCons)))
