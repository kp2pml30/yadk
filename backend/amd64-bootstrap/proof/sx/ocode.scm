# The octets of the code are bytes, with labels that hold quads of bytes
(define-library (backend amd64-bootstrap proof sx ocode)
	(import (owl toplevel)
		(core file)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(prefix (only (backend amd64-bootstrap proof sx ob) F) backend/amd64-bootstrap/proof/sx/ob:)
		(prefix (only (backend amd64-bootstrap proof sx lay) F) backend/amd64-bootstrap/proof/sx/lay:)
		(prefix (only (backend amd64-bootstrap proof sx head) F) backend/amd64-bootstrap/proof/sx/head:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/ocode"))
		(import-unit F backend/amd64-bootstrap/proof/sx/ob:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/lay:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/head:F)
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym p) `(Lsyl Teqcom ,p))
		(define refl '(La1i mEqId))
		(define (h k n) (cond ((= n 1) 'Lid) ((= k n) 'anr) (else `(Lsyl ,(h k (- n 1)) anl))))
		(define (exps n p) (if (<= n 1) p `(exp ,(exps (- n 1) p))))
		(define (ne a b) `(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne a b))))
		(define (snds k p) (if (= k 0) p `(Lsyl ws_sndEq ,(snds (- k 1) p))))
		(define (arg-eq k p) `(Lsyl ws_fstEq ,(snds k p)))
		(define (arg-node k) `(La1i ,(string->symbol (string-append "sx_arg" (number->string k) "Node"))))
		(define (num n) (if (= n 0) "sx_Z" (string-append "(" (if (even? n) "sx_B0 " "sx_B1 ") (num (quotient n 2)) ")")))
		(define (nz-of k) `(mtd (La1i ,(sx-sym-ne k 'Z)) (exp (mEqTrd (Lsyl Teqcom (La1i sx_headNode)) (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode))))))
		(define lit8 `(sylc sx_isNat_B0 (sylc sx_isNat_B0 (sylc sx_isNat_B0 (Lsyl sx_isNat_B1 (La1i sx_isNat_Z)) ,(nz-of 'B1)) ,(nz-of 'B0)) ,(nz-of 'B0)))
		(define lit64 `(sylc sx_isNat_B0 (sylc sx_isNat_B0 (sylc sx_isNat_B0 (sylc sx_isNat_B0 (sylc sx_isNat_B0 (sylc sx_isNat_B0 (Lsyl sx_isNat_B1 (La1i sx_isNat_Z))
			,(nz-of 'B1)) ,(nz-of 'B0)) ,(nz-of 'B0)) ,(nz-of 'B0)) ,(nz-of 'B0)) ,(nz-of 'B0)))
		(theorem F pub abs_byteSized () #"sxx_allSized abs_byte"
			'(!! ax_gen x (Lsyl sx_isNatSized (Lsyl anl (Lsyl abs_byteE (Lsyl sx_elOf Lid))))))
		(theorem F pub abs_insSized () #"sxx_allSized abs_ins"
			'(!! ax_gen x (Lsyl sx_isInsSized (Lsyl anl (Lsyl abs_insE (Lsyl sx_elOf Lid))))))
		(define bsz '(La1i abs_byteSized))
		(define (app-b a b) `(sxn_syl3 list_appendTy ,a ,b ,bsz))
		# --Quads of bytes
		(def F abs_qb ((Q class)) wff
			#"sx_isQuad Q /\ ((sx_arg1 Q e. abs_byte /\ sx_arg2 Q e. abs_byte) /\ (sx_arg3 Q e. abs_byte /\ sx_arg4 Q e. abs_byte))")
		(theorem F local abs_qbCg ((A B class))
			#"A = B -> (sx_isQuad A /\ ((sx_arg1 A e. abs_byte /\ sx_arg2 A e. abs_byte) /\ (sx_arg3 A e. abs_byte /\ sx_arg4 A e. abs_byte)) <-> sx_isQuad B /\ ((sx_arg1 B e. abs_byte /\ sx_arg2 B e. abs_byte) /\ (sx_arg3 B e. abs_byte /\ sx_arg4 B e. abs_byte)))"
			(let ((e (λ (k) `(Lsyl sxx_elEq ,(arg-eq k 'Lid)))))
				`(aneqd (Lsyl sx_indCong Lid) (aneqd (aneqd ,(e 1) ,(e 2)) (aneqd ,(e 3) ,(e 4))))))
		(define (qb-at k p)
			(case k ((1) `(Lsyl anl (Lsyl anl (Lsyl anr ,p)))) ((2) `(Lsyl anr (Lsyl anl (Lsyl anr ,p))))
				((3) `(Lsyl anl (Lsyl anr (Lsyl anr ,p)))) (else `(Lsyl anr (Lsyl anr (Lsyl anr ,p))))))
		(theorem F pub abs_qpB ((Q R class)) #"abs_qb Q -> sx_isList abs_byte R -> sx_isList abs_byte (ab_quad_put Q R)"
			`(exp (sylc sx_isList_Cons ,(qb-at 1 'anl) (sylc sx_isList_Cons ,(qb-at 2 'anl)
				(sylc sx_isList_Cons ,(qb-at 3 'anl) (sylc sx_isList_Cons ,(qb-at 4 'anl) anr))))))
		(define (qb-of ty a b c d)
			(let ((el (λ (k p) `(mpbird (Lsyl sxx_elEq ,(arg-node k)) ,p))))
				`(iand ,ty (iand (iand ,(el 1 a) ,(el 2 b)) (iand ,(el 3 c) ,(el 4 d))))))
		(theorem F pub abs_quadQb ((P class)) #"sx_isNat P -> abs_qb (ab_quad P)"
			(lets ((x1 `(sylc nat_shrTy Lid ,lit8)) (x2 `(sylc nat_shrTy ,x1 ,lit8)) (x3 `(sylc nat_shrTy ,x2 ,lit8)))
				(qb-of '(Lsyl ab_quadTy Lid) '(Lsyl abs_lowByte Lid) `(Lsyl abs_lowByte ,x1) `(Lsyl abs_lowByte ,x2) `(Lsyl abs_lowByte ,x3))))
		(theorem F local abs_zByte () #"sx_Z e. abs_byte"
			`(ax_mp sx_Z_set (sylc abs_kByte (La1i sx_isNat_Z) (mpbird (sylc sxa_ltV (La1i sx_isNat_Z) ,lit64) (sylc sxa_vnz ,lit64 ,(nz-of 'B0))))))
		(theorem F local abs_qbZ () #"abs_qb (sx_quad sx_Z sx_Z sx_Z sx_Z)"
			(let ((z '(La1i sx_isNat_Z)) (b '(La1i abs_zByte)))
				`(ax_mp sx_Z_set ,(qb-of `(Lmpd ,z (Lmpd ,z (sylc sx_isQuad_quad ,z ,z))) b b b b))))
		# --Labels of quads of bytes
		(def F abs_lb ((L class) (dummy m set)) wff #"A. m (sx_isNat m -> abs_qb (ab_quad_at L m))")
		(theorem F local abs_lbCg ((L X Y class))
			#"X = Y -> ((sx_isNat X -> abs_qb (ab_quad_at L X)) <-> (sx_isNat Y -> abs_qb (ab_quad_at L Y)))"
			`(imeqd (Lsyl sx_indCong Lid) (Lsyl abs_qbCg (sylc ab_quad_atEq ,refl Lid))))
		(theorem F pub abs_lbE ((L M class)) #"abs_lb L -> sx_isNat M -> abs_qb (ab_quad_at L M)"
			`(exp (Lmpd anr (!! opsUse a (Lsyl sx_indSet anr)
				(mpbid (Lsyl abs_lbCg anr) (Lsyl (!! get m (exp (mpbid (Lsyl abs_lbCg (Lsyl (bi2i mSetEq) anl)) anr))) (Lsyl anl anl)))))))
		(theorem F pub abs_lbNo () #"abs_lb sx_noLabel"
			(lets ((st (tr '(sylc ab_quad_at_eq (La1i sx_noLabel_set) (Lsyl sx_indSet Lid))
						'(Lsyl ws_ifT (mpbird (Lsyl sx_indCong (La1i ws_sndPr)) Lid))
						'(Lsyl ws_ifT (mEqTrd (Lsyl sx_headEq (La1i ws_fstPr)) (La1i sx_headNode))))))
				`(!! ax_gen m (mpbird (Lsyl abs_qbCg ,st) (La1i abs_qbZ)))))
		(theorem F pub abs_lbLabel ((K N Q class))
			#"sx_isLabels K -> abs_lb K -> sx_isNat N -> abs_qb Q -> abs_lb (ab_label K N Q)"
			(lets ((n 5) (k (λ (i) `(Lsyl ,(h i 4) anl))) (mN 'anr) (qT `(Lsyl anl ,(k 4)))
					(same `(exp (mpbird (Lsyl abs_qbCg (mEqTrd (sylc ab_quad_atEq ,refl anr)
								(sxn_syl3 abs_atLabel (Lsyl ,(k 1) anl) (Lsyl ,(k 3) anl) (Lsyl ,qT anl))))
							(Lsyl ,(k 4) anl))))
					(other `(exp (mpbird (Lsyl abs_qbCg (Lmpd anr (Lmpd (Lsyl ,qT anl) (Lmpd (Lsyl ,mN anl) (Lmpd (Lsyl ,(k 3) anl)
								(Lsyl abs_atLabelNe (Lsyl ,(k 1) anl)))))))
							(sylc abs_lbE (Lsyl ,(k 2) anl) (Lsyl ,mN anl))))))
				`(exp (exp (exp (!! iald m (exp (casesd ,same ,other))))))))
		# --The octets of the instructions
		(define (enc-raw) `(mEqTrd (La1i (ax_mp sx_headNode ws_ifT)) (sylc list_appendEq (La1i sx_arg1Node) ,refl)))
		(define (enc-quad) (tr `(Lsyl ws_ifF ,(ne 'iQuad 'iRaw)) '(La1i (ax_mp sx_headNode ws_ifT))
			`(sylc ab_quad_putEq (Lsyl ab_quadEq (La1i sx_arg1Node)) ,refl)))
		(define (enc-lab) (tr `(Lsyl ws_ifF ,(ne 'iLab 'iRaw)) `(Lsyl ws_ifF ,(ne 'iLab 'iQuad))
			`(sylc ab_quad_putEq (sylc ab_quad_atEq ,refl (La1i sx_arg1Node)) ,refl)))
		(theorem F local abs_encBRaw ((A L R class))
			#"sx_isList sxt_Nat A -> (sx_head (sx_iRaw A) = sym_iRaw -> sx_isList abs_byte (sx_arg1 (sx_iRaw A))) -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte R -> sx_isList abs_byte (ab_enc (sx_iRaw A) L R)"
			(lets ((n 5) (a `(mpbird (Lsyl sx_indCong (Lsyl Teqcom (La1i sx_arg1Node))) (Lmpd (La1i sx_headNode) ,(h 2 n)))))
				(exps n `(mpbird (Lsyl sx_indCong ,(enc-raw)) ,(app-b a (h 5 n))))))
		(theorem F local abs_encBQuad ((A L R class))
			#"sx_isNat A -> (sx_head (sx_iQuad A) = sym_iRaw -> sx_isList abs_byte (sx_arg1 (sx_iQuad A))) -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte R -> sx_isList abs_byte (ab_enc (sx_iQuad A) L R)"
			(let ((n 5)) (exps n `(mpbird (Lsyl sx_indCong ,(enc-quad)) (sylc abs_qpB (Lsyl abs_quadQb ,(h 1 n)) ,(h 5 n))))))
		(theorem F local abs_encBLab ((A L R class))
			#"sx_isNat A -> (sx_head (sx_iLab A) = sym_iRaw -> sx_isList abs_byte (sx_arg1 (sx_iLab A))) -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte R -> sx_isList abs_byte (ab_enc (sx_iLab A) L R)"
			(let ((n 5)) (exps n `(mpbird (Lsyl sx_indCong ,(enc-lab)) (sylc abs_qpB (sylc abs_lbE ,(h 4 n) ,(h 1 n)) ,(h 5 n))))))
		(theorem F local abs_encBCg ((L R X Y class))
			#"X = Y -> (((sx_head X = sym_iRaw -> sx_isList abs_byte (sx_arg1 X)) -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte R -> sx_isList abs_byte (ab_enc X L R)) <-> ((sx_head Y = sym_iRaw -> sx_isList abs_byte (sx_arg1 Y)) -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte R -> sx_isList abs_byte (ab_enc Y L R)))"
			`(imeqd (imeqd (Lsyl Teqeq1 (Lsyl sx_headEq Lid)) (Lsyl sx_indCong ,(arg-eq 1 'Lid)))
				(imeq2d (imeq2d (imeq2d (Lsyl sx_indCong (sxn_syl3 ab_encEq Lid ,refl ,refl)))))))
		(theorem F pub abs_encB ((I L R class))
			#"I e. abs_ins -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte R -> sx_isList abs_byte (ab_enc I L R)"
			(lets ((abI '(!! sx_abI w u abs_encBCg)) (c (λ (set th) `(sylc ,abI (La1i (ax_mp ws_setSet ,set)) ,th)))
					(n 4) (e `(Lsyl abs_insE ,(h 1 n)))
					(all `(Lsyl (!! sx_abE w u abs_encBCg)
						(Lsyl (!! sx_isInsInd a ,(c 'sx_iRaw_set 'abs_encBRaw) ,(c 'sx_iQuad_set 'abs_encBQuad) ,(c 'sx_iLab_set 'abs_encBLab)) (Lsyl anl ,e)))))
				(exps n `(Lmpd ,(h 4 n) (Lmpd ,(h 3 n) (Lmpd ,(h 2 n) (Lmpd (Lsyl anr ,e) ,all)))))))
		(define (puts-step-s ty sX sL sB)
			`(Lmpd ,sB (Lmpd ,sL (Lmpd ,sX (Lsyl abs_putsStep (sylc sx_isListSized (La1i abs_insSized) ,ty))))))
		(define (puts-step ty sL sB) (puts-step-s ty `(Lsyl sx_indSet ,ty) sL sB))
		(theorem F local abs_putsBCg ((L R X Y class))
			#"X = Y -> ((sx_isLabels L -> abs_lb L -> sx_isList abs_byte R -> sx_isList abs_byte (ab_puts X L R)) <-> (sx_isLabels L -> abs_lb L -> sx_isList abs_byte R -> sx_isList abs_byte (ab_puts Y L R)))"
			`(imeq2d (imeq2d (imeq2d (Lsyl sx_indCong (sxn_syl3 ab_putsEq Lid ,refl ,refl))))))
		(theorem F local abs_putsBN ((L R class))
			#"sx_isLabels L -> abs_lb L -> sx_isList abs_byte R -> sx_isList abs_byte (ab_puts sx_Nil L R)"
			(exps 3 `(mpbird (Lsyl sx_indCong (mEqTrd ,(puts-step-s '(La1i sx_isList_Nil) '(La1i sx_Nil_set) `(Lsyl sx_indSet ,(h 1 3)) `(Lsyl sx_indSet ,(h 3 3)))
					(Lsyl ws_ifT (La1i sx_headNode))))
				,(h 3 3))))
		(theorem F local abs_putsBC ((L R I J class))
			#"I e. abs_ins -> sx_isList abs_ins J -> (sx_isLabels L -> abs_lb L -> sx_isList abs_byte R -> sx_isList abs_byte (ab_puts J L R)) -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte R -> sx_isList abs_byte (ab_puts (sx_Cons I J) L R)"
			(lets ((n 6) (ty `(sylc sx_isList_Cons ,(h 1 n) ,(h 2 n)))
					(eq (tr (puts-step ty `(Lsyl sx_indSet ,(h 4 n)) `(Lsyl sx_indSet ,(h 6 n))) `(Lsyl ws_ifF ,(ne 'Cons 'Nil))
						`(sxn_syl3 ab_encEq (La1i sx_arg1Node) ,refl (sxn_syl3 ab_putsEq (La1i sx_arg2Node) ,refl ,refl)))))
				(exps n `(mpbird (Lsyl sx_indCong ,eq)
					(Lmpd (Lmpd ,(h 6 n) (Lmpd ,(h 5 n) (Lmpd ,(h 4 n) ,(h 3 n)))) (Lmpd ,(h 5 n) (Lmpd ,(h 4 n) (Lsyl abs_encB ,(h 1 n)))))))))
		(theorem F pub abs_putsB ((I L R class))
			#"sx_isList abs_ins I -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte R -> sx_isList abs_byte (ab_puts I L R)"
			(lets ((abI '(!! sx_abI w u abs_putsBCg)) (ihE '(!! sx_abE w u abs_putsBCg))
					(hn `(ax_mp abs_putsBN (ax_mp sx_Nil_set ,abI)))
					(step `(Lmpd (Lsyl ,ihE (Lsyl sx_elOf anr)) (Lmpd (Lsyl anr anl) (Lmpd (Lsyl sx_elOf (Lsyl anl anl)) (La1i abs_putsBC)))))
					(hc `(exp (exp (sylc ,abI (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set))) ,step)))))
				`(Lsyl ,ihE (!! sx_isListInd x l ,hn ,hc))))
		# --The octets of the code
		(define (code-ty t l) `(sylc ab_codeTy ,t ,l))
		(define (puts-b it l lb r) `(Lmpd ,r (Lmpd ,lb (Lmpd ,l (Lsyl abs_putsB ,it)))))
		(theorem F local abs_codeBLet ((A B C L class))
			#"sx_isNat A -> sx_isBOp B -> sx_isBTerm C -> (sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_code C L)) -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_code (sx_bLet A B C) L)"
			(lets ((n 6) (l (h 5 n)) (lb (h 6 n)) (ty `(sxn_syl3 sx_isBTerm_bLet ,(h 1 n) ,(h 2 n) ,(h 3 n))))
				(exps n `(mpbird (Lsyl sx_indCong (sylc abs_codeLet ,ty ,l))
					,(puts-b `(sylc abs_obOp ,(h 1 n) ,(h 2 n)) l lb `(Lmpd ,lb (Lmpd ,l ,(h 4 n))))))))
		(theorem F local abs_codeBDo ((B C L class))
			#"sx_isBOp B -> sx_isBTerm C -> (sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_code C L)) -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_code (sx_bDo B C) L)"
			(lets ((n 5) (l (h 4 n)) (lb (h 5 n)) (ty `(sylc sx_isBTerm_bDo ,(h 1 n) ,(h 2 n))))
				(exps n `(mpbird (Lsyl sx_indCong (sylc abs_codeDo ,ty ,l))
					,(puts-b `(sylc abs_obOp (La1i sx_isNat_Z) ,(h 1 n)) l lb `(Lmpd ,lb (Lmpd ,l ,(h 3 n))))))))
		(theorem F local abs_codeBBranch ((A U V L class))
			#"sx_isNat A -> sx_isBTerm U -> (sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_code U L)) -> sx_isBTerm V -> (sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_code V L)) -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_code (sx_bBranch A U V) L)"
			(lets ((n 7) (l (h 6 n)) (lb (h 7 n)) (ty `(sxn_syl3 sx_isBTerm_bBranch ,(h 1 n) ,(h 2 n) ,(h 4 n)))
					(lenN `(sylc list_lenTy ,(code-ty (h 2 n) l) (La1i sxt_NatSized))))
				(exps n `(mpbird (Lsyl sx_indCong (sylc abs_codeBranch ,ty ,l))
					,(puts-b `(sylc abs_obBranch ,(h 1 n) ,lenN) l lb
						(app-b `(Lmpd ,lb (Lmpd ,l ,(h 3 n))) `(Lmpd ,lb (Lmpd ,l ,(h 5 n)))))))))
		(define (end-b n at ob ty args)
			(lets ((l (h (- n 1) n)) (lb (h n n)))
				(exps n `(mpbird (Lsyl sx_indCong (sylc ,at ,ty ,l)) ,(puts-b `(,@ob ,@args) l lb '(La1i sx_isList_Nil))))))
		(theorem F local abs_codeBJump ((A B L class))
			#"sx_isNat A -> sx_isList sxt_Nat B -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_code (sx_bJump A B) L)"
			(end-b 4 'abs_codeJump '(sylc abs_obJump) `(sylc sx_isBTerm_bJump ,(h 1 4) ,(h 2 4)) (list (h 1 4) (h 2 4))))
		(theorem F local abs_codeBJumpInd ((A B L class))
			#"sx_isNat A -> sx_isList sxt_Nat B -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_code (sx_bJumpInd A B) L)"
			(end-b 4 'abs_codeJumpInd '(sylc abs_obJumpInd) `(sylc sx_isBTerm_bJumpInd ,(h 1 4) ,(h 2 4)) (list (h 1 4) (h 2 4))))
		(theorem F local abs_codeBExit ((A L class))
			#"sx_isNat A -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_code (sx_bExit A) L)"
			(end-b 3 'abs_codeExit '(Lsyl abs_obExit) `(Lsyl sx_isBTerm_bExit ,(h 1 3)) (list (h 1 3))))
		(theorem F local abs_codeBCg ((L X Y class))
			#"X = Y -> ((sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_code X L)) <-> (sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_code Y L)))"
			`(imeq2d (imeq2d (Lsyl sx_indCong (sylc ab_codeEq Lid ,refl)))))
		(theorem F pub abs_codeB ((T L class))
			#"sx_isBTerm T -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_code T L)"
			(lets ((abI '(!! sx_abI w u abs_codeBCg)) (ihE '(!! sx_abE w u abs_codeBCg))
					(set (λ (k s) (let loop ((k k) (p s)) (if (= k 0) `(La1i ,p) (loop (- k 1) `(ax_mp ws_setSet ,p))))))
					(ih (λ (k n) `(Lsyl ,ihE (Lsyl sx_elOf ,(h k n)))))
					(pass (λ (ps th) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,th) ps)))
					(case (λ (n k s ps th) (exps n `(sylc ,abI ,(set k s) ,(pass ps th))))))
				`(exp (exp (Lmpd anr (Lmpd (Lsyl anr anl) (Lsyl ,ihE
					(Lsyl (!! sx_isBTermInd a b c
						,(case 4 3 'sx_bLet_set (list (h 1 4) (h 2 4) (h 3 4) (ih 4 4)) 'abs_codeBLet)
						,(case 3 2 'sx_bDo_set (list (h 1 3) (h 2 3) (ih 3 3)) 'abs_codeBDo)
						,(case 5 3 'sx_bBranch_set (list (h 1 5) (h 2 5) (ih 3 5) (h 4 5) (ih 5 5)) 'abs_codeBBranch)
						,(case 2 2 'sx_bJump_set (list (h 1 2) (h 2 2)) 'abs_codeBJump)
						,(case 2 2 'sx_bJumpInd_set (list (h 1 2) (h 2 2)) 'abs_codeBJumpInd)
						,(case 1 1 'sx_bExit_set (list 'Lid) 'abs_codeBExit))
						(Lsyl anl anl)))))))))
		# --The octets of the blocks
		(theorem F local abs_blocksBCg ((L X Y class))
			#"X = Y -> ((sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_blocks X L)) <-> (sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_blocks Y L)))"
			`(imeq2d (imeq2d (Lsyl sx_indCong (sylc ab_blocksEq Lid ,refl)))))
		(theorem F local abs_blocksBN ((L class)) #"sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_blocks sx_Nil L)"
			'(exp (mpbird (Lsyl sx_indCong (Lsyl abs_blocksNil anl)) (La1i sx_isList_Nil))))
		(theorem F local abs_blocksBC ((L I J class))
			#"I e. sxt_BBlock -> sx_isList sxt_BBlock J -> (sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_blocks J L)) -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_blocks (sx_Cons I J) L)"
			(lets ((n 5) (t `(Lsyl anr (Lsyl anr (Lsyl sx_isBBlockInv (Lsyl sx_isBBlock_elE ,(h 1 n)))))))
				(exps n `(mpbird (Lsyl sx_indCong (sxn_syl3 abs_blocksConsI ,(h 1 n) ,(h 2 n) ,(h 4 n)))
					,(app-b `(sxn_syl3 abs_codeB ,t ,(h 4 n) ,(h 5 n)) `(Lmpd ,(h 5 n) (Lmpd ,(h 4 n) ,(h 3 n))))))))
		(theorem F pub abs_blocksB ((B L class))
			#"sx_isList sxt_BBlock B -> sx_isLabels L -> abs_lb L -> sx_isList abs_byte (ab_blocks B L)"
			(lets ((abI '(!! sx_abI w u abs_blocksBCg)) (ihE '(!! sx_abE w u abs_blocksBCg))
					(hn `(ax_mp abs_blocksBN (ax_mp sx_Nil_set ,abI)))
					(step `(Lmpd (Lsyl ,ihE (Lsyl sx_elOf anr)) (Lmpd (Lsyl anr anl) (Lmpd (Lsyl sx_elOf (Lsyl anl anl)) (La1i abs_blocksBC)))))
					(hc `(exp (exp (sylc ,abI (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set))) ,step)))))
				`(Lsyl ,ihE (!! sx_isListInd x l ,hn ,hc))))))
