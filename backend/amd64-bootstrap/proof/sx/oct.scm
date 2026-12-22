# A list of octets decodes to a sequence of bytes as long as the list
(define-library (backend amd64-bootstrap proof sx oct)
	(import (owl toplevel)
		(core file)
		(only (core mm1) with-dummies)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(prefix (only (bootstrap sx-compiler decode nat arith) F) bootstrap/sx-compiler/decode/nat/arith:)
		(prefix (only (logic bytes closure) F) logic/bytes/closure:)
		(prefix (only (logic bytes empty) F) logic/bytes/empty:)
		(prefix (only (logic bytes literal one) F) logic/bytes/literal/one:)
		(prefix (only (backend amd64-bootstrap proof sx dec) F) backend/amd64-bootstrap/proof/sx/dec:)
		(prefix (only (backend amd64-bootstrap proof export image) F) backend/amd64-bootstrap/proof/export/image:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/oct"))
		(import-unit F bootstrap/sx-compiler/decode/nat/arith:F)
		(import-unit F logic/bytes/closure:F)
		(import-unit F logic/bytes/empty:F)
		(import-unit F logic/bytes/literal/one:F)
		(import-unit F backend/amd64-bootstrap/proof/sx/dec:F)
		(import-unit F backend/amd64-bootstrap/proof/export/image:F)
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym p) `(Lsyl Teqcom ,p))
		(define refl '(La1i mEqId))
		(define (h k n) (cond ((= n 1) 'Lid) ((= k n) 'anr) (else `(Lsyl ,(h k (- n 1)) anl))))
		(define (ne a b) `(mtbird (Lsyl Teqeq1 (La1i sx_headNode)) (La1i ,(sx-sym-ne a b))))
		(define nat-sized '(ax_mp sxt_NatSized sx_isListSized))
		(define (len-ty ty) `(sylc list_lenTy ,ty (La1i sxt_NatSized)))
		(def F abs_byte ((dummy x set)) class #"{x | sx_isNat x /\ paLT (natv x) word_mod8}")
		(theorem F local abs_ltCgL ((A B C class)) #"A = B -> (paLT (natv A) C <-> paLT (natv B) C)"
			'(!! exeqd d (aneq2d (Lsyl Teqeq1 (sylc pAddEq (Lsyl Tsuceq (Lsyl natvEq Lid)) (La1i mEqId))))))
		(theorem F local abs_byteCg ((A B class)) #"A = B -> (sx_isNat A /\ paLT (natv A) word_mod8 <-> sx_isNat B /\ paLT (natv B) word_mod8)"
			'(aneqd (Lsyl sx_indCong Lid) abs_ltCgL))
		(theorem F pub abs_byteE ((A class)) #"A e. abs_byte -> sx_isNat A /\ paLT (natv A) word_mod8"
			'(!! sx_abE x v abs_byteCg))
		(theorem F pub abs_byteI ((A class)) #"sx_isNat A -> paLT (natv A) word_mod8 -> A e. abs_byte"
			'(exp (sylc (!! sx_abI x v abs_byteCg) (Lsyl sx_indSet anl) Lid)))
		(theorem F local abs_atEqB ((A B class) (i b set)) #"A = B -> (bytes_at A i b <-> bytes_at B i b)"
			'(!! exeqd t @ aneq2d (!! eal t)))
		(theorem F local abs_bsCgB ((A B N class)) #"A = B -> (bytes_seq A N <-> bytes_seq B N)"
			'(aneqd
				(aneqd
					(aneqd (aneq2d (!! aleqd t @ imeq1d (!! eal t)))
						(!! aleqd i @ imeq2d @ !! exeqd b abs_atEqB))
					(!! aleqd i @ !! aleqd b @ imeq1d abs_atEqB))
				(!! aleqd i @ !! aleqd b @ !! aleqd c @ imeqd abs_atEqB (imeq1d abs_atEqB))))
		(theorem F local abs_bsCgN ((B N M class)) #"N = M -> (bytes_seq B N <-> bytes_seq B M)"
			(let ((wb '(aneq2d (Lsyl ordLtCongR Lid))))
				(with-dummies (t1 c1) `(aneqd (aneqd (aneqd (aneqd (Lsyl bNatCong Lid) biidd) (!! aleqd i (imeq1d ,wb)))
					(!! aleqd i (!! aleqd b (imeq2d (aneq1d ,wb))))) biidd))))
		(theorem F local abs_bsCg ((B C N M class)) #"B = C -> N = M -> (bytes_seq B N <-> bytes_seq C M)"
			'(exp (bitrd (Lsyl abs_bsCgB anl) (Lsyl abs_bsCgN anr))))
		(theorem F local abs_llStep ((X class))
			#"sx_sized X -> ws_isSet X -> list_len X = ws_if (sx_head X = sym_Nil) sx_Z (nat_inc (list_len (sx_arg2 X)))"
			`(exp ,(tr '(Lsyl list_len_eq anr) '(Lsyl ws_ifT anl) `(sxn_syl3 ws_ifEq (La1i Lbiid) ,refl (Lsyl nat_incEq (La1i list_len__rc_app))))))
		(define phi "sx_isList sxt_Nat ~a /\\ bytes_seq (sxd_bytes ~a) (natv (list_len ~a))")
		(theorem F local abs_octCg ((A B class))
			#"A = B -> (sx_isList sxt_Nat A /\ bytes_seq (sxd_bytes A) (natv (list_len A)) <-> sx_isList sxt_Nat B /\ bytes_seq (sxd_bytes B) (natv (list_len B)))"
			'(aneqd (Lsyl sx_indCong Lid) (sylc abs_bsCg (Lsyl sxd_bytesEq Lid) (Lsyl natvEq (Lsyl list_lenEq Lid)))))
		(theorem F local abs_octN () #"sx_isList sxt_Nat sx_Nil /\ bytes_seq (sxd_bytes sx_Nil) (natv (list_len sx_Nil))"
			`(ax_mp sx_Nil_set
				(iand (La1i sx_isList_Nil)
					(mpbird (sylc abs_bsCg (La1i sxd_bytesNil)
							,(tr '(Lsyl natvEq (mEqTrd (Lmpd Lid (La1i (ax_mp (ax_mp sx_isList_Nil (ax_mp sxt_NatSized sx_isListSized)) abs_llStep))) (Lsyl ws_ifT (La1i sx_headNode)))) '(La1i natv_Z)))
						(La1i bytes_emptySeq)))))
		(theorem F local abs_octC ((A B class))
			#"A e. abs_byte -> sx_isList sxt_Nat B /\ bytes_seq (sxd_bytes B) (natv (list_len B)) -> sx_isList sxt_Nat (sx_Cons A B) /\ bytes_seq (sxd_bytes (sx_Cons A B)) (natv (list_len (sx_Cons A B)))"
			(lets ((aN '(Lsyl anl (Lsyl abs_byteE anl))) (aL '(Lsyl anr (Lsyl abs_byteE anl)))
					(bT '(Lsyl anl anr)) (bS '(Lsyl anr anr))
					(cT `(sylc sx_isList_Cons (Lsyl sx_isNat_el ,aN) ,bT))
					(pb `(Lsyl natvNat ,(len-ty bT)))
					(len (tr `(Lsyl natvEq ,(tr `(Lmpd (Lsyl sx_indSet ,cT) (Lsyl abs_llStep (Lsyl ,nat-sized ,cT))) `(Lsyl ws_ifF ,(ne 'Cons 'Nil))
								`(Lsyl nat_incEq (Lsyl list_lenEq (La1i sx_arg2Node)))))
							`(Lsyl sxa_incV ,(len-ty bT))
							(sym `(mEqTrd (DaddS1 (La1i pZeroNat) ,pb) (Lsyl Tsuceq (Dadd01 ,pb)))))))
				`(exp (iand ,cT
					(mpbird (sylc abs_bsCg (sylc sxd_bytesCons ,aN ,bT) ,len)
						(sylc bytes_catSeq (sylc bytes_oneSeqC (Lsyl natvNat ,aN) ,aL) ,bS))))))
		(theorem F pub abs_octSeq ((X class))
			#"sx_isList abs_byte X -> sx_isList sxt_Nat X /\ bytes_seq (sxd_bytes X) (natv (list_len X))"
			(lets ((abI '(!! sx_abI w u abs_octCg)) (ihE '(!! sx_abE w u abs_octCg))
					(hn `(ax_mp abs_octN (ax_mp sx_Nil_set ,abI)))
					(step `(sylc abs_octC (Lsyl sx_elOf (Lsyl anl anl)) (Lsyl ,ihE (Lsyl sx_elOf anr))))
					(hc `(exp (exp (sylc ,abI (La1i (ax_mp ws_setSet (ax_mp ws_setSet sx_Cons_set))) ,step)))))
				`(Lsyl ,ihE (!! sx_isListInd x l ,hn ,hc))))))
