# The octets of a word tell it. The lemmas are those of `bottom/access`, which can't be imported while it isn't proved
(define-library (model yair raw octets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf context)
		(only (model amd64 mem sem) bkM-nat bkM-suc bkM-lt bkM-mul)
		(prefix (only (model yair raw deps) F) model/yair/raw/deps:)
		(prefix (only (logic seq ops) F) logic/seq/ops:)
		(prefix (only (logic word pow) F) logic/word/pow:)
		(prefix (only (logic nat peano logic cong) F) logic/nat/peano/logic/cong:))
	(export F)
	(begin
		(define F (unit "model/yair/raw/octets"))
		(import-unit F model/yair/raw/deps:F)
		(import-unit F logic/seq/ops:F)
		(import-unit F logic/word/pow:F)
		(import-unit F logic/nat/peano/logic/cong:F)
		(define (up k) (if (= k 1) (quote anl) (list (quote Lsyl) (up (- k 1)) (quote anl))))
		(define (at d i) (if (= d i) (quote anr) (list (quote Lsyl) (quote anr) (up (- d i)))))
		(define (fst p) (list (quote Lsyl) (quote anl) p))
		(define (snd p) (list (quote Lsyl) (quote anr) p))
		# Eliminations prove `X → G → Q`, so that X is in no context
		(theorem F yo_g_andX ((A B G Q wff) (h #"B -> G /\ A -> Q")) #"A /\ B -> G -> Q" '(exp (sylc h (Lsyl anr anl) (iand anr (Lsyl anl anl)))))
		(define (el p k) (list 'Lmpd p (list 'Lcom12 k)))
		(define (el-ex names k) (foldr (λ (x k) (list '!! 'eex x k)) k names))
		(define (el-and k) (list 'yo_g_andX k))
		(define (el-or . ks) (fold (λ (l r) (list 'eori l r)) (car ks) (cdr ks)))
		(define (leaf body) (list 'Lcom12 (list 'exp body)))
		(define (ex names p) (foldr (λ (x p) (list 'Lsyl (list '!! 'iex x) p)) p names))
		(theorem F yo_w_divK ((X K M Q class)) #"K = M -> (word_div X K Q <-> word_div X M Q)"
			'(!! exeqd r @ aneqd (aneq2d ordLtCongR) (Teqeq1d (Lsyl Taddeq1 Tmuleq2))))

		# The octets of a word
		(theorem F yo_w_leRaw ((K X class) (i b set) (bound x set))
			#"iterEdge i b (mem_raw_le K X) <-> word_below K i /\ E. x (x = X /\ word_octet x i b)"
			'(!! relationAt aux1 aux2 @ exp @ aneqd (Lsyl seq_belowCong anl) (!! exeqd x @ aneq2d (word_octetCong (La1i eqid) anl anr))))
		(theorem F yo_w_leAt ((K X class) (y i b set)) #"y = X -> (iterEdge i b (mem_raw_le K X) <-> word_below K i /\ word_octet y i b)"
			'(bitrd (La1i (!! yo_w_leRaw x)) @ aneq2d @ ibid
				(Lcom12 @ !! eex x @ Lcom12 @ exp @ mpbid
					(word_octetCong (Lsyl (bi1i mSetEq) @ mEqTrd (Lsyl anl anr) (opsSym anl)) (La1i eqid) (La1i eqid)) anrr)
				(exp @ Lmpd (La1i set_is_set) @ !! eximd x @ exp @ iand (mEqTrd anr anll)
					(mpbird (word_octetCong (Lsyl (bi1i mSetEq) anr) (La1i eqid) (La1i eqid)) anlr))))
		# The octets below `K` of a number below `pow2 (8 K)` tell it
		(define (pow2-num n)
			(if (= n 0) `(Teqtr (ax_mp tu2 word_powZero) ,(bkM-suc 0))
				`(Teqtr
					(Teqtr (Teqtr (ax_mp (Teqcom ,(bkM-suc (- n 1))) word_powIdx) (ax_mp ,(bkM-nat (- n 1)) (ax_mp tu2 word_powSucc)))
						(Tmuleq1 ,(pow2-num (- n 1))))
					,(bkM-mul (expt 2 (- n 1)) 2))))
		(theorem F yo_w_pow2W ((N class)) #"pow2 N = word_pow u2 N" 'mEqId)
		(theorem F yo_w_pow8 () #"word_pow u2 u8 = word_mod8" (pow2-num 8))
		(theorem F yo_w_powK ((K class)) #"pNat K -> pow2 (pMul u8 K) = word_pow word_mod8 K"
			'(mEqTrd (La1i yo_w_pow2W) @ mEqTrd (ax_mp tu8 (ax_mp tu2 word_powMul)) (ax_mp yo_w_pow8 (ax_mp word_powNat word_powBase))))
		(define (sel p . ss) (fold (λ (acc s) (list 'Lsyl s acc)) p ss))
		(theorem F yo_w_div1 ((x set) (bound e set)) #"finiteNat x -> word_div x (ms mz) x"
			(let ((nx '(Lsyl indNatCv anl)))
				`(!! opsUse e (La1i emptySet) @ Lsyl (!! iex e) @ iand
					(iand (Lsyl finiteZero anr) (mpbird (Lsyl word_ltCongL (Lsyl mZeroBridge anr)) (La1i (ax_mp pZeroNat ordLtSuccSelf))))
					(mEqTrd (Lsyl Taddeq2 (Lsyl mZeroBridge anr)) @ mEqTrd
						(Dadd02 (sylc pMulNat ,nx (La1i (ax_mp pZeroNat pSuccNat)))) (Dmul12 ,nx)))))
		(theorem F yo_w_octQC ((X K M B Q R class))
			#"Q = R -> (word_div X K Q /\ paRem Q M B <-> word_div X K R /\ paRem R M B)" (proof (by congr)))
		# The quotient of `x` by the power at the octet `i` has that octet as its remainder
		(theorem F yo_w_octDiv ((x b set) (bound i w set))
			#"word_octet x i b -> E. w (finiteNat w /\ (word_div x (word_pow word_mod8 i) w /\ paRem w word_mod8 b))"
			(lets
				((put-w '(!! put w @ bi2d @ aneqd bFin (Lsyl yo_w_octQC (bi2i mSetEq))))
					(fx (sel 'anl 'anl 'anl 'anl))
					(c1 `(Lsyl ,put-w @ iand ,fx @ iand
						(mpbird
							(Lsyl yo_w_divK @ mEqTrd (Lsyl word_powIdx (Lsyl mZeroBridge (Lsyl anl anr))) (La1i (ax_mp word_mod8Nat word_powZero)))
							(Lsyl yo_w_div1 ,fx))
						(Lsyl anr anr)))
					(fi (sel (up 2) 'anl 'anl 'anr))
					(kq `(!! opsUseNat m1 (Lsyl indNatCv ,fi) @ opsSym @ Lmpd
						(mpbid (Lsyl word_powerIndex (Lsyl (bi1i mSetEq) (opsSym (Lsyl anr anr)))) (anwl ,(sel 'anr 'anl 'anl 'anr))) @
						Lmpd (Lsyl anr anr) @ Lmpd (anwl (Lsyl indNatCv ,fi)) (La1i (ax_mp word_mod8Nat word_powAt))))
					(c2 `(Lsyl ,put-w @ iand ,(sel 'anr 'anl 'anl 'anl 'anr) @ iand
						(mpbid (Lsyl yo_w_divK ,kq) ,(sel 'anr 'anl 'anr)) (Lsyl anr anr))))
				(with-dummies (k1 q1 e1 k2 q2 k3 q3 k4 q4) (el 'anr (el-or (leaf c1) (el-and (el-ex '(k q) (leaf c2))))))))
		(theorem F yo_w_modC ((M N A B class)) #"M = N -> (word_modEq M A B <-> word_modEq N A B)" (proof (by congr)))
		# With the quotients of `X` and `Y` by `K` of the same remainder `B` by 256, equal mod `K` gives equal mod `256 K`
		(theorem F yo_w_octMod
			((G wff) (X Y K Q R B class) (nx #"G -> pNat X") (ny #"G -> pNat Y") (nk #"G -> pNat K") (nq #"G -> pNat Q")
				(nr #"G -> pNat R") (nb #"G -> pNat B") (dx #"G -> word_div X K Q") (dy #"G -> word_div Y K R")
				(rx #"G -> paRem Q word_mod8 B") (ry #"G -> paRem R word_mod8 B") (m #"G -> word_modEq K X Y"))
			#"G -> word_modEq (pMul K word_mod8) X Y"
			(lets
				((lift (λ (h) `(Lsyl ,h ,(up 4)))) (p (λ (i) (at 4 i))) (n8 '(La1i word_mod8Nat))
					(nr1 `(Lsyl indNatCv ,(fst (fst (p 1))))) (ns1 `(Lsyl indNatCv ,(fst (fst (p 2)))))
					(na1 `(Lsyl indNatCv ,(fst (p 3)))) (nc1 `(Lsyl indNatCv ,(fst (p 4))))
					(nK (lift 'nk)) (nX (lift 'nx)) (nY (lift 'ny)) (nB (lift 'nb))
					(z+ (λ (n) `(mEqTrd (Lsyl Taddeq1 (Dmul01 ,nK)) (Dadd01 ,n))))
					(mod-rx `(word_modI ,(lift 'nq) (La1i pZeroNat) (mEqTrd ,(snd (p 1)) (opsSym ,(z+ nX)))))
					(mod-ys `(word_modI (La1i pZeroNat) ,(lift 'nr) (mEqTrd ,(z+ nY) (opsSym ,(snd (p 2))))))
					(rs `(word_canon ,nK ,nr1 ,ns1 ,(snd (fst (p 1))) ,(snd (fst (p 2)))
						(word_modTr ,nK ,nr1 ,nX ,ns1 ,mod-rx (word_modTr ,nK ,nX ,nY ,ns1 ,(lift 'm) ,mod-ys))))
					(nM `(sylc pMulNat ,nK ,n8))
					# `X` is `a (256 K) + (B K + r)` for its quotient `a 256 + B` and remainder `r`
					(parts (λ (e q na nr)
						`(mEqTrd (opsSym ,e) @ mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 (opsSym ,q))) @ mEqTrd
							(word_mulSum ,nK ,nr (sylc pMulNat ,na ,n8) ,nB)
							(Lsyl Taddeq1 @ mEqTrd (Dmulass ,na ,n8 ,nK) (Tmuleq2d (Dmulcom ,n8 ,nK))))))
					(ex (parts (snd (p 1)) (snd (p 3)) na1 nr1))
					(ey `(mEqTrd ,(parts (snd (p 2)) (snd (p 4)) nc1 ns1) (Lsyl Taddeq2 @ Lsyl Taddeq2 @ opsSym ,rs))))
				`(!! opsUse r1 dx @ !! opsUse s1 (anwl dy) @ !! opsUse a1 (Lsyl anr (anwll rx)) @
					!! opsUse c1 (Lsyl anr (Lsyl ry ,(up 3))) @ word_modI ,nc1 ,na1 @ mEqTrd (Lsyl Taddeq2 ,ex) @ mEqTrd
					(Daddlass (sylc pMulNat ,nc1 ,nM) (sylc pMulNat ,na1 ,nM) (sylc pAddNat (sylc pMulNat ,nB ,nK) ,nr1))
					(Lsyl Taddeq2 (opsSym ,ey)))))
		(theorem F yo_w_leModC ((A B K X Y class))
			#"A = B -> ((paLT A (ms K) -> word_modEq (word_pow word_mod8 A) X Y) <-> (paLT B (ms K) -> word_modEq (word_pow word_mod8 B) X Y))"
			(proof (by congr)))
		# Numbers whose octets below `K` are the same are equal below the power at `K`
		(theorem F yo_w_leMod
			((G wff) (K class) (x y set) (bound i b z v set) (nk #"G -> pNat K") (fx #"G -> finiteNat x")
				(fy #"G -> finiteNat y") (ho #"G -> word_below K i -> word_octet x i b -> word_octet y i b"))
			#"G -> word_modEq (word_pow word_mod8 K) x y"
			(lets
				((lift (λ (d h) `(Lsyl ,h ,(up d))))
					(one (λ (n) `(mEqTrd (Tmuleq2d (La1i (ax_mp word_mod8Nat word_powZero))) (Dmul12 ,n))))
					(nx0 '(Lsyl indNatCv (anwl fx))) (ny0 '(Lsyl indNatCv (anwl fy)))
					(ltv (λ (d) `(mpbid (sylc ordSucc ,(at d 1) ,(lift d 'nk)) ,(at d 3))))
					(below (λ (d) `(iand (Lsyl anl ,(at d 4)) (mpbird (Lsyl word_ltCongL (Lsyl anr ,(at d 4))) ,(ltv d)))))
					(octy (λ (d) `(Lmpd ,(at d 5) (Lmpd ,(below d) ,(lift d 'ho)))))
					(mod-v `(Lmpd (Lmpd (Lsyl ordLtSuccSelf ,(lift 7 'nk)) (sylc ordTrans ,(at 7 1) ,(ltv 7))) ,(at 7 2)))
					(mod-i `(mpbird (Lsyl yo_w_modC (Lsyl word_powIdx (Lsyl anr ,(at 7 4)))) ,mod-v))
					(nat (λ (p) `(Lsyl indNatCv ,p)))
					(om `(yo_w_octMod ,(nat (lift 7 'fx)) ,(nat (lift 7 'fy)) (La1i word_powNat) ,(nat (fst (at 7 6)))
						,(nat (fst (at 7 7))) ,(nat (sel (at 7 5) 'anl 'anr)) ,(sel (at 7 6) 'anr 'anl) ,(sel (at 7 7) 'anr 'anl)
						,(sel (at 7 6) 'anr 'anr) ,(sel (at 7 7) 'anr 'anr) ,mod-i))
					(step `(exp @ exp @ !! opsUseNat i ,(at 3 1) @ !! opsUse b (Lsyl xOctet (iand ,(lift 4 'fx) (Lsyl anl anr))) @
						!! opsUse t1 (Lsyl yo_w_octDiv anr) @ !! opsUse t2 (Lsyl yo_w_octDiv ,(octy 6)) @ mpbird
						(Lsyl yo_w_modC @ mEqTrd (sylc word_powSucc (La1i word_mod8Nat) ,(at 7 1))
							(Lsyl Tmuleq1 @ Lsyl word_powIdx @ opsSym @ Lsyl anr ,(at 7 4)))
						,om)))
				(with-dummies (k1 q1)
					`(Lmpd (Lsyl ordLtSuccSelf nk) @ Lmpd nk @ !! interpIndD z v yo_w_leModC yo_w_leModC yo_w_leModC yo_w_leModC
						(exp @ word_modI ,ny0 ,nx0 @ mEqTrd (Lsyl Taddeq1 ,(one ny0)) @ mEqTrd (Daddcom ,ny0 ,nx0) @ opsSym
							(Lsyl Taddeq1 ,(one nx0)))
						,step))))
		(theorem F yo_w_edgeC ((A B class) (i b set)) #"A = B -> (iterEdge i b A <-> iterEdge i b B)" '(!! exeqd p @ aneq2d @ !! eal p))
		(theorem F pub yo_leInj ((K X Y class))
			#"pNat K -> yb_bits (pMul u8 K) X -> yb_bits (pMul u8 K) Y -> mem_raw_le K X = mem_raw_le K Y -> X = Y"
			(lets
				((ho `(exp @ exp @ Lsyl anr @ mpbid (Lsyl yo_w_leAt (Lsyl anr ,(at 7 5))) @ mpbid (Lsyl yo_w_edgeC ,(at 7 3)) @ mpbird
						(Lsyl yo_w_leAt (Lsyl anr ,(at 7 4))) (iand anlr anr)))
					(lt (λ (i j) `(mpbid (Lsyl ordLtCongR (Lsyl yo_w_powK ,(up 5)))
						(mpbird (Lsyl word_ltCongL (Lsyl anr ,(at 5 i))) ,(sel (at 5 j) 'anr 'anr)))))
					(nat (λ (i) `(Lsyl indNatCv (Lsyl anl ,(at 5 i))))))
				`(exp @ exp @ exp @ !! opsUseNat x ,(sel (at 3 1) 'anr 'anl) @ !! opsUseNat y ,(sel (at 4 2) 'anr 'anl) @ mEqTrd
					(opsSym (Lsyl anr ,(at 5 4))) @ mEqTrd
					(word_canon (La1i word_powNat) ,(nat 4) ,(nat 5) ,(lt 4 1) ,(lt 5 2)
						(!! yo_w_leMod i b z v ,(up 5) (Lsyl anl ,(at 5 4)) (Lsyl anl ,(at 5 5)) ,ho))
					(Lsyl anr anr))))
		))
