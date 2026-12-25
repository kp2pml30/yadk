# The ops of `int`, each with its 1 outcome
(define-library (frontend sx baseline proof words)
	(import (owl toplevel)
		(core file)
		(only (core form) assert-text)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(frontend sx baseline proof tac)
		(only (backend object proof tac) named)
		(only (backend object proof opinv) el-ex el-and el-or leaf inj)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (backend amd64-bootstrap proof eff) F) backend/amd64-bootstrap/proof/eff:)
		(prefix (only (backend amd64-bootstrap proof sim det) F) backend/amd64-bootstrap/proof/sim/det:)
		(prefix (only (frontend sx baseline proof new) F) frontend/sx/baseline/proof/new:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/words"))
		(import-unit F frontend/sx/baseline/proof/new:F)
		(import-unit F backend/amd64-bootstrap/proof/sim/det:F)
		(import-unit F backend/amd64-bootstrap/proof/eff:F)
		(import-unit F logic/word/lia:F)
		(define F (congr-lemmas F '((pNat 1 #t))))
		(define V 'xSetS)
		(define BV `(xSetP ,(num 0) ,V))

		(theorem F skvIntOp ((Q wff) (P F H M G V X class) (bound v i n e set) (hF #"F = pr u1 X")
				(is #"Q -> (xSet H /\ xSet M) /\ (xSet V /\ yb_int F G V)") (only #"yb_int F G v -> Q -> v = V"))
			#"Q -> skv_op P F H M G V H M"
			`(iand (iand ,(fst (snd 'is)) ,(fst 'is))
				(iand (Lsyl obp_opInt ,(snd (snd 'is)))
					(!! iald v @ !! iald i @ !! iald n @ !! iald e @ exp
						,(note '(Lsyl (obp_opIntE hF) anr)
							`(iand (iand (sylc only ,(fst 'anr) ,(up 2)) ,(fst (snd 'anr)))
								,(snd (snd 'anr))))))))

		# From the outcome v, the word z1 of n1 bits, of the op with the tag WANT, by ARM in the case of it, where the operands have
		# the names a1 and b1 or k1 and their values are w1, x1 and y1. The context has the case's value, its operands and the op
		(define (int-inv want arm)
			(let* ((op-set (λ (k) (pS (num k) V V)))
					(case
						(λ (k)
							(leaf
								(if (= k want) (arm)
									`(xTag ,(num want) ,(num k) ,(ne want k) ,same ,(snd (inj (num 1) (op-set want) (num 1) (op-set k) (fst 'anr)))))))))
				(named (el-ex '(n1 z1) (el-and (el-or
					(el-ex '(a1 b1 w1 x1 y1) (el-and (el-or (case 0) (case 1) (case 2) (case 3) (case 8) (case 9) (case 10))))
					(el-ex '(a1 k1 w1 x1) (el-and (el-or (case 4) (case 5) (case 6) (case 7))))
					(el-ex '(a1 b1 w1 x1 y1) (el-and (apply el-or (map case (iota 11 1 20)))))
					(el-ex '(a1 k1 w1 x1) (el-and (el-or (case 20) (case 21))))))))))
		# the names of the operands of the case, by F = G of the tag K
		(define (operands k)
			(let ((q (inj V V V V (snd (inj (num k) `(xSetP ,V ,V) (num k) `(xSetP ,V ,V)
							(snd (inj (num 1) (pS (num k) V V) (num 1) (pS (num k) V V) (fst 'anr))))))))
				(list `(opsSym ,(fst q)) `(opsSym ,(snd q)))))
		# a value of the case at a name known to have the value AT: its width and its word
		(define (value-of at p)
			(let ((q `(Lsyl (skvTyped ,BV ,V ,BV ,V) (iand ,at ,p)))) (list (snd (inj (num 0) V (num 0) V (fst q))) (snd q))))
		# BOTH are the values of the operands
		(define (values-by both)
			(λ (k)
				(renamed (zip cons '(a1 b1) (operands k))
					(λ (lf rl eq)
						(let ((x (value-of (pth (up 3) 'anl 'anl) (lf '(yb_at G a1 (yb_bv w1) x1) (fst both))))
								(y (value-of (pth (up 3) 'anl 'anr) (lf '(yb_at G b1 (yb_bv w1) y1) (snd both)))))
							(zip cons '(w1 x1 y1) (list (car x) (cadr x) (cadr y))))))))
		(define values2 (values-by (at 3 2)))
		(define values-wide (values-by (snd (at 3 2))))
		# v = <bv N, Z> of the case's value, by the equalities of the width and of the word
		(define (value-is n z) `(mEqTrd ,(fst (at 3 1)) ,(cong2 `(Lsyl xEq2 ,n) z)))
		(define (value1 k)
			(let ((q (operands k)))
				(renamed (list (cons 'a1 (cadr q)))
					(λ (lf rl eq)
						(cons (cons 'k1 (car q))
							(zip cons '(w1 x1) (value-of (fst (up 3)) (lf '(yb_at G a1 (yb_bv w1) x1) (at 3 2)))))))))
		# the case of the op K with the outcome's width TYPE and TERM of the outcome's word
		(define (outcome values k type term unique)
			(int-inv k (λ ()
				(renamed (values k) (λ (lf rl eq)
					# zext and trunc have a condition on the widths after that of the outcome
					(let ((n (lf `(= n1 ,type) ((if (or (= k 4) (= k 5)) fst (λ (p) p)) (fst (snd 'anr))))) (rel (lf term (snd (snd 'anr)))))
						(value-is n (unique n rel))))))))
		(define known (snd (up 3)))
		(define known-bits (fst known))
		(define pow-nat `(sylc abpD_powNat ,known-bits ,refl))
		(define z1-nat (pth (at 3 1) 'anr 'anr 'anl))
		(define (same-rem n rel)
			`(Lmpd ,(snd known) (Lmpd ,rel (Lmpd ,(pth known-bits 'anr 'anl) (Lmpd ,z1-nat (Lsyl word_remUnique ,pow-nat))))))
		(define (fun2 op width rel)
			(string-append "yb_int (" op " a b) G v -> (skv_is G a (pr (yb_bv w) x) /\\ skv_is G b (pr (yb_bv w) y)) /\\ (yb_bits " width " z /\\ " rel ") -> v = pr (yb_bv " width ") z"))
		(define (fun1 op width rel)
			(string-append "yb_int (" op " k a) G v -> skv_is G a (pr (yb_bv w) x) /\\ (yb_bits " width " z /\\ " rel ") -> v = pr (yb_bv " width ") z"))
		(theorem F skvAddE ((G class) (a b w x y z v set)) (fun2 "yb_add" "w" "paRem (pAdd x y) (pow2 w) z")
			(outcome values2 0 'w1 '(paRem (pAdd x1 y1) (pow2 w1) z1) same-rem))
		(theorem F skvSubE ((G class) (a b w x y z v set)) (fun2 "yb_sub" "w" "((pNat x /\\ pNat y) /\\ paRem (pAdd z y) (pow2 w) x)")
			(outcome values2 1 'w1 '(paRem (pAdd z1 y1) (pow2 w1) x1)
				(λ (n rel)
					`(word_subUniqueD ,pow-nat ,(pth known 'anr 'anl 'anl) ,z1-nat ,(pth known-bits 'anr 'anl) ,(pth known 'anr 'anl 'anr)
						(mpbid (Lsyl abpD_ltPowC ,n) ,(pth (at 3 1) 'anr 'anr 'anr)) ,(pth known-bits 'anr 'anr) ,rel ,(pth known 'anr 'anr)))))
		# a word that is 1 if P and else 0, twice
		(theorem F skvTestSame ((p wff) (Y Z class)) #"(p /\ Y = u1 \/ ~ p /\ Y = mz) /\ (p /\ Z = u1 \/ ~ p /\ Z = mz) -> Y = Z"
			(split 'anl
				(split (snd 'anl) (to (snd 'anlr) (snd 'anr)) `(sylc absurd ,(fst 'anr) ,(fst 'anlr)))
				(split (snd 'anl) `(sylc absurd ,(fst 'anlr) ,(fst 'anr)) (to (snd 'anlr) (snd 'anr)))))
		(theorem F skvEqE ((G class) (a b w x y z v set)) (fun2 "yb_eq" "u1" "(x = y /\\ z = u1 \\/ ~ x = y /\\ z = mz)")
			(outcome values2 2 'u1 '(or (and (= x1 y1) (= z1 u1)) (and (not (= x1 y1)) (= z1 mz)))
				(λ (n rel) `(Lsyl skvTestSame (iand ,rel ,(snd known))))))
		(theorem F skvLtuE ((G class) (a b w x y z v set)) (fun2 "yb_ltu" "u1" "(paLT x y /\\ z = u1 \\/ ~ paLT x y /\\ z = mz)")
			(outcome values2 3 'u1 '(or (and (paLT x1 y1) (= z1 u1)) (and (not (paLT x1 y1)) (= z1 mz)))
				(λ (n rel) `(Lsyl skvTestSame (iand ,rel ,(snd known))))))
		(theorem F skvZextE ((G class) (a k w x z v set)) (fun1 "yb_zext" "k" "z = x")
			(outcome value1 4 'k1 '(= z1 x1) (λ (n rel) (to rel (snd known)))))
		(theorem F skvTruncE ((G class) (a k w x z v set)) (fun1 "yb_trunc" "k" "paRem x (pow2 k) z")
			(outcome value1 5 'k1 '(paRem x1 (pow2 k1) z1) same-rem))
		(theorem F skvShlE ((G class) (a k w x z v set)) (fun1 "yb_shl" "w" "paRem (pMul x (pow2 k)) (pow2 w) z")
			(outcome value1 6 'w1 '(paRem (pMul x1 (pow2 k1)) (pow2 w1) z1) same-rem))
		(theorem F skvLshrE ((G class) (a k w x z v set) (bound r s set)) (fun1 "yb_lshr" "w" "word_div x (pow2 k) z")
			(outcome value1 7 'w1 '(word_div x1 (pow2 k1) z1)
				(λ (n rel)
					`(!! word_quoUniqueD r s (Lsyl abpD_divNat ,rel) ,z1-nat ,(pth known-bits 'anr 'anl) ,rel ,(snd known)))))
		(theorem F skvMulE ((G class) (a b w x y z v set)) (fun2 "yb_mul" "w" "paRem (pMul x y) (pow2 w) z")
			(outcome values2 8 'w1 '(paRem (pMul x1 y1) (pow2 w1) z1) same-rem))
		(theorem F skvDivuE ((G class) (a b w x y z v set) (bound r s set)) (fun2 "yb_divu" "w" "word_div x y z")
			(outcome values2 9 'w1 '(word_div x1 y1 z1)
				(λ (n rel)
					`(!! word_quoUniqueD r s (Lsyl abpD_divNat ,rel) ,z1-nat ,(pth known-bits 'anr 'anl) ,rel ,(snd known)))))
		(theorem F skvRemuE ((G class) (a b w x y z v set)) (fun2 "yb_remu" "w" "(pNat y /\\ paRem x y z)")
			(outcome values2 10 'w1 '(paRem x1 y1 z1)
				(λ (n rel)
					`(Lmpd ,(pth known 'anr 'anr) (Lmpd ,rel (Lmpd ,(pth known-bits 'anr 'anl) (Lmpd ,z1-nat (Lsyl word_remUnique ,(pth known 'anr 'anl)))))))))

		(theorem F skvIntI ((F G N class) (z set) (hN #"xSet N")) #"yb_bits N z /\ (yb_int2 F G N z \/ yb_int1 F G N z) -> yb_int F G (pr (yb_bv N) z)"
			(put-names '() `((n1 hN) (z1 ,V))
				(λ (lf eq)
					`(iand (iand ,(eq #f '(pr (yb_bv n1) z1)) ,(lf '(yb_bits n1 z1) 'anl)) (orld (orld ,(lf '(or (yb_int2 F G n1 z1) (yb_int1 F G n1 z1)) 'anr)))))))
		# The op at sets, by its result R in the context of the known operands and the result: INTRO shows the outcome
		(define (int-op-of arm width intro only)
			`(!! skvIntOp v i n e mEqId
				(iand anl (iand (La1i ,(pS `(xSetP ,(num 0) ,width) V))
					(Lsyl (,(if (= arm 3) 'skvWideI 'skvIntI) ,width) (iand ,(pth 'anr 'anr 'anl) ,(case arm ((1) `(orrd ,intro)) ((2) `(orld ,intro)) (else intro))))))
				(Lcom12 (Lsyl (Lcom12 ,only) (iand ,(pth 'anr 'anl 'anl) ,(snd 'anr))))))
		(define (int-op arm intro only) (int-op-of arm V intro only))
		(define at2-given `(iand (Lsyl skv_val ,(pth 'anr 'anl 'anl 'anl)) (Lsyl skv_val ,(pth 'anr 'anl 'anl 'anr))))
		(define (op2 op width rel)
			(string-append "(xSet H /\\ xSet M) /\\ (((skv_is G a (pr (yb_bv w) x) /\\ skv_is G b (pr (yb_bv w) y)) /\\ (pNat x /\\ pNat y)) /\\ (yb_bits " width " z /\\ " rel ")) -> skv_op P (" op " a b) H M G (pr (yb_bv " width ") z) H M"))
		(theorem F skvAddS ((P H M G class) (a b w x y z set) (bound v i n e set)) (op2 "yb_add" "w" "paRem (pAdd x y) (pow2 w) z")
			(int-op 2 `(Lsyl abp_int2Add (iand ,at2-given ,(pth 'anr 'anr 'anr))) 'skvAddE))
		(theorem F skvSubS ((P H M G class) (a b w x y z set) (bound v i n e set))
			(op2 "yb_sub" "w" "((pNat x /\\ pNat y) /\\ paRem (pAdd z y) (pow2 w) x)")
			(int-op 2 `(Lsyl abp_int2Sub (iand ,at2-given ,(pth 'anr 'anr 'anr 'anr))) 'skvSubE))
		(theorem F skvEqS ((P H M G class) (a b w x y z set) (bound v i n e set)) (op2 "yb_eq" "u1" "(x = y /\\ z = u1 \\/ ~ x = y /\\ z = mz)")
			(int-op-of 2 (num 1) `(Lsyl abp_int2Eq (iand ,at2-given ,(pth 'anr 'anr 'anr))) 'skvEqE))
		(theorem F skvLtuS ((P H M G class) (a b w x y z set) (bound v i n e set)) (op2 "yb_ltu" "u1" "(paLT x y /\\ z = u1 \\/ ~ paLT x y /\\ z = mz)")
			(int-op-of 2 (num 1) `(Lsyl abp_int2Ltu (iand ,at2-given ,(pth 'anr 'anr 'anr))) 'skvLtuE))
		(theorem F skvMulS ((P H M G class) (a b w x y z set) (bound v i n e set)) (op2 "yb_mul" "w" "paRem (pMul x y) (pow2 w) z")
			(int-op 2 `(Lsyl abp_int2Mul (iand ,at2-given ,(pth 'anr 'anr 'anr))) 'skvMulE))
		(theorem F skvDivuS ((P H M G class) (a b w x y z set) (bound v i n e r s set)) (op2 "yb_divu" "w" "word_div x y z")
			(int-op 2 `(Lsyl abp_int2Divu (iand ,at2-given ,(pth 'anr 'anr 'anr))) '(!! skvDivuE r s)))
		(theorem F skvRemuS ((P H M G class) (a b w x y z set) (bound v i n e set)) (op2 "yb_remu" "w" "(pNat y /\\ paRem x y z)")
			(int-op 2 `(Lsyl abp_int2Remu (iand ,at2-given ,(pth 'anr 'anr 'anr 'anr))) 'skvRemuE))

		# The same at classes: SPECS names the operands, the goal is the op's statement WHOLE -> GOAL at these names
		(define (at-names specs whole goal small)
			(with-sets specs (λ (d lf rl eq) (lf goal `(Lsyl ,small ,(rl whole (up d)))))))
		(define (name-of . path) `(Lsyl skv_name ,(apply pth (cons 'Lid path))))
		(define (nat-of . path) `(Lsyl abpD_natSet ,(apply pth (cons 'Lid path))))
		(define (public2 op width rel small)
			(at-names
				`((a ,(name-of 'anr 'anl 'anl 'anl)) (b ,(name-of 'anr 'anl 'anl 'anr)) (w (La1i hW)) (x ,(nat-of 'anr 'anl 'anr 'anl)) (y ,(nat-of 'anr 'anl 'anr 'anr))
					(z ,(nat-of 'anr 'anr 'anl 'anr 'anl)))
				`(and (and (xSet H) (xSet M)) (and (and (and (skv_is G a (pr (yb_bv w) x)) (skv_is G b (pr (yb_bv w) y))) (and (pNat x) (pNat y))) (and (yb_bits ,width z) ,rel)))
				`(skv_op P (,op a b) H M G (pr (yb_bv ,width) z) H M) small))
		(theorem F pub skv_opAdd ((P H M G A B W X Y Z class) (hW #"xSet W"))
			#"(xSet H /\ xSet M) /\ (((skv_is G A (pr (yb_bv W) X) /\ skv_is G B (pr (yb_bv W) Y)) /\ (pNat X /\ pNat Y)) /\ (yb_bits W Z /\ paRem (pAdd X Y) (pow2 W) Z)) -> skv_op P (yb_add A B) H M G (pr (yb_bv W) Z) H M"
			(public2 'yb_add 'w '(paRem (pAdd x y) (pow2 w) z) '(!! skvAddS v i n e)))
		(theorem F pub skv_opSub ((P H M G A B W X Y Z class) (hW #"xSet W"))
			#"(xSet H /\ xSet M) /\ (((skv_is G A (pr (yb_bv W) X) /\ skv_is G B (pr (yb_bv W) Y)) /\ (pNat X /\ pNat Y)) /\ (yb_bits W Z /\ paRem (pAdd Z Y) (pow2 W) X)) -> skv_op P (yb_sub A B) H M G (pr (yb_bv W) Z) H M"
			(public2 'yb_sub 'w '(paRem (pAdd z y) (pow2 w) x)
				`(Lsyl (!! skvSubS v i n e) (iand anl (iand ,(fst 'anr) (iand ,(pth 'anr 'anr 'anl) (iand ,(pth 'anr 'anl 'anr) ,(pth 'anr 'anr 'anr))))))))
		(theorem F pub skv_opMul ((P H M G A B W X Y Z class) (hW #"xSet W"))
			#"(xSet H /\ xSet M) /\ (((skv_is G A (pr (yb_bv W) X) /\ skv_is G B (pr (yb_bv W) Y)) /\ (pNat X /\ pNat Y)) /\ (yb_bits W Z /\ paRem (pMul X Y) (pow2 W) Z)) -> skv_op P (yb_mul A B) H M G (pr (yb_bv W) Z) H M"
			(public2 'yb_mul 'w '(paRem (pMul x y) (pow2 w) z) '(!! skvMulS v i n e)))
		(theorem F pub skv_opDivu ((P H M G A B W X Y Z class) (hW #"xSet W"))
			#"(xSet H /\ xSet M) /\ (((skv_is G A (pr (yb_bv W) X) /\ skv_is G B (pr (yb_bv W) Y)) /\ (pNat X /\ pNat Y)) /\ (yb_bits W Z /\ word_div X Y Z)) -> skv_op P (yb_divu A B) H M G (pr (yb_bv W) Z) H M"
			(public2 'yb_divu 'w '(word_div x y z) '(!! skvDivuS v i n e r s)))
		(theorem F pub skv_opRemu ((P H M G A B W X Y Z class) (hW #"xSet W"))
			#"(xSet H /\ xSet M) /\ (((skv_is G A (pr (yb_bv W) X) /\ skv_is G B (pr (yb_bv W) Y)) /\ (pNat X /\ pNat Y)) /\ (yb_bits W Z /\ paRem X Y Z)) -> skv_op P (yb_remu A B) H M G (pr (yb_bv W) Z) H M"
			(public2 'yb_remu 'w '(paRem x y z)
				`(Lsyl (!! skvRemuS v i n e) (iand anl (iand ,(fst 'anr) (iand ,(pth 'anr 'anr 'anl) (iand ,(pth 'anr 'anl 'anr 'anr) ,(pth 'anr 'anr 'anr))))))))

		# The word of a test, of 1 bit
		(theorem F skvWidth1 () #"(pNat u1 /\ paLT mz u1) /\ ~ paLT u40 u1" (proof (by lia)))
		(theorem F skvBit ((Z class)) #"pNat Z /\ paLT Z u2 -> yb_bits u1 Z"
			`(iand (La1i skvWidth1) (iand anl (mpbird (La1i (ordLtCongR abp_pow1)) anr))))
		(theorem F skvBit1 () #"pNat u1 /\ paLT u1 u2" (proof (by lia)))
		(theorem F skvBit0 () #"pNat mz /\ paLT mz u2" (proof (by lia)))
		(theorem F skvBitC ((Z K class)) #"Z = K -> (yb_bits u1 Z <-> yb_bits u1 K)" (proof (by congr)))
		(theorem F skvTestBits ((p wff) (Z class)) #"p /\ Z = u1 \/ ~ p /\ Z = mz -> yb_bits u1 Z"
			`(eori (mpbird (Lsyl skvBitC anr) (La1i (ax_mp skvBit1 skvBit))) (mpbird (Lsyl skvBitC anr) (La1i (ax_mp skvBit0 skvBit)))))
		# eq and ltu, of the word Z by the test TERM
		(define (public-test op term small)
			(at-names
				`((a ,(name-of 'anr 'anl 'anl 'anl)) (b ,(name-of 'anr 'anl 'anl 'anr)) (w (La1i hW)) (x ,(nat-of 'anr 'anl 'anr 'anl)) (y ,(nat-of 'anr 'anl 'anr 'anr))
					(z ,(nat-of 'anr 'anr 'anl 'anr 'anl)))
				`(and (and (xSet H) (xSet M)) (and (and (and (skv_is G a (pr (yb_bv w) x)) (skv_is G b (pr (yb_bv w) y))) (and (pNat x) (pNat y)))
					(and (yb_bits u1 z) (or (and ,term (= z u1)) (and (not ,term) (= z mz))))))
				`(skv_op P (,op a b) H M G (pr (yb_bv u1) z) H M) small))
		(define (with-bit p) `(Lsyl ,p (iand anl (iand ,(fst 'anr) (iand (Lsyl skvTestBits ,(snd 'anr)) ,(snd 'anr))))))
		(theorem F skvOpEq ((P H M G A B W X Y Z class) (hW #"xSet W"))
			#"(xSet H /\ xSet M) /\ (((skv_is G A (pr (yb_bv W) X) /\ skv_is G B (pr (yb_bv W) Y)) /\ (pNat X /\ pNat Y)) /\ (yb_bits u1 Z /\ (X = Y /\ Z = u1 \/ ~ X = Y /\ Z = mz))) -> skv_op P (yb_eq A B) H M G (pr (yb_bv u1) Z) H M"
			(public-test 'yb_eq '(= x y) '(!! skvEqS v i n e)))
		(theorem F skvOpLtu ((P H M G A B W X Y Z class) (hW #"xSet W"))
			#"(xSet H /\ xSet M) /\ (((skv_is G A (pr (yb_bv W) X) /\ skv_is G B (pr (yb_bv W) Y)) /\ (pNat X /\ pNat Y)) /\ (yb_bits u1 Z /\ (paLT X Y /\ Z = u1 \/ ~ paLT X Y /\ Z = mz))) -> skv_op P (yb_ltu A B) H M G (pr (yb_bv u1) Z) H M"
			(public-test 'yb_ltu '(paLT x y) '(!! skvLtuS v i n e)))
		(theorem F pub skv_opEq ((P H M G A B W X Y Z class) (hW #"xSet W"))
			#"(xSet H /\ xSet M) /\ (((skv_is G A (pr (yb_bv W) X) /\ skv_is G B (pr (yb_bv W) Y)) /\ (pNat X /\ pNat Y)) /\ (X = Y /\ Z = u1 \/ ~ X = Y /\ Z = mz)) -> skv_op P (yb_eq A B) H M G (pr (yb_bv u1) Z) H M"
			(with-bit '(skvOpEq hW)))
		(theorem F pub skv_opLtu ((P H M G A B W X Y Z class) (hW #"xSet W"))
			#"(xSet H /\ xSet M) /\ (((skv_is G A (pr (yb_bv W) X) /\ skv_is G B (pr (yb_bv W) Y)) /\ (pNat X /\ pNat Y)) /\ (paLT X Y /\ Z = u1 \/ ~ paLT X Y /\ Z = mz)) -> skv_op P (yb_ltu A B) H M G (pr (yb_bv u1) Z) H M"
			(with-bit '(skvOpLtu hW)))

		(define (op1 op width cond rel)
			(string-append "(xSet H /\\ xSet M) /\\ ((skv_is G a (pr (yb_bv w) x) /\\ " cond ") /\\ (yb_bits " width " z /\\ " rel ")) -> skv_op P (" op " k a) H M G (pr (yb_bv " width ") z) H M"))
		(define at1-given `(Lsyl skv_val ,(pth 'anr 'anl 'anl)))
		(define the-rel (pth 'anr 'anr 'anr))
		(theorem F skvTruncS ((P H M G class) (a k w x z set) (bound v i n e set)) (op1 "yb_trunc" "k" "(pNat x /\\ ~ paLT w k)" "paRem x (pow2 k) z")
			(int-op 1 `(Lsyl abp_int1Trunc (iand ,at1-given (iand ,(pth 'anr 'anl 'anr 'anr) ,the-rel))) 'skvTruncE))
		(theorem F skvShlS ((P H M G class) (a k w x z set) (bound v i n e set)) (op1 "yb_shl" "w" "pNat x" "paRem (pMul x (pow2 k)) (pow2 w) z")
			(int-op 1 `(Lsyl abp_int1Shl (iand ,at1-given ,the-rel)) 'skvShlE))
		(theorem F skvLshrS ((P H M G class) (a k w x z set) (bound v i n e set)) (op1 "yb_lshr" "w" "pNat x" "word_div x (pow2 k) z")
			(int-op 1 `(Lsyl abp_int1Lshr (iand ,at1-given ,the-rel)) '(!! skvLshrE i n)))
		(theorem F skvZextS ((P H M G class) (a k w x set) (bound v i n e set))
			#"(xSet H /\ xSet M) /\ ((skv_is G a (pr (yb_bv w) x) /\ (pNat x /\ ~ paLT k w)) /\ yb_bits k x) -> skv_op P (yb_zext k a) H M G (pr (yb_bv k) x) H M"
			`(!! skvIntOp v i n e mEqId
				(iand anl (iand (La1i (xSetP ,BV ,V))
					(Lsyl (skvIntI ,V) (iand ,(snd 'anr) (orrd (Lsyl abp_int1Zext (iand ,at1-given ,(pth 'anr 'anl 'anr 'anr))))))))
				(Lcom12 (Lsyl (Lcom12 skvZextE) (iand ,(pth 'anr 'anl 'anl) (iand ,(snd 'anr) ,refl))))))
		(define unary-names `((k (La1i hK)) (a ,(name-of 'anr 'anl 'anl)) (w (La1i hW))))
		(define (public1 op width cond x-nat rel small)
			(at-names (append unary-names `((x ,x-nat) (z ,(nat-of 'anr 'anr 'anl 'anr 'anl))))
				`(and (and (xSet H) (xSet M)) (and (and (skv_is G a (pr (yb_bv w) x)) ,cond) (and (yb_bits ,width z) ,rel)))
				`(skv_op P (,op k a) H M G (pr (yb_bv ,width) z) H M) small))
		(theorem F pub skv_opTrunc ((P H M G K A W X Z class) (hK #"xSet K") (hW #"xSet W"))
			#"(xSet H /\ xSet M) /\ ((skv_is G A (pr (yb_bv W) X) /\ (pNat X /\ ~ paLT W K)) /\ (yb_bits K Z /\ paRem X (pow2 K) Z)) -> skv_op P (yb_trunc K A) H M G (pr (yb_bv K) Z) H M"
			(public1 'yb_trunc 'k '(and (pNat x) (not (paLT w k))) (nat-of 'anr 'anl 'anr 'anl) '(paRem x (pow2 k) z) '(!! skvTruncS v i n e)))
		(theorem F pub skv_opShl ((P H M G K A W X Z class) (hK #"xSet K") (hW #"xSet W"))
			#"(xSet H /\ xSet M) /\ ((skv_is G A (pr (yb_bv W) X) /\ pNat X) /\ (yb_bits W Z /\ paRem (pMul X (pow2 K)) (pow2 W) Z)) -> skv_op P (yb_shl K A) H M G (pr (yb_bv W) Z) H M"
			(public1 'yb_shl 'w '(pNat x) (nat-of 'anr 'anl 'anr) '(paRem (pMul x (pow2 k)) (pow2 w) z) '(!! skvShlS v i n e)))
		(theorem F pub skv_opLshr ((P H M G K A W X Z class) (hK #"xSet K") (hW #"xSet W"))
			#"(xSet H /\ xSet M) /\ ((skv_is G A (pr (yb_bv W) X) /\ pNat X) /\ (yb_bits W Z /\ word_div X (pow2 K) Z)) -> skv_op P (yb_lshr K A) H M G (pr (yb_bv W) Z) H M"
			(public1 'yb_lshr 'w '(pNat x) (nat-of 'anr 'anl 'anr) '(word_div x (pow2 k) z) '(!! skvLshrS v i n e)))
		(theorem F pub skv_opZext ((P H M G K A W X class) (hK #"xSet K") (hW #"xSet W"))
			#"(xSet H /\ xSet M) /\ ((skv_is G A (pr (yb_bv W) X) /\ (pNat X /\ ~ paLT K W)) /\ yb_bits K X) -> skv_op P (yb_zext K A) H M G (pr (yb_bv K) X) H M"
			(at-names (append unary-names `((x ,(nat-of 'anr 'anl 'anr 'anl))))
				'(and (and (xSet H) (xSet M)) (and (and (skv_is G a (pr (yb_bv w) x)) (and (pNat x) (not (paLT k w)))) (yb_bits k x)))
				'(skv_op P (yb_zext k a) H M G (pr (yb_bv k) x) H M) '(!! skvZextS v i n e)))

		# -- The ops of words of 32 and 64 bits

		(define wides
			'(("And" 11 yb_and abp_isAnd abp_andOne abp_wide2And) ("Or" 12 yb_or abp_isOr abp_orOne abp_wide2Or)
				("Xor" 13 yb_xor abp_isXor abp_xorOne abp_wide2Xor) ("ShlBy" 14 yb_shlBy abp_isShl abp_shlOne abp_wide2ShlBy)
				("LshrBy" 15 yb_lshrBy abp_isLshr abp_lshrOne abp_wide2LshrBy)))
		(define (add u kind name binders stmt proof)
			(put u 'decls (cons (list 'theorem name kind (assert-text "theorem" name binders stmt) (cons proof binders)) (get u 'decls '()))))
		(define (wide-rel rel w x y z) (str "(yb_wide " w " /\\ " rel " " w " " x " " y " " z ")"))
		(define (name a b) (string->symbol (str a b)))
		(define z1-bits (λ (n) `(iand ,(fst known-bits) (iand ,z1-nat (mpbid (Lsyl abpD_ltPowC ,n) ,(pth (at 3 1) 'anr 'anr 'anr))))))
		(theorem F skvWideI ((F G N class) (z set) (hN #"xSet N")) #"yb_bits N z /\ yb_wide2 F G N z -> yb_int F G (pr (yb_bv N) z)"
			(put-names '() `((n1 hN) (z1 ,V))
				(λ (lf eq)
					`(iand (iand ,(eq #f '(pr (yb_bv n1) z1)) ,(lf '(yb_bits n1 z1) 'anl)) (orld (orrd ,(lf '(yb_wide2 F G n1 z1) 'anr)))))))
		(define F
			(fold
				(λ (u w)
					(apply
						(λ (n tag op rel one intro)
							(let* ((e (name (str "skv" n) "E")) (s (name (str "skv" n) "S"))
									(u (add u 'local e '((G class) (a b w x y z v set)) (fun2 (str op) "w" (wide-rel rel "w" "x" "y" "z"))
											(outcome values-wide tag 'w1 `(,rel w1 x1 y1 z1)
												(λ (n p) `(Lmpd ,(pth known 'anr 'anr) (Lmpd ,p (Lsyl ,one (iand ,(z1-bits n) ,known-bits))))))))
									(u (add u 'local s '((P H M G class) (a b w x y z set) (bound v i n e set)) (op2 (str op) "w" (wide-rel rel "w" "x" "y" "z"))
											(int-op 3 `(Lsyl ,intro (iand (iand ,at2-given ,(pth 'anr 'anr 'anr 'anl)) ,(pth 'anr 'anr 'anr 'anr))) e))))
								(add u 'pub (name "skv_op" n) '((P H M G A B W X Y Z class) (hW #"xSet W"))
									(str "(xSet H /\\ xSet M) /\\ (((skv_is G A (pr (yb_bv W) X) /\\ skv_is G B (pr (yb_bv W) Y)) /\\ (pNat X /\\ pNat Y)) /\\ (yb_bits W Z /\\ "
										(wide-rel rel "W" "X" "Y" "Z") ")) -> skv_op P (" op " A B) H M G (pr (yb_bv W) Z) H M")
									(public2 op 'w `(and (yb_wide w) (,rel w x y z)) `(!! ,s v i n e)))))
						w))
				F wides))
))
