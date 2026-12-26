# What the items of rank 0 are made of: the widths and names of the types, the words of a record, the cases of `blt_let` and the prices
(define-library (backend baseline proof made)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx lib context) tr mp*)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) el-ex)
		(backend object proof tac)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(prefix (only (backend baseline proof listed) F) backend/baseline/proof/listed:)
		(prefix (only (backend baseline proof ledger) F) backend/baseline/proof/ledger:)
		(prefix (only (backend baseline proof lengths) F) backend/baseline/proof/lengths:)
		(prefix (only (backend baseline proof recorded) F) backend/baseline/proof/recorded:))
	(export F on from same sym with use-at ands cases nest text priced short tested)
	(begin
		(define F (unit "backend/baseline/proof/made"))
		(import-unit F backend/baseline/proof/listed:F)
		(import-unit F backend/baseline/proof/ledger:F)
		(import-unit F backend/baseline/proof/lengths:F)
		(import-unit F backend/baseline/proof/recorded:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define same '(La1i mEqId))
		(define (sym p) `(opsSym ,p))
		# What stands in the context as E. x P stays there as T., for the name x to be free of it
		(theorem F ble_opened ((G Q wff) (bound x set) (P (wff x)) (h #"(G /\ T.) /\ P -> Q")) #"G /\ E. x P -> Q"
			'(imp (Lcom12 (eex (Lcom12 (exp (Lsyl h (iand (iand anl (La1i tru)) anr))))))))
		(theorem F ble_openedR ((G A Q wff) (bound x set) (P (wff x)) (h #"(G /\ (A /\ T.)) /\ P -> Q")) #"G /\ (A /\ E. x P) -> Q"
			'(Lsyl (!! ble_opened x (Lsyl h (iand (iand (Lsyl anl (Lsyl anl anl)) (iand (Lsyl anr (Lsyl anl anl)) (La1i tru))) anr))) (iand (iand anl (Lsyl anl anr)) (Lsyl anr anr))))
		(theorem F ble_openedL ((A B Q wff) (bound x set) (P (wff x)) (h #"((A /\ T.) /\ B) /\ P -> Q")) #"(A /\ E. x P) /\ B -> Q"
			'(Lsyl (!! ble_opened x (Lsyl h (iand (iand (iand (Lsyl anl (Lsyl anl anl)) (La1i tru)) (Lsyl anr (Lsyl anl anl))) anr))) (iand (iand (Lsyl anl anl) anr) (Lsyl anr anl))))
		# From E, which proves E. x P, with BODY in the context with P behind it
		(define (with x e body)
			(cond
				((equal? e 'anr) `(!! ble_opened ,x ,body))
				((equal? e '(Lsyl anr anr)) `(!! ble_openedR ,x ,body))
				((equal? e (from 0 'anl 'anr)) `(!! ble_openedL ,x ,body))
				(else `(Lmpd ,e (Lcom12 (!! eex ,x (Lcom12 (exp ,body))))))))
		# from HYP : G -> A. w P with BODY : P /\ w = T -> Q, where IS-SET proves that T is a set
		(define (use-at w is-set hyp body) `(Lsyl (!! eex ,w Lid) (Lmpd (La1i ,is-set) (Lsyl (!! exim ,w) (Lsyl (!! alimi ,w (exp ,body)) ,hyp)))))
		(define (ands ps) (if (null? (cdr ps)) (car ps) `(iand ,(car ps) ,(ands (cdr ps)))))
		(define (cases p ks) `(Lmpd ,p ,(fold (λ (l r) `(eord ,l ,r)) `(exp ,(car ks)) (map (λ (k) `(exp ,k)) (cdr ks)))))
		# the disjunct I of N in `a \/ (b \/ (c ..`
		(define (nest i n p) (cond ((= n 1) p) ((= i 0) `(orld ,p)) (else `(orrd ,(nest (- i 1) (- n 1) p)))))
		(define (text n)
			(cond ((assv n '((0 . "mz") (1 . "u1") (2 . "u2") (4 . "u4") (8 . "u8") (16 . "u10") (32 . "u20"))) => cdr) ((even? n) (str "(Tb0 " (text (quotient n 2)) ")")) (else (str "(Tb1 " (text (quotient n 2)) ")"))))

		# --Every number is the value of a term
		(define (natv-is m b) (str "(sx_isNat " m #" /\ natv " m " = " b ")"))
		(theorem F ble_natvC ((X B class) (m set)) (str "m = X -> (" (natv-is "m" "B") " <-> " (natv-is "X" "B") ")") (proof (by congr)))
		(theorem F ble_natvAt ((X B class) (bound m set) (hX "xSet X")) (str (natv-is "X" "B") " -> E. m " (natv-is "m" "B")) '(!! xPut m hX (mpbird (Lsyl ble_natvC anr) anl)))
		(theorem F ble_natvTo ((B class) (bound n m set)) (str "E. n " (natv-is "n" "B") " -> E. m " (natv-is "m" "B")) '(!! eex n (ble_natvAt xSetS)))
		(theorem F ble_natvMore ((B class) (bound n m set)) (str "E. n " (natv-is "n" "B") " -> E. m " (natv-is "m" "(ms B)"))
			`(!! eex n (Lsyl (ble_natvAt (ax_mp ws_setSet nat_incSet)) (iand (Lsyl nat_incTy anl) ,(tr '(Lsyl sxa_incV anl) '(Lsyl Tsuceq anr))))))
		(theorem F ble_natvSomeC ((A B class) (bound m set)) (str "A = B -> (E. m " (natv-is "m" "A") " <-> E. m " (natv-is "m" "B") ")") (proof (by congr)))
		(theorem F ble_natvOn ((A class) (bound x y n m set)) (str "pNat A -> E. n " (natv-is "n" "A"))
			'(!! interpInd x y ble_natvSomeC ble_natvSomeC ble_natvSomeC ble_natvSomeC (ax_mp (iani sx_isNat_Z natv_Z) (ble_natvAt sx_Z_set))
				(a1i (Lsyl (!! ble_natvTo m n) (!! ble_natvMore n m)))))
		(theorem F ble_natvOf ((A class) (bound m set)) (str "pNat A -> E. m " (natv-is "m" "A")) (named '(!! ble_natvOn x1 y1 m n1)))
		(theorem F ble_natEx ((A class) (bound x set)) "pNat A -> E. x x = A" '(!! eximi x anr))
		(theorem F ble_natSet ((A class)) "pNat A -> xSet A" '(!! eximi a anr))

		# --Widths, names and what is known of the types `G`: `D` has the widths, and every name is one that the state can hold
		(theorem F ble_bvC ((M N class) (m set)) "M = N -> (yb_bv m = yb_bv M <-> yb_bv m = yb_bv N)" (proof (by congr)))
		(theorem F ble_bvInj ((N class) (m set) (bound n set)) #"pNat N /\ yb_bv m = yb_bv N -> m = N"
			(with 'n '(Lsyl ble_natEx anl) (tr `(Lsyl anr (xInjD ,(num 0) xSetS ,(num 0) xSetS (mpbird (Lsyl ble_bvC anr) (Lsyl anr anl)))) 'anr)))
		(def F ble_wide ((T W class) (dummy m set)) wff #"A. m (T = yb_bv m -> W = m /\ blv_width m)")
		(def F ble_agrees ((G D class) (dummy x n t set)) wff
			#"A. x A. n (pr x (yb_bv n) e. G -> pr x n e. D /\ blv_width n) /\ A. x A. t (pr x t e. G -> blv_isName x)")
		(theorem F ble_widthC ((A B class)) "A = B -> (blv_width A <-> blv_width B)" (proof (by congr)))
		(theorem F ble_widthNat ((N class)) "blv_width N -> pNat N" 'anl)
		(theorem F ble_positiveLia ((N class)) #"pNat N /\ paLT mz N -> ~ N = mz" (proof (by lia :cert (gt ((0 1))))))
		(theorem F ble_widthIs ((N class)) "blv_width N -> blt_isWidth N"
			'(iand (iand anl (Lsyl ble_positiveLia (iand anl (Lsyl anl anr)))) (Lsyl anr anr)))
		(theorem F ble_wideAs ((T W N class)) #"(T = yb_bv N /\ blv_width N) /\ W = N -> ble_wide T W"
			(let ((is `(Lsyl ble_bvInj (iand (Lsyl ble_widthNat ,(from 1 'anl 'anr)) ,(tr (sym 'anr) (from 1 'anl 'anl))))))
				(named `(!! ialda m (iand ,(tr (from 1 'anr) (sym is)) (mpbird (Lsyl ble_widthC ,is) ,(from 1 'anl 'anr)))))))
		(theorem F ble_wideCode ((T W class) (s set)) "T = yb_code s -> ble_wide T W"
			(named `(!! ialda m (sylc absurd (La1i ,(ne 1 0)) (Lsyl anl (xInjD ,(num 1) xSetS ,(num 0) xSetS ,(tr (sym 'anl) 'anr)))))))
		(theorem F ble_agreesC ((G T class) (x t set)) "t = T -> ((pr x t e. G -> blv_isName x) <-> (pr x T e. G -> blv_isName x))" (proof (by congr)))
		(theorem F ble_agreesName ((G D T class) (bound x set) (hT "xSet T")) #"ble_agrees G D /\ pr x T e. G -> blv_isName x"
			(named `(!! opsUse t (La1i hT) (Lmpd (Lsyl anr anl) (mpbid (Lsyl ble_agreesC anr) (Lsyl (!! eal t) (Lsyl (!! eal x) ,(from 1 'anl 'anr))))))))
		(theorem F ble_agreesAt ((G D class) (bound x n set)) #"ble_agrees G D /\ pr x (yb_bv n) e. G -> pr x n e. D /\ blv_width n"
			(named '(Lmpd anr (Lsyl (!! eal n) (Lsyl (!! eal x) (Lsyl anl anl))))))
		(theorem F ble_nameLia ((N class)) (str #"pNat N /\ ~ paLT " (text 4000) " N -> paLT N " (text 4096)) (proof (by lia :cert ((0 1)))))
		(theorem F ble_nameC ((A B class)) "A = B -> (bls_isName A <-> bls_isName B)" (proof (by congr)))
		(theorem F ble_nameOf ((A class) (bound m set)) #"blv_isName A -> E. m (blt_isName m /\ natv m = A)"
			`(Lmpd (Lsyl (!! ble_natvOf m) anl) (!! eximd m (exp (iand (iand (Lsyl anl anr)
				(mpbird (Lsyl ble_nameC (Lsyl anr anr)) (Lsyl (iand anl ble_nameLia) anl))) (Lsyl anr anr))))))
		(theorem F ble_memD ((A Y N D class)) #"pr A N e. D /\ Y = A -> pr Y N e. D"
			`(mpbird (Lsyl ble_elC (iand anr ,same)) anl))
		# where the width is a number
		(define has #"(ble_agrees G D /\ pNat N) /\ pr x (yb_bv N) e. G -> ")
		(theorem F ble_typeC ((G M N class) (x set)) "M = N -> (pr x (yb_bv M) e. G <-> pr x (yb_bv N) e. G)" (proof (by congr)))
		(define (has-by lemma) (λ (body) (with 'n '(Lsyl ble_natEx (Lsyl anr anl)) (body `(Lsyl ,lemma (iand ,(from 1 'anl 'anl) (mpbird (Lsyl ble_typeC anr) ,(from 1 'anr))))))))
		(theorem F ble_agreesWord ((G D N class) (bound x set)) (str has "blv_isName x") (named ((has-by `(ble_agreesName (xSetP ,(num 0) xSetS))) (λ (p) p))))
		(theorem F ble_agreesHas ((G D N class) (bound x set)) (str has "pr x N e. D") (named ((has-by 'ble_agreesAt) (λ (p) `(mpbid (Lsyl ble_elC (iand ,same anr)) ,(fst p))))))

		# --Records
		(theorem F ble_putC ((I J N X Y A B C V class)) #"I = J /\ X = Y -> blv_put I N X A B C V = blv_put J N Y A B C V" (proof (by congr)))
		(theorem F ble_putAs ((R I N X Y A B C V class)) #"R = blv_put I N X A B C V /\ Y = X -> R = blt_put I N Y A B C V"
			(tr 'anl `(Lsyl ble_putC (iand ,same ,(sym 'anr)))))
		(theorem F ble_putIs ((R I N X Y A B C V class)) #"(R = blv_put (pAdd mz I) N X A B C V /\ Y = X) /\ pNat I -> R = blt_put I N Y A B C V"
			(tr '(Lsyl anl anl) `(Lsyl ble_putC (iand (Dadd01 anr) ,(sym '(Lsyl anr anl))))))
		# the words of a record are numbers
		(def F ble_fields ((R class) (dummy i n a b c d v set)) wff #"E. i E. n E. a E. b E. c E. d E. v (R = blv_put i n a b c d v /\ (pNat b /\ pNat v))")
		(theorem F ble_numbersC ((A B C D class)) #"A = C /\ B = D -> (pNat A /\ pNat B <-> pNat C /\ pNat D)" (proof (by congr)))
		(theorem F ble_fieldsAt ((R I N X B C D V class) (bound i n a b c d v set)
				(hI "xSet I") (hN "xSet N") (hX "xSet X") (hB "xSet B") (hC "xSet C") (hD "xSet D") (hV "xSet V"))
			#"ble_fields R -> R = blv_put I N X B C D V -> pNat B /\ pNat V"
			(let* ((sets (λ (l) (if (null? (cdr l)) (car l) `(xSetP ,(car l) ,(foldr (λ (h t) (if t `(xSetP ,h ,t) h)) #f (cdr l))))))
					(inj (λ (h rest p) `(xInjD xSetS ,(sets (map (λ (_) 'xSetS) rest)) ,h ,(sets rest) ,p)))
					(e0 (tr (sym '(Lsyl anl anl)) 'anr)) (e1 (snd (inj 'hI '(hN hX hB hC hD hV) e0))) (e2 (snd (inj 'hN '(hX hB hC hD hV) e1)))
					(e3 (snd (inj 'hX '(hB hC hD hV) e2))) (e4 (inj 'hB '(hC hD hV) e3)) (e5 (snd (inj 'hC '(hD hV) (snd e4)))) (e6 (snd (inj 'hD '(hV) e5))))
				(named (el-ex '(i n a b c d v) `(exp (mpbid (Lsyl ble_numbersC (iand ,(fst e4) ,e6)) (Lsyl anr anl)))))))

		# --An item that binds a name
		(define (tail3 y z u i d) (str "((blt_isName " u #" /\ natv " u " = " d #") /\ blt_ternary " i " " y " " z " " u " O W)"))
		(define (tail2 y z i n c d) (str "((blt_isName " z #" /\ natv " z " = " c #") /\ (blt_binary D " i " " n " " y " " z #" O W \/ E. u1 " (tail3 y z "u1" i d) "))"))
		(define (tail1 y i n b c d v)
			(str "((blt_isName " y #" /\ natv " y " = " b #") /\ (blt_unary D " i " " n " " v " " y #" O W \/ E. z1 " (tail2 y "z1" i n c d) "))"))
		(define (head i n b c d v) (str "(R = blt_put " i " " n " (natv m) " b " " c " " d " " v #" /\ blt_isName m)"))
		(define (let-text i n b c d v) (str "(" (head i n b c d v) #" /\ (blt_none " i " " n " " b " " v #" O W \/ E. y1 " (tail1 "y1" i n b c d v) "))"))
		(define caps '("I" "N" "B" "C" "A" "V"))
		(define head-is (apply head caps))
		(theorem F ble_letC ((D R O W I N B C A V class) (m i n b c d v set) (bound y1 z1 u1 set))
			(str #"i = I /\ (n = N /\ (b = B /\ (c = C /\ (d = A /\ v = V)))) -> (" (let-text "i" "n" "b" "c" "d" "v") " <-> " (apply let-text caps) ")") (proof (by congr)))
		(theorem F ble_letIs ((D R O W I N B C A V class) (m set) (bound y1 z1 u1 set)
				(hI "xSet I") (hN "xSet N") (hB "xSet B") (hC "xSet C") (hA "xSet A") (hV "xSet V")) (str (apply let-text caps) " -> blt_let D R m O W")
			(named (foldr (λ (x p) `(!! xPut ,(car x) ,(cadr x) ,p)) `(mpbird (Lsyl (!! ble_letC y1 z1 u1) ,(ands (map (λ (k) (at 6 k)) (iota 1 1 7)))) ,(up 6))
				'((i hI) (n hN) (b hB) (c hC) (d hA) (v hV)))))
		(theorem F ble_tail1C ((D O W I N B C A V class) (y x set) (bound z1 u1 set)) (str "x = y -> (" (tail1 "x" "I" "N" "B" "C" "A" "V") " <-> " (tail1 "y" "I" "N" "B" "C" "A" "V") ")") (proof (by congr)))
		(theorem F ble_tail2C ((D O W I N C A class) (y z x set) (bound u1 set)) (str "x = z -> (" (tail2 "y" "x" "I" "N" "C" "A") " <-> " (tail2 "y" "z" "I" "N" "C" "A") ")") (proof (by congr)))
		(theorem F ble_tail3C ((O W I A class) (y z u x set)) (str "x = u -> (" (tail3 "y" "z" "x" "I" "A") " <-> " (tail3 "y" "z" "u" "I" "A") ")") (proof (by congr)))
		(define (put1 x lemma p) `(orrd (!! xPut ,x xSetS (mpbird (Lsyl ,lemma anr) (Lsyl ,p anl)))))
		(define let-is '(ble_letIs hI hN hB hC hA hV))
		(theorem F ble_letNone ((D R O W I N B C A V class) (m set) (hI "xSet I") (hN "xSet N") (hB "xSet B") (hC "xSet C") (hA "xSet A") (hV "xSet V"))
			(str head-is #" /\ blt_none I N B V O W -> blt_let D R m O W") (named `(Lsyl ,let-is (iand anl (orld anr)))))
		(theorem F ble_letUnary ((D R O W I N B C A V class) (m y set) (hI "xSet I") (hN "xSet N") (hB "xSet B") (hC "xSet C") (hA "xSet A") (hV "xSet V"))
			(str head-is #" /\ ((blt_isName y /\ natv y = B) /\ blt_unary D I N V y O W) -> blt_let D R m O W")
			(named `(Lsyl ,let-is (iand anl ,(put1 'x1 'ble_tail1C '(iand (Lsyl anl anr) (orld (Lsyl anr anr))))))))
		(theorem F ble_letBinary ((D R O W I N B C A V class) (m y z set) (hI "xSet I") (hN "xSet N") (hB "xSet B") (hC "xSet C") (hA "xSet A") (hV "xSet V"))
			(str head-is #" /\ ((blt_isName y /\ natv y = B) /\ ((blt_isName z /\ natv z = C) /\ blt_binary D I N y z O W)) -> blt_let D R m O W")
			(named `(Lsyl ,let-is (iand anl ,(put1 'x1 'ble_tail1C `(iand (Lsyl anl anr) (Lsyl ,(put1 'x2 'ble_tail2C '(iand anl (orld anr))) (Lsyl anr anr))))))))
		(theorem F ble_letTernary ((D R O W I N B C A V class) (m y z u set) (hI "xSet I") (hN "xSet N") (hB "xSet B") (hC "xSet C") (hA "xSet A") (hV "xSet V"))
			(str head-is #" /\ ((blt_isName y /\ natv y = B) /\ ((blt_isName z /\ natv z = C) /\ ((blt_isName u /\ natv u = A) /\ blt_ternary I y z u O W))) -> blt_let D R m O W")
			(named `(Lsyl ,let-is (iand anl ,(put1 'x1 'ble_tail1C `(iand (Lsyl anl anr) (Lsyl ,(put1 'x2 'ble_tail2C `(iand anl (Lsyl ,(put1 'x3 'ble_tail3C 'Lid) anr))) (Lsyl anr anr))))))))

		# --The instruction with its numbers
		(define (none-text m k)
			(str "(((sx_isNat " m #" /\ natv " m #" = N) /\ sx_isNat " k #") /\ (I = blc_op_const /\ ((blt_isWidth N /\ natv " k #" = V) /\ (O = sx_bConst " m " " k #" /\ W = N)) \/
			I = blc_op_addr /\ (natv " k #" = B /\ (O = sx_bAddr " k #" /\ W = mz))))"))
		(define (unary-text m k)
			(str "(((sx_isNat " m #" /\ natv " m #" = N) /\ (sx_isNat " k #" /\ natv " k #" = V)) /\ (
			I = blc_op_zext /\ (blt_isWidth N /\ (O = sx_bZext " m #" Y /\ W = N)) \/ (
			I = blt_opTrunc /\ (blt_isWidth N /\ (O = sx_bTrunc " m #" Y /\ W = N)) \/ (
			I = blc_op_shl /\ ((blt_isWidth N /\ pr (natv Y) N e. D) /\ (O = sx_bShl " m " " k #" Y /\ W = N)) \/ (
			I = blc_op_lshr /\ (pr (natv Y) W e. D /\ O = sx_bLshr " k #" Y) \/ (
			I = blc_op_ashr /\ ((yb_wide N /\ pr (natv Y) N e. D) /\ (O = sx_bAshr " m " " k #" Y /\ W = N)) \/ (
			I = blc_op_sext /\ ((N = u40 /\ pr (natv Y) u20 e. D) /\ (O = sx_bSext " m #" Y /\ W = N)) \/ (
			I = blc_op_to_word /\ (O = sx_bWord Y /\ W = u40) \/ (
			I = blt_opCode /\ (E. t1 (sx_isList sxt_BTy t1 /\ O = sx_bCode t1 Y) /\ W = mz) \/ (
			I = blc_op_load /\ (blt_isSize N /\ (O = sx_bLoad Y " m #" /\ W = pMul u8 N)) \/
			I = blc_op_mmap /\ (O = sx_bMmap Y /\ W = u40)))))))))))"))
		(define (binary-text m)
			(str "((sx_isNat " m #" /\ natv " m #" = N) /\ (
			I = blc_op_add /\ ((blt_isWidth N /\ pr (natv Y) N e. D) /\ (O = sx_bAdd " m #" Y X /\ W = N)) \/ (
			I = blc_op_sub /\ ((blt_isWidth N /\ pr (natv Y) N e. D) /\ (O = sx_bSub " m #" Y X /\ W = N)) \/ (
			I = blc_op_mul /\ ((blt_isWidth N /\ pr (natv Y) N e. D) /\ (O = sx_bMul " m #" Y X /\ W = N)) \/ (
			I = blc_op_divu /\ (pr (natv Y) W e. D /\ O = sx_bDivu Y X) \/ (
			I = blc_op_remu /\ (pr (natv Y) W e. D /\ O = sx_bRemu Y X) \/ (
			(yb_wide W /\ pr (natv Y) W e. D) /\ (I = blc_op_and /\ O = sx_bAnd Y X \/ (I = blc_op_or /\ O = sx_bOr Y X \/ I = blc_op_xor /\ O = sx_bXor Y X)) \/ (
			(yb_wide N /\ pr (natv Y) N e. D) /\ (W = N /\ (I = blc_op_shl_by /\ O = sx_bShlBy " m #" Y X \/ (I = blc_op_lshr_by /\ O = sx_bLshrBy " m #" Y X \/
			(I = blc_op_ashr_by /\ O = sx_bAshrBy " m #" Y X \/ (I = blc_op_divs /\ O = sx_bDivs " m #" Y X \/ I = blc_op_rems /\ O = sx_bRems " m #" Y X)))) \/
			I = blc_op_lts /\ (O = sx_bLts " m #" Y X /\ W = u1)) \/ (
			I = blc_op_eq /\ (O = sx_bEq Y X /\ W = u1) \/
			I = blc_op_ltu /\ (O = sx_bLtu Y X /\ W = u1))))))))))"))
		(theorem F ble_noneC ((O W I N B V class) (j k m l set)) (flat (str #"m = j /\ l = k -> (" (none-text "m" "l") " <-> " (none-text "j" "k") ")")) (proof (by congr)))
		(theorem F ble_noneIs ((O W I N B V class) (j k set)) (flat (str (none-text "j" "k") " -> blt_none I N B V O W"))
			(named '(!! xPut m xSetS (!! xPut l xSetS (mpbird (Lsyl ble_noneC (iand (Lsyl anr anl) anr)) (Lsyl anl anl))))))
		(theorem F ble_unaryC ((D O W I N V Y class) (j k m l set) (bound t1 set)) (flat (str #"m = j /\ l = k -> (" (unary-text "m" "l") " <-> " (unary-text "j" "k") ")")) (proof (by congr)))
		(theorem F ble_unaryIs ((D O W I N V Y class) (j k set) (bound t1 set)) (flat (str (unary-text "j" "k") " -> blt_unary D I N V Y O W"))
			(named '(!! xPut m xSetS (!! xPut l xSetS (mpbird (Lsyl (!! ble_unaryC t1) (iand (Lsyl anr anl) anr)) (Lsyl anl anl))))))
		(theorem F ble_binaryC ((D O W I N Y X class) (j m set)) (flat (str #"m = j -> (" (binary-text "m") " <-> " (binary-text "j") ")")) (proof (by congr)))
		(theorem F ble_binaryIs ((D O W I N Y X class) (j set)) (flat (str (binary-text "j") " -> blt_binary D I N Y X O W"))
			(named '(!! xPut m xSetS (mpbird (Lsyl ble_binaryC anr) anl))))
		(theorem F ble_codeC ((O Y class) (t set)) #"t = sx_Nil -> ((sx_isList sxt_BTy t /\ O = sx_bCode t Y) <-> (sx_isList sxt_BTy sx_Nil /\ O = sx_bCode sx_Nil Y))" (proof (by congr)))
		(theorem F ble_codeNil ((O Y class) (bound t set)) #"O = sx_bCode sx_Nil Y -> E. t (sx_isList sxt_BTy t /\ O = sx_bCode t Y)"
			'(!! xPut t sx_Nil_set (mpbird (Lsyl ble_codeC anr) (iand (La1i sx_isList_Nil) anl))))

		# --What is known of each item: its op is in the table of costs, and its code is short
		(def F ble_priced ((I class) (dummy k h g set)) wff "E. k E. h E. g bld_row0 I k h g")
		(theorem F ble_pricedC ((I K H G class) (k h g set)) #"k = K /\ (h = H /\ g = G) -> (bld_row0 I k h g <-> bld_row0 I K H G)" (proof (by congr)))
		(theorem F ble_pricedIs ((I K H G class) (hK "xSet K") (hH "xSet H") (hG "xSet G")) "bld_row0 I K H G -> ble_priced I"
			(named `(!! xPut k hK (!! xPut h hH (!! xPut g hG (mpbird (Lsyl ble_pricedC ,(ands (list (at 3 1) (at 3 2) (at 3 3)))) ,(up 3)))))))
		# the rows of the table in their order: the ops, then octets, changes and what an open branch takes
		(define prices
			'(((0 15) 0 0 0) ((1 2) 0 1 0) ((3 4) 39 2 0) ((5 6) 38 2 0) ((7 11 12) 18 2 0) ((8) 26 2 0) ((9) 30 2 0) ((10) 22 2 0) ((13) 23 2 0) ((14) 24 0 0)
				((16 17) 104 9 0) ((18) 134 9 0) ((19) 23 2 144) ((20) 8 0 0) ((21) 15 0 0) ((22) 17 0 0) ((23) 40 2 0) ((24 25) 53 2 0)
				((26 27 28) 31 2 0) ((29 30 31) 49 2 0) ((32) 33 2 0) ((33) 44 2 0) ((34) 21 2 0) ((35 36) 59 2 0)))
		(define (place x xs) (let loop ((i 0) (l xs)) (if (equal? x (car l)) i (loop (+ i 1) (cdr l)))))
		(define (priced k)
			(let ((g (find (λ (g) (memv k (car g))) prices)))
				`(ax_mp (ax_mp tru ,(nest (place g prices) (length prices) `(iand ,(nest (place k (car g)) (length (car g)) same) (iand ,same (iand ,same ,same)))))
					(ble_pricedIs ,@(map num (cdr g))))))
		(def F ble_low ((R class) (dummy i n a b c d v set)) wff #"E. i E. n E. a E. b E. c E. d E. v (R = blt_put i n a b c d v /\ ble_priced i)")
		(theorem F ble_lowC ((R I N X B C A V class) (i n a b c d v set))
			(str #"i = I /\ (n = N /\ (a = X /\ (b = B /\ (c = C /\ (d = A /\ v = V))))) -> ((R = blt_put i n a b c d v /\ ble_priced i) <-> (R = blt_put I N X B C A V /\ ble_priced I))") (proof (by congr)))
		(theorem F ble_lowPut ((R I N X B C A V class) (hI "xSet I") (hN "xSet N") (hX "xSet X") (hB "xSet B") (hC "xSet C") (hA "xSet A") (hV "xSet V") (hP "ble_priced I"))
			"R = blt_put I N X B C A V -> ble_low R"
			(named (foldr (λ (x p) `(!! xPut ,(car x) ,(cadr x) ,p)) `(mpbird (Lsyl ble_lowC ,(ands (map (λ (k) (at 7 k)) (iota 1 1 8)))) (iand ,(up 7) (La1i hP)))
				'((i hI) (n hN) (a hX) (b hB) (c hC) (d hA) (v hV)))))
		(def F ble_small ((O class) (dummy s set)) wff (str "A. s (abl_regsOk s -> ~ paLT " (text 134) " (natv (bl_len (bl_op s O))))"))
		(theorem F ble_smallLia ((K Z L class)) (str "((pNat K /\\ ~ paLT " (text 134) #" K) /\ (pNat L /\ Z = mz)) /\ ~ paLT (pAdd K Z) L -> ~ paLT " (text 134) " L") (proof (by lia :cert ((2 1) (0 1) (1 1)))))
		(theorem F ble_octetsC ((A B class)) "A = B -> natv (list_len A) = natv (list_len B)" (proof (by congr)))
		(theorem F ble_noCode () "T. -> natv (bl_len sx_Nil) = mz"
			(tr `(Lsyl ble_octetsC ,(mp* 'abg_putsNil '(La1i sx_isList_Nil) '(La1i sx_noLabel_set) '(La1i sx_Nil_set))) '(La1i abg_lenNil)))
		(theorem F ble_smallIs ((O H K class) (bound s set) (h #"(abl_regsOk s /\ sx_isBOp O) /\ sx_head O = H -> bly_by K sx_Nil (bl_op s O)") (hK #"pNat K /\ ~ paLT (Tb0 (Tb1 (Tb1 u10))) K"))
			#"sx_isBOp O /\ sx_head O = H -> ble_small O"
			(let ((ty `(sylc bl_opTy (Lsyl anl (Lsyl anl anr)) ,(on 'anl 'anl))))
				(named `(!! ialda s (Lsyl ble_smallLia (iand (iand (La1i hK) (iand (Lsyl natvNat (Lsyl bl_lenTy ,ty)) (La1i (ax_mp tru ble_noCode))))
					(Lsyl anr (Lmpd ,ty (Lsyl h (iand (iand anr ,(on 'anl 'anl)) ,(on 'anl 'anr)))))))))))
		(def F ble_tested ((O W class)) wff #"(sx_head O = sym_bEq \/ sx_head O = sym_bLtu) -> W = u1")
		(define mosts '((Const . 0) (Addr . 0) (Forget . 0) (Add . 39) (Sub . 39) (Eq . 38) (Ltu . 38) (Zext . 18) (Word . 18) (Code . 18) (Trunc . 26) (Shl . 30) (Lshr . 22)
			(Load . 23) (Store . 24) (Read . 104) (Write . 104) (Mmap . 134) (Mul . 40) (Divu . 53) (Remu . 53)
			(And . 31) (Or . 31) (Xor . 31) (ShlBy . 49) (LshrBy . 49) (AshrBy . 49) (Ashr . 33) (Lts . 44) (Sext . 21) (Divs . 59) (Rems . 59)))
		# NAME is like "bAdd"
		(define (short name)
			(let* ((op (substring name 1 (string-length name))) (k (cdr (assq (string->symbol op) mosts))))
				`(!! ble_smallIs s8 ,(string->symbol (str "bly_op" op)) (iani ,(bkM-nat k) ,(if (= k 134) `(ordIrrefl ,(bkM-nat 134)) `(sxrLtAsym ,(bkM-nat k) ,(bkM-lt k 134)))))))
		(define (tested name)
			(if (member name '("bEq" "bLtu")) `(exp ,same)
				(let ((not (λ (f) `(exp (sylc absurd (La1i ,(sx-sym-ne (string->symbol name) f)) ,(tr (sym 'anl) 'anr))))))
					`(eord ,(not 'bEq) ,(not 'bLtu)))))
	))
