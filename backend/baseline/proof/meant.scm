# The record of each op of rank 0 is an item that `blt_let` or `blt_do` has: the types of the names give the widths
(define-library (backend baseline proof meant)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx lib context) tr mp*)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) el-ex)
		(backend object proof tac)
		(prefix (only (backend baseline proof listed) F) backend/baseline/proof/listed:)
		(prefix (only (backend baseline proof recorded) F) backend/baseline/proof/recorded:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/meant"))
		(import-unit F backend/baseline/proof/listed:F)
		(import-unit F backend/baseline/proof/recorded:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define same '(La1i mEqId))
		(define (sym p) `(opsSym ,p))
		(define (with x e body) `(Lmpd ,e (Lcom12 (!! eex ,x (Lcom12 (exp ,body))))))
		(define (ands ps) (if (null? (cdr ps)) (car ps) `(iand ,(car ps) ,(ands (cdr ps)))))
		(define (cases p ks) `(Lmpd ,p ,(fold (λ (l r) `(eord ,l ,r)) `(exp ,(car ks)) (map (λ (k) `(exp ,k)) (cdr ks)))))
		# the disjunct I of N in `a \/ (b \/ (c ..`
		(define (nest i n p) (cond ((= n 1) p) ((= i 0) `(orld ,p)) (else `(orrd ,(nest (- i 1) (- n 1) p)))))
		(define (text n)
			(cond ((= n 0) "mz") ((= n 1) "u1") ((= n 2) "u2") ((even? n) (str "(Tb0 " (text (quotient n 2)) ")")) (else (str "(Tb1 " (text (quotient n 2)) ")"))))

		# --Widths, names and what is known of the types `G`: `D` has the widths, and every name is one that the state can hold
		(def F ble_wide ((T W class) (dummy m set)) wff #"A. m (T = yb_bv m -> W = m /\ blv_width m)")
		(def F ble_agrees ((G D class) (dummy x n t set)) wff
			#"A. x A. n (pr x (yb_bv n) e. G -> pr x n e. D /\ blv_width n) /\ A. x A. t (pr x t e. G -> blv_isName x)")
		(theorem F ble_widthC ((A B class)) "A = B -> (blv_width A <-> blv_width B)" (proof (by congr)))
		(theorem F ble_widthNat ((N class)) "blv_width N -> pNat N" 'anl)
		(theorem F ble_positiveLia ((N class)) #"pNat N /\ paLT mz N -> ~ N = mz" (proof (by lia)))
		(theorem F ble_widthIs ((N class)) "blv_width N -> blt_isWidth N"
			'(iand (iand anl (Lsyl ble_positiveLia (iand anl (Lsyl anl anr)))) (Lsyl anr anr)))
		(theorem F ble_wideAs ((T W N class)) #"(T = yb_bv N /\ blv_width N) /\ W = N -> ble_wide T W"
			(let ((is `(Lsyl abl_bvIs (iand (Lsyl ble_widthNat ,(from 1 'anl 'anr)) ,(tr (sym 'anr) (from 1 'anl 'anl))))))
				(named `(!! ialda m (iand ,(tr (from 1 'anr) (sym is)) (mpbird (Lsyl ble_widthC ,is) ,(from 1 'anl 'anr)))))))
		(theorem F ble_wideCode ((T W class) (s set)) "T = yb_code s -> ble_wide T W"
			(named `(!! ialda m (sylc absurd (La1i ,(ne 1 0)) (Lsyl anl (xInjD ,(num 1) xSetS ,(num 0) xSetS ,(tr (sym 'anl) 'anr)))))))
		(theorem F ble_agreesC ((G D T class) (x t set)) "t = T -> ((pr x t e. G -> blv_isName x) <-> (pr x T e. G -> blv_isName x))" (proof (by congr)))
		(theorem F ble_agreesName ((G D T class) (bound x set) (hT "xSet T")) #"ble_agrees G D /\ pr x T e. G -> blv_isName x"
			(named `(!! opsUse t (La1i hT) (Lmpd (Lsyl anr anl) (mpbid (Lsyl ble_agreesC anr) (Lsyl (!! eal t) (Lsyl (!! eal x) ,(from 1 'anl 'anr))))))))
		(theorem F ble_agreesAt ((G D class) (bound x n set)) #"ble_agrees G D /\ pr x (yb_bv n) e. G -> pr x n e. D /\ blv_width n"
			(named '(Lmpd anr (Lsyl (!! eal n) (Lsyl (!! eal x) (Lsyl anl anl))))))
		(theorem F ble_nameLia ((N class)) (str #"pNat N /\ ~ paLT " (text 4000) " N -> paLT N " (text 4096)) (proof (by lia)))
		(theorem F ble_nameC ((A B class)) "A = B -> (bls_isName A <-> bls_isName B)" (proof (by congr)))
		(theorem F ble_nameOf ((A class) (bound m set)) #"blv_isName A -> E. m (blt_isName m /\ natv m = A)"
			`(Lmpd (Lsyl (!! sxs_natvOnW m) anl) (!! eximd m (exp (iand (iand (Lsyl anl anr)
				(mpbird (Lsyl ble_nameC (Lsyl anr anr)) (Lsyl (iand anl ble_nameLia) anl))) (Lsyl anr anr))))))
		(theorem F ble_memD ((A Y N D class)) #"pr A N e. D /\ Y = A -> pr Y N e. D"
			`(mpbird (Lsyl ble_elC (iand anr ,same)) anl))

		# --Records
		(theorem F ble_putC ((I J N X Y A B C V class)) #"I = J /\ X = Y -> blv_put I N X A B C V = blt_put J N Y A B C V" (proof (by congr)))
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
		(define (put1 lemma p) `(orrd (!! xPut x1 xSetS (mpbird (Lsyl ,lemma anr) (Lsyl ,p anl)))))
		(define let-is '(ble_letIs hI hN hB hC hA hV))
		(theorem F ble_letNone ((D R O W I N B C A V class) (m set) (hI "xSet I") (hN "xSet N") (hB "xSet B") (hC "xSet C") (hA "xSet A") (hV "xSet V"))
			(str head-is #" /\ blt_none I N B V O W -> blt_let D R m O W") (named `(Lsyl ,let-is (iand anl (orld anr)))))
		(theorem F ble_letUnary ((D R O W I N B C A V class) (m y set) (hI "xSet I") (hN "xSet N") (hB "xSet B") (hC "xSet C") (hA "xSet A") (hV "xSet V"))
			(str head-is #" /\ ((blt_isName y /\ natv y = B) /\ blt_unary D I N V y O W) -> blt_let D R m O W")
			(named `(Lsyl ,let-is (iand anl ,(put1 'ble_tail1C '(iand (Lsyl anl anr) (orld (Lsyl anr anr))))))))
		(theorem F ble_letBinary ((D R O W I N B C A V class) (m y z set) (hI "xSet I") (hN "xSet N") (hB "xSet B") (hC "xSet C") (hA "xSet A") (hV "xSet V"))
			(str head-is #" /\ ((blt_isName y /\ natv y = B) /\ ((blt_isName z /\ natv z = C) /\ blt_binary D I N y z O W)) -> blt_let D R m O W")
			(named `(Lsyl ,let-is (iand anl ,(put1 'ble_tail1C `(iand (Lsyl anl anr) (Lsyl ,(put1 'ble_tail2C '(iand anl (orld anr))) (Lsyl anr anr))))))))
		(theorem F ble_letTernary ((D R O W I N B C A V class) (m y z u set) (hI "xSet I") (hN "xSet N") (hB "xSet B") (hC "xSet C") (hA "xSet A") (hV "xSet V"))
			(str head-is #" /\ ((blt_isName y /\ natv y = B) /\ ((blt_isName z /\ natv z = C) /\ ((blt_isName u /\ natv u = A) /\ blt_ternary I y z u O W))) -> blt_let D R m O W")
			(named `(Lsyl ,let-is (iand anl ,(put1 'ble_tail1C `(iand (Lsyl anl anr) (Lsyl ,(put1 'ble_tail2C `(iand anl (Lsyl ,(put1 'ble_tail3C 'Lid) anr))) (Lsyl anr anr))))))))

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
			I = blc_op_to_word /\ (O = sx_bWord Y /\ W = u40) \/ (
			I = blt_opCode /\ (E. t1 (sx_isList sxt_BTy t1 /\ O = sx_bCode t1 Y) /\ W = mz) \/ (
			I = blc_op_load /\ (blt_isSize N /\ (O = sx_bLoad Y " m #" /\ W = pMul u8 N)) \/
			I = blc_op_mmap /\ (O = sx_bMmap Y /\ W = u40)))))))))"))
		(define (binary-text m)
			(str "((sx_isNat " m #" /\ natv " m #" = N) /\ (
			I = blc_op_add /\ ((blt_isWidth N /\ pr (natv Y) N e. D) /\ (O = sx_bAdd " m #" Y X /\ W = N)) \/ (
			I = blc_op_sub /\ ((blt_isWidth N /\ pr (natv Y) N e. D) /\ (O = sx_bSub " m #" Y X /\ W = N)) \/ (
			I = blc_op_mul /\ ((blt_isWidth N /\ pr (natv Y) N e. D) /\ (O = sx_bMul " m #" Y X /\ W = N)) \/ (
			I = blc_op_divu /\ (pr (natv Y) W e. D /\ O = sx_bDivu Y X) \/ (
			I = blc_op_remu /\ (pr (natv Y) W e. D /\ O = sx_bRemu Y X) \/ (
			I = blc_op_eq /\ (O = sx_bEq Y X /\ W = u1) \/
			I = blc_op_ltu /\ (O = sx_bLtu Y X /\ W = u1))))))))"))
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

		# --What an op of the program becomes: an instruction `o` whose value has the width `w`, which is the one of the type `T`
		(define (op-text o w) (str "(((sx_isNat n /\\ natv n = X) /\\ sx_isBOp " o #") /\ (blt_let D R n " o " " w #" /\ ble_wide T " w "))"))
		(def F ble_op ((D R X T class) (dummy n o w set)) wff (str "E. n E. o E. w " (op-text "o" "w")))
		(theorem F ble_opC ((D R X T O W class) (n o w set)) (str #"o = O /\ w = W -> (" (op-text "o" "w") " <-> " (op-text "O" "W") ")") (proof (by congr)))
		(theorem F ble_opIs ((D R X T O W class) (bound n set) (hO "xSet O") (hW "xSet W")) (str (op-text "O" "W") " -> ble_op D R X T")
			(named '(Lsyl (!! iex n) (!! xPut o hO (!! xPut w hW (mpbird (Lsyl ble_opC (iand (Lsyl anr anl) anr)) (Lsyl anl anl)))))))
		(define known #"((ble_agrees G D /\ blv_isName x) /\ ble_fields R)")

		(define (nat-of p) `(Lsyl sxs_natvOnW ,p))
		(define (con name n) (fold (λ (p _) `(ax_mp ws_setSet ,p)) (string->symbol (str "sx_" name "_set")) (iota 0 1 n)))
		(define (is-op name . ps) (apply mp* (cons (string->symbol (str "sx_isBOp_" name)) ps)))
		(define (nat p) (pth p 'anl 'anl))
		# from the name of the value, P, the parts of `ble_op`
		(define (made p o w bop is wide) `(Lsyl (ble_opIs ,o ,w) (iand (iand (iand ,(nat p) ,(snd p)) ,bop) (iand ,is ,wide))))
		(define (put r p k) `(iand (Lsyl ble_putIs (iand (iand ,r ,(snd p)) (La1i ,(bkM-nat k)))) ,(fst p)))
		(define (wide t n w) `(Lsyl ble_wideAs (iand (iand ,t ,n) ,w)))
		(define (width k) `(La1i (iani ,(bkM-nat k) (iani ,(bkM-lt 0 k) ,(if (= k 64) `(ordIrrefl ,(bkM-nat 64)) `(sxrLtAsym ,(bkM-nat k) ,(bkM-lt k 64)))))))
		(define mz-set (num 0))
		(define zero '(La1i pZeroNat))

		# --No operand
		(define (row f k n a b c v t) (str "(F = " f #" /\ (R = blv_put (pAdd mz " (text k) ") " n " x " a " " b " " c " " v #" /\ T = " t "))"))
		(define const-text (str #"((F = yb_const n k /\ yb_bits n k) /\ (R = blv_put (pAdd mz u1) n x mz mz mz k /\ T = yb_bv n))"))
		(theorem F ble_const ((G D R T F class) (x set) (bound n k set)) (str "E. n E. k " const-text " -> " known " -> ble_op D R x T")
			(let* ((bits (λ (d) (from d 'anl 'anl 'anr))) (w (λ (d) `(iand ,(pth (bits d) 'anl 'anl 'anl) (iand ,(pth (bits d) 'anl 'anl 'anr) ,(pth (bits d) 'anl 'anr))))))
				(named (el-ex '(n k) `(exp ,(with 'j (nat-of (fst (w 0))) (with 'l (nat-of (pth (bits 1) 'anr 'anl)) (with 'm `(Lsyl ble_nameOf ,(from 2 'anr 'anl 'anr))
					(made (at 3 3) (con "bConst" 2) 'xSetS (is-op "bConst" (fst (at 3 1)) (fst (at 3 2)))
						`(Lsyl (ble_letNone ,(num 1) xSetS ,mz-set ,mz-set ,mz-set xSetS) (iand ,(put (from 3 'anl 'anr 'anl) (at 3 3) 1)
							(Lsyl ble_noneIs (iand (iand ,(at 3 1) ,(fst (at 3 2))) (orld (iand ,same (iand (iand (Lsyl ble_widthIs ,(w 3)) ,(snd (at 3 2))) (iand ,same ,same))))))))
						(wide (from 3 'anl 'anr 'anr) (w 3) same))))))))))
		(define addr-text (str #"(F = yb_addr b /\ (pr b (pr s k) e. P /\ (R = blv_put (pAdd mz u2) mz x b mz mz mz /\ T = yb_code s)))"))
		(define (fields sets d r) `(Lmpd ,r (Lsyl (ble_fieldsAt ,@sets) ,(from d 'anr 'anr))))
		(theorem F ble_addZero ((K class) (hK "pNat K")) "xSet (pAdd mz K)" '(ax_mp (ax_mp hK (ax_mp pZeroNat pAddNat)) abl_natSet))
		(define (op-set k) `(ble_addZero ,(bkM-nat k)))
		(theorem F ble_addr ((P G D R T F class) (x set) (bound b s k set)) (str "E. b E. s E. k " addr-text " -> " known " -> ble_op D R x T")
			(let ((r (λ (d) (from d 'anl 'anr 'anr 'anl))))
				(named (el-ex '(b s k) `(exp ,(with 'j (nat-of zero) (with 'l (nat-of (fst (fields (list (op-set 2) mz-set 'xSetS 'xSetS mz-set mz-set mz-set) 1 (r 1))))
					(with 'm `(Lsyl ble_nameOf ,(from 2 'anr 'anl 'anr))
						(made (at 3 3) (con "bAddr" 1) mz-set (is-op "bAddr" (fst (at 3 2)))
							`(Lsyl (ble_letNone ,(num 2) ,mz-set xSetS ,mz-set ,mz-set ,mz-set) (iand ,(put (r 3) (at 3 3) 2)
								(Lsyl ble_noneIs (iand (iand ,(at 3 1) ,(fst (at 3 2))) (orrd (iand ,same (iand ,(snd (at 3 2)) (iand ,same ,same))))))))
							`(Lsyl ble_wideCode ,(from 3 'anl 'anr 'anr 'anr)))))))))))

		# --2 operands of 1 width
		(define binaries '((3 "add" #t "n") (4 "sub" #t "n") (23 "mul" #t "n") (5 "eq" #f "u1") (6 "ltu" #f "u1") (24 "divu" #f "n") (25 "remu" #f "n")))
		(define binary-text0
			(str #"((pr a (yb_bv n) e. G /\ pr b (yb_bv n) e. G) /\ ("
				(let ((rows (map (λ (o) (row (str "yb_" (cadr o) " a b") (car o) (if (caddr o) "n" "mz") "a" "b" "mz" "mz" (str "yb_bv " (cadddr o)))) binaries)))
					(fold (λ (l r) (str l #" \/ " r)) (car rows) (cdr rows))) "))"))
		# the names a and b at their places in `P /\ known`
		(define (name-of d p) `(Lsyl ble_nameOf (Lsyl (ble_agreesName (xSetP ,mz-set xSetS)) (iand ,(from d 'anr 'anl 'anl) ,p))))
		(theorem F ble_binary ((G D R T F class) (x set) (bound a b n set)) (str "E. a E. b E. n " binary-text0 " -> " known " -> ble_op D R x T")
			(let* ((typed (λ (d) `(Lsyl ble_agreesAt (iand ,(from d 'anr 'anl 'anl) ,(from d 'anl 'anl 'anl)))))
					# 1 j is n, 2 l is 0, 3 the value, 4 and 5 the operands, 6 the row
					(case (λ (k con-name sized w-at)
						(let* ((r (at 6 6)) (y (at 6 4)) (z (at 6 5)) (own? (eq? w-at 'n)) (in-d `(Lsyl ble_memD (iand ,(fst (typed 6)) ,(snd y)))) (m (at 6 (if sized 1 2)))
								(idx (cdr (assq k '((3 . 0) (4 . 1) (23 . 2) (24 . 3) (25 . 4) (5 . 5) (6 . 6))))))
							(made (at 6 3) (con con-name (if sized 3 2)) (if own? 'xSetS (num 1))
								(apply is-op (append (list con-name) (append (if sized (list (fst m)) '()) (list (nat y) (nat z)))))
								`(Lsyl (ble_letBinary ,(num k) ,(if sized 'xSetS mz-set) xSetS xSetS ,mz-set ,mz-set) (iand ,(put (pth r 'anr 'anl) (at 6 3) k) (iand ,y (iand ,z
									(Lsyl ble_binaryIs (iand ,m ,(nest idx 7 `(iand ,same
										,(cond (sized `(iand (iand (Lsyl ble_widthIs ,(snd (typed 6))) ,in-d) (iand ,same ,same))) (own? `(iand ,in-d ,same)) (else `(iand ,same ,same)))))))))))
								(wide (pth r 'anr 'anr) (if own? (snd (typed 6)) (width 1)) same))))))
				(named (el-ex '(a b n) `(exp ,(with 'j (nat-of `(Lsyl ble_widthNat ,(snd (typed 0)))) (with 'l (nat-of zero) (with 'm `(Lsyl ble_nameOf ,(from 2 'anr 'anl 'anr))
					(with 'y (name-of 3 (from 3 'anl 'anl 'anl)) (with 'z (name-of 4 (from 4 'anl 'anl 'anr))
						(cases (from 5 'anl 'anr) (list (case 3 "bAdd" #t 'n) (case 4 "bSub" #t 'n) (case 23 "bMul" #t 'n) (case 5 "bEq" #f 1) (case 6 "bLtu" #f 1)
							(case 24 "bDivu" #f 'n) (case 25 "bRemu" #f 'n)))))))))))))
	))
