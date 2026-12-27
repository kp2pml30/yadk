# Each let of a body of rank 1: by the typing of its op one of the rows shows it, in front of a body that shows its lowered term
(define-library (backend baseline proof downrows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add)
		(only (bootstrap sx lib context) tr)
		(backend object proof tac)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof made) ands from sym same nest with)
		(only (backend baseline proof terms) str V)
		(only (backend baseline proof pairs) ones twos threes)
		(only (backend baseline proof downops) opened)
		(only (backend baseline proof downready) low word shows)
		(prefix (only (backend baseline proof downslots) F) backend/baseline/proof/downslots:))
	(export F fields-is clause-of low-of num-is slot-more octet-more)
	(begin
		(define F (unit "backend/baseline/proof/downrows"))
		(import-unit F backend/baseline/proof/downslots:F)
		(define z (num 0))
		(define nat 'sxd_natvSet)

		# --The goal of a row, with the item H for the op O, whose value has the width W, and Z is known of it
		(def F local blq_letGoal ((Bs Rr En N S D V H O W Z class) (k u e r t g j x f h set)) wff
			(str #"((blq_objects Bs Rr /\ blq_ready N S D V k u e) /\ blq_shown Rr En N S (yb_set D (pAdd u2 (natv x)) W) (yb_set V (natv x) Z) r t g j) /\ (sx_isOTerm (sx_oLet x O t) /\ " (low "x") ") -> "
				(shows "(pr k u)" "(pr (blt_with H f h) r)" "(pr (ol_term (sx_oLet x O t) e) g)" "j")))
		(theorem F blq_letGoalC ((Bs Rr En N S D V H I O P W M Z Q class) (k u e r t g j x f h set))
			#"(H = I /\ O = P) /\ (W = M /\ Z = Q) -> (blq_letGoal Bs Rr En N S D V H O W Z k u e r t g j x f h <-> blq_letGoal Bs Rr En N S D V I P M Q k u e r t g j x f h)" (proof (by congr)))
		(define (goal h o w p) (str "blq_letGoal Bs Rr En N S D V " h " " o " " w " " p " k u e r t g j x f h"))
		(define (binders classes sets) `((Bs Rr En N S D V ,@classes class) (k u e r t g j x f h ,@sets set) (bound t1 z1 p1 v1 c1 set) (hN "xSet N")))
		(define (row name more) `(Lsyl (Lcom12 (exp (!! ,name t1 z1 p1 v1 c1 hN))) ,more))
		(define (as h-is o-is w-is z-is p) `(mpbird (Lsyl blq_letGoalC (iand (iand ,h-is ,o-is) (iand ,w-is ,z-is))) ,p))

		# --Equal items, names and numbers
		(theorem F blq_fieldsC ((I J N M A B C D E K L P Q R class)) #"I = J /\ (N = M /\ (A = B /\ (C = D /\ (E = K /\ (L = P /\ Q = R))))) -> blt_put I N A C E L Q = blt_put J M B D K P R" (proof (by congr)))
		(define (fields-is . ps) `(Lsyl blq_fieldsC ,(ands ps)))
		(theorem F blq_nameC ((A B class)) "A = B -> (blz_isName A <-> blz_isName B)" (proof (by congr)))
		(theorem F blq_nameLow ((X A class)) (str "blz_name X A -> " (low "X")) '(iand (Lsyl anl anl) (mpbird (Lsyl blq_nameC anr) (Lsyl anr anl))))
		(theorem F blq_kindC ((V A P Q S T class)) #"P = Q /\ S = T -> (pr A (pr P S) e. V <-> pr A (pr Q T) e. V)" (proof (by congr)))
		(theorem F blq_lessC ((A B M class)) "A = B -> (paLT A M <-> paLT B M)" (proof (by congr)))
		(theorem F blq_afterC ((P A B class)) "A = B -> pr P A = pr P B" (proof (by congr)))
		(theorem F blq_opItemC ((I J K N A B C D E M O W class)) "I = J -> (blt_let K (blt_put I N A B C D E) M O W <-> blt_let K (blt_put J N A B C D E) M O W)" (proof (by congr)))
		(theorem F blq_opToC ((K F X O P W M class)) #"O = P /\ W = M -> (blt_let K F X O W <-> blt_let K F X P M)" (proof (by congr)))
		(theorem F blq_zeroNumC ((M N class)) #"M = N -> (sx_isNat M /\ natv M = mz <-> sx_isNat N /\ natv N = mz)" (proof (by congr)))
		(theorem F blq_zeroNum ((M class)) #"M = sx_Z -> sx_isNat M /\ natv M = mz" '(mpbird blq_zeroNumC (La1i (iani sx_isNat_Z natv_Z))))
		(define (low-of p) `(Lsyl blq_nameLow ,p))
		(define (num-is p) (sym (snd p)))

		# --What the typing says: CLAUSE-OF is the one I of N in the conjunction P, for NAMES, by which op it is
		(define (clause-of p i n eq names)
			`(Lmpd ,eq ,(fold (λ (q x) `(Lsyl (!! eal ,x) ,q)) (let ((q (fold (λ (q _) (snd q)) p (iota 0 1 i)))) (if (= i (- n 1)) q (fst q))) names)))
		(theorem F blq_opPartsC ((D W Z O P class)) #"O = P -> (blq_uses O /\ (blq_width D O W /\ blq_value O Z) <-> blq_uses P /\ (blq_width D P W /\ blq_value P Z))" (proof (by congr)))
		(theorem F blq_opOf ((N D V G W Z O class) (hO "xSet O")) #"blq_op N D V G W Z /\ G = sx_oB O -> blq_uses O /\ (blq_width D O W /\ blq_value O Z)"
			(named `(!! opsUse g1 (La1i hO) (mpbid (Lsyl blq_opPartsC anr) ,(clause-of (from 1 'anl) 0 7 (tr (from 1 'anr) (sym '(Lsyl sx_oBEq anr))) '(g1))))))

		# --The items of rank 0. A constant is known
		(define (item-text i n fields) (str "blt_let k (blt_put " i " " n " (pAdd u2 (natv x)) " fields ") (ol_x x) (ol_bottom o) w"))
		(theorem F blq_upSwap ((I class)) "pNat I -> pAdd blc_up I = pAdd I blc_up" (proof (by lia)))
		(define wide-word `(La1i (iani (iani ,(bkM-nat 64) ,(bkM-lt 0 64)) (ordIrrefl ,(bkM-nat 64)))))
		(define F (add-theorem F 'blq_byConst (binders '(I Z) '(o w n b c d v))
			(str #"(blq_value o Z /\ I = blc_op_const) /\ (E. m E. s (o = sx_bConst m s /\ (sx_isNat s /\ natv s = v)) /\ " (item-text "I" "n" "mz mz mz v") ") -> " (goal "(blt_put (pAdd blc_up I) n (natv x) b c d v)" "(sx_oB o)" "w" "Z"))
			(let ((to-value (tr `(Lsyl natvEq (Lsyl sx_bConst_inj2 ,(tr (sym (from 0 'anr 'anl)) (from 3 'anr 'anl)))) (from 3 'anr 'anr 'anr))))
				(named (with 'm3 (from 0 'anr 'anl) (with 's3 'anr `(Lmpd ,(from 2 'anl 'anl) (eord
					(exp ,(with 'm4 'anr (with 's4 'anr
						(as (fields-is (tr `(sylc pAddEq ,same ,(from 5 'anl 'anr)) `(La1i ,(bkM-add 37 1))) same same same same same same) same same (tr (from 0 'anr 'anr 'anr) `(Lsyl blq_afterC ,to-value))
							(row 'blq_letConst `(iand (iand ,(from 3 'anr) (iand ,wide-word (iand (Lsyl blq_numNat ,(from 3 'anr 'anr)) (mpbird (La1i (ordLtCongR blm_pow64)) (mpbid (Lsyl blq_lessC ,to-value) ,(from 0 'anr 'anr 'anl))))))
								(mpbid (Lsyl blq_opItemC ,(from 5 'anl 'anr)) ,(from 5 'anr 'anr))))))))
					(exp (sylc absurd ,(from 0 'anr 'anl) (Lsyl (!! iex m3) (Lsyl (!! iex s3) ,(from 1 'anr 'anl)))))))))))))

		# and nothing is of another value
		(theorem F blq_plainValue ((O Z class)) #"blq_value O Z /\ blq_plain O -> Z = pr mz mz"
			(named `(Lmpd anl (eord (exp ,(with 'm1 'anr (with 'k1 'anr `(sylc absurd ,(from 3 'anr 'anr) (Lsyl (!! iex m1) (Lsyl (!! iex k1) ,(from 0 'anr 'anl))))))) (exp (Lsyl anl (Lsyl anr anr)))))))
		(define (add-nat F name kind numbers)
			(add-theorem F name '((I class)) (str kind " I -> pNat I") (foldr (λ (k r) (let ((p `(mpbird bNatCong (La1i ,(bkM-nat k))))) (if r `(eori ,p ,r) p))) #false numbers)))
		(define F (add-nat F 'blq_natOne "bpr_isOne" ones))
		(define F (add-nat F 'blq_natTwo "bpr_isTwo" twos))
		(define F (add-nat F 'blq_natThree "bpr_isThree" threes))

		# --An item that `blq_image` has
		(define own #"(i = blc_op_addr \/ (i = blc_op_to_word \/ i = blt_opCode))")
		(theorem F blq_ownC ((I J class)) (let ((o (λ (i) (str "(" i #" = blc_op_addr \/ (" i #" = blc_op_to_word \/ " i " = blt_opCode))")))) (str "I = J -> (" (o "I") " <-> " (o "J") ")")) (proof (by congr)))
		# the 7 fields of 2 equal items, the 2nd with the name of x
		(define (field-parts p)
			(let loop ((p p) (left (list V V V V V V V)) (right (list V V nat V V V V)))
				(if (null? (cdr left)) (list p)
					(let ((q `(xInjD ,(car left) ,(apply pS (cdr left)) ,(car right) ,(apply pS (cdr right)) ,p))) (cons (fst q) (loop (snd q) (cdr left) (cdr right)))))))
		(define F (add-theorem F 'blq_byImage (binders '(Z) '(o w i n a b c d v))
			(str #"(blq_value o Z /\ ~ " own #") /\ blq_image k (blt_put i n a b c d v) x o w -> " (goal "(blt_put (pAdd blc_up i) n a b c d v)" "(sx_oB o)" "w" "Z"))
			(let* ((parts (field-parts (from 1 'anr 'anl))) (value (from 8 'anl 'anl)) (given 'anr)
					(by (λ (op-is z-is p) (as (apply fields-is (cons op-is (cdr parts))) same same z-is p)))
					(up-is `(sylc pAddEq ,same ,(car parts)))
					(other (λ (nat-is plain p) (by (tr up-is `(Lsyl blq_upSwap ,nat-is)) `(Lsyl blq_plainValue (iand ,value ,plain)) p))))
				(named (opened '(i3 n3 b3 c3 d3 v3) 'anr `(Lmpd (Lsyl anr anr) (eord
					(exp (sylc absurd ,(from 8 'anl 'anr) (mpbird (Lsyl blq_ownC ,(car parts)) ,given)))
					(eord (exp ,(by up-is same `(Lsyl (!! blq_byConst t1 z1 p1 v1 c1 hN) (iand (iand ,value ,(fst given)) ,(snd given)))))
						(eord (exp ,(other `(Lsyl blq_natOne ,(pth given 'anl 'anl)) (pth given 'anr 'anl 'anr) (row 'blq_letOne given)))
							(eord (exp ,(other `(Lsyl blq_natTwo ,(fst given)) (pth given 'anr 'anl 'anr) (row 'blq_letTwo `(iand (iand ,(fst given) (La1i tru)) ,(snd given)))))
								(exp ,(other `(Lsyl blq_natThree ,(fst given)) (pth given 'anr 'anl 'anr) (row 'blq_letThree `(iand (iand ,(fst given) (La1i tru)) ,(snd given)))))))))))))))

		# --The cases of `blz_let`, behind what is ready and what the typing says of the op: each opens NAMES, and gets what holds D deeper
		(define given #"blq_ready N S D V k u e /\ blq_op N D V o w z")
		(define let-goal (goal "l" "o" "w" "z"))
		(define (add-case F name text names body)
			(let ((k (length names)))
				(add-theorem F name (binders '() '(o w z l)) (str "(" given #") /\ (" text ") -> " let-goal)
					(named (opened names 'anr (body
						(λ (d . steps) (apply from (append (list d 'anr) steps)))
						(λ (d . steps) (apply from (cons (+ d k 1) steps)))))))))
		# the item is that with the names themselves
		(define (item-is d fact . ps) (tr (fact d 'anr 'anl) (apply fields-is ps)))
		(define (case-op d fact c i names) (clause-of (c d 'anr) i 7 (fact d 'anr 'anr) names))
		(define (bound-to names p yes no) (with (car names) p (with (cadr names) 'anr `(casesd (exp ,yes) (exp ,no)))))

		(define F (add-case F 'blq_caseConst
			#"E. n E. a E. v E. m E. y ((blz_name x a /\ (blz_num m n /\ blz_num y v)) /\ (l = blt_put blc_any_const n a mz mz mz v /\ o = sx_oB (sx_bConst m y)))" '(n2 a2 v2 m2 y2)
			(λ (fact c)
				(let* ((const-set `(ax_mp ,V (ax_mp ,V sx_bConst_set))) (parts `(Lsyl (blq_opOf ,V) (iand ,(c 1 'anr) ,(tr (fact 1 'anr 'anr) (sym '(Lsyl sx_oBEq anr))))))
						(wide `(Lmpd anr (Lsyl (!! blq_wide_bConst m2 y2) ,(fst (snd parts))))) (n-is (snd (fact 1 'anl 'anr 'anl))) (w-is (tr (fst wide) n-is)))
					`(!! opsUse o2 (La1i ,const-set) ,(as (item-is 1 fact `(La1i (Teqcom ,(bkM-add 37 1))) same (num-is (fact 1 'anl 'anl)) same same same same) (tr (fact 1 'anr 'anr) (sym '(Lsyl sx_oBEq anr))) same same
						`(Lsyl (!! blq_byConst t1 z1 p1 v1 c1 hN) (iand (iand ,(snd (snd parts)) ,same) (iand
							(Lsyl (!! iex m2) (Lsyl (!! iex y2) (iand anr ,(fact 1 'anl 'anr 'anr))))
							(mpbird (Lsyl blq_opToC (iand ,(tr '(Lsyl ol_bottomEq anr) '(La1i obq_bottomConst)) ,w-is))
								(Lsyl (blq_itemConst (ax_mp ,V ol_xSet) ,V ,V) (iand (Lsyl blq_upIs ,(low-of (fact 1 'anl 'anl))) (iand ,(fact 1 'anl 'anr 'anl) (iand ,(fact 1 'anl 'anr 'anr)
									(mpbid (Lsyl blq_widthC ,w-is) ,(snd wide))))))))))))))))

		(define F (add-case F 'blq_caseAny
			#"E. a E. b E. y ((blz_name x a /\ blz_name y b) /\ (l = blt_put blc_any_to_any mz a b mz mz mz /\ o = sx_oToAny y))" '(a2 b2 y2)
			(λ (fact c)
				(let* ((op (λ (d) (case-op d fact c 2 '(y2)))) (it (λ (p) (as (item-is 3 fact same same (num-is (fact 3 'anl 'anl)) (num-is (fact 3 'anl 'anr)) same same same) (fact 3 'anr 'anr) (fst (snd (op 3))) (snd (snd (op 3))) p)))
						(y-low (low-of (fact 3 'anl 'anr))))
					(bound-to '(p2 s2) (fst (op 0))
						(it (row 'blq_letObject `(iand ,y-low (mpbid (Lsyl blq_kindC (iand anr ,same)) ,(from 1 'anr)))))
						(it (row 'blq_letWord `(iand ,y-low (iand ,(from 1 'anr) anr)))))))))

		(define F (add-case F 'blq_caseAddr
			#"E. a E. b E. y ((blz_name x a /\ blz_num y b) /\ (l = blt_put blc_any_addr mz a b mz mz mz /\ o = sx_oAddr y))" '(a2 b2 y2)
			(λ (fact c)
				(let ((op (case-op 0 fact c 1 '(y2))))
					(as (item-is 0 fact same same (num-is (fact 0 'anl 'anl)) (num-is (fact 0 'anl 'anr)) same same same) (fact 0 'anr 'anr) (fst (snd op)) (snd (snd op))
						(row 'blq_letAddr `(iand ,(fact 0 'anl 'anr 'anl) ,(fst op))))))))

		# `eq` has no width in its record, and it's an op like the others
		(define F (add-case F 'blq_caseEq
			#"E. a E. b E. c E. y E. z ((blz_name x a /\ (blz_name y b /\ blz_name z c)) /\ (l = blt_put blc_any_eq mz a b c mz mz /\ o = sx_oB (sx_bEq y z)))" '(a2 b2 c2 y2 z2)
			(λ (fact c)
				(let* ((eq-set `(ax_mp ,V (ax_mp ,V sx_bEq_set))) (o-is (tr (fact 4 'anr 'anr) (sym `(Lsyl sx_oBEq ,(at 4 1))))) (parts `(Lsyl (blq_opOf ,V) (iand ,(c 4 'anr) ,o-is)))
						(x-low (low-of (fact 4 'anl 'anl))) (y-low (low-of (fact 4 'anl 'anr 'anl))) (z-low (low-of (fact 4 'anl 'anr 'anr)))
						(made `(Lsyl (!! blq_down_bEq m9 y9 x9 t9) (iand (iand (iand ,(c 4 'anl 'anl 'anl) (iand ,(fst parts) ,(fst (snd parts))))
							(iand (iand ,(fst y-low) ,(fst z-low)) (iand (Lsyl anl (Lsyl blq_zeroNum ,(at 4 4))) ,(tr `(Lsyl anr (Lsyl blq_zeroNum ,(at 4 4))) (sym (at 4 3))))))
							(iand (iand ,(at 4 2) ,(at 4 1)) (La1i tru)))))
						(two `(Lsyl (blq_twoMade ,V ,V) (iand (iand (iand ,x-low (iand ,(fst y-low) ,(fst z-low))) (iand ,(snd (fact 4 'anl 'anr 'anl)) ,(snd (fact 4 'anl 'anr 'anr)))) (iand ,made ,(nest 2 (length twos) (at 4 2)))))))
					`(!! opsUse o2 (La1i ,eq-set) (!! opsUse i2 (La1i ,(num 5)) (!! opsUse n2 (La1i ,z) (!! opsUse m2 (La1i sx_Z_set)
						,(as (item-is 4 fact (tr `(La1i (Teqcom ,(bkM-add 5 37))) `(sylc pAddEq ,(sym (at 4 2)) ,same)) (sym (at 4 3)) (num-is (fact 4 'anl 'anl)) same same (sym (at 4 3)) (sym (at 4 3)))
							o-is same `(Lsyl blq_plainValue (iand ,(snd (snd parts)) (Lsyl anr (Lsyl anl ,made))))
							(row 'blq_letTwo `(iand (iand ,(fst two) (La1i tru)) ,(snd two))))))))))))

		# --The ops with an object and a slot or an octet: what the rows ask of them at the depth D
		(define (slot-more y x longs known) `(iand (iand (iand ,y ,x) ,longs) ,known))
		(define (octet-more y x long num-p size known)
			`(iand (iand (iand ,y ,x) (iand ,long (iand ,(fst num-p) (mpbird (Lsyl blq_sizeC ,(snd num-p)) ,size)))) ,known))
		(define F (add-case F 'blq_caseGet
			#"E. a E. b E. c E. y E. z ((blz_name x a /\ (blz_name y b /\ blz_name z c)) /\ (l = blt_put blc_op_get mz a b c mz mz /\ o = sx_oGet y z))" '(a2 b2 c2 y2 z2)
			(λ (fact c)
				(let* ((op (λ (d) (case-op d fact c 4 '(y2 z2)))) (y (fact 3 'anl 'anr 'anl)) (x (fact 3 'anl 'anr 'anr))
						(it (λ (p) (as (item-is 3 fact same same (num-is (fact 3 'anl 'anl)) (num-is y) (num-is x) same same) (fact 3 'anr 'anr) (fst (snd (op 3))) (snd (snd (op 3))) p)))
						(more (λ (known) (slot-more (low-of y) (low-of x) (fst (fst (op 3))) known))))
					(bound-to '(p2 s2) (snd (fst (op 0)))
						(it (row 'blq_letGetSlot (more `(iand (mpbid (Lsyl blq_kindC (iand anr ,same)) ,(from 1 'anr 'anl)) (Lmpd anr ,(from 1 'anr 'anr))))))
						(it (row 'blq_letGet (more `(iand ,(from 1 'anr 'anl) anr)))))))))
		(define F (add-case F 'blq_caseLoad
			#"E. n E. a E. b E. c E. m E. y E. z ((blz_name x a /\ ((blz_num m n /\ blt_isSize n) /\ (blz_name y b /\ blz_name z c))) /\ (l = blt_put blc_op_get_octets n a b c mz mz /\ o = sx_oLoad m y z))"
			'(n2 a2 b2 c2 m2 y2 z2)
			(λ (fact c)
				(let* ((op (λ (d) (case-op d fact c 5 '(m2 y2 z2)))) (size (fact 3 'anl 'anr 'anl)) (y (fact 3 'anl 'anr 'anr 'anl)) (x (fact 3 'anl 'anr 'anr 'anr))
						(it (λ (name known) (as (item-is 3 fact same (num-is (fst size)) (num-is (fact 3 'anl 'anl)) (num-is y) (num-is x) same same) (fact 3 'anr 'anr) same (snd (snd (op 3)))
							(row name `(iand ,(fst (snd (op 3))) ,(octet-more (low-of y) (low-of x) (fst (fst (op 3))) (fst size) (snd size) known)))))))
					(bound-to '(p2 s2) (snd (fst (op 0)))
						(it 'blq_letLoadStart `(mpbid (Lsyl blq_kindC anr) ,(from 1 'anr)))
						(it 'blq_letLoad `(iand ,(from 1 'anr) anr)))))))

		(define F (add-case F 'blq_caseCast
			#"E. a E. b E. s E. y ((blz_name x a /\ (blz_name y b /\ sx_isList sxt_OTy s)) /\ (l = blt_put (pAdd blc_up blt_opCode) mz a b mz mz mz /\ o = sx_oCast s y))" '(a2 b2 s2 y2)
			(λ (fact c)
				(let ((op (case-op 0 fact c 3 '(s2 y2))) (y (fact 0 'anl 'anr 'anl)))
					(as (item-is 0 fact `(La1i (Teqtr ,(bkM-add 37 12) (Teqcom ,(bkM-add 12 37)))) same (num-is (fact 0 'anl 'anl)) (num-is y) same same same) (fact 0 'anr 'anr) (fst op) (snd op)
						(row 'blq_letCast `(iand ,(low-of y) ,(fact 0 'anl 'anr 'anr))))))))
		(define F (add-case F 'blq_caseEmpty #"E. a (blz_name x a /\ (l = blt_put blc_op_empty mz a mz mz mz mz /\ o = sx_oEmpty))" '(a2)
			(λ (fact c)
				(let ((op (case-op 0 fact c 6 '())))
					(as (item-is 0 fact same same (num-is (fact 0 'anl)) same same same same) (fact 0 'anr 'anr) (fst op) (snd op) (row 'blq_letEmpty '(La1i tru)))))))
		(define F (add-case F 'blq_caseImage
			(str #"E. n E. a E. b E. c E. d E. v E. i E. m E. s E. y ((blz_name x a /\ (blt_let m (blt_put i n a b c d v) x s y /\ ~ " own #")) /\ (l = blt_put (pAdd blc_up i) n a b c d v /\ o = sx_oB s))")
			'(n2 a2 b2 c2 d2 v2 i2 m2 s2 y2)
			(λ (fact c)
				(let ((parts `(Lsyl (blq_opOf ,V) (iand ,(c 0 'anr) ,(fact 0 'anr 'anr)))))
					(as (fact 0 'anr 'anl) (fact 0 'anr 'anr) same same
						`(Lsyl (!! blq_byImage t1 z1 p1 v1 c1 hN) (iand (iand ,(snd (snd parts)) ,(fact 0 'anl 'anr 'anr))
							(Lsyl blq_letImage (iand (iand ,(c 0 'anl 'anl 'anl) (iand ,(fst parts) ,(fst (snd parts)))) (iand ,(low-of (fact 0 'anl 'anl)) ,(fact 0 'anl 'anr 'anl)))))))))))

		# --All of them
		(define let-cases '(blq_caseConst blq_caseAny blq_caseAddr blq_caseEq blq_caseGet blq_caseLoad blq_caseCast blq_caseEmpty blq_caseImage))
		(define F (add-theorem F 'blq_letRow (binders '() '(o w z l)) (str "(" given #") /\ blz_let l x o -> " let-goal)
			`(Lmpd anr ,(foldr (λ (name r) (let ((p `(exp (Lsyl (!! ,name t1 z1 p1 v1 c1 hN) (iand anll anr))))) (if r `(eord ,p ,r) p))) #false let-cases))))
	))
