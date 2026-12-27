# The bodies with objects whose names are all bound and have the widths that their uses ask for: what the layout needs to know of the blocks, of rank 1 and of rank 2 alike
(define-library (backend baseline proof typing)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx text terms) eqs)
		(only (frontend lisp source machine) flat)
		(backend object proof tac)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof terms) str V conj or-of deep for-classes)
		(prefix (only (backend baseline proof terms) F) backend/baseline/proof/terms:))
	(export F width-rows use-rows op-rows act-rows clause clauses)
	(begin
		(define F (unit "backend/baseline/proof/typing"))
		(import-unit F backend/baseline/proof/terms:F)

		# --What an op asks for: a row (FORM NAMES CLAUSE) of a table says that of the op FORM with the parts NAMES the CLAUSE holds
		(define (form-text f names) (if (null? names) (str "sx_" f) (str "sx_" f (foldr (λ (x r) (str " " (symbol->string x) r)) "" names))))
		(define (clause g row) (str (foldr (λ (x r) (str "A. " (symbol->string x) " " r)) "" (cadr row)) "(" g " = " (form-text (car row) (cadr row)) " -> " (list-ref row 2) ")"))
		(define (clauses g rows) (foldr (λ (row r) (if r (str (clause g row) #" /\ (" r ")") (clause g row))) #false rows))
		(define operand "pr (pAdd u2 (natv y)) (natv m) e. D")
		(define (all-of names forms text) (map (λ (f) (list f names text)) forms))
		# of rank 0: the names have the widths D, 2 higher as in the lowering, and the op has the width W. Those that are left out have ops of their own in rank 1
		(define width-rows
			(append
				(all-of '(m k) '("bConst") #"W = natv m /\ blt_isWidth W")
				(all-of '(m y) '("bZext" "bTrunc") "W = natv m")
				(all-of '(m k y) '("bShl" "bAshr") (str operand #" /\ W = natv m"))
				(all-of '(k y) '("bLshr") "pr (pAdd u2 (natv y)) W e. D")
				(all-of '(m y) '("bSext") #"pr (pAdd u2 (natv y)) u20 e. D /\ W = natv m")
				(all-of '(y m) '("bLoad") "W = pMul u8 (natv m)")
				(all-of '(y) '("bMmap") "W = u40")
				(all-of '(m y x) '("bAdd" "bSub" "bMul" "bShlBy" "bLshrBy" "bAshrBy" "bDivs" "bRems") (str operand #" /\ W = natv m"))
				(all-of '(m y x) '("bLts") (str operand #" /\ W = u1"))
				(all-of '(y x) '("bDivu" "bRemu") "pr (pAdd u2 (natv y)) W e. D")
				(all-of '(y x) '("bAnd" "bOr" "bXor") #"yb_wide W /\ pr (pAdd u2 (natv y)) W e. D")
				(all-of '(y x) '("bEq" "bLtu") "W = u1")
				(all-of '(y x u) '("bRead" "bWrite") "W = u40")))
		(def F blq_width ((D G W class) (dummy m k y x u set)) wff (clauses "G" width-rows))
		# and its operands are names of rank 1, of those that get a number 2 higher
		(define use-rows
			(append
				(map (λ (row) (list (car row) (cadr row) (conj (map (λ (x) (str "blq_isUse " (symbol->string x))) (filter (λ (x) (memq x '(y x u))) (cadr row)))))) (cdr width-rows))
				(all-of '(y m x) '("bStore") #"blq_isUse y /\ blq_isUse x") (all-of '(y x) '("bForget") #"blq_isUse y /\ blq_isUse x")))
		(def F blq_isUse ((Y class)) wff "blz_isName (natv Y)")
		(def F blq_uses ((G class) (dummy m k y x u set)) wff (clauses "G" use-rows))
		# what is known of a name, as the loop knows it: `pr u1 mz` for an object, `pr u2 v` for the constant v, and else `pr mz mz`
		(def F blq_value ((G Z class) (dummy m k set)) wff
			(flat #"E. m E. k (G = sx_bConst m k /\ (paLT (natv k) u10000000000000000 /\ Z = pr u2 (natv k))) \/ (~ E. m E. k G = sx_bConst m k /\ (Z = pr mz mz /\ ~ E. k G = sx_bAddr k))"))
		(def F blq_bound ((V Y class) (dummy p v set)) wff "E. p E. v pr (natv Y) (pr p v) e. V")
		(def F blq_slot ((V Y class) (dummy p v set)) wff #"E. p E. v (pr (natv Y) (pr p v) e. V /\ (p = u2 -> paLT v u10000000000))")
		(def F blq_block ((N K class)) wff "paLT (ms (natv K)) N")
		(def F blq_long ((D Y class)) wff "pr (pAdd u2 (natv Y)) u40 e. D")
		(def F blq_short ((S class)) wff "paLT (natv (list_len S)) u400")
		(define other "Z = pr mz mz")
		(define op-rows
			(list
				(list "oB" '(g) #"blq_uses g /\ (blq_width D g W /\ blq_value g Z)")
				(list "oAddr" '(k) (str #"blq_block N k /\ (W = mz /\ " other ")"))
				(list "oToAny" '(y) #"blq_bound V y /\ (W = u40 /\ Z = pr u1 mz)")
				(list "oCast" '(s y) (str #"W = mz /\ " other))
				(list "oGet" '(y x) #"((blq_long D y /\ blq_long D x) /\ blq_slot V x) /\ (W = u40 /\ Z = pr u1 mz)")
				(list "oLoad" '(m y x) (str #"(blq_long D y /\ blq_bound V x) /\ (W = pMul u8 (natv m) /\ " other ")"))
				(list "oEmpty" '() #"W = u40 /\ Z = pr u1 mz")))
		(define act-rows (list (list "oB" '(g) "blq_uses g") (list "oSet" '(y x u) #"(blq_long D y /\ blq_long D x) /\ blq_slot V x")
			(list "oStore" '(m y x u) #"blq_long D y /\ blq_bound V x")))
		(def F blq_op ((N D V G W Z class) (dummy g k y s x m set)) wff (clauses "G" op-rows))
		(def F blq_act ((D V G class) (dummy g m y x u set)) wff (clauses "G" act-rows))
		(def F blq_last ((N D V T class) (dummy k s y x l t set)) wff
			(flat #"E. k E. s (T = sx_oJump k s /\ (blq_block N k /\ blq_short s)) \/ (E. y E. s (T = sx_oJumpInd y s /\ blq_short s) \/ (E. y T = sx_oExit y \/
			E. y E. x E. k E. s E. l E. t (T = sx_oNew y x k s l t /\ (((blq_long D y /\ blq_long D x) /\ (blq_bound V y /\ blq_bound V x)) /\ ((blq_block N k /\ blq_short s) /\ (blq_block N l /\ blq_short t))))))"))

		# --A member ((D, V), T): so are all ops in the body T, before which the names have the widths D and are known as V. A rule is (NAME NAMES PREMISES SIDE MADE SET), as in `bodies`
		(define both `(xSetP ,V ,V))
		(define (node thm k) (fold (λ (p _) `(ax_mp ,V ,p)) thm (iota 0 1 k)))
		(define rules
			(list
				(list "End" '(d v t) '() "blq_last N d v t" "pr (pr d v) t" `(xSetP ,both ,V))
				(list "Let" '(d v x o t w z) '("pr (pr (yb_set d (pAdd u2 (natv x)) w) (yb_set v (natv x) z)) t") "blq_op N d v o w z" "pr (pr d v) (sx_oLet x o t)"
					`(xSetP ,both ,(node 'sx_oLet_set 3)))
				(list "Do" '(d v o t) '("pr (pr d v) t") "blq_act d v o" "pr (pr d v) (sx_oDo o t)" `(xSetP ,both ,(node 'sx_oDo_set 2)))
				(list "Branch" '(d v x t u) '("pr (pr d v) t" "pr (pr d v) u") "T." "pr (pr d v) (sx_oBranch x t u)" `(xSetP ,both ,(node 'sx_oBranch_set 3)))))
		(define (rule-row rule) (str (conj (append (map (λ (p) (str p " e. i")) (list-ref rule 2)) (list (list-ref rule 3)))) #" /\ y = " (list-ref rule 4)))
		(define rows (or-of (map (λ (rule) (str (foldr (λ (x r) (str "E. " (symbol->string x) " " r)) "" (cadr rule)) "(" (rule-row rule) ")")) rules)))
		(def F blq_bodyRule ((N class) (dummy i y d v x o t w z u set)) class (str "relationClass i y (" rows ")"))
		(def F blq_body ((N D V T class)) wff "sx_ind (blq_bodyRule N) (pr (pr D V) T)")
		(define F (congr-lemmas F '((blq_op 6 #t) (blq_act 3 #t) (blq_last 4 #t) (blq_body 4 #t))))
		(def F local blq_bodyRow ((N class) (i y set) (dummy d v x o t w z u set)) wff rows)
		(theorem F blq_bodyRowC ((N class) (i y j z set)) #"i = j /\ y = z -> (blq_bodyRow N i y <-> blq_bodyRow N j z)" (proof (by congr)))
		(theorem F blq_bodyAt ((N class) (i y set)) "iterEdge i y (blq_bodyRule N) <-> blq_bodyRow N i y"
			(with-dummies (d1 d2 d3 d4 d5 d6 d7 d8) `(!! relationAt i1 y1 @ exp @ Lsyl blq_bodyRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(define (part i n p) (if (= i 0) (if (= n 1) p (fst p)) (part (- i 1) (- n 1) (snd p))))
		(define (add-rule F rule place)
			(define names (cadr rule))
			(define prems (list-ref rule 2))
			(define count (length prems))
			(define row (string->symbol (str "blq_row" (car rule))))
			(define set `(La1i ,(list-ref rule 5)))
			(define (given d i) (part i (+ count 1) (up d)))
			(define (member k d) `(Lsyl blt_mem (iand ,(at d (+ k 1)) ,(at d (+ count 2 k)))))
			(define (row-from p) `(Lsyl (bi2i blq_bodyAt) (Lsyl (!! ,row ,@names) ,p)))
			(let ((F (add-theorem F row `((N class) (i y set) (bound ,@names set)) (str (rule-row rule) " -> blq_bodyRow N i y") (named (deep place (length rules) (ex names 'Lid))))))
				(for-classes F (string->symbol (str "blq_body" (car rule))) '(N) names
					(str (conj (append (map (λ (p) (str "sx_ind (blq_bodyRule N) (" p ")")) prems) (list (list-ref rule 3)))) " -> sx_ind (blq_bodyRule N) (" (list-ref rule 4) ")")
					(case count
						((0) `(Lmpd ,set (!! sx_indI0c y1 (exp (!! iald i1 ,(row-from 'Lid))))))
						((1) `(Lmpd ,set (Lmpd ,(given 0 0) (!! sx_indI1c x1 y1 (exp (exp (!! iald i1 (exp ,(row-from `(iand (iand ,(member 0 3) ,(given 3 1)) ,(at 3 2)))))))))))
						(else `(Lmpd ,set (Lmpd ,(given 0 1) (Lmpd ,(given 0 0) (!! sx_indI2c x1 z1 y1 (exp (exp (exp (!! iald i1 (exp (exp
							,(row-from `(iand (iand ,(member 0 5) (iand ,(member 1 5) ,(given 5 2))) ,(at 5 3))))))))))))))))))
		(define F (fold (λ (F at) (add-rule F (cdr at) (car at))) F (zip cons (iota 0 1 (length rules)) rules)))

		# --The parameters of the types S are the names from 1 on, and D and V have what is known of each
		(def F blq_param ((T W Z class) (dummy n s set)) wff
			(flat (str #"(T = sx_oAny /\ (W = u40 /\ Z = pr u1 mz)) \/ (E. n (T = sx_oBv n /\ (W = natv n /\ " other #")) \/ E. s (T = sx_oCodeOf s /\ (W = mz /\ " other ")))")))
		(def F blq_params ((S D V class) (dummy b t c w z set)) wff
			(flat #"A. b A. t A. c (S = list_append b (sx_Cons t c) -> E. w E. z ((pr (pAdd u2 (ms (natv (list_len b)))) w e. D /\ pr (ms (natv (list_len b))) z e. V) /\ blq_param t w z))"))
		(def F blq_sound ((N Q class) (dummy b s t d v set)) wff
			(flat #"A. b A. s A. t (pr b (pr s t) e. Q -> blq_short s /\ A. d A. v (blq_params s d v -> blq_body N d v t))"))

		# What an item counts for in the limit of the reader: 1, and 1 for each of its words
		(def F blq_words ((dummy z f e x set)) class "{z | E. f E. e E. x z = pr (blt_with f e x) (ms e)}")
	))
