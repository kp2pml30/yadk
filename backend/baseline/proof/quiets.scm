# The steps of a course for the items of rank 1: those that change nothing, and an `any-block`
(define-library (backend baseline proof quiets)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx lib context) tr)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) open)
		(backend object proof tac)
		(only (backend baseline proof made) on from sym cases nest)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof objects) add-public)
		(only (backend baseline proof courses) calls-row counts-row leaves-row turn-row)
		(prefix (only (backend baseline proof course) F) backend/baseline/proof/course:))
	(export F no-calls put item item-sets is-set sets-of pairs words ands-of)
	(begin
		(define F (unit "backend/baseline/proof/quiets"))
		(import-unit F backend/baseline/proof/course:F)
		(define (str . parts) (flat (foldr string-append "" parts)))
		(define (op name) (offset (string-append "blc_" name)))
		(define V 'xSetS)
		(define (is-set x) (list (string->symbol (string-append "h" (symbol->string x))) (string-append "xSet " (symbol->string x))))
		(define (sets-of xs) (map (λ (x) (car (is-set x))) xs))
		(define (pairs sets) (if (null? (cdr sets)) (car sets) `(xSetP ,(car sets) ,(pairs (cdr sets)))))
		(define (names->text xs) (map symbol->string xs))
		(define (ands-of ps) (foldr (λ (p q) (if q `(iand ,p ,q) p)) #false ps))
		# T with the terms SETS for the names NAMES, from the congruence CONG of the row and the row SHOWN with them
		(define (put names sets cong shown)
			(let ((n (length names)))
				(let loop ((names names) (sets sets))
					(if (null? names)
						`(mpbird (Lsyl ,cong ,(ands-of (map (λ (i) (at n i)) (iota 1 1 (+ n 1))))) (Lsyl ,shown ,(up n)))
						`(!! xPut ,(car names) ,(car sets) ,(loop (cdr names) (cdr sets)))))))
		(define (ands-text ts) (foldr (λ (p q) (if q (str p #" /\ (" q ")") p)) #false ts))
		(define (same-text xs ys) (ands-text (map (λ (p) (str (car p) " = " (cdr p))) (zip cons xs ys))))

		# --What an item calls
		(def F pub blp_callsOn ((I B C D Y class)) wff (calls-row "I" "B" "C" "D" "Y"))
		(def F pub blp_callsBelow ((I B C D L class) (dummy y set)) wff #"A. y (blp_callsOn I B C D y -> paLT y L)")
		(theorem F blp_callsOnC ((I B C D Y J K L M class)) #"(I = J /\ (B = K /\ (C = L /\ D = M))) -> (blp_callsOn I B C D Y <-> blp_callsOn J K L M Y)" (proof (by congr)))
		# from EQ, that a list of variables is that of classes with these SETS, the equality of each
		(define (injected sets eq)
			(if (null? (cdr sets)) (list eq)
				(let ((p `(xInjD ,V ,(pairs (map (λ (_) V) (cdr sets))) ,(car sets) ,(pairs (cdr sets)) ,eq))) (cons (fst p) (injected (cdr sets) (snd p))))))
		(define words '(I N A B C D V))
		(define item-sets (sets-of (append words '(Ec Xw))))
		(define item "(blt_with (blt_put I N A B C D V) Ec Xw)")
		(define F (add-public F 'blp_callsOut `((I N A B C D V Ec Xw Y class) ,@(map is-set (append words '(Ec Xw)))) (str "blp_calls " item " Y -> blp_callsOn I B C D Y")
			(let* ((seven (λ (x) (pairs (map x words)))) (var (λ (_) V)) (eqs (injected (sets-of words) (fst `(xInjD ,(seven var) (xSetP ,V ,V) ,(seven (λ (x) (car (is-set x)))) (xSetP hEc hXw) ,(tr (sym '(Lsyl anl anr)) same))))))
				(named (open 'Lid (list '(i n a b c d v e x)
					`(mpbid (Lsyl blp_callsOnC ,(ands-of (map (λ (k) (list-ref eqs k)) '(0 3 4 5)))) ,(on 'anr 'anr))))))))
		(define first-calls '("op-block" "op-addr" "op-jump"))
		(define next-calls '("any-block" "any-addr" "any-jump" "op-program" "op-body" "op-rest" "op-enter" "op-closure" "op-lambda" "op-frame"))
		# from P, that the op K is 1 of NAMES
		(define (none-of k names p)
			(let ((no `(sylc absurd (La1i ,(ne k (op (car names)))) ,(if (null? (cdr names)) p 'anr))))
				(if (null? (cdr names)) no (cases p (list no (none-of k (cdr names) 'anr))))))
		(theorem F blp_notBoth ((a b wff)) #"a -> ~ (~ a /\ b)" '(mtd notnot1 (exp (Lsyl anl anr))))
		(theorem F blp_notLisp ((O class)) "paLT O blc_op_program -> ~ blp_isLisp O" 'blp_notBoth)
		(theorem F blp_notEither ((a b wff)) #"b -> ~ (a /\ ~ b)" '(mtd notnot1 (exp (Lsyl anr anr))))
		(theorem F blp_notLispHigh ((O class)) "paLT blc_op_bind O -> ~ blp_isLisp O" 'blp_notEither)
		(define (rank-1 k) (if (< k (op "op-program")) `(ax_mp ,(bkM-lt k (op "op-program")) blp_notLisp) `(ax_mp ,(bkM-lt (op "op-bind") k) blp_notLispHigh)))
		# from P that the op K, which is none of rank 2, calls a block: SECOND and NEW are for what `any` ones and `op-new` call, where K is such a one
		(define (no-calls k p second new)
			(cases p (list
				(none-of k first-calls '(Lsyl anl anr))
				(cases 'anr (list
					(or second (none-of k next-calls '(Lsyl anl anr)))
					(cases 'anr (list
						(or new `(sylc absurd (La1i ,(ne k (op "op-new"))) (Lsyl anl anr)))
						`(sylc absurd (La1i ,(rank-1 k)) (Lsyl anl anr)))))))))
		(theorem F blp_callsAny ((B C D Y class)) "blp_callsOn blc_any_block B C D Y -> Y = pAdd u1 B" (no-calls (op "any-block") 'Lid '(Lsyl anr anr) #false))

		# --Quiet ops
		(def F pub blp_isQuiet ((O class)) wff (str #"~ ((O = blc_op_block \/ O = blc_op_start) \/ ((O = blc_any_block \/ (O = blc_op_body \/ O = blc_op_rest)) \/ (blp_splits O \/ O = blc_op_program))) /\
			~ blp_isLisp O"))
		(define split-ops '("op-word" "op-two" "op-octets" "op-closure" "op-group" "op-lambda" "op-frame" "op-apply" "op-bind"))
		(define (right-nested xs) (if (null? (cdr xs)) (car xs) (list (car xs) (right-nested (cdr xs)))))
		(define changing `(("op-block" "op-start") (("any-block" ("op-body" "op-rest")) (,(right-nested split-ops) "op-program"))))
		# from the last fact, which is TREE, and (LEAF NAME D) for that the op is NAME, D facts behind the premise
		(define (each tree d leaf) (if (string? tree) (leaf tree d) (cases 'anr (map (λ (t) (each t (+ d 1) leaf)) tree))))
		(define (not-changing leaf) `(mtd (La1i (ordIrrefl ,(bkM-nat 0))) (exp ,(each changing 1 leaf))))
		(theorem F blp_isBelow ((O K P class)) "O = K -> (paLT O P <-> paLT K P)" (proof (by congr)))
		(theorem F blp_isAbove ((O K P class)) "O = K -> (paLT P O <-> paLT P K)" (proof (by congr)))
		(define (not-below a b) (if (= a b) `(ordIrrefl ,(bkM-nat a)) `(sxrLtAsym ,(bkM-nat b) ,(bkM-lt b a))))
		(define first (op "op-program"))
		(define last (op "op-bind"))
		(theorem F pub blp_quietLow ((O class)) #"paLT O blc_op_program /\ (~ O = blc_op_block /\ (~ O = blc_op_start /\ ~ O = blc_any_block)) -> blp_isQuiet O"
			(named `(iand
				,(not-changing (λ (name d)
					(cond
						((equal? name "op-block") `(sylc absurd (Lsyl ,(on 'anr 'anl) ,(up d)) anr))
						((equal? name "op-start") `(sylc absurd (Lsyl ,(on 'anr 'anr 'anl) ,(up d)) anr))
						((equal? name "any-block") `(sylc absurd (Lsyl ,(on 'anr 'anr 'anr) ,(up d)) anr))
						(else `(sylc absurd (La1i ,(not-below (op name) first)) (mpbid (Lsyl blp_isBelow anr) (Lsyl anl ,(up d))))))))
				(Lsyl blp_notLisp anl))))
		(theorem F pub blp_quietHigh ((O class)) "paLT blc_op_bind O -> blp_isQuiet O"
			(named `(iand
				,(not-changing (λ (name d) `(sylc absurd (La1i ,(not-below last (op name))) (mpbid (Lsyl blp_isAbove anr) ,(up d)))))
				blp_notEither)))
		(theorem F blp_quietLeaves ((a b c d e f g wff)) #"~ ((a \/ b) \/ ((c \/ (d \/ e)) \/ (f \/ g))) -> ~ ((a \/ b) \/ (c \/ (d \/ (e \/ g))))"
			`(mtd Lid (exp ,(cases 'anr (list '(orld anr) (cases 'anr (list '(orrd (orld (orld anr))) (cases 'anr (list '(orrd (orld (orrd (orld anr))))
				(cases 'anr (list '(orrd (orld (orrd (orrd anr)))) '(orrd (orrd (orrd anr))))))))))))))
		(define not-first '(mtd Lid (exp (orld (orld anr)))))
		(theorem F blp_quietFirst ((a b c d e f g wff)) #"~ ((a \/ b) \/ ((c \/ (d \/ e)) \/ (f \/ g))) -> ~ a /\ (~ c /\ ~ f)"
			`(iand ,not-first (iand (mtd Lid (exp (orrd (orld (orld anr))))) (mtd Lid (exp (orrd (orrd (orld anr))))))))
		(theorem F blp_slotSplits ((O class)) "blp_slots O -> blp_splits O" (cases 'Lid (list '(orld anr) (cases 'anr (list '(orrd (orld anr)) '(orrd (orrd (orld anr))))))))

		# --The parts of a step with terms for their names
		(theorem F blp_countsC ((O S T C P L D Q M class)) (str #"C = D /\ (P = Q /\ L = M) -> (" (counts-row "O" "S" "T" "C" "P" "L") " <-> " (counts-row "O" "S" "T" "D" "Q" "M") ")") (proof (by congr)))
		(theorem F blp_countsOf ((O S T C P L class) (hC "xSet C") (hP "xSet P") (hL "xSet L")) (str (counts-row "O" "S" "T" "C" "P" "L") " -> blp_counts O S T")
			(named (put '(c s l) '(hC hP hL) 'blp_countsC 'Lid)))
		(theorem F blp_leavesC ((O B E G S T C P L D Q M class)) (str #"C = D /\ (P = Q /\ L = M) -> (" (leaves-row "C" "P" "L") " <-> " (leaves-row "D" "Q" "M") ")") (proof (by congr)))
		(theorem F blp_leavesOf ((O B E G S T C P L class) (hC "xSet C") (hP "xSet P") (hL "xSet L")) (str (leaves-row "C" "P" "L") " -> blp_leaves O B E G S T")
			(named (put '(c s l) '(hC hP hL) 'blp_leavesC 'Lid)))
		(define (entry s x) (str "(pr B (pr " s " " x #") e. E /\ S = pr u1 " x ")"))
		(theorem F blp_entryC ((E B S P X Q Y class)) (str #"P = Q /\ X = Y -> (" (entry "P" "X") " <-> " (entry "Q" "Y") ")") (proof (by congr)))
		(theorem F blp_quietEntry ((E B S P X class) (bound s x set) (hP "xSet P") (hX "xSet X")) (str (entry "P" "X") " -> E. s E. x " (entry "s" "x"))
			(put '(s x) '(hP hX) 'blp_entryC 'Lid))
		(define (called g r s) (str "(" g " = pr " r " " s #" /\ A. y (blp_calls F y -> paLT y " r "))"))
		(theorem F blp_calledC ((F G R S P Q class) (bound y set)) (str #"R = P /\ S = Q -> (" (called "G" "R" "S") " <-> " (called "G" "P" "Q") ")") (proof (by congr)))
		(theorem F blp_calledOf ((F G R S class) (bound r s y set) (hR "xSet R") (hS "xSet S")) (str (called "G" "R" "S") " -> E. r E. s " (called "G" "r" "s"))
			(put '(r s) '(hR hS) '(!! blp_calledC y) 'Lid))
		(define turn-names '(i n a b c d v e x g h p q j k u w m z))
		(define (capitals k) (map (λ (x) (string->symbol (string-append (string (- (string-ref (symbol->string x) 0) 32)) (number->string k)))) turn-names))
		(define (row-of xs) (apply turn-row (names->text xs)))
		(define F (add-theorem F 'blp_turnC `((E F S T ,@(capitals 1) ,@(capitals 2) class) (bound o r s y set))
			(str (same-text (names->text (capitals 1)) (names->text (capitals 2))) " -> (" (row-of (capitals 1)) " <-> " (row-of (capitals 2)) ")") '(:steps (by congr))))
		(define F (add-theorem F 'blp_turnOf `((E F S T ,@(capitals 1) class) (bound o r s y set) ,@(map is-set (capitals 1))) (str (row-of (capitals 1)) " -> blp_turn E F S T")
			(named (put turn-names (sets-of (capitals 1)) '(!! blp_turnC o r s y) 'Lid))))

		# --The steps
		(define counts "(pr Cn (pr Pn Ln))")
		(define counts-set '(xSetP hCn (xSetP hPn hLn)))
		(define F (add-public F 'blp_stepQuiet `((E R I N A B C D V Ec Xw Cn Pn Ln G J W M class) ,@(map is-set (append words '(Ec Xw Cn Pn Ln G J W M))))
			(str #"(blp_isQuiet I /\ (pNat Cn /\ (pNat Pn /\ pNat Ln))) /\ (blp_callsBelow I B C D Cn /\ ~ blp_heads R) ->
				blp_step E " item " R (blp_state " counts " G J W M) (blp_state " counts " G J W M)")
			(let* ((quiet (on 'anl 'anl 'anl)) (rank (on 'anl 'anl 'anr)) (firsts `(Lsyl blp_quietFirst ,quiet)) (not (λ (p) `(exp (sylc absurd (Lsyl ,p anl) anr)))))
				(named `(iand
					(Lsyl (!! blp_turnOf o r s y ,@item-sets ,counts-set ,counts-set hG hG hJ hJ hW hW hM hM) (iand
						(iand (iand (orld ,same) (iand ,same ,same)) (iand
							(iand (Lsyl (blp_countsOf hCn hPn hLn) (iand (iand ,same ,(on 'anl 'anr)) ,(nest 4 5 `(iand ,quiet ,same)))) ,(ex '(a z) (nest 4 5 `(iand ,rank ,same))))
							(iand ,(ex '(i j) (nest 3 4 `(iand ,rank ,same))) (iand
								(iand (iand (iand ,(not (fst (snd firsts))) ,(not (fst firsts))) (exp (sylc absurd (Lsyl ,(snd (snd firsts)) anl) (Lsyl blp_slotSplits anr)))) (iand ,(not rank) (orld ,same)))
								(Lsyl (blp_leavesOf hCn hPn hLn) (iand ,same ,(nest 3 4 `(iand (Lsyl blp_quietLeaves ,quiet) (iand ,same ,(not (snd (snd firsts))))))))))))
						(Lsyl (!! blp_calledOf r s y hCn (xSetP hPn hLn)) (iand ,same
							(!! iald y (exp (Lmpd (Lsyl (blp_callsOut ,@item-sets) anr) (Lsyl (!! eal y) ,(on 'anl 'anr 'anl)))))))))
					,(on 'anr 'anr))))))
		(define any (op "any-block"))
		(define not-lisp `(La1i ,(rank-1 any)))
		(define (never name) `(sylc absurd (La1i ,(ne any (op name))) anr))
		(define any-words '(N A B C D V))
		(define any-sets `(,(num any) ,@(sets-of (append any-words '(Ec Xw)))))
		(define new-counts "(pr Cn (pr (pAdd u1 Pn) (pAdd u2 Ln)))")
		(theorem F blp_justAt ((X Y Z class)) #"X = Y /\ paLT Y Z -> paLT X Z" '(mpbird (Lsyl blp_isBelow anl) anr))
		(define F (add-public F 'blp_stepAny `((E R N A B C D V Ec Xw Cn Pn Ln G J Sy Xn W M Z class) ,@(map is-set (append any-words '(Ec Xw Cn Pn Ln G J Sy Xn W M Z))))
			(str #"(((pNat Cn /\ (pNat Pn /\ pNat Ln)) /\ ~ Pn = mz) /\ (paLT (pAdd u1 B) Cn /\ (pr B (pr Sy Xn) e. E /\ blp_takes (pAdd u1 B) M Z))) /\
				((W = pr u1 Xn \/ W = mz) /\ ~ blp_heads R) ->
				blp_step E (blt_with (blt_put blc_any_block N A B C D V) Ec Xw) R (blp_state " counts " G J (pr u1 Xn) M) (blp_state " new-counts " G J W Z)")
			(named `(iand
				(Lsyl (!! blp_turnOf o r s y ,@any-sets ,counts-set (xSetP hCn (xSetP blm_addSet blm_addSet)) hG hG hJ hJ (xSetP ,(num 1) hXn) hW hM hZ) (iand
					(iand (iand (orld ,same) (iand ,same ,same)) (iand
						(iand (Lsyl (blp_countsOf hCn hPn hLn) (iand (iand ,same ,(on 'anl 'anl 'anl)) ,(nest 1 5 `(iand (orld ,same) ,same)))) ,(ex '(a z) (nest 4 5 `(iand ,not-lisp ,same))))
						(iand ,(ex '(i j) (nest 3 4 `(iand ,not-lisp ,same))) (iand
							(iand (iand (iand (a1d (Lsyl (!! blp_quietEntry s x hSy hXn) (iand ,(on 'anl 'anr 'anr 'anl) ,same))) (exp ,(never "op-block")))
									(exp ,(none-of any '("op-word" "op-two" "op-octets") 'anr)))
								(iand (exp (sylc absurd ,not-lisp anr)) ,(cases (on 'anr 'anl) '((orld anr) (orrd (orld anr))))))
							(Lsyl (blp_leavesOf hCn hPn hLn) (iand ,same ,(nest 2 4 `(iand (orld ,same) (iand ,(on 'anl 'anl 'anr) ,(on 'anl 'anr 'anr 'anr))))))))))
					(Lsyl (!! blp_calledOf r s y hCn (xSetP hPn hLn)) (iand ,same
						(!! iald y (exp (Lsyl blp_justAt (iand (Lsyl blp_callsAny (Lsyl (blp_callsOut ,@any-sets) anr)) ,(on 'anl 'anl 'anr 'anl)))))))))
				,(on 'anr 'anr)))))
	))
