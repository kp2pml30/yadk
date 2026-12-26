# The steps of a course for the records of rank 2, 1 for each op
(define-library (backend baseline proof coursesteps)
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
		(only (backend baseline proof quiets) put is-set sets-of words)
		(prefix (only (backend baseline proof quiets) F) backend/baseline/proof/quiets:))
	(export F specs step-name number-term)
	(begin
		(define F (unit "backend/baseline/proof/coursesteps"))
		(import-unit F backend/baseline/proof/quiets:F)
		(define (str . parts) (flat (foldr string-append "" parts)))
		(define (op name) (offset (string-append "blc_" name)))

		# --The parts of a step that quiets.scm has no terms for
		(define (stages-row a z)
			(str #"(O = blc_op_program /\ (S = pr mz (pr " a " " z #") /\ T = pr u1 (pr mz V)) \/ (
				(O = blc_op_word \/ (O = blc_op_two \/ O = blc_op_octets)) /\ ((S = pr u1 (pr C " z #") /\ paLT C " z #") /\ T = pr u1 (pr (pAdd u1 C) " z #")) \/ (
				O = blc_op_enter /\ (S = pr u1 (pr " z " " z #") /\ T = pr u2 (pr " z " " z #")) \/ (
				(O = blc_op_body \/ (O = blc_op_rest \/ ~ paLT O blc_op_constant)) /\ (blp_isLisp O /\ ((S = pr u2 (pr " a " " z #") /\ T = S) /\ (O = blc_op_constant -> paLT B " z #"))) \/
				~ blp_isLisp O /\ T = S))))"))
		(theorem F blj_stagesC ((O B C V S T A Z X Y class)) (str #"A = X /\ Z = Y -> (" (stages-row "A" "Z") " <-> " (stages-row "X" "Y") ")") (proof (by congr)))
		(theorem F blj_stagesOf ((O B C V S T A Z class) (hA "xSet A") (hZ "xSet Z")) (str (stages-row "A" "Z") " -> blp_stages O B C V S T")
			(named (put '(a z) '(hA hZ) 'blj_stagesC 'Lid)))
		(define (lambdas-row i j)
			(str #"(O = blc_op_lambda /\ ((S = pr D " j #" /\ ~ D = " j #") /\ T = pr (pAdd u1 D) " j #") \/ (
				O = blc_op_group /\ (S = pr " i " " i #" /\ T = pr u1 (pAdd u1 V)) \/ (
				(blp_isLisp O /\ ~ (O = blc_op_lambda \/ O = blc_op_group)) /\ (S = pr " i " " i #" /\ T = S) \/
				~ blp_isLisp O /\ T = S)))"))
		(theorem F blj_lambdasC ((O D V S T A Z X Y class)) (str #"A = X /\ Z = Y -> (" (lambdas-row "A" "Z") " <-> " (lambdas-row "X" "Y") ")") (proof (by congr)))
		(theorem F blj_lambdasOf ((O D V S T A Z class) (hA "xSet A") (hZ "xSet Z")) (str (lambdas-row "A" "Z") " -> blp_lambdas O D V S T")
			(named (put '(i j) '(hA hZ) 'blj_lambdasC 'Lid)))
		(define (split-row c s x l) (str "((G = pr (pAdd u1 " c ") " l #" /\ pr " c " (pr " s " " x #") e. E) /\ W = pr u1 " x ")"))
		(theorem F blj_splitRowC ((E G W C S X L K T Y M class)) (str #"C = K /\ (S = T /\ (X = Y /\ L = M)) -> (" (split-row "C" "S" "X" "L") " <-> " (split-row "K" "T" "Y" "M") ")") (proof (by congr)))
		(theorem F blj_splitOf ((E G W C S X L class) (hC "xSet C") (hS "xSet S") (hX "xSet X") (hL "xSet L")) (str (split-row "C" "S" "X" "L") " -> blp_split E G W")
			(named (put '(c s x l) '(hC hS hX hL) 'blj_splitRowC 'Lid)))

		# --An op by its number K
		(define (is? k . names) (and (member k (map op names)) #true))
		(define (never k name) `(sylc absurd (La1i ,(ne k (op name))) anr))
		(define (place k names) (let loop ((i 0) (l names)) (if (= k (op (car l))) i (loop (+ i 1) (cdr l)))))
		(define (one-of k names) (nest (place k names) (length names) same))
		(define (nested xs) (if (null? (cdr xs)) (car xs) (list (car xs) (nested (cdr xs)))))
		# from the last fact, which is a TREE of ops, any statement
		(define (refuted k tree) (if (string? tree) (never k tree) (cases 'anr (map (λ (t) (refuted k t)) tree))))
		(define (not-in k tree) `(mtd (La1i (ordIrrefl ,(bkM-nat 0))) (exp ,(refuted k tree))))
		(define splitting '("op-word" "op-two" "op-octets" "op-closure" "op-group" "op-lambda" "op-frame" "op-apply" "op-bind"))
		(define slotted '("op-word" "op-two" "op-octets"))
		(define seen '("any-block" "op-body" "op-rest"))
		(define started '("any-block" "op-body" "op-rest" "op-program"))
		(define calling '("any-block" "any-addr" "any-jump" "op-program" "op-body" "op-rest" "op-enter" "op-closure" "op-lambda" "op-frame"))
		(define (not-below a b) (if (= a b) `(ordIrrefl ,(bkM-nat a)) `(sxrLtAsym ,(bkM-nat b) ,(bkM-lt b a))))
		(define (is-lisp k) `(La1i (iani ,(not-below k (op "op-program")) ,(not-below (op "op-bind") k))))

		# --The steps. All have in front: the counts are numbers, a block was seen, and block 27 of the sink, `run-return`, is there; what they ask for themselves; and what follows
		(define nats (on 'anl 'anl 'anl 'anl))
		(define later (on 'anl 'anl 'anl 'anr))
		(define (own d . steps) (apply from (append (list d 'anl 'anr) steps)))
		(define (number-term k) (cond ((= k 1) "u1") ((even? k) (str "(Tb0 " (number-term (quotient k 2)) ")")) (else (str "(Tb1 " (number-term (quotient k 2)) ")"))))
		(define (step-name k) (string->symbol (string-append "blj_step" (number->string k 10))))
		# ASK is what the op asks for. CN is the count, of the set CN-SET; G and J with their next values, each (TEXT SET), and W and W2 the names. The set of the blocks to start is M, then Z.
		# LESS proves in a context D deeper that the block B is there, TAKEN that it starts, SLOT that the slot fits, ENTRY what `E` has
		(define (add-step F k vars ask cn cn-set g g2 j j2 w w2 stage-sets lambda-sets less taken slot other entry)
			(let* ((split? (is? k "op-word" "op-two" "op-octets" "op-closure" "op-group" "op-lambda" "op-frame" "op-apply" "op-bind"))
					(program? (is? k "op-program")) (seen? (is? k "op-body" "op-rest")) (slot? (is? k "op-word" "op-two" "op-octets")) (starts? (or program? seen?))
					(new-count (if (or split? program?) (str "(pAdd u1 " cn ")") cn)) (new-set (if (or split? program?) 'blm_addSet cn-set))
					(more (λ (a b) (str "(pr (pAdd " a " Pn) (pAdd " b " Ln))")))
					(new-rest (cond (split? (more "u1" "u2")) (seen? (more "u1" "u2")) (program? (more "u2" "u4")) (else "(pr Pn Ln)")))
					(rest-set (if (or split? starts?) '(xSetP blm_addSet blm_addSet) '(xSetP hPn hLn)))
					(m2 (if starts? "Z" "M")) (m2-set (if starts? 'hZ 'hM))
					(item-sets `(,(num k) hN hA hB hC hD hV hEc hXw))
					(split-is (λ () `(Lsyl (blj_splitOf hCq hSy hXn (xSetP hPn hLn)) (iand (iand ,same ,entry) ,same)))))
				(add-theorem F (step-name k)
					`((E R N A B C D V Ec Xw Pn Ln W M Z ,@vars class) ,@(map is-set (append '(N A B C D V Ec Xw Pn Ln W M Z) vars)))
					(str "(((((pNat " cn #" /\ (pNat Pn /\ pNat Ln)) /\ ~ Pn = mz) /\ paLT (Tb1 (Tb1 (Tb0 (Tb1 u1)))) " cn #") /\ " ask #") /\ ~ blp_heads R) ->
						blp_step E (blt_with (blt_put " (number-term k) " N A B C D V) Ec Xw) R (blp_state (pr " cn " (pr Pn Ln)) " (car g) " " (car j) " " (car w) " M)
							(blp_state (pr " new-count " " new-rest ") " (car g2) " " (car j2) " " (car w2) " " m2 ")")
					(named `(iand
						(Lsyl (!! blp_turnOf o r s y ,@item-sets (xSetP ,cn-set (xSetP hPn hLn)) (xSetP ,new-set ,rest-set) ,(cadr g) ,(cadr g2) ,(cadr j) ,(cadr j2) ,(cadr w) ,(cadr w2) hM ,m2-set) (iand
							(iand (iand (orld ,same) (iand ,same ,same)) (iand
								(iand
									(Lsyl (blp_countsOf ,cn-set hPn hLn) (iand (iand ,same ,nats) ,(cond
										(seen? (nest 1 5 `(iand ,(one-of k seen) ,same)))
										(split? (nest 2 5 `(iand ,(one-of k splitting) ,same)))
										(program? (nest 3 5 `(iand ,same ,same)))
										(else (nest 4 5 `(iand ,(not-in k `(("op-block" "op-start") (,(nested seen) (,(nested splitting) "op-program")))) ,same))))))
									(Lsyl (blj_stagesOf ,@stage-sets) ,(cond
										(program? (nest 0 5 `(iand ,same (iand ,same ,same))))
										(slot? (nest 1 5 `(iand ,(one-of k slotted) (iand (iand ,same ,slot) ,same))))
										((is? k "op-enter") (nest 2 5 `(iand ,same (iand ,same ,same))))
										(else (nest 3 5 `(iand ,(cond ((is? k "op-body") `(orld ,same)) ((is? k "op-rest") `(orrd (orld ,same))) (else `(orrd (orrd (La1i ,(not-below k (op "op-constant")))))))
											(iand ,(is-lisp k) (iand (iand ,same ,same) ,(if slot `(a1d ,slot) `(exp ,(never k "op-constant")))))))))))
								(iand
									(Lsyl (blj_lambdasOf ,@lambda-sets) ,(cond
										((is? k "op-lambda") (nest 0 4 `(iand ,same (iand (iand ,same ,other) ,same))))
										((is? k "op-group") (nest 1 4 `(iand ,same (iand ,same ,same))))
										(else (nest 2 4 `(iand (iand ,(is-lisp k) ,(not-in k '("op-lambda" "op-group"))) (iand ,same ,same))))))
									(iand
										(iand
											(iand (iand (exp ,(never k "any-block")) (exp ,(never k "op-block")))
												,(if slot? `(a1d (iand ,(split-is) ,same)) `(exp ,(refuted k (nested slotted)))))
											(iand (a1d ,(cond (slot? `(orld ,(one-of k slotted))) (program? `(orrd (orrd (iand ,same ,(split-is))))) (else `(orrd (orld ,same)))))
												,(cond (slot? `(orld ,same)) (program? `(orrd (orrd ,same))) (else `(orrd (orld ,same))))))
										(Lsyl (blp_leavesOf ,cn-set hPn hLn) (iand ,same ,(if starts?
											(nest 2 4 `(iand ,(one-of k started) (iand ,later ,taken)))
											(nest 3 4 `(iand ,(not-in k `(("op-block" "op-start") ,(nested started))) (iand ,same (a1d ,later)))))))))))
							(Lsyl (!! blp_calledOf r s y ,cn-set (xSetP hPn hLn)) (iand ,same
								(!! iald y (exp ,(cases `(Lsyl (blp_callsOut ,@item-sets) anr) (list
									`(Lsyl ,(refuted k (nested '("op-block" "op-addr" "op-jump"))) (iand (La1i tru) (Lsyl anl anr)))
									(cases 'anr (list
										(if less `(Lsyl blp_justAt (iand (Lsyl anr anr) ,(less 3))) `(Lsyl ,(refuted k (nested calling)) (iand (La1i tru) (Lsyl anl anr))))
										(cases 'anr (list
											`(sylc absurd (La1i ,(ne k (op "op-new"))) (Lsyl anl anr))
											`(Lsyl blp_justAt (iand (Lsyl anr anr) ,(from 4 'anl 'anl 'anr)))))))))))))))
						anr)))))
		(define any (num 0))
		(define nothing '("mz" (xSetN pZeroNat)))
		(define names '("W" hW))
		(define in-code `("(pr u2 (pr Sl Sl))" (xSetP ,(num 2) (xSetP hSl hSl))))
		(define no-group '("(pr Jn Jn)" (xSetP hJn hJn)))
		(define is-there "paLT (pAdd u1 B) Cn")
		(define takes "blp_takes (pAdd u1 B) M Z")
		(define new-entry "pr Cq (pr Sy Xn) e. E")
		(define its-names `("(pr u1 Xn)" (xSetP ,(num 1) hXn)))
		# an op in a body
		(define (code ask less slot)
			(λ (k) (list k '(Cn Sl Jn) ask "Cn" 'hCn in-code in-code no-group no-group names nothing '(hSl hSl) '(hJn hJn) less #false slot #false #false)))
		(define (ops f . names) (map f (map op names)))
		# for each op what `add-step` takes
		(define specs
			(foldr append '() (list
				(ops (code "T." #false #false) "op-variable" "op-is-false" "op-lisp-branch" "op-return" "op-apply" "op-bind")
				(ops (code "paLT B Sl" #false (own 0)) "op-constant")
				(ops (code is-there (λ (d) (own d)) #false) "op-closure" "op-frame")
				(ops (λ (k) (list k '(Cn Sl Jn) "T." "Cn" 'hCn in-code in-code no-group `("(pr u1 (pAdd u1 V))" (xSetP ,(num 1) blm_addSet)) names nothing '(hSl hSl) '(hJn hJn) #false #false #false #false #false)) "op-group")
				(ops (λ (k) (list k '(Cn Sl Jn) (str #"(~ D = Jn /\ " is-there ")") "Cn" 'hCn in-code in-code '("(pr D Jn)" (xSetP hD hJn)) '("(pr (pAdd u1 D) Jn)" (xSetP blm_addSet hJn)) names nothing
					'(hSl hSl) '(hJn hJn) (λ (d) (own d 'anr)) #false #false (own 0 'anl) #false)) "op-lambda")
				# the 1st record of a block
				(ops (λ (k) (list k '(Cn Sl Jn) (str "(" is-there #" /\ " takes ")") "Cn" 'hCn in-code in-code no-group no-group names nothing '(hSl hSl) '(hJn hJn) (λ (d) (own d 'anl)) (own 0 'anr) #false #false #false))
					"op-body" "op-rest")
				# the slots, from `program` to `enter`: the new block has the entry of its number, 1 less than the count
				(ops (λ (k) (list k '(Cn Sl Jn) is-there "Cn" 'hCn `("(pr u1 (pr Sl Sl))" (xSetP ,(num 1) (xSetP hSl hSl))) in-code no-group no-group names nothing `(,any hSl) '(hJn hJn) (λ (d) (own d)) #false #false #false #false))
					"op-enter")
				(ops (λ (k) (list k '(Cq Sy Xn Sl Jn) (str #"(paLT C Sl /\ " new-entry ")") "(pAdd u1 Cq)" 'blm_addSet
						`("(pr u1 (pr C Sl))" (xSetP ,(num 1) (xSetP hC hSl))) `("(pr u1 (pr (pAdd u1 C) Sl))" (xSetP ,(num 1) (xSetP blm_addSet hSl))) no-group no-group its-names its-names
						`(,any hSl) '(hJn hJn) #false #false (own 0 'anl) #false (own 0 'anr)))
					"op-word" "op-two" "op-octets")
				(ops (λ (k) (list k '(Cq Sy Xn Ga Gz Jn) (str "((paLT (pAdd u1 B) (pAdd u1 Cq) /\\ " takes #") /\ " new-entry ")") "(pAdd u1 Cq)" 'blm_addSet
						`("(pr mz (pr Ga Gz))" (xSetP ,any (xSetP hGa hGz))) `("(pr u1 (pr mz V))" (xSetP ,(num 1) (xSetP ,any hV))) no-group no-group names its-names '(hGa hGz) '(hJn hJn)
						(λ (d) (own d 'anl 'anl)) (own 0 'anl 'anr) #false #false (own 0 'anr)))
					"op-program"))))
		(define F (fold (λ (F spec) (apply add-step (cons F spec))) F specs))
	))
