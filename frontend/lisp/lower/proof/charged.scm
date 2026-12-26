# Bounds of blocks of the runtime: a walk through a body with the rules of `paying`, and `small` and `trim`
(define-library (frontend lisp lower proof charged)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-mul)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend lisp dialect every) every induct)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 set-of-body set-of-args set-of-types set-of-op)
		(only (frontend lisp lower proof blocks) block-of number-text)
		(only (frontend lisp lower proof lets) after const lit lit-below sum shl difference equal64 below seen here-at then else-of)
		(prefix (only (frontend sx baseline proof paying) F) frontend/sx/baseline/proof/paying:)
		(prefix (only (logic zf levels) F) logic/zf/levels:)
		(prefix (only (frontend lisp lower proof cuts) F) frontend/lisp/lower/proof/cuts:)
		(prefix (only (frontend lisp lower proof blocks) F) frontend/lisp/lower/proof/blocks:))
	(export F start pay value known-let test-on argument name-is numeral body-of same-cost go-on not-below new-object leaves depth env-of vals-of with root)
	(begin
		(define F (unit "frontend/lisp/lower/proof/charged"))
		(import-unit F frontend/sx/baseline/proof/paying:F)
		(import-unit F logic/zf/levels:F)
		(import-unit F frontend/lisp/lower/proof/blocks:F)
		(import-unit F frontend/lisp/lower/proof/cuts:F)
		(define V 'xSetS)
		(define numeral number-text)
		(define (body-of n) (cadr (block-of n)))
		(define (has n rt) `(Lsyl ,(string->symbol (str "lzHas_" n)) ,rt))

		# -- Where the counts end: at `return` and at `no-memory`

		(define halted-text "E. h E. m E. g (s = yo_state h m g lzb_26 \\/ s = yo_state h m g lzb_1)")
		(def F lz_halted ((dummy s h m g set)) class (str "{s | " halted-text "}"))
		(theorem F lmsHaltedAt ((t set) (bound s h m g set)) #"t ec. lz_halted <-> E. h E. m E. g (t = yo_state h m g lzb_26 \/ t = yo_state h m g lzb_1)"
			(let ((eq '(Lsyl Teqeq1 (bi2i mSetEq)))) `(!! lvBeta s y (!! exeqd h (!! exeqd m (!! exeqd g (oreqd ,eq ,eq)))))))
		(define (halts side k)
			`(ax_mp tru (!! opsUse t (La1i ,(pS V V V (set-of-body (body-of k)))) (Lsyl skvSetEl (iand anr (Lsyl (bi2i (!! lmsHaltedAt s h1 m1 g1))
				,(put-as 'h1 V (put-as 'm1 V (put-as 'g1 V `(,side (mEqTrd ,(at 4 1) (Lsyl congr_yo_state
					(iand (opsSym ,(at 4 2)) (iand (opsSym ,(at 4 3)) (iand (opsSym ,(at 4 4)) (La1i mEqId))))))))))))))))
		(theorem F lmsReturns ((h m g set) (bound s t h1 m1 g1 set)) #"yo_state h m g lzb_26 e. lz_halted" (halts 'orld 26))
		(theorem F lmsGivesUp ((h m g set) (bound s t h1 m1 g1 set)) #"yo_state h m g lzb_1 e. lz_halted" (halts 'orrd 1))
		(define (halted n) `(!! skc_end h8 m8 g8 ,(set-of-body (body-of n)) (!! ,(if (= n 26) 'lmsReturns 'lmsGivesUp) s8 t8 h9 m9 g9)))

		# -- The walk. A state is (D ENV VALS RT CUSTOM GOTO): the depth of the context, the environment as in `lets.scm`, what is known of
		# the names, that there is the runtime, and what to do at the lets of CUSTOM and at the jumps

		(define (depth st) (car st))
		(define (env-of st) (cadr st))
		(define (vals-of st) (caddr st))
		(define (rt-of st) (list-ref st 3))
		(define (custom-of st) (list-ref st 4))
		(define (goto-of st) (list-ref st 5))
		(define (walk st k j) ((list-ref st 6) st k j))
		(define (with st d env vals) (append (list d env vals) (cdr (cddr st))))
		(define (types-of n) (set-of-types (map (λ (t) (if (equal? t 'oAny) ANY BV64)) (car (block-of n)))))
		# a number: NAT that it is one, LOWS that it and the ones after it are below 2^32, and its numeral or #f
		(define (value nat lows literal) (list nat lows literal))
		(define (known st x) (cdr (or (assq x (vals-of st)) '(#f . #f))))
		(define (steps j) (if (< j 0) (error "charged: more steps than the budget has" j)) (list (bkM-nat j) (bkM-add j 1)))
		(define free '(La1i (iani xSetS xSetS)))
		# the let of a known value that TERM is by the rule for safe runs, with the numeral J before it
		(define (charge j term)
			(let*
				((args (cdr term)) (op (cadr (list-ref args 3))))
					(if (not (eq? (car term) 'skr_let)) (error "charged: this is no let" (car term)))
					`(!! skc_let h9 m9 ,(car args) ,(cadr args) ,(caddr args) ,@(steps (- j 1)) (Lsyl ,(cadr op) (iand ,free ,(caddr (caddr op)))) ,(list-ref args 4))))
		(define (unknown st k j go)
			`(!! skc_letAny ,(string->symbol (str "v" (cadr k))) ,(num (cadr k)) ,(set-of-op (caddr k)) ,(set-of-body (cadddr k)) ,@(steps (- j 1))
				,(go (with st (depth st) (cons (list (cadr k) (λ (_) #f) #t) (env-of st)) (vals-of st)))))
		# the let K by RULE of `lets.scm`, then its name has VAL
		(define (known-let rule val)
			(λ (st k j)
				(charge j (rule k (depth st) (env-of st) (λ (env) (walk (with st (depth st) env (cons (cons (cadr k) val) (vals-of st))) (after 1 k) (- j 1)))))))
		(theorem F lmsNextLow ((I class)) #"pNat I /\ paLT I u100000000 -> paLT (ms I) word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F lmsNumberNext ((I class)) "pNat I -> pAdd I u1 = ms I" (proof (by lia)))
		(define (next-of val)
			(let* ((nat (car val)) (low (car (cadr val))) (below (λ (d) `(Lsyl lmsNextLow (iand ,(nat d) ,(low d))))) (next (λ (d) `(Lsyl pSuccNat ,(nat d)))))
				(known-let (sum 64 nat (lit 1) next below (λ (d) `(mpbird (Lsyl skxRemC (Lsyl lmsNumberNext ,(nat d))) (Lsyl skxRemSelf (iand ,(next d) ,(below d))))))
					(value next (cdr (cadr val)) #f))))
		(define (pay st k j)
			(case (car k)
				((oLet)
					(let* ((custom (assq (cadr k) (custom-of st))) (op (caddr k)) (o (if (eq? (car op) 'oB) (cadr op) '(none))))
						(cond
							(custom ((cadr custom) st k j))
							((and (eq? (car o) 'bConst) (= (cadr o) 64)) ((known-let (const 64 (caddr o)) (value (lit (caddr o)) '() (caddr o))) st k j))
							((and (eq? (car o) 'bAdd) (known st (caddr o)) (known st (cadddr o)) (eqv? (caddr (known st (cadddr o))) 1) (pair? (cadr (known st (caddr o)))))
								((next-of (known st (caddr o))) st k j))
							(else (unknown st k j (λ (st) (pay st (after 1 k) (- j 1))))))))
				((oDo) `(skc_do ,(set-of-op (cadr k)) ,(set-of-body (caddr k)) ,@(steps (- j 1)) ,(pay st (caddr k) (- j 1))))
				((oBranch)
					(let ((sets (list (num (cadr k)) (set-of-body (then k)) (set-of-body (else-of k)))) (bit (known st (cadr k))) (on (λ (k) (pay st k (- j 1)))))
						(if bit
							`(,(if (= (caddr bit) 1) 'skc_branch1 'skc_branch0) ,@sets ,@(steps (- j 1)) ,((seen (env-of st) (cadr k)) (depth st)) ,(on ((if (= (caddr bit) 1) then else-of) k)))
							`(skc_branch ,@sets ,@(steps (- j 1)) ,(on (then k)) ,(on (else-of k))))))
				((oJump)
					`(skc_jump ,(num (cadr k)) ,(set-of-args (caddr k)) ,(types-of (cadr k)) ,(set-of-body (body-of (cadr k))) ,@(steps (- j 1)) ,(has (cadr k) ((rt-of st) (depth st)))
						,(if (memv (cadr k) '(1 26)) (halted (cadr k)) ((goto-of st) st k (- j 1)))))
				(else ((goto-of st) st k j))))
		# the state at the start of a body. Depths start at 1, since the ops of `lets.scm` name the 1st fact of a context; (ROOT D) is what was given
		(define (start rt env vals custom goto) (list 1 env vals rt custom goto pay))
		(define (root d) (up (- d 1)))
		# a test of `lets.scm` on words A and B: the walk goes on in both cases, 1 deeper, with what YES and NO make of the state
		(define (test-on op a b yes no)
			(λ (st k j)
				(let ((side (λ (bit change)
						(let* ((d (+ (depth st) 1)) (st (change (with st d (env-of st) (vals-of st)))))
							(charge j ((op bit a b (λ (_) 'anr)) k d (env-of st)
								(λ (env) (pay (with st d env (cons (cons (cadr k) (value #f '() bit)) (vals-of st))) (after 1 k) (- j 1)))))))))
					(split '(La1i em) (side 1 yes) (side 0 no)))))
		(define places '(skxOne skxTwo skxThree skxFour skxFive skxSix skxSeven skxEight))
		(define (place-of i) (if (<= i 8) (list-ref places (- i 1)) (string->symbol (str "skxPlace" i))))
		# what the block jumped to has at its name I, by the arguments of K; MORE names come before them, as at ref_new
		(define (name-is st xs i)
			`(Lsyl skc_argsAt (iand
				(mpd (Lsyl skv_from1 ,(fold (λ (p _) `(Lsyl skv_consS ,p)) `(Lsyl skv_cons0 (La1i ,(num (list-ref xs (- i 1))))) (iota 1 1 i)))
					(La1i (ax_mp (iani (iani mEqId ,(place-of i)) mEqId) skv_isEq)))
				,((seen (env-of st) (list-ref xs (- i 1))) (depth st)))))
		# the same at I + 1 for the block of a ref_new, whose 1st name is the object
		(define (argument st xs i)
			`(Lsyl skv_there (iand (La1i ,(ne (+ i 1) 1)) (Lsyl skc_argsAt (iand
				(mpd (Lsyl skv_from1 (Lsyl skv_from1 ,(fold (λ (p _) `(Lsyl skv_consS ,p)) `(Lsyl skv_cons0 (La1i ,(num (list-ref xs (- i 1))))) (iota 1 1 i))))
					(La1i (ax_mp (iani (iani mEqId ,(place-of (+ i 1))) mEqId) skv_isEq)))
				,((seen (env-of st) (list-ref xs (- i 1))) (depth st)))))))

		# -- Budgets

		(define (not-below a b) (if (= a b) `(ordIrrefl ,(bkM-nat a)) `(sxrLtAsym ,(bkM-nat b) ,(bkM-lt b a))))
		(theorem F lmsSelf ((W class)) "pNat W -> ~ paLT W W" (proof (by lia)))
		(theorem F lmsSame1 ((N J I class)) #"pNat N /\ ((pNat J /\ pNat I) /\ ~ paLT J I) -> ~ paLT (pAdd N J) (pAdd N I)" (proof (by lia :cert ((0 1)))))
		(theorem F lmsSame ((N J I class) (hj #"pNat J") (hi #"pNat I") (h #"~ paLT J I")) #"pNat N -> ~ paLT (pAdd N J) (pAdd N I)"
			'(Lsyl lmsSame1 (iand Lid (La1i (iani (iani hj hi) h)))))
		(theorem F lmsRound1 ((K J S I class)) #"pNat K /\ (((pNat J /\ pNat I) /\ pAdd u20 J = S) /\ ~ paLT S I) -> ~ paLT (pAdd (pMul u20 (ms K)) J) (pAdd (pMul u20 K) I)" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F lmsRound ((K J S I class) (hj #"pNat J") (hi #"pNat I") (hs #"pAdd u20 J = S") (h #"~ paLT S I"))
			#"pNat K -> ~ paLT (pAdd (pMul u20 (ms K)) J) (pAdd (pMul u20 K) I)" '(Lsyl lmsRound1 (iand Lid (La1i (iani (iani (iani hj hi) hs) h)))))
		# that J steps beside as many others are enough for I, and those of 1 round more
		(define (same-cost nat j i) `(Lsyl (lmsSame ,(bkM-nat j) ,(bkM-nat i) ,(not-below j i)) ,nat))
		(define (round-cost nat j i) `(Lsyl (lmsRound ,(bkM-nat j) ,(bkM-nat i) ,(bkM-add 32 j) ,(not-below (+ 32 j) i)) ,nat))
		# the goal by GO with a budget of I and the number that NAT proves one, which COST says is enough, and the same octets
		(define (go-on nat nat-w i cost go) `(skc_less (iand (iand ,nat (La1i ,(bkM-nat i))) ,nat-w) (iand ,cost (Lsyl lmsSelf ,nat-w)) ,go))
		(theorem F lmsRoom ((Y U W class)) #"((pNat Y /\ pNat U) /\ ~ paLT W (pAdd Y U)) /\ pNat W -> (pNat (pAdd (pMul u8 mz) Y) /\ pNat U) /\ ~ paLT W (pAdd (pAdd (pMul u8 mz) Y) U)"
			(proof (by lia :cert (#false ((0 1))))))
		# the ref_new K without slots, of octets that OCTETS proves a set; ROOM is that these and the rest are there, and GO is for the object's block
		(define (new-object st k j octets room go)
			(let ((k (cdr k)) (d (depth st)) (at-name (λ (n) ((seen (env-of st) n) (depth st)))) (at-block (λ (n) (has n ((rt-of st) (depth st))))))
				`(!! skc_new o8 ,(num (car k)) ,(num (cadr k)) ,(num (caddr k)) (skxFromSet ,(set-of-args (list-ref k 3))) ,(num (list-ref k 4)) ,(set-of-args '())
					,(num 0) ,octets ,(types-of (caddr k)) ,(set-of-body (body-of (caddr k))) ,(types-of 1) ,(set-of-body (body-of 1)) ,@(steps (- j 1))
					(Lsyl lmsRoom (iand (Lsyl ,room anl) anr)) (iand ,(at-name (car k)) ,(at-name (cadr k))) (iand ,(at-block (caddr k)) ,(at-block (list-ref k 4)))
					,(go (- j 1)) ,(halted 1))))

		# -- `small`

		(define (word n x) (str "skv_is G " (numeral n) " (pr (yb_bv u40) " x ")"))
		(define (runs n budget j w) (str "skc_run P lz_halted " budget " " (numeral j) " " w " G lzb_" (number->string n)))
		(define given #"(lz_hasRuntime P /\ pNat N) /\ (pNat W /\ ~ paLT W u8)")
		(define (runtime d) (pth (root d) 'anl 'anl))
		(define (nat-n d) (pth (root d) 'anl 'anr))
		(define (nat-w d) (pth (root d) 'anr 'anl))
		# THM, whose bound names are those of the ends, and MORE
		(define (at-names thm more) `(!! ,thm s8 t8 h8 m8 g8 h9 m9 g9 ,@more))
		(define (no-goto st k j) (error "charged: a jump that nothing is said of:" k))
		(theorem F lmsMadeSmall ((P N G class) (bound s8 t8 h8 m8 g8 h9 m9 g9 set)) (str #"lz_hasRuntime P /\ pNat N -> " (runs 25 "N" 3 "mz"))
			(pay (start (λ (d) (fst (root d))) '() '() '() no-goto) (body-of 25) 3))
		(theorem F lmsEightRoom ((W class)) #"pNat W /\ ~ paLT W u8 -> (pNat u8 /\ pNat mz) /\ ~ paLT W (pAdd u8 mz)" (proof (by lia :cert (#false ((0 1))))))
		(theorem F lmsSmall ((P N W G class) (bound s8 t8 h8 m8 g8 h9 m9 g9 o8 set)) (str given " -> " (runs 24 "N" 6 "W"))
			(pay (start runtime '() '() '()
					(λ (st k j) (new-object st k j (num 8) `(Lsyl lmsEightRoom ,(snd (up 0))) (λ (j) `(Lsyl ,(at-names 'lmsMadeSmall '()) anl)))))
				(body-of 24) 6))

		# -- `trim`

		(define (leaves . rows)
			(λ (st k j)
				(let ((row (assv (cadr k) rows)))
					(if (not row) (no-goto st k j))
					((cadr row) st (caddr k) j))))
		# to a block that THM bounds from any environment by I steps
		(define (plain-at thm i nat-n nat-w given) (λ (st xs j) (let ((d (depth st))) (go-on (nat-n d) (nat-w d) i (same-cost (nat-n d) j i) `(!! skc_anywhere g7 (Lsyl ,thm ,(given d)))))))
		(define (plain thm i) (plain-at thm i nat-n nat-w root))
		(theorem F lmsTrimWord ((P N W G class) (bound s8 t8 h8 m8 g8 h9 m9 g9 v9 v11 v13 v15 set)) (str given " -> " (runs 73 "N" 13 "W"))
			(pay (start runtime '() '() '() no-goto) (body-of 73) 13))
		(theorem F lmsTrimOne ((P N W G class) (bound s8 t8 h8 m8 g8 h9 m9 g9 o8 v9 v11 v13 v15 v16 v17 g7 set)) (str given " -> " (runs 72 "N" 22 "W"))
			(pay (start runtime '() '() '() (leaves (list 24 (plain (at-names 'lmsSmall '(o8)) 6)) (list 73 (plain (at-names 'lmsTrimWord '(v9 v11 v13 v15)) 13)))) (body-of 72) 22))

		# The rounds: K digits, 1 or more. A round takes 32 steps at most, and the end as many as the numeral says
		(define (loop-text k g)
			(str #"((lz_hasRuntime P /\ (pNat W /\ ~ paLT W u8)) /\ paLT " k #" u100000000) /\ (~ " k " = mz /\\ skv_is " g " " (numeral 2) " (pr (yb_bv u40) " k ")) -> skc_run P lz_halted (pMul u20 " k ") " (numeral 40) " W " g " lzb_71"))
		(define F (every F 'lmsTrim '(P W) '(g) loop-text))
		(theorem F lmsTrimIn ((P W K G class) (bound g1 set)) (str #"lmsTrimAll P W K /\ xSet G -> " (loop-text "K" "G"))
			`(!! opsUse g1 anr (mpbid (Lsyl lmsTrimOneC anr) (Lsyl (!! eal g1) ,(fst (up 1))))))
		(theorem F lmsPred ((K class)) #"pNat K /\ paLT (ms K) u100000000 -> paLT K word_mod64 /\ paLT K u100000000" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F lmsNotOne ((K class)) #"pNat K /\ ~ ms K = u1 -> ~ K = mz" '(mtd anr (exp (mEqTrd (Lsyl Tsuceq anr) (La1i (Teqcom Tb10))))))
		(theorem F lmsNone ((P W class) (g set)) (loop-text "mz" "g") `(sylc absurd ,(fst 'anr) ,refl))
		(theorem F lmsTrimMore ((P W class) (k g set) (bound s8 t8 h8 m8 g8 h9 m9 g9 o8 v9 v10 v11 v13 v15 v16 v17 g7 g1 g2 set)) (str #"pNat k /\ lmsTrimAll P W k -> " (loop-text "(ms k)" "g"))
			(let*
				((at-root (λ path (λ (d) (apply pth (cons (root d) path))))) (nat-k (at-root 'anl 'anl)) (all (at-root 'anl 'anr)) (rt (at-root 'anr 'anl 'anl 'anl)) (eight (at-root 'anr 'anl 'anl 'anr))
					(nat-w (λ (d) (fst (eight d)))) (low (at-root 'anr 'anl 'anr)) (nat (λ (d) `(Lsyl pSuccNat ,(nat-k d)))) (pred (λ (d) `(Lsyl lmsPred (iand ,(nat-k d) ,(low d)))))
					(times (λ (nat) (λ (d) `(sylc pMulNat (La1i ,(bkM-nat 32)) ,(nat d)))))
					(last-digit (difference nat (lit 1) nat-k (λ (d) (fst (pred d))) (λ (d) `(mpbird (Lsyl skxRemC (Lsyl lmsNumberNext ,(nat-k d))) (Lsyl skxRemSelf (iand ,(nat d) (Lsyl lmsNextLow (iand ,(nat-k d) ,(snd (pred d)))))))))))
				`(exp ,(pay
					(start rt (list (here-at 2 (at-root 'anr 'anr 'anr))) (list (cons 2 (value nat (list low) #f)))
						(list (list 7 (test-on equal64 nat (lit 1) (λ (st) st) (λ (st) st))) (list 8 (known-let last-digit (value nat-k '() #f))))
						(leaves
							(list 72 (plain-at (at-names 'lmsTrimOne '(o8 v9 v11 v13 v15 v16 v17 g2)) 22 (times nat) nat-w (λ (d) `(iand (iand ,(rt d) ,((times nat) d)) ,(eight d)))))
							(list 71 (λ (st xs j)
								(let ((d (depth st)))
									(go-on ((times nat-k) d) (nat-w d) 40 (round-cost (nat-k d) j 40)
										(let ((d (+ d 1)))
											`(skc_given (Lmpd
												(iand (iand (iand ,(rt d) ,(eight d)) ,(snd (pred d))) (iand (Lsyl lmsNotOne (iand ,(nat-k d) ,(at (- d 1) 1))) ,(name-is (with st d (env-of st) (vals-of st)) xs 2)))
												(Lsyl (!! lmsTrimIn g2) (iand ,(all d) anr)))))))))))
					(body-of 71) 40))))
		(define F (induct F 'lmsTrim '((P W class)) '(P W) '(g) '(s8 t8 h8 m8 g8 h9 m9 g9 o8 v9 v10 v11 v13 v15 v16 v17 g7 g1 g2) #f 'lmsNone '(!! lmsTrimMore s8 t8 h8 m8 g8 h9 m9 g9 o8 v9 v10 v11 v13 v15 v16 v17 g7 g1 g2)))
))
