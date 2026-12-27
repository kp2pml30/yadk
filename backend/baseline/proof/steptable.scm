# How many steps an item of any rank takes, with all that is made of it, by its op and the number of its words
(define-library (backend baseline proof steptable)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) tr sym)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx text terms) el-ex)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof walk) add-theorem)
		(prefix (only (backend baseline proof ledger) F) backend/baseline/proof/ledger:))
	(export F row-steps word-steps groups steps-of steps-row)
	(begin
		(define F (unit "backend/baseline/proof/steptable"))
		(import-unit F backend/baseline/proof/ledger:F)
		(define str string-append)
		(define S 'xSetS)
		(define same '(La1i mEqId))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (sym-of . xs) (string->symbol (apply str xs)))

		# --No row takes more steps itself than ROW-STEPS and WORD-STEPS for each word of its item. A branch takes the most, as it pays for
		# both of its arms too, and for each word `sink-block`
		(define row-steps 2048)
		(define word-steps 256)
		# ((OPS) ITEMS WORDS ITEMS-A-WORD LISTS-A-WORD): the items that are made of 1, itself among them, and the words of their lists besides its own; then for each word of its
		# own how many items there are and how many lists have it. A row that goes on with the rest of its list takes ROW-STEPS each time, and none for the words
		(define counts
			(append (map (λ (op) `((,op) 1 0 0 1)) (iota 0 1 37))
				'(((37 57 58) 2 2 0 2) ((38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 59 60 61 62 63 64 65 66 67 68 69 70 71 72 73 74) 2 0 0 1)
					((75 76) 6 0 0 1) ((77 78 97) 3 0 0 1) ((79) 26 10 0 5) ((80) 10 4 0 1) ((83) 42 25 0 1) ((84) 5 8 0 1) ((85) 22 8 9 1) ((86) 48 21 0 1) ((87) 80 21 0 1)
					((88) 49 21 8 1) ((89) 5 6 0 1) ((90) 9 0 0 1) ((91) 10 0 9 1) ((92) 10 0 0 1) ((93) 62 21 0 8) ((94) 50 21 0 8) ((95) 68 21 0 8) ((96) 55 21 9 8)
					((98) 3 8 0 1) ((99) 43 31 9 8) ((100) 58 21 0 8) ((101 103) 1 0 9 0) ((102) 9 0 9 0) ((104) 1 0 8 0))))
		(define (costs c) (map (λ (at) (+ (* row-steps (at (cdr c))) (* word-steps (at (cddr c))))) (list car caddr)))
		# ((OPS) K W), with all ops of the same costs together
		(define groups
			(foldr (λ (c gs) (let ((same? (λ (g) (equal? (cdr g) (costs c)))))
					(if (null? (filter same? gs)) (cons (cons (car c) (costs c)) gs) (map (λ (g) (if (same? g) (cons (append (car c) (car g)) (cdr g)) g)) gs))))
				'() counts))
		(define ops (foldr append '() (map car groups)))
		(define (steps-of op) (cdr (car (filter (λ (g) (memv op (car g))) groups))))

		(define (all-by f xs) (if (null? (cdr xs)) (car xs) (f (car xs) (all-by f (cdr xs)))))
		(define (either ts) (all-by (λ (x r) (str "(" x #" \/ " r ")")) ts))
		(define (is x k) (str x " = " (number-text k)))
		(define (one-of x ks) (either (map (λ (k) (is x k)) ks)))
		(define (costs-text x y g) (str "(" (is x (cadr g)) #" /\ " (is y (caddr g)) ")"))
		(def F bcn_spends ((I K W class)) wff (either (map (λ (g) (str "(" (one-of "I" (car g)) #" /\ " (costs-text "K" "W" g) ")")) groups)))
		(theorem F bcn_spendsC ((I K W J L V class)) #"I = J /\ (K = L /\ W = V) -> (bcn_spends I K W <-> bcn_spends J L V)" (proof (by congr)))
		(def F bcn_steps ((dummy i y k w set)) class #"relationClass i y (E. k E. w (bcn_spends i k w /\ y = pr k w))")

		# --Each op has 1 row
		(define (either-at i n p) (cond ((= n 1) p) ((= i 0) `(orld ,p)) (else `(orrd ,(either-at (- i 1) (- n 1) p)))))
		(define (index-by f xs) (let loop ((xs xs) (i 0)) (if (f (car xs)) i (loop (cdr xs) (+ i 1)))))
		(define (cases ps) (all-by (λ (p r) `(eori ,p ,r)) ps))
		(define (row-name op) (sym-of "bcn_spends" (number->string op)))
		(define (only-name op) (sym-of "bcn_spendsOnly" (number->string op)))
		(define (add-row F op)
			(let* ((g (index-by (λ (g) (memv op (car g))) groups)) (peers (car (list-ref groups g))))
				(add-theorem F (row-name op) '() (str "bcn_spends " (number-text op) (foldr (λ (k r) (str " " (number-text k) r)) "" (steps-of op)))
					`(ax_mp mEqId ,(either-at g (length groups) `(iand ,(either-at (index-by (λ (o) (= o op)) peers) (length peers) 'Lid) (iand ,same ,same)))))))
		(define (add-only F op)
			(add-theorem F (only-name op) '((K W class)) (str "bcn_spends " (number-text op) " K W -> " (costs-text "K" "W" (cons '() (steps-of op))))
				(cases (map (λ (g) (if (memv op (car g)) 'anr `(Lsyl ,(cases (map (λ (o) `(ax_mp ,(ne op o) absurd)) (car g))) anl))) groups))))
		(define F (fold (λ (F op) (add-only (add-row F op) op)) F ops))

		# --The table
		(theorem F bcn_stepsIn ((I K W class) (hI "xSet I") (hK "xSet K") (hW "xSet W")) "bcn_spends I K W -> pr I (pr K W) e. bcn_steps"
			(named `(Lsyl (!! xRelI i1 y1 hI (xSetP hK hW)) (!! xPut i1 hI (!! xPut y1 (xSetP hK hW) (iand (iand ,(on 'anl 'anr) ,(on 'anr)) (!! xPut k1 hK (!! xPut w1 hW
				(iand (mpbird (Lsyl bcn_spendsC (iand ,(at 4 1) (iand ,(at 4 3) ,(at 4 4)))) ,(up 4)) ,(tr (at 4 2) `(sylc xPairEq ,(sym (at 4 3)) ,(sym (at 4 4)))))))))))))
		(theorem F bcn_stepsGot ((I class) (k w set) (hI "xSet I")) "pr I (pr k w) e. bcn_steps -> bcn_spends I k w"
			(let ((pair `(xInjD ,S ,S ,S ,S ,(tr (sym (on 'anl 'anr)) (on 'anr 'anr)))))
				(named `(Lsyl ,(el-ex '(i1 y1) `(imp (!! opsElim k1 (!! opsElim w1 (exp (mpbird (Lsyl bcn_spendsC (iand ,(sym (on 'anl 'anl)) (iand ,(fst pair) ,(snd pair)))) ,(on 'anr 'anl)))))))
					(!! xRelE i1 y1 hI (xSetP ,S ,S))))))
		(define (got-name op) (sym-of "bcn_stepsOf" (number->string op)))
		(define F (fold (λ (F op)
				(add-theorem F (got-name op) '((k w set)) (str "pr " (number-text op) " (pr k w) e. bcn_steps -> " (costs-text "k" "w" (cons '() (steps-of op)))) `(Lsyl ,(only-name op) (bcn_stepsGot ,(num op)))))
			F ops))
		# the row of OP, as `row-of` of `tolls` gives one
		(define (steps-row op) (append (steps-of op) (list (got-name op) `(ax_mp ,(row-name op) (bcn_stepsIn ,(num op) ,@(map num (steps-of op)))))))

		# --The octets of a record pay
		(define most (+ 1 (fold max 0 (map cadr groups))))
		(define by-word (foldr (λ (g r) (if (memv (caddr g) r) r (cons (caddr g) r))) '() groups))
		(define an-octet 2688)
		(define low (str "(pNat K /\\ paLT K " (number-text most) ")"))
		(define (bound w) (str "~ paLT (pMul " (number-text an-octet) " (pAdd u40 (pMul u8 E))) (pMul u1 (pAdd K (pMul " w " E)))"))
		(define (paid-name w) (sym-of "bcn_paid" (number->string w)))
		(theorem F bcn_spendsLow ((I K W class)) (str "bcn_spends I K W -> " low #" /\ " (one-of "W" by-word))
			(cases (map (λ (g) `(iand (mpbird (Lsyl bld_lowC ,(on 'anr 'anl)) (La1i (iani ,(bkM-nat (cadr g)) ,(bkM-lt (cadr g) most))))
				,(either-at (index-by (λ (w) (= w (caddr g))) by-word) (length by-word) (on 'anr 'anr)))) groups)))
		(define F (fold (λ (F w) (add-theorem F (paid-name w) '((K E class)) (str low #" /\ pNat E -> " (bound (number-text w))) '(:steps (by lia :cert ((0 1)))))) F by-word))
		(theorem F bcn_spendsPaid ((K E W class)) (str "(" low #" /\ " (one-of "W" by-word) #") /\ pNat E -> pNat W /\ " (bound "W"))
			`(imp (imp (Lcom12 ,(cases (map (λ (w)
				`(exp (exp (iand (mpbird (Lsyl bld_natC ,(on 'anl 'anl)) (La1i ,(bkM-nat w)))
					(mpbird (Lsyl bld_fitC ,(on 'anl 'anl)) (Lsyl ,(paid-name w) (iand ,(on 'anl 'anr) anr))))))) by-word))))))
		(theorem F pub bcn_stepsPaid () (str "bld_fits bcn_steps u1 " (number-text an-octet))
			(let* ((low `(Lsyl bcn_spendsLow (Lsyl (bcn_stepsGot ,S) anl))) (paid `(Lsyl bcn_spendsPaid (iand ,low anr))))
				(named `(iani (iani ,(bkM-nat 1) ,(bkM-nat an-octet)) (!! ax_gen i (!! ax_gen k (!! ax_gen w (!! ax_gen e (iand (iand ,(fst (fst low)) ,(fst paid)) ,(snd paid))))))))))
))
