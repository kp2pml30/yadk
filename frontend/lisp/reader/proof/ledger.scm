# What the first loop uses of the arena against the octets that it has read
(define-library (frontend lisp reader proof ledger)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp push letters) number)
		(prefix (only (frontend lisp reader proof table) F) frontend/lisp/reader/proof/table:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/ledger"))
		(import-unit F frontend/lisp/reader/proof/table:F)
		(define (cat . xs) (string->symbol (foldr (λ (x s) (str x s)) "" xs)))

		(def F lrn_paid ((K U A V P H W class)) wff
			(flat #"((pNat K /\ pNat U) /\ (pNat A /\ pNat V)) /\ (~ paLT (pAdd (pMul u2 K) u1) (pAdd U P) /\
				(~ paLT (pAdd (pMul u4 K) (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 u1))))))))))) (pAdd A H) /\
					~ paLT (pAdd K (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1))))))) (pAdd (pMul u2 V) W)))"))
		(def F lrn_ledger ((K R U A V class)) wff
			(flat #"(((R = mz \/ R = u1) \/ (R = Tb1 u1 \/ R = u8)) /\ lrn_paid K U A V mz mz mz \/ R = u2 /\ lrn_paid K U A V mz u4 mz) \/
				((R = u4 \/ R = Tb0 (Tb1 u1)) /\ lrn_paid K U A V u1 mz mz \/ (R = Tb1 u2 \/ R = Tb1 (Tb1 u1)) /\ lrn_paid K U A V u1 mz u1)"))

		# -- By the rows: what each has to come
		(define (due r) (case r ((2) '(0 4 0)) ((4 6) '(1 0 0)) ((5 7) '(1 0 1)) (else '(0 0 0))))
		(define (paid r) (fold (λ (s n) (str s " " (number n))) "lrn_paid K U A V" (due r)))
		(define groups '(((((0 . 1) . (3 . 8))) . 2) . (((4 . 6)) . ((5 . 7)))))
		# a list of 1 element is a group of rows, which are alternatives of what they have to come
		(define (has? t r) (cond ((null? t) #false) ((pair? t) (or (has? (car t) r) (has? (cdr t) r))) (else (= t r))))
		(define (group? t) (and (pair? t) (null? (cdr t))))
		(define (in-rows r t) (if (pair? t) (if (has? (car t) r) `(orld ,(in-rows r (car t))) `(orrd ,(in-rows r (cdr t)))) refl))
		(define (into r t)
			(cond ((group? t) `(iand ,(in-rows r (car t)) Lid))
				((pair? t) (if (has? (car t) r) `(orld ,(into r (car t))) `(orrd ,(into r (cdr t)))))
				(else `(iand ,refl Lid))))
		(define (no-row r t p) (if (pair? t) (cases* p (no-row r (car t) 'anr) (no-row r (cdr t) 'anr)) `(sylc absurd (La1i ,(ne r t)) ,p)))
		(define (out-of r t p)
			(cond ((group? t) (if (has? t r) `(Lsyl anr ,p) (no-row r (car t) `(Lsyl anl ,p))))
				((pair? t) (cases* p (out-of r (car t) 'anr) (out-of r (cdr t) 'anr)))
				((= t r) `(Lsyl anr ,p))
				(else `(sylc absurd (La1i ,(ne r t)) (Lsyl anl ,p)))))
		(define F
			(fold (λ (u r)
					(let ((ledger (str "lrn_ledger K " (number r) " U A V")))
						(add-theorem (add-theorem u (cat "lrnPaidPut" r) '((K U A V class)) (str (paid r) " -> " ledger) (into r groups))
							(cat "lrnPaidOf" r) '((K U A V class)) (str ledger " -> " (paid r)) (out-of r groups 'Lid))))
				F (iota 0 1 9)))

		# -- 1 more octet, with at most I more nodes, J more steps and L more symbols
		(def F local lrnUpTo ((X U I class)) wff #"pNat X /\ ~ paLT (pAdd U I) X")
		(define nats #"((pNat K /\ pNat U) /\ (pNat P /\ pNat X)) /\ (pNat I /\ pNat Q)")
		(theorem F lrnPayNodes ((K U P X I Q class))
			(str "(" nats #") /\ ((~ paLT (pAdd (pMul u2 K) u1) (pAdd U P) /\ ~ paLT (pAdd U I) X) /\ ~ paLT (pAdd P u2) (pAdd I Q)) -> ~ paLT (pAdd (pMul u2 (ms K)) u1) (pAdd X Q)")
			(proof (by lia :cert ((1 1) (2 1) (0 1)))))
		(theorem F lrnPaySteps ((K U P X I Q C class))
			(str "(" nats #") /\ (((pNat C /\ ~ paLT (pAdd (pMul u4 K) C) (pAdd U P)) /\ ~ paLT (pAdd U I) X) /\ ~ paLT (pAdd P u4) (pAdd I Q)) -> ~ paLT (pAdd (pMul u4 (ms K)) C) (pAdd X Q)")
			(proof (by lia :cert ((1 1) (2 1) (0 1)))))
		(theorem F lrnPaySymbols ((K U P X I Q C class))
			(str "(" nats #") /\ (((pNat C /\ ~ paLT (pAdd K C) (pAdd (pMul u2 U) P)) /\ ~ paLT (pAdd U I) X) /\ ~ paLT (pAdd P u1) (pAdd (pMul u2 I) Q)) -> ~ paLT (pAdd (ms K) C) (pAdd (pMul u2 X) Q)")
			(proof (by lia :cert ((1 2) (2 1) (0 1)))))
		# rows, and the nodes, steps and symbols that the octet may add
		(define moves
			'((0 0 2 0 0) (0 2 0 0 0) (0 3 0 0 0) (0 5 0 4 0) (0 6 0 0 0) (0 7 0 4 0) (0 8 0 0 0) (1 0 0 0 0) (1 1 0 0 0) (2 0 0 0 0) (2 1 0 0 0) (2 4 0 8 0)
				(3 0 1 0 0) (4 4 0 4 0) (4 0 2 0 0) (5 6 0 0 0) (5 7 0 4 0) (5 0 2 0 1) (6 6 0 0 0) (6 0 2 0 0) (7 7 0 4 0) (7 0 2 0 1) (8 8 0 0 0) (8 0 1 0 0)))
		(define (add-move u m)
			(lets ((r (list-ref m 0)) (q (list-ref m 1)) (more (cddr m)) (from (due r)) (to (due q))
					(name (cat "lrnPays" r "To" q)) (old `(Lsyl ,(cat "lrnPaidOf" r) anl)) (nats (fst old)) (sums (snd old))
					(nat-k (fst (fst nats))) (x (fst 'anr)) (b (fst (snd 'anr))) (c (snd (snd 'anr)))
					(closed (λ (part base twice)
						(let ((i (list-ref more part))) (str "~ paLT (pAdd " (number (list-ref from part)) " " (number base) ") (pAdd "
							(if twice (str "(pMul u2 " (number i) ")") (number i)) " " (number (list-ref to part)) ")"))))
					(fact (λ (part) (cat name "By" part)))
					(num (λ (n) `(La1i ,(nat n))))
					(nat-part (λ (part nat-u new) `(iand (iand (iand ,nat-k ,nat-u) (iand ,(num (list-ref from part)) ,(fst new))) (iand ,(num (list-ref more part)) ,(num (list-ref to part))))))
					(u (add-theorem u (fact 0) '() (closed 0 2 #false) '(:steps (by ground))))
					(u (add-theorem u (fact 1) '() (closed 1 4 #false) '(:steps (by ground))))
					(u (add-theorem u (fact 2) '() (closed 2 1 #true) '(:steps (by ground)))))
				(add-theorem u name '((K U A V X B C class))
					(str "lrn_ledger K " (number r) " U A V /\\ (lrnUpTo X U " (number (list-ref more 0)) " /\\ (lrnUpTo B A " (number (list-ref more 1)) " /\\ lrnUpTo C V " (number (list-ref more 2))
						")) -> lrn_ledger (ms K) " (number q) " X B C")
					`(Lsyl ,(cat "lrnPaidPut" q) (iand (iand (iand (Lsyl pSuccNat ,nat-k) ,(fst x)) (iand ,(fst b) ,(fst c)))
						(iand (Lsyl lrnPayNodes (iand ,(nat-part 0 (snd (fst nats)) x) (iand (iand ,(fst sums) ,(snd x)) (La1i ,(fact 0)))))
							(iand (Lsyl lrnPaySteps (iand ,(nat-part 1 (fst (snd nats)) b) (iand (iand (iand ,(num 1457) ,(fst (snd sums))) ,(snd b)) (La1i ,(fact 1)))))
								(Lsyl lrnPaySymbols (iand ,(nat-part 2 (snd (snd nats)) c) (iand (iand (iand ,(num 116) ,(snd (snd sums))) ,(snd c)) (La1i ,(fact 2))))))))))))
		(define F (fold add-move F moves))

		# -- The start, and the end
		(theorem F lrnStartNodes () #"((pNat mz /\ pNat u1) /\ pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1)))))) /\ (~ paLT (pAdd (pMul u2 mz) u1) (pAdd u1 mz) /\ ~ paLT (pAdd mz (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1))))))) (pAdd (pMul u2 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1)))))) mz))"
			(proof (by ground)))
		(theorem F lrnStartSteps ((A C class)) #"(pNat A /\ pNat C) /\ ~ paLT C A -> ~ paLT (pAdd (pMul u4 mz) C) (pAdd A mz)" (proof (by lia :cert ((0 1)))))
		(theorem F pub lrn_ledgerStart ((A class))
			#"pNat A /\ ~ paLT (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 u1)))))))))) A -> lrn_ledger mz mz u1 A (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 u1)))))"
			`(Lsyl lrnPaidPut0 (iand (iand (La1i (ax_mp lrnStartNodes (Lsyl anl anl))) (iand anl (La1i (ax_mp lrnStartNodes (Lsyl anr anl)))))
				(iand (La1i (ax_mp lrnStartNodes (Lsyl anl anr))) (iand (Lsyl lrnStartSteps (iand (iand anl (La1i ,(nat 1457))) anr)) (La1i (ax_mp lrnStartNodes (Lsyl anr anr))))))))
		(def F lrn_rooms ((N U A V class)) wff
			(flat #"~ paLT (pAdd (pMul u40 N) u40) (pMul u20 U) /\
				(~ paLT (pAdd (pMul (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) N) (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u1)))))))))))))))) (pMul (Tb0 (Tb0 (Tb0 (Tb1 u2)))) A) /\
					~ paLT (pAdd (pMul u10 N) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 u1))))))))))) (pMul u20 V))"))
		(define within #"((pNat K /\ pNat U) /\ (pNat P /\ (pNat N /\ ~ paLT N K))) /\ ")
		(theorem F lrnFitNodes ((K N U P class)) (str within #"~ paLT (pAdd (pMul u2 K) u1) (pAdd U P) -> ~ paLT (pAdd (pMul u40 N) u40) (pMul u20 U)") (proof (by lia :cert ((1 32) (0 64)))))
		(theorem F lrnFitSteps ((K N U P class))
			(str within "~ paLT (pAdd (pMul u4 K) " (number 1457) ") (pAdd U P) -> ~ paLT (pAdd (pMul " (number 160) " N) " (number 58280) ") (pMul " (number 40) " U)") (proof (by lia :cert ((1 40) (0 160)))))
		(theorem F lrnFitSymbols ((K N U P class))
			(str within "~ paLT (pAdd K " (number 116) ") (pAdd (pMul u2 U) P) -> ~ paLT (pAdd (pMul u10 N) " (number 1888) ") (pMul u20 U)") (proof (by lia :cert ((1 16) (0 16)))))
		(define (fits p h w)
			(let* ((paid '(Lsyl anr anr)) (nats (fst paid)) (sums (snd paid)) (nat-k (fst (fst nats)))
					(fit (λ (name nat-u n sum) `(Lsyl ,name (iand (iand (iand ,nat-k ,nat-u) (iand (La1i ,(nat n)) ,(downs 2 'anr))) ,sum)))))
				`(iand ,(fit 'lrnFitNodes (snd (fst nats)) p (fst sums))
					(iand ,(fit 'lrnFitSteps (fst (snd nats)) h (fst (snd sums))) ,(fit 'lrnFitSymbols (snd (snd nats)) w (snd (snd sums)))))))
		(theorem F pub lrn_ledgerFits ((K R N U A V class)) #"lrn_ledger K R U A V /\ (pNat N /\ ~ paLT N K) -> lrn_rooms N U A V"
			(cases* 'anl (cases* 'anr (fits 0 0 0) (fits 0 4 0)) (cases* 'anr (fits 1 0 0) (fits 1 0 1))))

		# the end of a line behind the text ends what is being read: 1 node more, and 1 symbol more for a sign and a word
		(theorem F lrnLastNode ((K N U class)) (str #"((pNat K /\ pNat U) /\ (pNat N /\ ~ paLT N K)) /\ "
				#"~ paLT (pAdd (pMul u2 K) u1) (pAdd U u1) -> ~ paLT (pAdd (pMul u40 N) u40) (pMul u20 (ms U))") (proof (by lia :cert ((1 32) (0 64)))))
		(theorem F lrnLastSymbol ((K N U class)) (str #"((pNat K /\ pNat U) /\ (pNat N /\ ~ paLT N K)) /\ "
				"~ paLT (pAdd K " (number 116) ") (pAdd (pMul u2 U) u1) -> ~ paLT (pAdd (pMul u10 N) " (number 1888) ") (pMul u20 (ms U))") (proof (by lia :cert ((1 16) (0 16)))))
		(define (add-last u r)
			(let* ((given (str "lrn_ledger K " (number r) #" U A V /\ (pNat N /\ ~ paLT N K) -> ")) (paid `(Lsyl ,(cat "lrnPaidOf" r) anl)) (nats (fst paid)) (sums (snd paid))
					(last (λ (name nat-u sum) `(Lsyl ,name (iand (iand (iand ,(fst (fst nats)) ,nat-u) anr) ,sum))))
					(u (add-theorem u (cat "lrnLastNode" r) '((K N U A V class)) (str given "~ paLT (pAdd (pMul u40 N) u40) (pMul u20 (ms U))")
							(last 'lrnLastNode (snd (fst nats)) (fst sums)))))
				(if (even? r) u
					(add-theorem u (cat "lrnLastSymbol" r) '((K N U A V class)) (str given "~ paLT (pAdd (pMul u10 N) " (number 1888) ") (pMul u20 (ms V))")
						(last 'lrnLastSymbol (snd (snd nats)) (snd (snd sums)))))))
		(define F (fold add-last F '(4 5 6 7)))
))
