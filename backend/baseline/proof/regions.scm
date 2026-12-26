# Proofs about regions of the arena: lists of spans whose ends are offsets from A, or B, C, O and End, the starts of the open branches and the log and the ends of the output
#
# All proofs are from a proof of `bls_order A B C O S`, so an end is compared by its offset, or by the order of the parts behind the struct
(define-library (backend baseline proof regions)
	(import (owl toplevel)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(backend object proof tac)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof walk) le))
	(export region-text region-far region-less region-under region-under-word region-far-word at-end end-text)
	(begin
		(define str string-append)
		(define arena (offset "blc_size_arena"))
		# an end is the name of a field, `arena`, or one of B, C, O and End
		(define (at-end e) (cond ((symbol? e) e) ((number? e) e) ((equal? e "arena") arena) (else (field e))))
		(define (end-text e)
			(cond ((eq? e 'End) "(pAdd A S)") ((symbol? e) (symbol->string e)) ((equal? e "arena") "(pAdd A blc_size_arena)") (else (str "(pAdd A blf_" (mm0-name e) ")"))))
		(define (region-text spans)
			(foldr (λ (s r) (let ((t (str "(blm_span " (end-text (car s)) " " (end-text (cadr s)) ")"))) (if r (str "(blm_and " t " " r ")") t))) #false spans))
		(define ranks '((B . 1) (C . 2) (O . 3) (End . 4)))
		(define (rank e) (let ((r (assq (at-end e) ranks))) (if r (cdr r) 0)))
		(define (before? a b) (let ((x (at-end a)) (y (at-end b))) (if (and (number? x) (number? y)) (<= x y) (<= (rank a) (rank b)))))

		# from the order P: that an end is a number, and that A is not above B
		(define (nat-of p e) (let ((x (at-end e))) (if (number? x) `(Lsyl blr_fieldNat (iand (Lsyl bls_natA ,p) (La1i ,(bkM-nat x)))) `(Lsyl ,(cdr (assq x '((B . bls_natB) (C . bls_natC)(O . bls_natO) (End . bls_natEnd)))) ,p))))
		(define (order p a b)
			(let ((x (at-end a)) (y (at-end b)))
				(cond
					((and (number? x) (number? y)) `(Lsyl blm_addLe (iand (iand (iand (Lsyl bls_natA ,p) (La1i ,(bkM-nat x))) (La1i ,(bkM-nat y))) (La1i ,(le x y)))))
					((number? x) `(Lsyl ,(cdr (assq y '((B . bls_upBranches) (C . bls_upC) (O . bls_upO) (End . bls_upEnd)))) (iand ,p (La1i (iani ,(bkM-nat x) ,(le x arena))))))
					((eq? x y) `(Lsyl ordIrrefl ,(nat-of p a)))
					(else `(Lsyl ,(cdr (assoc (cons x y) '(((B . C) . bls_upB) ((C . O) . bls_upLog) ((B . End) . bls_upOpens) ((C . End) . bls_upAll) ((O . End) . bls_upOut)))) ,p)))))
		(define (nats p s) `(iand ,(nat-of p (car s)) ,(nat-of p (cadr s))))
		(define (all-in lemma ps) (foldr (λ (p r) (if r `(Lsyl ,lemma (iand ,p ,r)) p)) #false ps))
		(define (pick i n) (if (= i 0) (if (= n 1) (λ (p) p) (λ (p) `(Lsyl blm_underLeft ,p))) (let ((in (pick (- i 1) (- n 1)))) (λ (p) `(Lsyl blm_underRight ,(in p))))))
		(define (index-of f xs) (let loop ((xs xs) (i 0)) (cond ((null? xs) #false) ((f (car xs)) i) (else (loop (cdr xs) (+ i 1))))))

		# `blm_far S T`
		(define (region-far p s t)
			(define (one a b)
				`(Lsyl blm_farSpan (iand (iand ,(nats p a) ,(nats p b))
					,(cond ((before? (cadr b) (car a)) `(orrd ,(order p (cadr b) (car a)))) ((before? (cadr a) (car b)) `(orld ,(order p (cadr a) (car b)))) (else (error "regions: not apart" (list a b)))))))
			(all-in 'blm_farAnd (map (λ (a) (all-in 'blm_farBoth (map (λ (b) (one a b)) t))) s)))
		# `blm_under X Y T` of a span
		(define (region-under p a t)
			(let ((i (index-of (λ (b) (and (before? (car b) (car a)) (before? (cadr a) (cadr b)))) t)))
				(if (not i) (error "regions: not within" a))
				(let ((b (list-ref t i)))
					((pick i (length t)) `(Lsyl blm_underEnds (iand (iand ,(nats p a) ,(nats p b)) (iand ,(order p (car b) (car a)) ,(order p (cadr a) (cadr b)))))))))
		(define (region-less p s t) (all-in 'blm_lessAnd (map (λ (a) `(Lsyl blm_lessSpan ,(region-under p a t))) s)))
		# the word C octets behind A: `blm_under (pAdd A C) (pAdd (pAdd A C) u8) T`
		(define (region-under-word p c t) (let ((x (at-end c))) `(Lsyl (blm_underWord ,(bkM-add x 8)) (iand (iand (Lsyl bls_natA ,p) (La1i ,(bkM-nat x))) ,(region-under p (list x (+ x 8)) t)))))
		# `blm_clear (pAdd A C) S`, as that word is under T
		(define (region-far-word p c far t) `(Lsyl blm_farClear (iand ,far (iand ,(nat-of p c) ,(region-under-word p c t)))))
))
