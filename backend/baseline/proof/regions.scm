# Proofs about regions of the arena: lists of spans whose ends are offsets from A, or symbols, the starts and ends of the parts behind the struct
#
# All proofs are from a proof P of the order of the parts, so an end is compared by its offset, or by the order of the parts. `(regions AT-END SIZE NAT-A ENDS PAIRS)`
# has them for any program: AT-END gives the offset of an end that is no symbol, SIZE is that of the struct, the lemma NAT-A has `pNat A` from the order,
# ENDS has (END NAT UP) for each symbol in the order of the parts, NAT with `pNat END` and UP with `~ paLT END (pAdd A K)` from the order and K up to SIZE,
# and PAIRS ((X . Y) . LEMMA) with `~ paLT Y X`. What this library exports besides is for the compiler: B, C, O and End are the starts of the open branches, of the
# log and of the output, and the end of that
(define-library (backend baseline proof regions)
	(import (owl toplevel)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(backend object proof tac)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof walk) le))
	(export regions region-text region-far region-less region-under region-under-word region-far-word at-end end-text)
	(begin
		(define str string-append)
		(define (all-in lemma ps) (foldr (λ (p r) (if r `(Lsyl ,lemma (iand ,p ,r)) p)) #false ps))
		(define (pick i n) (if (= i 0) (if (= n 1) (λ (p) p) (λ (p) `(Lsyl blm_underLeft ,p))) (let ((in (pick (- i 1) (- n 1)))) (λ (p) `(Lsyl blm_underRight ,(in p))))))
		(define (index-of f xs) (let loop ((xs xs) (i 0)) (cond ((null? xs) #false) ((f (car xs)) i) (else (loop (cdr xs) (+ i 1))))))

		(define (regions at-end size nat-a ends pairs)
			(define (rank e) (or (index-of (λ (r) (eq? (car r) (at-end e))) ends) -1))
			(define (before? a b) (let ((x (at-end a)) (y (at-end b))) (if (and (number? x) (number? y)) (<= x y) (<= (rank a) (rank b)))))
			# from the order P: that an end is a number, and that A is not above B
			(define (nat-of p e) (let ((x (at-end e))) (if (number? x) `(Lsyl blr_fieldNat (iand (Lsyl ,nat-a ,p) (La1i ,(bkM-nat x)))) `(Lsyl ,(cadr (assq x ends)) ,p))))
			(define (order p a b)
				(let ((x (at-end a)) (y (at-end b)))
					(cond
						((and (number? x) (number? y)) `(Lsyl blm_addLe (iand (iand (iand (Lsyl ,nat-a ,p) (La1i ,(bkM-nat x))) (La1i ,(bkM-nat y))) (La1i ,(le x y)))))
						((number? x) `(Lsyl ,(caddr (assq y ends)) (iand ,p (La1i (iani ,(bkM-nat x) ,(le x size))))))
						((eq? x y) `(Lsyl ordIrrefl ,(nat-of p a)))
						(else `(Lsyl ,(cdr (or (assoc (cons x y) pairs) (error "regions: no order of" (list x y)))) ,p)))))
			(define (nats p s) `(iand ,(nat-of p (car s)) ,(nat-of p (cadr s))))

			# `blm_far S T`
			(define (far p s t)
				(define (one a b)
					`(Lsyl blm_farSpan (iand (iand ,(nats p a) ,(nats p b))
						,(cond ((before? (cadr b) (car a)) `(orrd ,(order p (cadr b) (car a)))) ((before? (cadr a) (car b)) `(orld ,(order p (cadr a) (car b)))) (else (error "regions: not apart" (list a b)))))))
				(all-in 'blm_farAnd (map (λ (a) (all-in 'blm_farBoth (map (λ (b) (one a b)) t))) s)))
			# `blm_under X Y T` of a span
			(define (under p a t)
				(let ((i (index-of (λ (b) (and (before? (car b) (car a)) (before? (cadr a) (cadr b)))) t)))
					(if (not i) (error "regions: not within" a))
					(let ((b (list-ref t i)))
						((pick i (length t)) `(Lsyl blm_underEnds (iand (iand ,(nats p a) ,(nats p b)) (iand ,(order p (car b) (car a)) ,(order p (cadr a) (cadr b)))))))))
			(define (less p s t) (all-in 'blm_lessAnd (map (λ (a) `(Lsyl blm_lessSpan ,(under p a t))) s)))
			# the word C octets behind A: `blm_under (pAdd A C) (pAdd (pAdd A C) u8) T`
			(define (under-word p c t) (let ((x (at-end c))) `(Lsyl (blm_underWord ,(bkM-add x 8)) (iand (iand (Lsyl ,nat-a ,p) (La1i ,(bkM-nat x))) ,(under p (list x (+ x 8)) t)))))
			# `blm_clear (pAdd A C) S`, as that word is under T
			(define (far-word p c far t) `(Lsyl blm_farClear (iand ,far (iand ,(nat-of p c) ,(under-word p c t)))))
			(λ (what) (case what ((far) far) ((under) under) ((less) less) ((under-word) under-word) ((far-word) far-word) ((nat) nat-of) ((order) order) (else (error "regions: no" what)))))

		# --The compiler's
		(define arena (offset "blc_size_arena"))
		# an end is the name of a field, `arena`, or one of B, C, O and End
		(define (at-end e) (cond ((symbol? e) e) ((number? e) e) ((equal? e "arena") arena) (else (field e))))
		(define (end-text e)
			(cond ((eq? e 'End) "(pAdd A S)") ((symbol? e) (symbol->string e)) ((equal? e "arena") "(pAdd A blc_size_arena)") (else (str "(pAdd A blf_" (mm0-name e) ")"))))
		(define (region-text spans)
			(foldr (λ (s r) (let ((t (str "(blm_span " (end-text (car s)) " " (end-text (cadr s)) ")"))) (if r (str "(blm_and " t " " r ")") t))) #false spans))
		(define by-order
			(regions at-end arena 'bls_natA '((B bls_natB bls_upBranches) (C bls_natC bls_upC) (O bls_natO bls_upO) (End bls_natEnd bls_upEnd))
				'(((B . C) . bls_upB) ((C . O) . bls_upLog) ((B . End) . bls_upOpens) ((C . End) . bls_upAll) ((O . End) . bls_upOut) ((B . O) . blr_upBlocks))))
		(define region-far (by-order 'far))
		(define region-under (by-order 'under))
		(define region-less (by-order 'less))
		(define region-under-word (by-order 'under-word))
		(define region-far-word (by-order 'far-word))
))
