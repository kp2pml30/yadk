# Proofs on numbers as MMU, by the theorems of digits.scm: `(:let NAME PROOF ..)` for each fact and those that it needs, each 1 time
#
# (number-proof KIND NUMBERS SEEN) → (values NAME SEEN'), where SEEN has the names so far and (NAME . PROOF) for each, the last one first
(define-library (backend baseline proof number-proofs)
	(import (owl toplevel))
	(export num power-of-2? number-proof number-fact?)
	(begin
		(define str string-append)
		(define (hex n) (number->string n 16))
		(define most-named (expt 2 64)) # by logic/word/widths
		(define (power-of-2? n) (and (<= 1 n most-named) (= (band n (- n 1)) 0)))
		(define (digit n) (if (even? n) 'Tb0 'Tb1))
		# the term of N as terms.scm has it: `u10` for a power of 2, which is defined as `Tb0 u8`
		(define (num-by below n)
			(cond
				((= n 0) '(mz))
				((get below n #false) => (λ (t) t))
				((power-of-2? n) (list (string->symbol (str "u" (hex n)))))
				(else (list (digit n) (num-by below (quotient n 2))))))
		# small ones are the same terms everywhere, as proofs have many
		(define small (fold (λ (ff n) (put ff n (num-by ff n))) empty (iota 1 1 2048)))
		(define (num n) (num-by small n))
		# the conversion from it to its last digit and the rest
		(define (opened n)
			(if (power-of-2? n) (list ':unfold (car (num n)) '() '() (list (digit n) (num (quotient n 2)))) (num n)))
		(define (sum a b c) (list 'wceq (list 'pAdd a b) c))
		(define kinds '(nat nat2 nat3 set suc add mul lt ge ne bits))
		(define (number-fact? kind xs) (and (memq kind kinds) (or (not (eq? kind 'bits)) (= (car xs) 64))))
		(define (number-proof kind xs seen)
			(define name (string->symbol (foldr str "" (cons (symbol->string kind) (foldr (λ (x r) (ilist "_" (hex x) r)) '() xs)))))
			(define a (car xs))
			(define b (if (null? (cdr xs)) 0 (cadr xs)))
			(define ha (quotient a 2))
			(define hb (quotient b 2))
			(define (done seen p) (values name (cons (put (car seen) name #true) (cons (cons name p) (cdr seen)))))
			# P proves (STATEMENT of the open forms)
			(define (closed f p . ns)
				(if (any power-of-2? ns) (list ':conv (apply f (map num ns)) (apply f (map opened ns)) p) p))
			(define (nat n seen) (number-proof 'nat (list n) seen))
			(if (get (car seen) name #false) (values name seen)
				(case kind
					((nat)
						(if (= a 0) (done seen '(pZeroNat ()))
							(lets ((p seen (nat ha seen))) (done seen (closed (λ (x) (list 'pNat x)) (list (if (even? a) 'yk_nat0 'yk_nat1) (list (num ha)) p) a)))))
					((nat2) (lets ((p seen (nat a seen)) (q seen (nat b seen))) (done seen (list 'iani (list (list 'pNat (num a)) (list 'pNat (num b))) p q))))
					((nat3)
						(lets ((c (caddr xs)) (p seen (nat a seen)) (q seen (number-proof 'nat2 (list b c) seen)))
							(done seen (list 'iani (list (list 'pNat (num a)) (list 'wa (list 'pNat (num b)) (list 'pNat (num c)))) p q))))
					((set) (lets ((p seen (nat a seen))) (done seen (list 'yk_set (list (num a)) p))))
					((suc)
						(let ((f (λ (x y) (list 'wceq (list 'ms x) y))))
							(cond
								((= a 0) (done seen (closed (λ (y) (f '(mz) y)) '(yk_suc ()) 1)))
								((even? a) (lets ((p seen (nat ha seen))) (done seen (closed f (list 'yk_suc0 (list (num ha)) p) a (+ a 1)))))
								(else (lets ((p seen (nat ha seen)) (q seen (number-proof 'suc (list ha) seen))) (done seen (closed f (list 'yk_suc1 (list (num ha) (num (+ ha 1))) p q) a (+ a 1))))))))
					((add)
						(cond
							((= b 0) (lets ((p seen (nat a seen))) (done seen (list 'yk_add0 (list (num a)) p))))
							((= a 0) (lets ((p seen (nat b seen))) (done seen (list 'yk_0add (list (num b)) p))))
							(else
								(lets ((p seen (nat ha seen)) (q seen (nat hb seen)) (h seen (number-proof 'add (list ha hb) seen)) (c (+ ha hb)) (args (list (num ha) (num hb) (num c))))
									(if (and (odd? a) (odd? b))
										(lets ((s seen (number-proof 'suc (list c) seen))) (done seen (closed sum (list 'yk_add11 (append args (list (num (+ c 1)))) p q h s) a b (+ a b))))
										(done seen (closed sum (list (cond ((odd? a) 'yk_add10) ((odd? b) 'yk_add01) (else 'yk_add00)) args p q h) a b (+ a b))))))))
					# by a power of 2
					((mul)
						(let ((f (λ (x y) (list 'wceq (list 'pMul (num a) x) y))))
							(cond
								((= b 1) (lets ((p seen (nat a seen))) (done seen (closed (λ (x) (f x (num a))) (list 'yk_mul1 (list (num a)) p) 1))))
								((= a 0) (lets ((p seen (nat b seen))) (done seen (list 'yk_0mul (list (num b)) p))))
								((even? b) (lets ((p seen (nat a seen)) (q seen (nat hb seen)) (h seen (number-proof 'mul (list a hb) seen))) (done seen (closed f (list 'yk_mul0 (list (num a) (num hb) (num (* a hb))) p q h) b (* a b)))))
								(else (error "number-proof: no power of 2 " b)))))
					((lt)
						(lets ((s (+ a 1)) (d (- b s)) (p seen (nat d seen)) (q seen (number-proof 'suc (list a) seen)) (h seen (number-proof 'add (list s d) seen)))
							(done seen (list 'yk_lt (list (num a) (num s) (num d) (num b)) p q h))))
					# not a < b
					((ge)
						(lets ((d (- a b)) (p seen (nat b seen)) (q seen (nat d seen)) (h seen (number-proof 'add (list b d) seen)))
							(done seen (list 'yk_ge (list (num a) (num b) (num d)) p q h))))
					((ne)
						(lets ((lo (min a b)) (hi (max a b)) (p seen (nat lo seen)) (l seen (number-proof 'lt (list lo hi) seen)))
							(done seen (list (if (< a b) 'yk_ne 'yk_en) (list (num lo) (num hi)) p l))))
					# below 2^64
					((bits)
						(lets ((p seen (nat b seen)) (l seen (number-proof 'lt (list b (expt 2 64)) seen))) (done seen (list 'yk_bits (list (num b)) p l))))
					(else (error "number-proof: no kind " kind)))))))
