# Terms for the proofs that the module is valid
(define-library (backend wasm proof valtac)
	(import (owl toplevel) (mm0 env) (only (logic nat peano logic cong) congr-name) (only (backend object proof tac) at up))
	(export same rw puts uses mono-theorem)
	(begin
		(define same '(La1i mEqId))
		(define own '((natv . natvEq) (list_len . list_lenEq) (ms . Tsuceq) (pNat . bNatCong) (paLT . bwv_ltEq) (pAdd . bwv_addEq) (pr . bwv_pairEq) (yb_bits . xBits) (pow2 . xPow)
			(bytes_seq . w32ex_bytesEq) (seq_write . w32ex_writeEq) (seq_cons . w32ex_consEq) (xSet . bwv_setEq)))
		(define (congr-of f) (let ((o (assq f own))) (if o (cdr o) (congr-name f))))
		(define (conj ps) (foldr (λ (p q) (if q (list 'iand p q) p)) #f ps))
		# EQS is a list of (NAME . PROOF), PROOF of G -> NAME = its term: G -> (T <-> T with the terms), or = for a class where CLS
		(define (rw eqs t cls)
			(define (has? t) (if (pair? t) (any has? (cdr t)) (assq t eqs)))
			(let loop ((t t) (cls cls))
				(cond
					((not (has? t)) (if cls same '(La1i Lbiid)))
					((symbol? t) (cdr (assq t eqs)))
					((eq? (car t) '=) `(Teqeqd ,(loop (cadr t) #t) ,(loop (caddr t) #t)))
					((eq? (car t) 'not) `(noteqd ,(loop (cadr t) #f)))
					((assq (car t) '((and . aneqd) (or . oreqd) (imp . imeqd)))
						=> (λ (c) (list (cdr c) (loop (cadr t) #f) (loop (caddr t) #f))))
					((eq? (car t) 'ex) `(!! exeqd ,(cadr t) ,(loop (caddr t) #f)))
					((eq? (car t) 'all) `(!! aleqd ,(cadr t) ,(loop (caddr t) #f)))
					(else `(Lsyl ,(congr-of (car t)) ,(conj (map (λ (a) (loop a #t)) (cdr t))))))))
		# SPECS is a list of (NAME SET), SET a proof of G -> xSet TERM. G -> E. NAMES T, where (BODY LF EQS) proves T in G with the
		# equations: (LF T P) proves T from P, a proof in G of T with the terms
		(define (names-by bind specs body)
			(let* ((d (length specs)) (is (iota 1 1 (+ d 1))) (eqs (zip (λ (s i) (cons (car s) (at d i))) specs is)))
				(foldr (λ (si p) (bind (car (car si)) `(Lsyl ,(cadr (car si)) ,(up (- (cdr si) 1))) p))
					(body (λ (t p) `(mpbird ,(rw eqs t #f) (Lsyl ,p ,(up d)))) eqs)
					(zip cons specs is))))
		(define (puts specs body) (names-by (λ (x s p) `(!! bwv_put ,x ,s ,p)) specs body))
		# G -> T for terms from THM, T for the names
		(define (uses specs t thm) (names-by (λ (x s p) `(!! bwv_use ,x ,s ,p)) specs (λ (lf eqs) `(mpbid ,(rw eqs t #f) (La1i ,thm)))))

		# -- Implications along a definition

		(define (subst e sub)
			(if (pair? e) (cons (car e) (map (λ (x) (subst x sub)) (cdr e)))
				(let ((v (assq e sub))) (if v (cdr v) e))))
		(define (unfold env e n)
			(let ((d (env-term env (car e))))
				(subst (list-ref d 5)
					(append (zip (λ (b x) (cons (binder-name b) x)) (term-args d) (cdr e))
						(zip (λ (x i) (cons (car x) (string->symbol (string-append "_g" (number->string (+ n i)))))) (list-ref d 4) (iota 0 1 (length (list-ref d 4))))))))
		# (VARS S T) with S and T of 1 head: NAME: G -> S -> T, by LEMMA where the head is HEAD
		(define (mono-theorem env name vars g s t head lemma)
			(define (walk s t n)
				(cond
					((equal? s t) '(La1i Lid))
					((eq? (car s) head) lemma)
					((eq? (car s) 'wa) `(bwv_andIm ,(walk (cadr s) (cadr t) n) ,(walk (caddr s) (caddr t) n)))
					((eq? (car s) 'or) `(bwv_orIm ,(walk (cadr s) (cadr t) n) ,(walk (caddr s) (caddr t) n)))
					((eq? (car s) 'wex) `(!! eximd ,(cadr s) ,(walk (caddr s) (caddr t) n)))
					(else (walk (unfold env s n) (unfold env t n) (+ n (length (list-ref (env-term env (car s)) 4)))))))
			(list 'local (list 'theorem name (map (λ (x) (list 'reg x 'class '())) vars) '() (list 'wi g (list 'wi s t))) (walk s t 0)))))
