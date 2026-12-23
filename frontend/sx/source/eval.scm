# The meaning of machine.mm0 computed, a test tool: (sx-source-run P V) is the value of function 0 of `P`, a `(List SFun)`, at
# the value V, or #false where it has none. A value is (T V ...): constructor number and fields. (value-of-octets L) and
# (octets-of-value V) are `sxm_nats`, the latter #false for a value that is no list of numbers

(define-library (frontend sx source eval)
	(import (owl toplevel) (owl ff) (bootstrap sx lang sx))
	(export sx-source-run value-of-octets octets-of-value from-list)
	(begin
		(define (from-list l) (let loop ((l l) (out '())) (if (eq? l 'Nil) (reverse out) (loop (caddr l) (cons (cadr l) out)))))
		(define n nat->number)
		# of a variable in an environment: an `ff` compares large numbers by address
		(define (key x) (string->symbol (number->string (n x))))

		(define (value-of-nat x) (cond ((= x 0) '(0)) ((= (modulo x 2) 0) (list 1 (value-of-nat (quotient x 2)))) (else (list 2 (value-of-nat (quotient x 2))))))
		(define (nat-of-value v)
			(case (car v)
				((0) (and (null? (cdr v)) 0))
				((1) (and (= (length v) 2) (let ((x (nat-of-value (cadr v)))) (and x (> x 0) (* 2 x)))))
				((2) (and (= (length v) 2) (let ((x (nat-of-value (cadr v)))) (and x (+ 1 (* 2 x))))))
				(else #false)))
		(define (value-of-octets l) (foldr (λ (x r) (list 4 (value-of-nat x) r)) '(3) l))
		(define (octets-of-value v)
			(let loop ((v v) (out '()))
				(cond
					((equal? v '(3)) (reverse out))
					((and (= (car v) 4) (= (length v) 3)) (let ((x (nat-of-value (cadr v)))) (and x (loop (caddr v) (cons x out)))))
					(else #false))))

		# no variable; `empty` itself counts as #false
		(define start (put empty 'none 'none))
		# the environment after the spine QS matches the values VS, or #false
		(define (bind-all qs vs env)
			(define (bind q v env)
				(if (eq? q 'pAny) env
					(case (car q)
						((pVar) (put env (key (cadr q)) v))
						((pCon) (and (= (n (cadr q)) (car v)) (bind-all (caddr q) (cdr v) env)))
						(else #false))))
			(cond
				((eq? qs 'pNil) (and (null? vs) env))
				((null? vs) #false)
				(else (let ((env (bind (cadr qs) (car vs) env))) (and env (bind-all (caddr qs) (cdr vs) env))))))
		(define (bind q v env) (bind-all (list 'pArg q 'pNil) (list v) env))
		(define (nth-of spine j) (cond ((eq? spine 'eNil) #false) ((= j 0) (cadr spine)) (else (nth-of (caddr spine) (- j 1)))))

		(define (sx-source-run p v)
			(define funs (list->ff (zip cons (iota 0 1 (length (from-list p))) (from-list p))))
			(define (call f vs)
				(let ((h (get funs f #false))) (and h (let ((env (bind-all (cadr h) vs start))) (and env (walk (caddr h) env))))))
			(define (all es env)
				(if (eq? es 'eNil) '()
					(let ((v (walk (cadr es) env))) (and v (let ((vs (all (caddr es) env))) (and vs (cons v vs)))))))
			(define (rows rs v bodies env)
				(if (eq? rs 'Nil) #false
					(let ((h (bind (cadr (cadr rs)) v env)))
						(if h (let ((e (nth-of bodies (n (caddr (cadr rs)))))) (and e (walk e h))) (rows (caddr rs) v bodies env)))))
			(define (walk e env)
				(case (car e)
					((eVar) (get env (key (cadr e)) #false))
					((eLet) (let ((v (walk (caddr e) env))) (and v (walk (cadddr e) (put env (key (cadr e)) v)))))
					((eCon) (let ((vs (all (caddr e) env))) (and vs (cons (n (cadr e)) vs))))
					((eCall) (let ((vs (all (caddr e) env))) (and vs (call (n (cadr e)) vs))))
					((eMatch) (let ((v (walk (cadr e) env))) (and v (rows (caddr e) v (cadddr e) env))))
					(else #false)))
			(call 0 (list v)))))
