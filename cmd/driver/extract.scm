# The output a checked `ya-prove sx` theorem names, from the .mm0 mm0-c judged (as hello-extract.scm):
#   ya-elab cmd/driver/extract.scm SPEC.mm0 CLAIM.mm0 ROOT FN MODE IN UNTRUSTED OUT
# SPEC's declarations must be CLAIM's and the shipped files' under ROOT ((cmd driver trust): ZF's axioms, the
# expected numerals and pairs), CLAIM's own nullary defs sx_cmd_oK, theorems sx_cmd_tK: P .. AK' about argument
# K (from 0) of sx_cmd_result as it stands there, no binders and no hypotheses, and, last, theorem sx_cmd_result.
# SPEC must have theorem sx_cmd_result: FN A1 .. An = V, no binders and no hypotheses, FN a def. The
# Ai and V must be values: a constructor def sx_S (X1 .. Xk) = sx_node sym_S (ws_pr X1 (.. (ws_pr Xk
# mz))) applied to values, sx_node (S A) = ws_pr S A, the name of S the UTF-8 octets that are the
# base-256 digits, least significant first, of sym_S's numeral; or a nullary def of such a value
# (mm0-c checked its body, there are no cycles). The Ai must be the values of IN (1
# datum per argument: numerals are Nats, symbols constant constructors, (H X ...) constructors). V is
# written as MODE says: value, its datum with Nats as numerals and a newline; octets, a list of
# octets (Cons/Nil of Nats below 256); octets-ok, ('ok L), L as for octets. OUT is written only when
# those octets are UNTRUSTED's. SPEC is what mm0-c accepted with the MMB, so the output is the checked
# theorem's. Independent of the SX tools and of the evaluator. Exit status 1 on any mismatch
(import (mm0 env) (cmd driver trust))

(define (say sys . parts)
	(write-stdout sys (string-append (string-concatenate (map (λ (x) (if (string? x) x (str x))) parts)) "\n")))

(define usage "usage: ya-elab cmd/driver/extract.scm SPEC.mm0 CLAIM.mm0 ROOT FN MODE IN UNTRUSTED OUT")

(define (fact? d) (and (eq? (decl-kind d) 'theorem) (prefix? "sx_cmd_t" (symbol->string (decl-name d)))))

(define (own? ds)
	(and (pair? ds) (eq? (decl-kind (last ds #f)) 'theorem) (eq? (decl-name (last ds #f)) 'sx_cmd_result)
		(all (λ (d)
				(case (decl-kind d)
					((def) (and (prefix? "sx_cmd_o" (symbol->string (decl-name d)))
						(null? (caddr d)) (equal? (cadddr d) '(class ())) (null? (list-ref d 4))))
					((theorem) (fact? d))
					(else #f)))
			(reverse (cdr (reverse ds))))))

(define (nat->value n) (if (= n 0) 'Z (list (if (even? n) 'B0 'B1) (nat->value (quotient n 2)))))

(define (nat? v) (or (eq? v 'Z) (and (pair? v) (memq (car v) '(B0 B1)) (= (length v) 2) (nat? (cadr v)) (not (equal? v '(B0 Z))))))

(define (value->nat v) (if (eq? v 'Z) 0 (+ (* 2 (value->nat (cadr v))) (if (eq? (car v) 'B1) 1 0))))

(define (datum v) (cond ((nat? v) (value->nat v)) ((pair? v) (cons (car v) (map datum (cdr v)))) (else v)))

(define (digits n) (if (= n 0) '() (cons (remainder n 256) (digits (quotient n 256)))))

# an SX name: a letter, then letters, digits, -, ? and >
(define (letter? c) (or (<= 65 c 90) (<= 97 c 122)))
(define (name? cs) (and (pair? cs) (letter? (car cs)) (all (λ (c) (or (letter? c) (<= 48 c 57) (memv c '(45 63 62)))) cs)))

(define (main sys)
	(lets ((args (cdr (command-line sys))) (fs (sys-fs sys)))
		(if (not (= (length args) 8))
			(begin (write-stderr sys (string-append usage "\n")) 2)
			(call/cc
				(λ (ret)
					(define (fail . parts) (apply say (cons sys (cons "sx extract: " parts))) (ret 1))
					(lets ((spec (list-ref args 0)) (claim (list-ref args 1)) (root (list-ref args 2))
							(fn (string->symbol (list-ref args 3))) (mode (list-ref args 4))
							(in (list-ref args 5)) (untrusted (list-ref args 6)) (out (list-ref args 7))
							(decls (trusted-decls fs spec claim root own?)))
						(cond
							((string? decls) (fail decls))
							((prefix? "sx_cmd_" (symbol->string fn)) (fail fn " is a def of the claim")))
						(lets (
								(key (λ (kind name) (string->symbol (string-append (symbol->string kind) " " (symbol->string name)))))
								(index (fold (λ (ff d) (let ((k (key (decl-kind d) (decl-name d)))) (put ff k (cons d (get ff k '()))))) empty
									(filter (λ (d) (memq (decl-kind d) '(def theorem))) decls))))
							(define (lookup kind name)
								(let ((ds (get index (key kind name) '())))
									(if (= (length ds) 1) (car ds) (fail kind " " name ": " (length ds) " declarations, not 1"))))
							(define (vars d) (map binder-name (caddr d)))
							(define (body d)
								(if (and (equal? (cadddr d) '(class ())) (null? (list-ref d 4)) (list-ref d 5) (all (λ (b) (equal? (cddr b) '(class ()))) (caddr d)))
									(list-ref d 5)
									(fail (decl-name d) " is not a class def with a value and class arguments")))
							(define (number e)
								(cond
									((equal? e '(mz)) 0)
									((and (pair? e) (memq (car e) '(Tb0 Tb1)) (= (length e) 2))
										(let ((n (number (cadr e)))) (if (and (eq? (car e) 'Tb0) (= n 0)) (fail "a numeral with a leading Tb0") (+ (* 2 n) (if (eq? (car e) 'Tb1) 1 0)))))
									(else (fail "not a numeral: " e))))
							(define (cons-list l xs)
								(if (null? xs)
									(equal? l '(mz))
									(and (pair? l) (eq? (car l) 'ws_pr) (= (length l) 3) (eq? (cadr l) (car xs)) (cons-list (caddr l) (cdr xs)))))
							# the head symbol of constructor def h
							(define (ctor h)
								(lets ((d (lookup 'def h)) (b (body d)))
									(if (not (and (pair? b) (eq? (car b) 'sx_node) (= (length b) 3) (pair? (cadr b)) (null? (cdr (cadr b))) (cons-list (caddr b) (vars d))))
										(fail h " is not a constructor"))
									(lets ((n (number (body (lookup 'def (car (cadr b))))))
											(s (bytes->string (digits n))))
										(if (not (and s (equal? (string->bytes s) (digits n)) (name? (string->list s))))
											(fail h ": the name of its symbol is not an SX name"))
										(string->symbol s))))
							# a nullary def that is no constructor stands for its body: the theorem's value in pieces
							(define (value e)
								(if (not (and (pair? e) (symbol? (car e)))) (fail "not a value: " e))
								(let ((b (and (null? (cdr e)) (body (lookup 'def (car e))))))
									(if (and b (not (and (pair? b) (eq? (car b) 'sx_node))))
										(value b)
										(let ((h (ctor (car e))))
											(if (null? (cdr e)) h (cons h (map value (cdr e))))))))
							(define (octets v)
								(let loop ((v v) (o '()))
									(cond
										((eq? v 'Nil) (reverse o))
										((and (pair? v) (eq? (car v) 'Cons) (= (length v) 3) (nat? (cadr v)) (< (value->nat (cadr v)) 256)) (loop (caddr v) (cons (value->nat (cadr v)) o)))
										(else (fail "not a list of octets")))))
							(define (input d)
								(cond
									((and (integer? d) (>= d 0)) (nat->value d))
									((symbol? d) d)
									((and (pair? d) (list? d) (symbol? (car d)) (pair? (cdr d))) (cons (car d) (map input (cdr d))))
									(else (fail in ": not a value: " d))))
							(let ((d (lookup 'def 'sx_node)))
								(if (not (and (equal? (vars d) '(S A)) (equal? (body d) '(ws_pr S A)))) (fail "sx_node is not ws_pr S A")))
							(lets ((t (lookup 'theorem 'sx_cmd_result)) (c (list-ref t 4)))
								(if (not (and (null? (caddr t)) (null? (cadddr t)) (eq? (car c) 'wceq) (pair? (cadr c)) (eq? (car (cadr c)) fn)))
									(fail "sx_cmd_result is not " fn " .. = V without binders and hypotheses"))
								(lookup 'def fn)
								(for-each
									(λ (d)
										(let ((w (list-ref d 4)))
											(if (not (and (null? (caddr d)) (null? (cadddr d)) (pair? (cdr w))
														(any (λ (kx) (and (eq? (decl-name d) (string->symbol (string-append "sx_cmd_t" (number->string (car kx))))) (equal? (last w #f) (cdr kx))))
															(zip cons (iota 0 1 (length (cdr (cadr c)))) (cdr (cadr c))))))
												(fail (decl-name d) " is not a fact of the argument of " fn " of its number, without binders and hypotheses"))))
									(filter fact? decls))
								(lets ((src (or (read-file-string fs in) (fail "cannot read " in)))
										(ins (map input (let ((r (read-ll src))) (if r (force-ll r) (fail in ": not read as data")))))
										(args (map value (cdr (cadr c))))
										(v (value (caddr c)))
										(bytes
											(cond
												((equal? mode "value") (string->bytes (string-append (str (datum v)) "\n")))
												((equal? mode "octets") (octets v))
												((equal? mode "octets-ok") (if (and (pair? v) (eq? (car v) 'ok) (= (length v) 2)) (octets (cadr v)) (fail "the value is not ('ok L)")))
												(else (fail "no mode " mode))))
										(run (read-file fs untrusted)))
									(cond
										((not (equal? ins args)) (fail "the theorem's arguments are not the values of " in))
										((not run) (fail "cannot read " untrusted))
										((not (equal? (bytevector->list run) bytes)) (fail "the theorem's output differs from the run's (" (length bytes) " octets against " (bytevector-length run) "): nothing written"))
										((write-file fs out (list->bytevector bytes))
											(say sys "sx extract: " fn ": " (length bytes) " octets") 0)
										(else (fail "cannot write " out))))))))))))
