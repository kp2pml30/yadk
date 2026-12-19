# SX, the typed pure subset of ya-lisp. (define-sx NAME (DEP ...) FORM ...) binds NAME to the checked
# program, or ends the load with the refusal, and its functions to code compiled from the checked data:
# their code is the data's, whatever the scope binds. DEP are programs whose types and functions FORM
# uses, results of the checker only (a dep is checked again from its sources). The data of a program:
#   (sx-program (DEP ...) (TYPE ...) (FN ...) (INSTANCE ...)), DEP closed under deps
#   TYPE      (type NAME (PARAM ...) ((HEAD TYPE ...) ...))
#   FN        (fn NAME (TVAR ...) ((PARAM TYPE) ...) TYPE (FN-PARAM ...) BODY SOURCE)
#   INSTANCE  (instance FN ((FN-PARAM . FUNCTION) ...)), a specialization the program reaches
#   TYPE      NAME | (NAME TYPE ...) | PARAM | TVAR | (-> TYPE ... TYPE), the last as a parameter's only;
#             a function's result also Nat+, a non-zero Nat
#   BODY      (var X) | (con HEAD BODY ...) | (call F ARG ...) | (pcall FN-PARAM BODY ...)
#             | (let X TYPE BODY BODY) | (if BODY BODY BODY) | (match BODY TYPE (PAT BODY) ...)
#             | (equal BODY BODY), structural equality of 2 values of 1 type, a Bool,
#             ARG for a function parameter (fn F) or (var FN-PARAM), else a BODY
#   PAT       (pany) | (pvar X) | (pcon HEAD PAT ...) | (por PAT ...)
# A refusal is (sx-refused KEY MESSAGE (DATUM ...))

(define-library (SX lisp sx)
	(import (owl toplevel) (SX rec names))
	(export
		define-sx sx-check sx-checked sx-refused? sx-refusal-key sx-mangle sx-reserved-prefixes number->nat nat->number
		sx-program-deps sx-program-types sx-program-fns sx-program-instances
		sx-type-name sx-type-params sx-type-shapes
		sx-fn-name sx-fn-tvars sx-fn-params sx-fn-result sx-fn-fn-params sx-fn-body sx-fn-source)
	(begin
		(define (sx-program-deps p) (list-ref p 1))
		(define (sx-program-types p) (list-ref p 2))
		(define (sx-program-fns p) (list-ref p 3))
		(define (sx-program-instances p) (list-ref p 4))
		(define (sx-type-name t) (list-ref t 1))
		(define (sx-type-params t) (list-ref t 2))
		(define (sx-type-shapes t) (list-ref t 3))
		(define (sx-fn-name f) (list-ref f 1))
		(define (sx-fn-tvars f) (list-ref f 2))
		(define (sx-fn-params f) (list-ref f 3))
		(define (sx-fn-result f) (list-ref f 4))
		(define (sx-fn-fn-params f) (list-ref f 5))
		(define (sx-fn-body f) (list-ref f 6))
		(define (sx-fn-source f) (list-ref f 7))

		(define (sx-refused? x) (and (pair? x) (eq? (car x) 'sx-refused)))
		(define (sx-refusal-key r) (cadr r))

		(define (append-map f l) (foldr (λ (x acc) (append (f x) acc)) '() l))
		(define (map2 f a b) (if (null? a) '() (cons (f (car a) (car b)) (map2 f (cdr a) (cdr b)))))

		# the first element twice, or #f
		(define (duplicate xs)
			(cond ((null? xs) #f) ((memq (car xs) (cdr xs)) (car xs)) (else (duplicate (cdr xs)))))

		(define (refuse no key msg . data) (no (list 'sx-refused key msg data)))

		# --Names

		# the forms of SX and of ya-lisp
		(define reserved
			'(quote quasiquote unquote unquote-splicing if let let* letrec lambda rlambda match define
				define-type define-fn define-sx or and begin set! receive values _branch _define
				_define-macro sx-equal?))

		# MM0 names of the encoding and the env of the exported code start so; no generated name may
		(define sx-reserved-prefixes '("sx_" "sxe_" "sxn_" "sxr_" "sxt_" "sym_" "ws_" "natv" "rec_"))

		(define (letter? c) (or (and (<= 65 c) (<= c 90)) (and (<= 97 c) (<= c 122))))
		(define (digit? c) (and (<= 48 c) (<= c 57)))

		# a letter, then letters, digits, - and ?, and > only in ->
		(define (name? s)
			(and (symbol? s) (not (memq s reserved))
				(let ((cs (string->list (symbol->string s))))
					(and (pair? cs) (letter? (car cs))
						(let loop ((cs (cdr cs)) (prev (car cs)))
							(cond
								((null? cs) #t)
								((or (letter? (car cs)) (digit? (car cs)) (eq? (car cs) 45) (eq? (car cs) 63))
									(loop (cdr cs) (car cs)))
								((and (eq? (car cs) 62) (eq? prev 45)) (loop (cdr cs) 62))
								(else #f)))))))

		# the MM0 name: - to _, ? to _p, -> to _to_
		(define (sx-mangle s)
			(string->symbol
				(list->string
					(let loop ((cs (string->list (symbol->string s))))
						(cond
							((null? cs) '())
							((and (eq? (car cs) 45) (pair? (cdr cs)) (eq? (cadr cs) 62))
								(append (string->list "_to_") (loop (cddr cs))))
							((eq? (car cs) 45) (cons 95 (loop (cdr cs))))
							((eq? (car cs) 63) (append (string->list "_p") (loop (cdr cs))))
							(else (cons (car cs) (loop (cdr cs)))))))))

		(define (check-name no what s)
			(if (not (name? s)) (refuse no 'name (string-append "not a valid SX name for " what) s)))

		# distinct names must have distinct MM0 names
		(define (check-mangled no what names)
			(let loop ((ns names) (seen '()))
				(if (pair? ns)
					(let* ((m (sx-mangle (car ns))) (hit (assq m seen)))
						(if (and hit (not (eq? (cdr hit) (car ns))))
							(refuse no 'mangle (string-append what " with the same MM0 name") (cdr hit) (car ns)))
						(loop (cdr ns) (cons (cons m (car ns)) seen))))))

		# --Numerals

		(define (number->nat n)
			(cond
				((eq? n 0) 'Z)
				((even? n) (list 'B0 (number->nat (quotient n 2))))
				(else (list 'B1 (number->nat (quotient n 2))))))

		(define (nat->number v)
			(cond
				((eq? v 'Z) 0)
				((and (list? v) (= (length v) 2) (memq (car v) '(B0 B1)) (not (and (eq? (car v) 'B0) (eq? (cadr v) 'Z))))
					(+ (* 2 (nat->number (cadr v))) (if (eq? (car v) 'B1) 1 0)))
				(else (error "nat->number: not a Nat" v))))

		(define (numeral? x) (and (integer? x) (>= x 0)))

		(define (numeral-pat n)
			(if (eq? n 0) '(pcon Z) (list 'pcon (if (even? n) 'B0 'B1) (numeral-pat (quotient n 2)))))

		(define (numeral-core n)
			(if (eq? n 0) '(con Z) (list 'con (if (even? n) 'B0 'B1) (numeral-core (quotient n 2)))))

		# --Syntax. Forms parse to (type NAME PARAMS ((HEAD TYPE ...) ...)) and
		# (sfn NAME ((P TYPE) ...) TYPE EXPR SOURCE), expressions to (num N) (con S E ...) (ref X)
		# (app F E ...) (let|let* ((X E) ...) E) (if E E E) (match E (PAT E) ...) (equal E E), patterns to (pany)
		# (pvar X) (pnum N) (pcon S PAT ...) (por PAT ...)

		(define (quoted? x) (and (list? x) (= (length x) 2) (eq? (car x) 'quote)))
		(define (head-shape? x) (and (pair? x) (quoted? (car x)) (symbol? (cadar x))))

		(define (bad-atom no x)
			(if (number? x)
				(refuse no 'host-number "host numbers do not exist in SX" x)
				(refuse no 'syntax "not SX" x)))

		# the head of (HEAD ARG ...), which has an argument: a constant is the symbol, as in Lisp
		(define (list-head no d)
			(check-name no "a constructor" (car d))
			(if (null? (cdr d)) (refuse no 'syntax "a constant constructor is a symbol, not a list" d))
			(car d))

		(define (parse-datum no d)
			(cond
				((numeral? d) (list 'num d))
				((symbol? d) (check-name no "a constructor" d) (list 'con d))
				((and (list? d) (pair? d) (symbol? (car d)))
					(cons 'con (cons (list-head no d) (map (λ (x) (parse-datum no x)) (cdr d)))))
				(else (bad-atom no d))))

		(define (parse-pat-datum no d)
			(cond
				((numeral? d) (list 'pnum d))
				((symbol? d) (check-name no "a constructor" d) (list 'pcon d))
				((and (list? d) (pair? d) (symbol? (car d)))
					(cons 'pcon (cons (list-head no d) (map (λ (x) (parse-pat-datum no x)) (cdr d)))))
				(else (bad-atom no d))))

		(define (parse-pat no p)
			(cond
				((eq? p '_) '(pany))
				((symbol? p) (list 'pvar p))
				((numeral? p) (list 'pnum p))
				((quoted? p) (parse-pat-datum no (cadr p)))
				((and (list? p) (head-shape? p))
					(cons 'pcon (cons (list-head no (cons (cadar p) (cdr p))) (map (λ (x) (parse-pat no x)) (cdr p)))))
				((and (list? p) (pair? p) (eq? (car p) 'or) (pair? (cdr p)))
					(cons 'por (map (λ (x) (parse-pat no x)) (cdr p))))
				(else (if (number? p) (bad-atom no p) (refuse no 'syntax "not a pattern" p)))))

		(define (parse-expr no e)
			(define (quasi d)
				(cond
					((and (list? d) (= (length d) 2) (eq? (car d) 'unquote)) (parse-expr no (cadr d)))
					((and (pair? d) (memq (car d) '(unquote unquote-splicing quasiquote)))
						(refuse no 'syntax "only unquote of 1 expression inside quasiquote" d))
					((and (list? d) (pair? d) (symbol? (car d)))
						(cons 'con (cons (list-head no d) (map quasi (cdr d)))))
					(else (parse-datum no d))))
			(define (bindings bs)
				(if (not (and (list? bs) (all (λ (b) (and (list? b) (= (length b) 2) (symbol? (car b)))) bs)))
					(refuse no 'syntax "bindings are ((NAME EXPR) ...)" bs))
				(map (λ (b) (list (car b) (parse-expr no (cadr b)))) bs))
			(define (arity n what)
				(if (not (= (length e) n)) (refuse no 'syntax what e)))
			(cond
				((numeral? e) (list 'num e))
				((symbol? e) (list 'ref e))
				((not (and (list? e) (pair? e))) (bad-atom no e))
				((eq? (car e) 'quote) (arity 2 "quote takes 1 datum") (parse-datum no (cadr e)))
				((eq? (car e) 'quasiquote) (arity 2 "quasiquote takes 1 template") (quasi (cadr e)))
				((eq? (car e) 'set!) (refuse no 'set! "set! is outside SX" e))
				((memq (car e) '(lambda rlambda)) (refuse no 'closure "closures are outside SX" e))
				((memq (car e) '(let let*))
					(arity 3 "let takes bindings and 1 body")
					(list (car e) (bindings (cadr e)) (parse-expr no (caddr e))))
				((eq? (car e) 'if)
					(arity 4 "if takes a condition and 2 branches")
					(cons 'if (map (λ (x) (parse-expr no x)) (cdr e))))
				((eq? (car e) 'sx-equal?)
					(arity 3 "sx-equal? takes 2 values")
					(cons 'equal (map (λ (x) (parse-expr no x)) (cdr e))))
				((eq? (car e) 'match)
					(if (< (length e) 3) (refuse no 'syntax "match takes an expression and arms" e))
					(cons 'match
						(cons (parse-expr no (cadr e))
							(map
								(λ (arm)
									(if (not (and (list? arm) (= (length arm) 2))) (refuse no 'syntax "an arm is (PATTERN BODY)" arm))
									(list (parse-pat no (car arm)) (parse-expr no (cadr arm))))
								(cddr e)))))
				((head-shape? e) (refuse no 'syntax "a constructor is built with quasiquote" e))
				((symbol? (car e))
					(if (memq (car e) reserved) (refuse no 'non-sx-call "not an SX form" e))
					(cons 'app (cons (car e) (map (λ (x) (parse-expr no x)) (cdr e)))))
				((and (pair? (car e)) (memq (car (car e)) '(lambda rlambda))) (refuse no 'closure "closures are outside SX" e))
				(else (refuse no 'syntax "the head of an application is a function name" e))))

		# a type's shape; the checker resolves its names
		(define (parse-type no t fun-ok)
			(cond
				((symbol? t) (if (eq? t '->) (refuse no 'syntax "-> alone is not a type" t)) t)
				((and (list? t) (pair? t) (eq? (car t) '->))
					(if (not fun-ok) (refuse no 'fn-param "a function type is only a parameter's type" t))
					(if (null? (cdr t)) (refuse no 'syntax "-> takes a result" t))
					(cons '-> (map (λ (x) (parse-type no x #f)) (cdr t))))
				((and (list? t) (pair? t) (pair? (cdr t)) (symbol? (car t)))
					(cons (car t) (map (λ (x) (parse-type no x #f)) (cdr t))))
				(else (refuse no 'syntax "not a type" t))))

		(define (parse-shape no s)
			(cond
				((and (quoted? s) (symbol? (cadr s))) (list (cadr s)))
				((and (list? s) (head-shape? s)) (cons (cadar s) (map (λ (t) (parse-type no t #f)) (cdr s))))
				(else (refuse no 'syntax "a shape is 'HEAD or ('HEAD TYPE ...)" s))))

		(define (parse-form no f)
			(cond
				((and (list? f) (= (length f) 3) (eq? (car f) 'define-type))
					(lets ((head (cadr f)) (body (caddr f))
							(name params (if (pair? head) (values (car head) (cdr head)) (values head '()))))
						(if (not (and (symbol? name) (list? params) (all symbol? params)))
							(refuse no 'syntax "define-type takes NAME or (NAME PARAM ...)" head))
						(if (not (and (list? body) (pair? body) (eq? (car body) 'or) (pair? (cdr body))))
							(refuse no 'syntax "a type is (or SHAPE ...)" body))
						(list 'type name params (map (λ (s) (parse-shape no s)) (cdr body)))))
				((and (list? f) (= (length f) 4) (eq? (car f) 'define-fn))
					(let ((head (cadr f)))
						(if (not (and (list? head) (pair? head) (symbol? (car head))
								(all (λ (p) (and (list? p) (= (length p) 2) (symbol? (car p)))) (cdr head))))
							(refuse no 'syntax "define-fn takes (NAME (PARAM TYPE) ...)" head))
						(list 'sfn (car head)
							(map (λ (p) (list (car p) (parse-type no (cadr p) #t))) (cdr head))
							(parse-type no (caddr f) #f)
							(parse-expr no (cadddr f))
							f)))
				((and (pair? f) (eq? (car f) 'set!)) (refuse no 'set! "set! is outside SX" f))
				(else (refuse no 'syntax "an SX form is define-type or define-fn" f))))

		(define (parse-forms no forms)
			(if (not (list? forms)) (refuse no 'syntax "forms are a list" forms))
			(map (λ (f) (parse-form no f)) forms))

		# --Types: (t NAME TYPE ...) (tv X) (mv N) (fun (TYPE ...) TYPE). A substitution is
		# (COUNTER . ((N . TYPE) ...))

		(define (t-of name . args) (cons 't (cons name args)))

		(define (fresh s) (values (list 'mv (car s)) (cons (+ (car s) 1) (cdr s))))

		(define (walk ty s)
			(if (eq? (car ty) 'mv)
				(let ((b (assv (cadr ty) (cdr s)))) (if b (walk (cdr b) s) ty))
				ty))

		(define (zonk ty s)
			(let ((ty (walk ty s)))
				(case (car ty)
					((t) (cons 't (cons (cadr ty) (map (λ (a) (zonk a s)) (cddr ty)))))
					((fun) (list 'fun (map (λ (a) (zonk a s)) (cadr ty)) (zonk (caddr ty) s)))
					(else ty))))

		(define (closed? ty)
			(case (car ty)
				((t) (all closed? (cddr ty)))
				((fun) (and (all closed? (cadr ty)) (closed? (caddr ty))))
				((mv) #f)
				(else #t)))

		(define (surface ty)
			(case (car ty)
				((t) (if (null? (cddr ty)) (cadr ty) (cons (cadr ty) (map surface (cddr ty)))))
				((tv) (cadr ty))
				((fun) (append '(->) (map surface (cadr ty)) (list (surface (caddr ty)))))
				(else '_)))

		# (tv X) replaced by its value in the alist sub
		(define (subst-tv ty sub)
			(case (car ty)
				((t) (cons 't (cons (cadr ty) (map (λ (a) (subst-tv a sub)) (cddr ty)))))
				((tv) (let ((b (assq (cadr ty) sub))) (if b (cdr b) ty)))
				((fun) (list 'fun (map (λ (a) (subst-tv a sub)) (cadr ty)) (subst-tv (caddr ty) sub)))
				(else ty)))

		(define (occurs? n ty s)
			(let ((ty (walk ty s)))
				(case (car ty)
					((mv) (eqv? (cadr ty) n))
					((t) (any (λ (a) (occurs? n a s)) (cddr ty)))
					((fun) (or (any (λ (a) (occurs? n a s)) (cadr ty)) (occurs? n (caddr ty) s)))
					(else #f))))

		(define (unify no a b s where)
			(let ((a (walk a s)) (b (walk b s)))
				(define (all-of s as bs) (fold (λ (s ab) (unify no (car ab) (cdr ab) s where)) s (zip cons as bs)))
				(cond
					((and (eq? (car a) 'mv) (eq? (car b) 'mv) (eqv? (cadr a) (cadr b))) s)
					((and (eq? (car a) 'mv) (not (occurs? (cadr a) b s))) (cons (car s) (cons (cons (cadr a) b) (cdr s))))
					((and (eq? (car b) 'mv) (not (occurs? (cadr b) a s))) (cons (car s) (cons (cons (cadr b) a) (cdr s))))
					((and (eq? (car a) 't) (eq? (car b) 't) (eq? (cadr a) (cadr b)) (= (length a) (length b)))
						(all-of s (cddr a) (cddr b)))
					((and (eq? (car a) 'tv) (eq? (car b) 'tv) (eq? (cadr a) (cadr b))) s)
					((and (eq? (car a) 'fun) (eq? (car b) 'fun) (= (length (cadr a)) (length (cadr b))))
						(unify no (caddr a) (caddr b) (all-of s (cadr a) (cadr b)) where))
					(else (refuse no 'type "type mismatch" (surface (zonk a s)) (surface (zonk b s)) where)))))

		# --A check's context (NO TYPES SIGS): TYPES ((NAME PARAMS ((HEAD TYPE ...) ...)) ...),
		# SIGS ((NAME TVARS PARAM-TYPES RESULT FN-PARAMS) ...)

		(define (cx-no cx) (car cx))
		(define (cx-types cx) (cadr cx))
		(define (cx-sigs cx) (caddr cx))

		(define (type-decl cx name) (assq name (cx-types cx)))

		(define (owners cx head) (filter (λ (d) (assq head (caddr d))) (cx-types cx)))

		# a surface type; tvar? says which symbols are variables
		(define (resolve-type cx ty tvar?)
			(let ((no (cx-no cx)))
				(cond
					((symbol? ty)
						(cond
							((eq? ty 'Nat+) (refuse no 'type "Nat+ is only a function's result type" ty))
							((tvar? ty) (list 'tv ty))
							((type-decl cx ty) => (λ (d) (if (pair? (cadr d)) (refuse no 'type "a type without its arguments" ty)) (t-of ty)))
							(else (refuse no 'type "unknown type" ty))))
					((eq? (car ty) '->)
						(let ((ts (map (λ (x) (resolve-type cx x tvar?)) (cdr ty))))
							(list 'fun (take ts (- (length ts) 1)) (last ts #f))))
					(else
						(let ((d (type-decl cx (car ty))))
							(if (not d) (refuse no 'type "unknown type" (car ty)))
							(if (not (= (length (cadr d)) (length (cdr ty)))) (refuse no 'type "wrong number of type arguments" ty))
							(cons 't (cons (car ty) (map (λ (x) (resolve-type cx x tvar?)) (cdr ty)))))))))

		# the symbols of a surface type that name no type, in order
		(define (type-vars cx ty)
			(if (symbol? ty)
				(if (or (type-decl cx ty) (eq? ty 'Nat+)) '() (list ty))
				(fold (λ (acc x) (append acc (remove (λ (v) (memq v acc)) (type-vars cx x)))) '() (cdr ty))))

		# the constructors of a type, ((HEAD TYPE ...) ...), or #f; Nat+ is a Nat but 'Z, what 'B0 holds
		(define (ctors cx ty s)
			(let ((ty (walk ty s)))
				(cond
					((not (eq? (car ty) 't)) #f)
					((eq? (cadr ty) 'Nat) (list '(Z) (list 'B0 (t-of 'Nat+)) (list 'B1 (t-of 'Nat))))
					((eq? (cadr ty) 'Nat+) (list (list 'B0 (t-of 'Nat+)) (list 'B1 (t-of 'Nat))))
					(else
						(let* ((d (type-decl cx (cadr ty))) (sub (zip cons (cadr d) (cddr ty))))
							(map (λ (sh) (cons (car sh) (map (λ (a) (subst-tv a sub)) (cdr sh)))) (caddr d)))))))

		(define (need-type cx name what)
			(if (not (type-decl cx name))
				(refuse (cx-no cx) 'type (string-append what " needs the type " (symbol->string name)) name)))

		(define (expect-unify cx ty expect s where)
			(if expect (unify (cx-no cx) ty expect s where) s))

		(define (check-arity cx f n args)
			(if (not (= n (length args))) (refuse (cx-no cx) 'arity "wrong number of arguments" f (length args))))

		(define (instantiate tvars s)
			(if (null? tvars) (values '() s)
				(lets ((m s (fresh s)) (rest s (instantiate (cdr tvars) s)))
					(values (cons (cons (car tvars) m) rest) s))))

		# the type of a constructor whose type is not known: its only owner, instantiated
		(define (owner-type cx head s)
			(let ((os (owners cx head)) (no (cx-no cx)))
				(cond
					((null? os) (refuse no 'type "no type has the constructor" head))
					((pair? (cdr os)) (refuse no 'type "the type of the constructor is not known here" head))
					(else
						(lets ((sub s (instantiate (cadr (car os)) s)))
							(values (cons 't (cons (car (car os)) (map cdr sub))) s))))))

		# the argument types of HEAD in the data type TY, checked against N arguments
		(define (shape-args cx ty head n s where)
			(let* ((no (cx-no cx)) (ty (walk ty s)) (d (type-decl cx (cadr ty))) (shape (assq head (caddr d))))
				(if (not shape) (refuse no 'type "not a constructor of the type" head (surface (zonk ty s))))
				(if (not (= (length (cdr shape)) n)) (refuse no 'arity "wrong number of constructor arguments" where))
				(map (λ (a) (subst-tv a (zip cons (cadr d) (cddr ty)))) (cdr shape))))

		# a binder hides no variable or function; B is (var TYPE NONZERO) or (fnp TYPE #f)
		(define (bind cx env x b)
			(let ((no (cx-no cx)))
				(check-name no "a variable" x)
				(cond
					((assq x env) (refuse no 'shadow "a variable hides another" x))
					((assq x (cx-sigs cx)) (refuse no 'shadow "a variable hides a function" x))
					(else (cons (cons x b) env)))))

		# a pattern against a type, NONZERO if the value is a non-zero Nat:
		# (values CORE ((X TYPE NONZERO) ...) S)
		(define (elab-pat cx p ty nonzero s)
			(let ((no (cx-no cx)))
				(case (car p)
					((pany) (values p '() s))
					((pvar)
						(let ((x (cadr p)) (cs (ctors cx ty s)))
							(check-name no "a variable" x)
							(if (and cs (assq x cs)) (refuse no 'shadow "a pattern variable named as a constructor of its type" x))
							(values p (list (list x ty nonzero)) s)))
					((pnum)
						(need-type cx 'Nat "a numeral")
						(elab-pat cx (numeral-pat (cadr p)) ty nonzero (unify no ty (t-of 'Nat) s p)))
					((pcon)
						(lets ((head (cadr p))
								(s (case (car (walk ty s))
									((t) s)
									((mv) (lets ((oty s (owner-type cx head s))) (unify no ty oty s p)))
									(else (refuse no 'type "a pattern on a value of an abstract type" p))))
								(under-b0 (and (eq? head 'B0) (eq? (cadr (walk ty s)) 'Nat))))
							(let loop ((ps (cddr p)) (ts (shape-args cx ty head (length (cddr p)) s p)) (out '()) (binds '()) (s s))
								(if (null? ps)
									(values (cons 'pcon (cons head (reverse out))) binds s)
									(lets ((c bs s (elab-pat cx (car ps) (car ts) under-b0 s)))
										(let ((d (find (λ (x) (assq x binds)) (map car bs))))
											(if d (refuse no 'duplicate "a variable twice in 1 pattern" d)))
										(loop (cdr ps) (cdr ts) (cons c out) (append binds bs) s))))))
					((por)
						(lets ((c0 b0 s (elab-pat cx (cadr p) ty nonzero s)))
							(let loop ((ps (cddr p)) (out (list c0)) (binds b0) (s s))
								(if (null? ps)
									(values (cons 'por (reverse out)) binds s)
									(lets ((c bs s (elab-pat cx (car ps) ty nonzero s)))
										(if (not (and (= (length bs) (length b0)) (all (λ (b) (assq (car b) b0)) bs)))
											(refuse no 'or-pattern "alternatives bind different variables" p))
										(loop (cdr ps) (cons c out)
											(map (λ (b) (list (car b) (cadr b) (and (caddr b) (caddr (assq (car b) bs))))) binds)
											(fold (λ (s b) (unify no (cadr b) (cadr (assq (car b) b0)) s (car b))) s bs)))))))
					(else (refuse no 'syntax "not a pattern" p)))))

		# whether the pattern of a Nat matches 'Z
		(define (matches-z? p)
			(case (car p)
				((pany pvar) #t)
				((pcon) (and (eq? (cadr p) 'Z) (null? (cddr p))))
				((por) (any matches-z? (cdr p)))
				(else #f)))

		(define (pat->source p)
			(case (car p)
				((pany) '_)
				((pcon) (if (null? (cddr p)) (list 'quote (cadr p)) (cons (list 'quote (cadr p)) (map pat->source (cddr p)))))
				(else p)))

		# --Exhaustiveness: patterns, 1 per type of TYS, that no row matches, or #f

		(define (wild? p) (memq (car p) '(pany pvar)))

		(define (expand-first rows)
			(append-map
				(λ (row) (if (eq? (car (car row)) 'por) (expand-first (map (λ (q) (cons q (cdr row))) (cdr (car row)))) (list row)))
				rows))

		(define (wilds n) (map (λ (_) '(pany)) (iota 0 1 n)))

		(define (row-heads rows)
			(fold (λ (acc r) (let ((p (car r))) (if (and (eq? (car p) 'pcon) (not (memq (cadr p) acc))) (cons (cadr p) acc) acc))) '() rows))

		# the rows for values of the constructor HEAD of arity N, its arguments first
		(define (specialize rows head n)
			(append-map
				(λ (r)
					(let ((p (car r)))
						(cond
							((wild? p) (list (append (wilds n) (cdr r))))
							((eq? (cadr p) head) (list (append (cddr p) (cdr r))))
							(else '()))))
				rows))

		(define (defaults rows) (map cdr (filter (λ (r) (wild? (car r))) rows)))

		(define (witness cx rows tys s)
			(if (null? tys)
				(if (null? rows) '() #f)
				(lets ((rows (expand-first rows)) (cs (ctors cx (car tys) s)) (heads (row-heads rows)))
					(if (and cs (all (λ (c) (memq (car c) heads)) cs))
						(let loop ((cs cs))
							(if (null? cs) #f
								(let* ((c (car cs)) (n (length (cdr c)))
										(w (witness cx (specialize rows (car c) n) (append (cdr c) (cdr tys)) s)))
									(if w (cons (cons 'pcon (cons (car c) (take w n))) (drop w n)) (loop (cdr cs))))))
						(let ((w (witness cx (defaults rows) (cdr tys) s)))
							(and w
								(let ((missing (and cs (pair? heads) (find (λ (c) (not (memq (car c) heads))) cs))))
									(cons (if missing (cons 'pcon (cons (car missing) (wilds (length (cdr missing))))) '(pany)) w))))))))

		# whether a value of the types TYS matches the patterns Q and no row
		(define (useful? cx rows q tys s)
			(if (null? tys)
				(null? rows)
				(let ((rows (expand-first rows)) (p (car q)) (cs (ctors cx (car tys) s)))
					(case (car p)
						((por) (any (λ (a) (useful? cx rows (cons a (cdr q)) tys s)) (cdr p)))
						((pcon)
							(let ((c (and cs (assq (cadr p) cs))))
								(and c (useful? cx (specialize rows (car c) (length (cdr c))) (append (cddr p) (cdr q)) (append (cdr c) (cdr tys)) s))))
						(else
							(if (and cs (let ((heads (row-heads rows))) (all (λ (c) (memq (car c) heads)) cs)))
								(any
									(λ (c)
										(let ((n (length (cdr c))))
											(useful? cx (specialize rows (car c) n) (append (wilds n) (cdr q)) (append (cdr c) (cdr tys)) s)))
									cs)
								(useful? cx (defaults rows) (cdr q) (cdr tys) s)))))))

		# --Expressions: (values CORE TYPE NONZERO S), NONZERO if the value is known to be a non-zero Nat;
		# EXPECT a type or #f; ENV ((X var TYPE NONZERO) | (X fnp TYPE #f) ...)

		# an argument for a function parameter: a function parameter, or a top-level function without any
		(define (fn-arg cx env a ty s)
			(let ((no (cx-no cx)))
				(if (not (eq? (car a) 'ref)) (refuse no 'fn-param "a function parameter takes a top-level SX function name" a))
				(let ((h (cadr a)))
					(cond
						((assq h env) => (λ (b)
							(if (eq? (cadr b) 'var) (refuse no 'fn-param "data where a function is expected" h))
							(values (list 'var h) (unify no (caddr b) ty s h))))
						((assq h (cx-sigs cx)) => (λ (d)
							(if (pair? (list-ref d 4)) (refuse no 'fn-param "a function with function parameters passed" h))
							(lets ((sub s (instantiate (cadr d) s)))
								(values (list 'fn h)
									(unify no (list 'fun (map (λ (p) (subst-tv p sub)) (caddr d)) (subst-tv (cadddr d) sub)) ty s h)))))
						(else (refuse no 'fn-param "not an SX function" h))))))

		(define elab
			(let ()
				(define (elab cx env e expect s)
					(let ((no (cx-no cx)))
						(case (car e)
							((num)
								(need-type cx 'Nat "a numeral")
								(values (numeral-core (cadr e)) (t-of 'Nat) (not (eq? (cadr e) 0)) (expect-unify cx (t-of 'Nat) expect s e)))
							((con) (elab-con cx env e expect s))
							((ref)
								(let ((x (cadr e)))
									(cond
										((assq x env) => (λ (b)
											(if (eq? (cadr b) 'fnp) (refuse no 'closure "a function parameter used as a value" x))
											(values (list 'var x) (caddr b) (cadddr b) (expect-unify cx (caddr b) expect s e))))
										((assq x (cx-sigs cx)) (refuse no 'closure "a function used as a value" x))
										(else (refuse no 'unbound "unbound variable" x)))))
							((app)
								(let ((f (cadr e)))
									(cond
										((assq f env) => (λ (b)
											(if (eq? (cadr b) 'var) (refuse no 'non-sx-call "a variable applied as a function" f))
											(let ((ty (caddr b)))
												(check-arity cx f (length (cadr ty)) (cddr e))
												(lets ((args nonzeros s (elab-args cx env (cddr e) (cadr ty) s)))
													(values (cons 'pcall (cons f args)) (caddr ty) #f (expect-unify cx (caddr ty) expect s e))))))
										((assq f (cx-sigs cx)) (elab-call cx env e expect s))
										(else (refuse no 'non-sx-call "not an SX function" f)))))
							((let let*) (elab-let cx env e expect s))
							((if)
								(need-type cx 'Bool "if")
								(lets ((c ct cn s (elab cx env (cadr e) (t-of 'Bool) s))
										(a at an s (elab cx env (caddr e) expect s))
										(b bt bn s (elab cx env (cadddr e) at s)))
									(values (list 'if c a b) at (and an bn) s)))
							((match) (elab-match cx env e expect s))
							((equal)
								(need-type cx 'Bool "sx-equal?")
								(lets ((a at an s (elab cx env (cadr e) #f s))
										(b bt bn s (elab cx env (caddr e) at s)))
									(values (list 'equal a b) (t-of 'Bool) #f (expect-unify cx (t-of 'Bool) expect s e))))
							(else (refuse no 'syntax "not an expression" e)))))

				(define (elab-args cx env es tys s)
					(if (null? es) (values '() '() s)
						(lets ((a at an s (elab cx env (car es) (car tys) s))
								(rest nonzeros s (elab-args cx env (cdr es) (cdr tys) s)))
							(values (cons a rest) (cons an nonzeros) s))))

				(define (elab-call cx env e expect s)
					(lets ((f (cadr e)) (sig (cdr (assq f (cx-sigs cx))))
							(sub s (instantiate (car sig) s))
							(result (subst-tv (caddr sig) sub)))
						(check-arity cx f (length (cadr sig)) (cddr e))
						(let loop ((es (cddr e)) (ps (map (λ (p) (subst-tv p sub)) (cadr sig))) (out '()) (s s))
							(cond
								((null? es) (values (cons 'call (cons f (reverse out))) result (list-ref sig 4) (expect-unify cx result expect s e)))
								((eq? (car (car ps)) 'fun)
									(lets ((a s (fn-arg cx env (car es) (car ps) s))) (loop (cdr es) (cdr ps) (cons a out) s)))
								(else
									(lets ((a at an s (elab cx env (car es) (car ps) s))) (loop (cdr es) (cdr ps) (cons a out) s)))))))

				(define (elab-con cx env e expect s)
					(lets ((head (cadr e)) (args (cddr e))
							(target (and expect (walk expect s)))
							(ty s (if (and target (eq? (car target) 't)) (values target s) (owner-type cx head s)))
							(cores nonzeros s (elab-args cx env args (shape-args cx ty head (length args) s e) s))
							(nat (eq? (cadr ty) 'Nat)))
						(if (and nat (eq? head 'B0) (not (car nonzeros)))
							(refuse (cx-no cx) 'canonical "the argument of 'B0 is not known to be a non-zero Nat" e))
						(values (cons 'con (cons head cores)) ty (and nat (memq head '(B0 B1)) #t) (expect-unify cx ty expect s e))))

				(define (elab-let cx env e expect s)
					(let ((bs (cadr e)) (seq (eq? (car e) 'let*)))
						(let ((d (duplicate (map car bs)))) (if d (refuse (cx-no cx) 'duplicate "a name twice in 1 let" d)))
						(let loop ((bs bs) (inner env) (done '()) (s s))
							(if (null? bs)
								(lets ((body bt bn s (elab cx inner (caddr e) expect s)))
									(values (fold (λ (body b) (list 'let (car b) (cadr b) (caddr b) body)) body done) bt bn s))
								(lets ((x (car (car bs))) (core ty nonzero s (elab cx (if seq inner env) (cadr (car bs)) #f s)))
									(loop (cdr bs) (bind cx inner x (list 'var ty nonzero)) (cons (list x ty core) done) s))))))

				(define (elab-match cx env e expect s)
					(lets ((no (cx-no cx)) (scrut sty snz s (elab cx env (cadr e) #f s))
							# a scrutinee variable of a Nat is non-zero in an arm that 'Z does not reach
							(nat-var (and (eq? (car scrut) 'var) (eq? (cadr (walk sty s)) 'Nat))))
						(if (not (eq? (car (walk sty s)) 't)) (refuse no 'type "a match on a value of an abstract type" (cadr e)))
						(let loop ((arms (cddr e)) (out '()) (rty expect) (nonzero #t) (s s))
							(if (null? arms)
								(let ((w (witness cx (map (λ (arm) (list (car arm))) (reverse out)) (list sty) s)))
									(if w (refuse no 'non-exhaustive "match does not cover" (pat->source (car w))))
									(values (cons 'match (cons scrut (cons sty (reverse out)))) rty nonzero s))
								(lets ((p binds s (elab-pat cx (car (car arms)) sty snz s))
										(before (map car out))
										(inner (fold (λ (env b) (bind cx env (car b) (list 'var (cadr b) (caddr b)))) env binds))
										(inner (if (and nat-var (not (and (matches-z? p) (not (any matches-z? before)))))
											(cons (list (cadr scrut) 'var sty #t) inner)
											inner)))
									(if (not (useful? cx (map (λ (q) (list q)) before) (list p) (list sty) s))
										(refuse no 'unreachable "no value reaches the arm" (pat->source p)))
									(lets ((body bty bn s (elab cx inner (cadr (car arms)) rty s)))
										(loop (cdr arms) (cons (list p body) out) (or rty bty) (and nonzero bn) s)))))))
				elab))

		# --Programs

		(define (all-deps deps)
			(fold (λ (acc p) (if (member p acc) acc (append acc (list p))))
				'() (append-map (λ (p) (append (sx-program-deps p) (list p))) deps)))

		(define canonical '((Nat () ((Z) (B0 Nat) (B1 Nat))) (Bool () ((True) (False)))))

		(define (same-set? a b) (and (= (length a) (length b)) (all (λ (x) (member x b)) a)))

		# the types of the program and its deps, resolved: ((NAME PARAMS SHAPES) ...)
		(define (check-types no mine theirs)
			(lets ((decls (map (λ (t) (list (sx-type-name t) (sx-type-params t) (sx-type-shapes t))) (append theirs mine)))
					(cx (list no (map (λ (d) (list (car d) (cadr d) '())) decls) '())))
				(for-each
					(λ (t)
						(check-name no "a type" (sx-type-name t))
						(for-each
							(λ (p)
								(check-name no "a type parameter" p)
								(if (type-decl cx p) (refuse no 'name "a type parameter named as a type" p)))
							(sx-type-params t))
						(let ((d (duplicate (sx-type-params t)))) (if d (refuse no 'duplicate "a type parameter twice" d)))
						(let ((d (duplicate (map car (sx-type-shapes t))))) (if d (refuse no 'overlap "a head symbol twice in 1 or" d)))
						(let ((c (assq (sx-type-name t) canonical)))
							(if (and c (not (and (null? (sx-type-params t)) (same-set? (sx-type-shapes t) (caddr c)))))
								(refuse no 'canonical "the type is declared as SX-pilot says" (sx-type-name t)))))
					mine)
				(let ((d (duplicate (map car decls)))) (if d (refuse no 'duplicate "a type declared twice" d)))
				(check-mangled no "types" (map car decls))
				(let ((heads (append-map (λ (d) (map (λ (sh) (cons (car sh) (length (cdr sh)))) (caddr d))) decls)))
					(for-each
						(λ (h)
							(if (find (λ (o) (and (eq? (car o) (car h)) (not (= (cdr o) (cdr h))))) heads)
								(refuse no 'arity "a head symbol with 2 arities" (car h))))
						heads)
					(check-mangled no "head symbols" (map car heads)))
				(map
					(λ (d)
						(list (car d) (cadr d)
							(map (λ (sh) (cons (car sh) (map (λ (a) (resolve-type cx a (λ (x) (memq x (cadr d))))) (cdr sh))))
								(caddr d))))
					decls)))

		# (NAME TVARS PARAM-TYPES RESULT FN-PARAMS NONZERO), NONZERO for the result Nat+
		# TVARS #f: the symbols that name no type; a dep's are recorded, as a later type may take their names
		(define (signature cx name tvars params result)
			(let* ((nonzero (eq? result 'Nat+))
					(result (if nonzero 'Nat result))
					(tvars (or tvars
						(fold (λ (acc ty) (append acc (remove (λ (v) (memq v acc)) (type-vars cx ty)))) '()
							(append (map cadr params) (list result)))))
					(tvar? (λ (x) (memq x tvars))))
				(if nonzero (need-type cx 'Nat "Nat+"))
				(for-each (λ (v) (check-name (cx-no cx) "a type variable" v)) tvars)
				(list name tvars
					(map (λ (p) (resolve-type cx (cadr p) tvar?)) params)
					(resolve-type cx result tvar?)
					(map car (filter (λ (p) (and (pair? (cadr p)) (eq? (car (cadr p)) '->))) params))
					nonzero)))

		(define (sub-cores core)
			(case (car core)
				((let) (list (list-ref core 3) (list-ref core 4)))
				((con call pcall) (cddr core))
				((if equal) (cdr core))
				((match) (cons (cadr core) (map cadr (cdddr core))))
				(else '())))

		(define (let-names core)
			(append (if (eq? (car core) 'let) (list (cadr core)) '()) (append-map let-names (sub-cores core))))

		(define (pat-vars p)
			(case (car p)
				((pvar) (list (cadr p)))
				((pcon) (append-map pat-vars (cddr p)))
				((por) (pat-vars (cadr p)))
				(else '())))

		(define (binders core)
			(append
				(case (car core)
					((let) (list (cadr core)))
					((match) (append-map (λ (arm) (pat-vars (car arm))) (cdddr core)))
					(else '()))
				(append-map binders (sub-cores core))))

		# the final types of let and match, which must be known
		(define (zonk-core no core s)
			(define (ty t what) (let ((t (zonk t s))) (if (not (closed? t)) (refuse no 'type "a type is not determined" what (surface t))) (surface t)))
			(define (z c) (zonk-core no c s))
			(case (car core)
				((let) (list 'let (cadr core) (ty (caddr core) (cadr core)) (z (list-ref core 3)) (z (list-ref core 4))))
				((con call pcall) (cons (car core) (cons (cadr core) (map z (cddr core)))))
				((if equal) (cons (car core) (map z (cdr core))))
				((match) (cons 'match (cons (z (cadr core)) (cons (ty (caddr core) 'match) (map (λ (arm) (list (car arm) (z (cadr arm)))) (cdddr core))))))
				(else core)))

		(define (prefix? p str)
			(let ((a (string->list p)) (b (string->list str)))
				(and (<= (length a) (length b)) (equal? a (take b (length a))))))

		(define (check-fn cx f)
			(lets ((no (cx-no cx)) (name (list-ref f 1)) (params (list-ref f 2))
					(sig (cdr (assq name (cx-sigs cx)))) (ptys (cadr sig)) (result (caddr sig)))
				(let ((d (duplicate (map car params)))) (if d (refuse no 'duplicate "a parameter twice" d)))
				(lets ((env (fold (λ (env p) (bind cx env (car p) (list (if (eq? (car (cdr p)) 'fun) 'fnp 'var) (cdr p) #f)))
							'() (zip cons (map car params) ptys)))
						(body bty nonzero s (elab cx env (list-ref f 4) result (cons 0 '())))
						(body (zonk-core no body s)))
					(if (and (list-ref sig 4) (not nonzero))
						(refuse no 'canonical "the result is not known to be non-zero, as Nat+ says" name))
					(let ((d (duplicate (let-names body)))) (if d (refuse no 'duplicate "a let name twice in 1 function, as a helper def's" d)))
					(check-mangled no "variables" (append (map car params) (binders body)))
					(list 'fn name (car sig) (map2 (λ (p t) (list (car p) (surface t))) params ptys)
						(if (list-ref sig 4) 'Nat+ (surface result)) (list-ref sig 3) body (list-ref f 5)))))

		(define (fn-vars f) (append (map car (sx-fn-params f)) (binders (sx-fn-body f))))

		(define (join . parts)
			(string->symbol (foldr (λ (p acc) (string-append (if (symbol? p) (symbol->string (sx-mangle p)) p) acc)) "" parts)))

		(define (infix? p str)
			(let ((a (string->list p)))
				(let loop ((b (string->list str)))
					(and (<= (length a) (length b)) (or (equal? a (take b (length a))) (loop (cdr b)))))))

		(define (reserved-prefix? m) (any (λ (p) (prefix? p (symbol->string m))) sx-reserved-prefixes))

		(define (heads-of types)
			(fold (λ (acc h) (if (memq h acc) acc (cons h acc))) '() (append-map (λ (d) (map car (caddr d))) types)))

		# the MM0 names of the types, head symbols and functions, of the encoding and the exporter:
		# ((NAME . ORIGIN) ...), ORIGIN (type T) (head S) (function F) or (let F X); symbols are mangled
		(define (mm0-names types fns)
			(append
				(append-map
					(λ (d)
						(let ((t (car d)) (o (list 'type (car d))))
							(map (λ (n) (cons n o))
								(append
									(list (join "sx_is" t) (join "sxr_" t) (join "sxt_" t) (join "sx_is" t "Ind"))
									(map (λ (sh) (join "sx_is" t "_" (car sh))) (caddr d))))))
					types)
				(append-map
					(λ (h)
						(map (λ (n) (cons n (list 'head h)))
							(list (join "sym_" h) (join "sx_" h) (join "sym_" h "_nat") (join "sx_" h "_set") (join "sx_" h "_eq"))))
					(heads-of types))
				(append-map
					(λ (f)
						(let ((g (sx-fn-name f)))
							(append
								(map (λ (n) (cons n (list 'function g))) (cons (join g) (map (λ (s) (join g s)) rec-fn-suffixes)))
								(map (λ (x) (cons (join g "_" x) (list 'let g x))) (let-names (sx-fn-body f))))))
					fns)))

		# generated MM0 names are distinct and have no prefix of the encoding, and no variable has one
		(define (check-mm0-names no types fns)
			(let ((names (mm0-names types fns)))
				(for-each
					(λ (h)
						(if (infix? "_ne_" (string-append (symbol->string (sx-mangle h)) "_"))
							(refuse no 'mangle "a head symbol's MM0 name holds _ne_ or ends in _ne, as sym_S_ne_T separates 2 heads" h)))
					(heads-of types))
				(for-each
					(λ (n)
						(if (and (memq (car (cdr n)) '(function let)) (reserved-prefix? (car n)))
							(refuse no 'name "a generated MM0 name has a prefix of the encoding" (car n) (cdr n)))
						(if (and (eq? (car (cdr n)) 'let) (rec-fn-suffix? (string-append "_" (symbol->string (sx-mangle (caddr (cdr n)))))))
							(refuse no 'mangle "a helper is named as a name of (SX rec gen)" (car n) (cdr n))))
					names)
				(let ((seen (fold
							(λ (seen n)
								(let ((o (get seen (car n) #f)))
									(if (and o (not (equal? o (cdr n)))) (refuse no 'mangle "2 generated MM0 names are the same" (car n) o (cdr n)))
									(put seen (car n) (cdr n))))
							empty names)))
					(let ((gs (map (λ (f) (symbol->string (join (sx-fn-name f)))) fns)))
						(for-each
							(λ (g)
								(for-each
									(λ (h)
										(if (and (> (string-length h) (string-length g)) (string=? (substring h 0 (string-length g)) g)
												(rec-fn-suffix? (substring h (string-length g) (string-length h))))
											(refuse no 'mangle "a function is named as a name (SX rec gen) makes for another" h g)))
									gs))
							gs))
					(for-each
						(λ (f)
							(for-each
								(λ (x)
									(let ((m (sx-mangle x)))
										(cond
											((get seen m #f) => (λ (o) (refuse no 'mangle "a variable has a generated MM0 name" x o)))
											((reserved-prefix? m) (refuse no 'name "a variable's MM0 name has a prefix of the encoding" x)))))
								(fn-vars f)))
						fns))))

		# the specializations reached from the functions of MINE without function parameters
		(define (instances fns mine)
			(define (fn-of g) (find (λ (f) (eq? (sx-fn-name f) g)) fns))
			(define (calls core b)
				(append
					(if (and (eq? (car core) 'call) (pair? (sx-fn-fn-params (fn-of (cadr core)))))
						(let ((g (fn-of (cadr core))))
							(list (list 'instance (cadr core)
								(filter pair?
									(map2
										(λ (p a)
											(and (memq (car p) (sx-fn-fn-params g))
												(cons (car p) (if (eq? (car a) 'fn) (cadr a) (cdr (assq (cadr a) b))))))
										(sx-fn-params g) (cddr core))))))
						'())
					(append-map (λ (c) (calls c b)) (sub-cores core))))
			(let loop ((todo (append-map (λ (f) (if (null? (sx-fn-fn-params f)) (calls (sx-fn-body f) '()) '())) mine)) (done '()))
				(cond
					((null? todo) (reverse done))
					((member (car todo) done) (loop (cdr todo) done))
					(else (loop (append (cdr todo) (calls (sx-fn-body (fn-of (cadr (car todo)))) (caddr (car todo)))) (cons (car todo) done))))))

		# (sx-program ...) or a refusal; DEPS are checked already
		(define (check-checked deps forms)
			(call/cc
				(λ (no)
					(lets ((deps (all-deps deps))
							(forms (parse-forms no forms))
							(mine-types (map (λ (f) (cons 'type (cdr f))) (filter (λ (f) (eq? (car f) 'type)) forms)))
							(types (check-types no mine-types (append-map sx-program-types deps)))
							(theirs (append-map sx-program-fns deps))
							(mine (filter (λ (f) (eq? (car f) 'sfn)) forms))
							(names (append (map sx-fn-name theirs) (map cadr mine)))
							(cx0 (list no types '())))
						(for-each (λ (f) (check-name no "a function" (cadr f))) mine)
						(let ((d (duplicate names))) (if d (refuse no 'duplicate "a function defined twice" d)))
						(check-mangled no "functions" names)
						(lets ((sigs (append
									(map (λ (f) (signature cx0 (sx-fn-name f) (sx-fn-tvars f) (sx-fn-params f) (sx-fn-result f))) theirs)
									(map (λ (f) (signature cx0 (cadr f) #f (list-ref f 2) (list-ref f 3))) mine)))
								(checked (map (λ (f) (check-fn (list no types sigs) f)) mine)))
							(check-mm0-names no types (append theirs checked))
							(list 'sx-program deps mine-types checked (instances (append theirs checked) checked)))))))

		(define (type-source t)
			(list 'define-type
				(if (null? (sx-type-params t)) (sx-type-name t) (cons (sx-type-name t) (sx-type-params t)))
				(cons 'or (map (λ (sh) (if (null? (cdr sh)) (list 'quote (car sh)) (cons (list 'quote (car sh)) (cdr sh)))) (sx-type-shapes t)))))

		(define (program-shape? p)
			(and (list? p) (= (length p) 5) (eq? (car p) 'sx-program) (all list? (cdr p))
				(all (λ (t) (and (list? t) (= (length t) 4) (eq? (car t) 'type) (list? (sx-type-shapes t)) (all pair? (sx-type-shapes t))))
					(sx-program-types p))
				(all (λ (f) (and (list? f) (= (length f) 8) (eq? (car f) 'fn))) (sx-program-fns p))))

		# OK, the deps checked, dep-first, with D's deps and D, if D is what the checker makes of its sources
		(define (check-dep no ok d)
			(cond
				((member d ok) ok)
				((not (program-shape? d)) (refuse no 'dep "not a program of the checker" d))
				(else
					(let* ((ok (fold (λ (ok x) (check-dep no ok x)) ok (sx-program-deps d)))
							(again (check-checked (sx-program-deps d)
								(append (map type-source (sx-program-types d)) (map sx-fn-source (sx-program-fns d))))))
						(if (not (equal? again d))
							(refuse no 'dep "not what the checker makes of its sources" (map sx-fn-name (sx-program-fns d))))
						(append ok (list d))))))

		# (sx-program ...) or a refusal
		(define (sx-check deps forms)
			(call/cc
				(λ (no)
					(if (not (list? deps)) (refuse no 'dep "deps are a list" deps))
					(fold (λ (ok d) (check-dep no ok d)) '() deps)
					(check-checked deps forms))))

		(define (sx-checked deps forms)
			(let ((p (sx-check deps forms)))
				(if (sx-refused? p) (error "SX refused:" (cdr p)) p)))

		# --Code: ya-lisp made from the cores of the checked functions, compiled where define-sx is used.
		# It holds the special forms lambda rlambda _branch quote, variables it binds itself and the
		# procedures of this library as values, so no name of the scope of the use is in it

		(define (core-constant? c) (and (eq? (car c) 'con) (all core-constant? (cddr c))))

		(define (core-datum c) (if (null? (cddr c)) (cadr c) (cons (cadr c) (map core-datum (cddr c)))))

		(define (gen-sym prefix d) (string->symbol (string-append prefix (number->string d 10))))

		# a test is (eq A B) or (pair A)
		(define (gen-branch test then otherwise)
			(if (eq? (car test) 'eq)
				(list '_branch 0 (cadr test) (caddr test) then otherwise)
				(list '_branch 0 (list pair? (cadr test)) #f otherwise then)))

		# #t if all TESTS hold, else #f
		(define (gen-and tests)
			(gen-branch (car tests) (if (null? (cdr tests)) #t (gen-and (cdr tests))) #f))

		# THEN if 1 of the alternatives' tests ALTS all hold, else OTHERWISE
		(define (gen-test alts then otherwise)
			(cond
				((any null? alts) then)
				((and (null? (cdr alts)) (null? (cdr (car alts)))) (gen-branch (car (car alts)) then otherwise))
				(else (list '_branch 0 (foldr (λ (tests rest) (if rest (list '_branch 0 (gen-and tests) #f rest #t) (gen-and tests))) #f alts) #f otherwise then))))

		# the alternatives of P at the value PATH: ((TEST ...) ((X . PATH) ...)) ...; PATH a value of P's type,
		# so a head decides its arguments' shape
		(define (alternatives p path)
			(case (car p)
				((pany) (list (list '() '())))
				((pvar) (list (list '() (list (cons (cadr p) path)))))
				((por) (append-map (λ (q) (alternatives q path)) (cdr p)))
				((pcon)
					(if (null? (cddr p))
						(list (list (list (list 'eq path (list 'quote (cadr p)))) '()))
						(let loop ((ps (cddr p)) (rest (list cdr path))
								(acc (list (list (list (list 'pair path) (list 'eq (list car path) (list 'quote (cadr p)))) '()))))
							(if (null? ps)
								acc
								(loop (cdr ps) (list cdr rest)
									(append-map
										(λ (a)
											(map (λ (b) (list (append (car a) (car b)) (append (cadr a) (cadr b))))
												(alternatives (car ps) (list car rest))))
										acc))))))
				(else (error "sx: not a pattern" p))))

		# the code of a core; D the depth of matches, which names the temporaries sx/mD and sx/kD; FN the code
		# of a function's name
		(define (gen-core core d fn)
			(define (gen c) (gen-core c d fn))
			(case (car core)
				((var) (cadr core))
				((fn) (fn (cadr core)))
				((con)
					(if (core-constant? core)
						(list 'quote (core-datum core))
						(list cons (list 'quote (cadr core)) (foldr (λ (c acc) (list cons (gen c) acc)) ''() (cddr core)))))
				((call) (cons (fn (cadr core)) (map gen (cddr core))))
				((pcall) (cons (cadr core) (map gen (cddr core))))
				((let) (list (list 'lambda (list (cadr core)) (gen (list-ref core 4))) (gen (list-ref core 3))))
				((if)
					(let ((c (cadr core)))
						(if (eq? (car c) 'equal)
							(list '_branch 0 (list equal? (gen (cadr c)) (gen (caddr c))) #f (gen (cadddr core)) (gen (caddr core)))
							(list '_branch 0 (gen c) ''True (gen (caddr core)) (gen (cadddr core))))))
				((equal) (list '_branch 0 (list equal? (gen (cadr core)) (gen (caddr core))) #f ''False ''True))
				((match)
					(let* ((scrut (cadr core))
							(v (if (eq? (car scrut) 'var) (cadr scrut) (gen-sym "sx/m" d)))
							(k (gen-sym "sx/k" d))
							(arms (foldr
								(λ (arm rest)
									(lets ((alts (alternatives (car arm) v)) (body (gen-core (cadr arm) (+ d 1) fn)) (xs (pat-vars (car arm))))
										(cond
											((null? xs) (gen-test (map car alts) body rest))
											((null? (cdr alts))
												(let ((binds (cadr (car alts))))
													(gen-test (list (car (car alts))) (cons (list 'lambda (map car binds) body) (map cdr binds)) rest)))
											(else
												# 1 procedure of the variables for all alternatives
												(list (list 'lambda (list k)
														(foldr (λ (alt rest) (gen-test (list (car alt)) (cons k (map (λ (x) (cdr (assq x (cadr alt)))) xs)) rest)) rest alts))
													(list 'lambda xs body))))))
								(list error "sx: no arm matches" v)
								(cdddr core))))
						(if (eq? (car scrut) 'var) arms (list (list 'lambda (list v) arms) (gen scrut)))))
				(else (error "sx: not a core" core))))

		# the strongly connected components of the graph ((NODE SUCCESSOR ...) ...) reached from ROOTS,
		# successors first (Tarjan); a state is (N INDEX LOW STACK OUT)
		(define (components graph roots)
			# LOW of V at most X
			(define (lower v x st)
				(apply (λ (n index low stack out) (list n index (put low v (min (get low v #f) x)) stack out)) st))
			(define (visit v st)
				(let ((st (fold
							(λ (st w)
								(cond
									((not (get (cadr st) w #f)) (let ((st (visit w st))) (lower v (get (caddr st) w #f) st)))
									((memq w (cadddr st)) (lower v (get (cadr st) w #f) st))
									(else st)))
							(apply (λ (n index low stack out) (list (+ n 1) (put index v n) (put low v n) (cons v stack) out)) st)
							(cdr (assq v graph)))))
					(apply
						(λ (n index low stack out)
							(if (= (get low v #f) (get index v #f))
								(let loop ((s stack) (c '()))
									(if (eq? (car s) v)
										(list n index low (cdr s) (cons (cons v c) out))
										(loop (cdr s) (cons (car s) c))))
								st))
						st)))
			(reverse
				(list-ref
					(fold (λ (st v) (if (get (cadr st) v #f) st (visit v st))) (list 0 empty empty '() '()) roots)
					4)))

		(define (callees core)
			(append (if (memq (car core) '(call fn)) (list (cadr core)) '()) (append-map callees (sub-cores core))))

		# a macro whose expansion defines NAME and the functions MINE of P, compiling 1 component of the call
		# graph at a time into a definition of macro NAME again: its expression is the component's code, in
		# which the functions DONE ((FUNCTION . PROCEDURE) ...) are values, the next stage taking the result
		(define (sx-stage name p fns mine components done)
			(λ (form free)
				(cons
					(if (null? components)
						(list '_define (cons name mine) (list 'quote (cons p (map (λ (f) (cdr (assq f done))) mine))))
						(lets ((c (car components))
								(fn (λ (g) (if (memq g c) g (cdr (assq g done)))))
								(code (list 'rlambda c
									(map (λ (g) (let ((f (find (λ (f) (eq? (sx-fn-name f) g)) fns))) (list 'lambda (map car (sx-fn-params f)) (gen-core (sx-fn-body f) 0 fn)))) c)
									(foldr (λ (g acc) (list cons g acc)) ''() c))))
							(list '__repl_begin
								(list 'quote
									(list
										(list '_define-macro name
											(list (λ (procs) (sx-stage name p fns mine (cdr components) (append (zip cons c procs) done))) code))
										(list name))))))
					free)))

		# the macro of define-sx at load: the stages over the functions the program reaches, or 1 expanding to
		# a call of error with the refusal
		(define (sx-code name deps forms)
			(let* ((p (sx-check deps forms))
					(fns (if (sx-refused? p) '() (append (append-map sx-program-fns (sx-program-deps p)) (sx-program-fns p))))
					(r (if (sx-refused? p)
						p
						(call/cc
							(λ (no)
								(check-name no "a program" name)
								(if (memq name (map sx-fn-name fns)) (refuse no 'duplicate "the program is named as a function" name))
								#f)))))
				(if r
					(λ (form free) (cons (list error "SX refused:" (list 'quote (cdr r))) free))
					(let ((graph (map (λ (f) (cons (sx-fn-name f) (callees (sx-fn-body f)))) fns))
							(mine (map sx-fn-name (sx-program-fns p))))
						(sx-stage name p fns mine (components graph mine) '())))))

		(define (expand-sx form)
			(call/cc
				(λ (no)
					(if (not (and (list? form) (>= (length form) 3) (symbol? (cadr form)) (list? (caddr form)) (all symbol? (caddr form))))
						(refuse no 'syntax "define-sx takes NAME (DEP ...) FORM ..." form))
					(lets ((name (cadr form)) (deps (caddr form)) (forms (parse-forms no (cdddr form))))
						(if (find (λ (f) (and (eq? (car f) 'sfn) (eq? (cadr f) name))) forms)
							(refuse no 'duplicate "the program is named as 1 of its functions" name))
						(if (memq name deps) (refuse no 'duplicate "the program is named as 1 of its deps" name))
						# NAME is first the macro made by sx-code from the deps' values at load, then the program
						(list '__repl_begin
							(list 'quote
								(list
									(list '_define-macro name
										(list (list 'quote sx-code) (list 'quote name) (cons (list 'quote (λ xs xs)) deps) (list 'quote (cdddr form))))
									(list name))))))))

		(_define-macro define-sx
			(λ (form free)
				(let ((r (expand-sx form)))
					(cons (if (sx-refused? r) (list 'syntax-error "SX refused:" (cdr r)) r) free))))))
