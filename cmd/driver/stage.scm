# The untrusted stage of `ya-prove sx` (sx.sh): runs an SX function on the values of an input file and
# writes what the proof is to say. A command (a runner library's `cmd`, see cmd) is
#   (sx-command (unit LIB ...) (prefix . "P") (program . PROGRAM) (fn . F) (code . CLOSURE)
#     (mode value | octets | octets-ok) (options . EVAL-OPTIONS) [(facts (PRED X ...) ...)])
# LIB is the export unit of PROGRAM, its .mm0 next to its source; P its export prefix. An input file
# has 1 datum per parameter of F: a numeral is a Nat, a symbol a constant constructor, (H X ...) a
# constructor; each must be a value of the parameter's type. Output by mode: value, the datum of the
# result, Nats as numerals; octets, the result a (List Nat) of octets, written as they are; octets-ok,
# the result ('ok L) with L as for octets. Fact number K is proved of parameter K's value IN, as
# theorem sx_cmd_tK: PRED X .. IN. (sx-stage sys COMMAND) with arguments IN DIR TREE [CONTROL]
# writes into DIR: claim.mm0 (those, and theorem sx_cmd_result: F IN.. = OUT, importing LIB's .mm0 of TREE, roots.sh;
# IN.. and OUT in pieces, the defs sx_cmd_oX of chunk.scm),
# proof.scm (the proof program that proves it by (bootstrap sx eval eval)), untrusted.out (the run's output),
# request (the MM0 name of F, then the mode). CONTROL is a negative control: out, the claim states
# another value than the run; result, the evaluator claims a wrong value with the honest proof, and
# the claim states it; differ, untrusted.out is not the run's; input, the run and the claim are on
# another first argument than IN's
(define-library (cmd driver stage)
	(import (owl toplevel) (ya sys) (cmd driver data) (only (cmd driver chunk) sx-cmd-cut sx-cmd-cut-call sx-cmd-defs sx-cmd-facts sx-cmd-wrong)
		(only (bootstrap sx lang sx) sx-mangle number->nat nat->number sx-program-deps sx-program-types sx-program-fns
			sx-type-name sx-type-params sx-type-shapes sx-fn-name sx-fn-params sx-fn-tvars sx-fn-fn-params))
	(export sx-stage sx-value-datum)
	(begin
		(define (field cmd k)
			(let ((x (assq k (cdr cmd)))) (if x (cdr x) (error "sx-command: no field" k))))

		(define (append-map f l) (foldr (λ (x acc) (append (f x) acc)) '() l))
		(define (map2 f a b) (if (null? a) '() (cons (f (car a) (car b)) (map2 f (cdr a) (cdr b)))))

		(define (fail . parts) (error (string-concatenate (cons "sx: " (map (λ (p) (if (string? p) p (str p))) parts)))))

		# --Values

		(define (nat? v) (or (eq? v 'Z) (and (pair? v) (memq (car v) '(B0 B1)) (= (length v) 2) (nat? (cadr v)) (not (equal? v '(B0 Z))))))

		# a datum of the input → a value, numerals expanded
		(define (datum-value d)
			(cond
				((and (integer? d) (>= d 0)) (number->nat d))
				((symbol? d) d)
				((and (pair? d) (list? d) (symbol? (car d)) (pair? (cdr d))) (cons (car d) (map datum-value (cdr d))))
				(else (fail "not a value: " d))))

		# a value → its datum, each Nat as a numeral
		(define (sx-value-datum v)
			(cond
				((nat? v) (nat->number v))
				((pair? v) (cons (car v) (map sx-value-datum (cdr v))))
				(else v)))

		(define (subst t s)
			(cond ((assq t s) => cdr) ((pair? t) (cons (car t) (map (λ (x) (subst x s)) (cdr t)))) (else t)))

		# v is a value of type t, the types of the program and its deps in types
		(define (typed? types v t)
			(lets ((name (if (pair? t) (car t) t)) (args (if (pair? t) (cdr t) '()))
					(ty (find (λ (x) (eq? (sx-type-name x) name)) types)))
				(and ty (= (length args) (length (sx-type-params ty)))
					(lets ((s (zip cons (sx-type-params ty) args))
							(head (if (pair? v) (car v) v)) (vs (if (pair? v) (cdr v) '()))
							(shape (find (λ (sh) (eq? (car sh) head)) (sx-type-shapes ty))))
						(and shape (= (length (cdr shape)) (length vs))
							(not (and (eq? name 'Nat) (equal? v '(B0 Z))))
							(all (λ (x) x) (map2 (λ (a at) (typed? types a (subst at s))) vs (cdr shape))))))))

		# --MM0 terms, as the evaluator reads and writes them

		(define (mm name) (symbol->string (sx-mangle name)))

		(define (term v)
			(if (pair? v)
				(cons (string->symbol (string-append "sx_" (mm (car v)))) (map term (cdr v)))
				(list (string->symbol (string-append "sx_" (mm v))))))

		# in linear time: the pieces are joined once
		(define (text e)
			(string-concatenate
				(reverse
					(let walk ((e e) (out '()))
						(cond
							((symbol? e) (cons (symbol->string e) out))
							((null? (cdr e)) (cons (symbol->string (car e)) out))
							(else
								(fold
									(λ (out x) (if (and (pair? x) (pair? (cdr x))) (cons ")" (walk x (cons " (" out))) (walk x (cons " " out))))
									(cons (symbol->string (car e)) out)
									(cdr e))))))))

		# another value: the last Nat in v plus 1
		(define (bump v)
			# (values V' CHANGED?)
			(define (walk v)
				(cond
					((nat? v) (values (number->nat (+ 1 (nat->number v))) #true))
					((pair? v)
						(let loop ((l (reverse (cdr v))) (r '()))
							(if (null? l)
								(values v #false)
								(lets ((x done (walk (car l))))
									(if done
										(values (cons (car v) (append (reverse (cdr l)) (cons x r))) #true)
										(loop (cdr l) (cons (car l) r)))))))
					(else (values v #false))))
			(lets ((r done (walk v)))
				(if done r (fail "no Nat to change in " r))))

		# --Output

		(define (octets v)
			(let loop ((v v) (out '()))
				(cond
					((eq? v 'Nil) (reverse out))
					((and (pair? v) (eq? (car v) 'Cons) (= (length v) 3) (nat? (cadr v)) (< (nat->number (cadr v)) 256))
						(loop (caddr v) (cons (nat->number (cadr v)) out)))
					(else (fail "not a list of octets")))))

		(define (output mode v)
			(case mode
				((value) (string->bytes (string-append (str (sx-value-datum v)) "\n")))
				((octets) (octets v))
				((octets-ok)
					(if (and (pair? v) (eq? (car v) 'ok) (= (length v) 2)) (octets (cadr v)) (fail "the result is not ('ok L): " (if (pair? v) (car v) v))))
				(else (fail "no mode " mode))))

		(define (sx-stage sys cmd)
			(lets ((args (cdr (command-line sys))) (fs (sys-fs sys))
					(in (car args)) (dir (cadr args)) (tree (caddr args)) (control (and (pair? (cdddr args)) (cadddr args)))
					(program (field cmd 'program)) (f (field cmd 'fn)) (lib (field cmd 'unit)) (mode (car (field cmd 'mode)))
					(fn (or (find (λ (x) (eq? (sx-fn-name x) f)) (sx-program-fns program)) (fail "no function " f)))
					(types (append-map sx-program-types (cons program (sx-program-deps program))))
					(src (or (read-file-string fs in) (fail "cannot read " in)))
					(ins (map datum-value (or (read-data src) (fail in ": not read as data"))))
					(name (string->symbol (string-append (field cmd 'prefix) (mm f)))))
				(if (not (and (null? (sx-fn-tvars fn)) (null? (sx-fn-fn-params fn)))) (fail f ": a type variable or function parameter"))
				(if (not (= (length ins) (length (sx-fn-params fn)))) (fail in ": " (length ins) " values for " (length (sx-fn-params fn)) " parameters of " f))
				(map2 (λ (v p) (if (not (typed? types v (cadr p))) (fail in ": not a value of " (cadr p) ": " (sx-value-datum v)))) ins (sx-fn-params fn))
				(lets ((ins (if (equal? control "input") (cons (bump (car ins)) (cdr ins)) ins))
						(v (apply (field cmd 'code) ins))
						(claimed (if (equal? control "out") (bump v) v))
						(call in-defs (sx-cmd-cut-call (cons name (map term ins))))
						(facts (let ((x (assq 'facts (cdr cmd)))) (if x (cdr x) '())))
						(top defs (sx-cmd-cut (term claimed) (length in-defs)))
						(rhs (if (equal? control "result") (sx-cmd-wrong top) top))
						(run (output mode v))
						(run (if (equal? control "differ") (let ((r (reverse run))) (reverse (cons (remainder (+ 1 (car r)) 256) (cdr r)))) run))
						(unit (string-concatenate (append (map (λ (p) (string-append "/" (symbol->string p))) lib) '(".mm0"))))
						(unit-path (string-append tree unit))
						(mutation (equal? control "result")))
					(define (put-file path data) (if (not (write-file fs (string-append dir "/" path) data)) (fail "cannot write " path)))
					(define (bytes . parts) (list->bytevector (string->bytes (string-concatenate parts))))
					(define (def-lines defs) (map (λ (d) (bytes "def " (symbol->string (car d)) ": class = $ " (text (cadr d)) " $;\n")) defs))
					# a bytevector a line: 1 holds at most 16 MB
					(put-file "claim.mm0"
						(append
							(list (bytes "import \"" tree "/bootstrap/sx/eval/lemmas.mm0\";\nimport \"" unit-path "\";\n"))
							(def-lines in-defs)
							(map (λ (g) (bytes "theorem " (symbol->string (car g)) ": $ " (text (cadr g)) " $;\n")) (sx-cmd-facts call facts))
							(def-lines defs)
							(list (bytes "theorem sx_cmd_result: $ " (text call) " = " (text rhs) " $;\n"))))
					(put-file "proof.scm"
						(string->bytes
							(string-append "(import (owl toplevel) (core file) (core main) (only (cmd driver chunk) sx-cmd-goals) "
								"(prefix (only (bootstrap sx eval lemmas) F) lemmas:) (prefix (only " (str lib) " F) top:))\n"
								"(define P (proof-file \"claim.mm0\"))\n"
								"(import-unit P lemmas:F)\n(import-unit P top:F)\n"
								# apart, so that the environment of the goals has them
								"(generate P (λ (env param) '" (str (sx-cmd-defs in-defs)) "))\n"
								# for cmd/sxc-elf.sh, which puts equations of parts of the run there
								"(define also '())\n"
								"(generate P (λ (env param) (sx-cmd-goals env '" (str call) " " (str (length in-defs)) " '" (str facts) " '" (str (field cmd 'options)) " " (if mutation "#true" "#false") " also)))\n"
								"(define main (proof-main P))\n")))
					(put-file "untrusted.out" run)
					(put-file "request" (string->bytes (string-append (symbol->string name) "\n" (symbol->string mode) "\n")))
					0)))))
