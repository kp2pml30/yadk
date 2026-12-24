# Unit tests of the MM0 layer: ya-lisp elab/unit.scm prints each failure and a summary

(import (mm0 error) (mm0 lex) (mm0 pieces) (mm0 env) (mm0 math) (mm0 print) (mm0 load) (mm0 mmb))

(define (bytes s) (list->bytevector (string->bytes s)))

(define prelude
	"delimiter $ ( ~ $ $ ) $;
strict provable sort wff; pure sort set; sort nat; sort cls;
term wi (a b: wff): wff; infixr wi: $->$ prec 25;
term wn (a: wff): wff; prefix wn: $~$ prec 41;
term wa (a b: wff): wff; infixl wa: $/\\$ prec 34;
term al {x: set} (p: wff x): wff; prefix al: $A.$ prec 41;
term eq (a b: nat): wff; infixl eq: $=$ prec 50;
term add (a b: nat): nat; infixl add: $+$ prec 60;
term suc (a: nat): nat;
term z: nat; prefix z: $0$ prec max;
term cv (x: set): cls; coercion cv: set > cls;
term el (a b: cls): wff; infixl el: $e.$ prec 50;
term tr (a: nat): wff; coercion tr: nat > wff;
term sb (a: nat) {x: set} (p: wff x): wff;
notation sb (a: nat) {x: set} (p: wff x): wff = ($[$: 41) a ($/$: 0) x ($]$: 0) p;
")

(define tricky "import \"a;b\";--;\";$\nsort s;-- it's; $\nterm t: s > s; axiom a: $;\n--;$;\n-- end;")

# (ENV . DECLS) or an mm0-error for prelude + text
(define (parse fs text)
	(lets ((r cache atoms (load-bytes fs empty-cache empty-atoms "unit.mm0" (bytes (string-append prelude text)))))
		r))

(define (concl r) (list-ref (last (cdr r) #f) 4))
(define (error-kind r) (and (mm0-error? r) (mm0-error-kind r)))

(define (tests fs)
	(define (formula f) (concl (parse fs (string-append "theorem t (p q r: wff) (a b: nat) {x: set} (s: cls): $ " f " $;"))))
	(define (printed f)
		(let ((r (parse fs (string-append "theorem t (p q r: wff) (a b: nat) {x: set} (s: cls): $ " f " $;"))))
			(print-expr (car r) (concl r))))
	(define (kind text) (error-kind (parse fs text)))
	(define (lexed s)
		(lets ((toks atoms (lex (bytes s) empty-atoms)))
			(map (lambda (t) (list (car t) (cadr t))) toks)))
	(list
		# lexer
		(list "lex" (lexed "sort a_1; --c\n$x$ 12 _ .")
			'((id sort) (id a_1) (sym 59) (math (15 . 16)) (num 12) (sym 95) (sym 46) (eof #f)))
		(list "lex tab" (car (last (lexed "a\tb") #f)) 'bad)
		(list "lex leading zero" (cadr (last (lexed "01") #f)) "number with a leading zero")
		(list "lex unclosed" (cadr (last (lexed "$ a") #f)) "unclosed math string")
		(list "colliding identifier hashes" (lexed "abcdefghij0123456789Aa abcdefghij0123456789BB abcdefghij0123456789Aa")
			'((id abcdefghij0123456789Aa) (id abcdefghij0123456789BB) (id abcdefghij0123456789Aa) (eof #f)))
		(list "lex comment at end" (lexed "a --x") '((id a) (eof #f)))
		(list "math tokens"
			(lets ((ts atoms (math-tokens (bytes "a*b(**{}) c") 0 11 (delims-add delims-empty '(40 42) '(41 42)) empty-atoms)))
				(map (lambda (t) (symbol->string (car t))) ts))
			'("a" "*" "b(" "*" "*" "{}" ")" "c"))
		# paths
		(list "normalize" (normalize-path "a/./b/../c//d") "a/c/d")
		(list "normalize up" (normalize-path "../x/../../y") "../../y")
		(list "resolve" (resolve-import "model/a/b.mm0" "../c/d.mm0") "model/c/d.mm0")
		# math
		(list "infixr" (formula "p -> q -> r") '(wi p (wi q r)))
		(list "infixl" (formula "p /\\ q /\\ r") '(wa (wa p q) r))
		(list "precedence" (formula "~ p /\\ q -> r") '(wi (wa (wn p) q) r))
		(list "prefix stops at a lower infix" (formula "A. x p -> q") (quote (wi (al x p) q)))
		(list "parens" (formula "(p -> q) -> r") '(wi (wi p q) r))
		(list "application" (formula "suc a + b = a") '(eq (add (suc a) b) a))
		(list "nullary notation" (formula "0 = suc 0") '(eq (z) (suc (z))))
		(list "coercion" (formula "x e. s") '(el (cv x) s))
		(list "coercion to provable" (formula "a") '(tr a))
		(list "general notation" (formula "[ a / x ] p -> q") '(wi (sb a x p) q))
		(list "infix after notation" (formula "[ a / x ] p /\\ q") (quote (wa (sb a x p) q)))
		# printer: minimal parentheses, no space after a left or before a right delimiter
		(list "print infixr" (printed "(p -> q) -> p -> q") "$ (p -> q) -> p -> q $")
		(list "print infixl" (printed "p /\\ (q /\\ r)") "$ p /\\ (q /\\ r) $")
		(list "print prefix" (printed "~ (p -> q)") "$ ~(p -> q) $")
		(list "print app" (printed "suc (suc a) = a") "$ suc (suc a) = a $")
		(list "print coercion" (printed "x e. s") "$ x e. s $")
		(list "print notation" (printed "[ a / x ] (p /\\ q)") "$ [ a / x ] (p /\\ q) $")
		# errors
		(list "ok" (mm0-error? (parse fs "")) #f)
		(list "bound argument" (kind "theorem t (a: set): $ A. a T $;") 'binder)
		(list "sort mismatch" (kind "theorem t (a: set) (b: nat): $ a = b $;") 'sort)
		(list "unknown token" (kind "theorem t: $ p $;") 'math)
		(list "missing argument" (kind "theorem t (p: wff): $ p -> $;") 'math)
		(list "needs parentheses" (kind "theorem t (a: nat): $ suc suc a = a $;") 'math)
		(list "duplicate term" (kind "term wn: wff;") 'duplicate)
		(list "theorem named like a term" (kind "axiom wn: $ 0 = 0 $;") 'duplicate)
		(list "precedence range" (kind "term o: wff; prefix o: $o$ prec 65535;") 'notation)
		(list "math not UTF-8"
			(error-kind (lets ((r c a (load-bytes fs empty-cache empty-atoms "u.mm0" (list->bytevector '(36 97 255 36))))) r))
			'lex)
		(list "same sort again" (error-kind (parse fs "pure sort set;")) #f)
		(list "sort with other modifiers" (kind "sort set;") 'duplicate)
		(list "assoc conflict" (kind "term o (a b: wff): wff; infixl o: $o$ prec 25;") 'notation)
		(list "token precedence" (kind "term o (a b: wff): wff; infixr o: $->$ prec 26;") 'notation)
		(list "token reused" (kind "term o (a b: wff): wff; infixr o: $->$ prec 25;") 'notation)
		(list "infix max" (kind "term o (a b: wff): wff; infixl o: $o$ prec max;") 'notation)
		(list "paren token" (kind "term o: wff; prefix o: $($ prec max;") 'notation)
		(list "coercion diamond" (kind "term c2 (x: set): wff; coercion c2: set > wff; term c3 (x: cls): nat; coercion c3: cls > nat;") 'coercion)
		(list "coercion cycle" (kind "term c4 (x: wff): nat; coercion c4: wff > nat;") 'coercion)
		(list "dummy outside def" (kind "term o (.x: set): wff;") 'binder)
		(list "strict bound" (kind "term o {p: wff}: wff;") 'binder)
		(list "pure target" (kind "term o: set;") 'binder)
		(list "hypothesis order" (kind "axiom h (p: wff) (h: $ p $) (q: wff): $ q $;") 'binder)
		(list "twice" (kind "axiom h (p p: wff): $ p $;") 'binder)
		(list "free dummy" (kind "free sort fs; def d (.v: fs): wff;") 'binder)
		(list "undeclared sort" (kind "term o: nope;") 'undeclared)
		(list "unknown notation term" (kind "prefix nope: $nope$ prec 1;") 'undeclared)
		(list "notation shape" (kind "notation wi (a: wff): wff = ($=>$: 1) a;") 'notation)
		(list "error position"
			(let ((e (parse fs "\n\nterm o: nope;")))
				(list (mm0-error-line e) (mm0-error-column e) (mm0-error-decl e)))
			'(18 9 o))
		# pieces: chunk borders and piece sizes at every byte of a file with ; in a comment, in math and in a string
		(list "pieces are the file, cut between statements"
			(all
				(λ (n)
					(lets ((bv (bytes tricky)) (k (bytevector-length bv)))
						(all
							(λ (at)
								(let ((ps (mm0-pieces (list (bytevector-copy bv 0 at) (bytevector-copy bv at k)) n k)))
									(and (equal? (bytevector->list (bytevector-concatenate ps)) (bytevector->list bv))
										(all (λ (p) (all (λ (t) (not (eq? (tok-kind t) 'bad))) (lets ((toks _ (lex p empty-atoms))) toks))) ps)
										(all (λ (p) (eq? (bytevector-u8-ref p (- (bytevector-length p) 1)) 59)) (cdr (reverse ps))))))
							(iota 0 1 (+ k 1)))))
				(iota 1 1 (+ 1 (string-length tricky))))
			#t)
		(list "pieces of 1 statement" (map bytevector-length (mm0-pieces (list (bytes tricky)) 1 1000)) '(13 14 25 18 8))
		(list "pieces of a file without a last statement" (map bytevector-length (mm0-pieces (list (bytes "a;b")) 1 9)) '(2 1))
		(list "pieces of an empty file" (map bytevector-length (mm0-pieces '() 1 9)) '(0))
		(list "a statement longer than a piece" (mm0-pieces (list (bytes "a;bcdefgh;i;")) 1 6) "a statement of more than 5 bytes")
		(list "a statement longer than a piece, unended" (mm0-pieces (list (bytes "a;bcd") (bytes "efgh")) 1 6) "a statement of more than 5 bytes")
		(list "load in pieces"
			(lets ((load (λ (ps) (lets ((r c a (load-pieces load-file fs empty-cache empty-atoms "u.mm0" ps))) r)))
					(bv (bytes (string-append prelude "theorem t (p: wff): $ p -> p $;"))))
				(equal? (cdr (load (mm0-pieces (list bv) 1 1000))) (cdr (load (list bv)))))
			#t)
		(list "error position in a later piece"
			(lets ((text (string-append prelude "\n\nsort s; term o: nope;"))
					(e c a (load-pieces load-file fs empty-cache empty-atoms "u.mm0" (mm0-pieces (list (bytes text)) 1 1000))) (f (parse fs "\n\nsort s; term o: nope;")))
				(equal? (format-error e) (string-append "u.mm0" (list->string (drop (string->list (format-error f)) 8)))))
			#t)
		(list "error format"
			(format-error (make-mm0-error 'math "f.mm0" 3 7 'thm "unknown token p"))
			"f.mm0:3:7: error[math] in thm: unknown token p")
		# MMB name table: 1 sort, 0 terms, 0 theorems
		(list "mmb names"
			(mmb-names
				(list->bytevector
					(append
						(string->bytes "MM0B") '(1 1 0 0) '(0 0 0 0) '(0 0 0 0) '(0 0 0 0 0 0 0 0) '(0 0 0 0) '(0 0 0 0)
						'(48 0 0 0 0 0 0 0) '(0 0 0 0 0 0 0 0)
						'(1 0 0 0 0 0 0 0) (string->bytes "Name") '(0 0 0 0) '(72 0 0 0 0 0 0 0)
						'(0 0 0 0 0 0 0 0) '(88 0 0 0 0 0 0 0) (string->bytes "wff") '(0))))
			'((wff) () ()))
		(list "mmb garbage" (mmb-names (bytes "nope")) "not an MMB file")))

(define (main sys)
	(let loop ((ts (tests (sys-fs sys))) (failed 0) (n 0))
		(if (null? ts)
			(begin
				(write-stdout sys (string-append "unit: " (show n) " tests, " (show failed) " failed\n"))
				(if (= failed 0) 0 1))
			(let* ((t (car ts)) (ok (equal? (cadr t) (caddr t))))
				(if (not ok)
					(write-stdout sys
						(string-append "FAIL " (car t) ": got " (list->string (render (cadr t) '()))
							", expected " (list->string (render (caddr t) '())) "\n")))
				(loop (cdr ts) (if ok failed (+ failed 1)) (+ n 1))))))
