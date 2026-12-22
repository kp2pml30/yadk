# Proof files (ELABORATOR.md E11.3). A proof file is a ya-lisp program: declarations are forms that
# extend a file value F, which the file threads by name, and other top-level code is ordinary Lisp:
#   (define F (proof-file "x.mm0"))        the .mm0 it proves, relative to the proof file
#   (sort F wff strict provable)
#   (term F im ((p q wff)) wff)
#   (def F [pub|abstract|local] an ((a b wff)) wff #"~(a -> ~b)")
#   (axiom F ax_mp ((a b wff) (_ #"a -> b") (_ #"a")) #"b")
#   (theorem F [pub|local] a1i ((a b wff) (h #"b")) #"a -> b" '(ax_1 h))
#   (theorem F [pub|local] NAME BINDERS STATEMENT (proof (h1 #"a" TERM) ... TERM))
#                                          a proof in stated steps, data (core steps)
#   (tactic F NAME PROCEDURE)              what (by NAME ...) in such a proof calls
#   (delimiter F #"( ~" #") ,")  (prefix F not #"~" 41)  (infixl F an #"/\" 34)  (infixr ...)
#   (coercion F name from to)  (set-option F extra-args PROCEDURE)  (set-option F fuel N)
#   (notation F cab ((bound x set) (ph (wff x))) class (#"{" max) x (#"|" 0) ph (#"}" 0))
#   (frozen F "lib.mmu" ["lib.mm0"])     the declarations of an MMU file, proofs as they are
#   (generate F PROCEDURE)               declarations as values, made from the environment so far; the
#                                          end of their list may be a procedure () that gives the rest so
#   (define main (proof-main F))           the program, of (core main)
# A binder group is (x ... SORT), (x ... (SORT DEP ...)), (bound x ... SORT) or a hypothesis
# (NAME #"FORMULA"), _ for no name. Each form becomes the MM0 statement it stands for, parsed and
# checked by (mm0 parse) against the environment so far. A proof is a refine pre-expression or a
# tactic, a procedure from a state to a result (core tactic), or the form (proof ...) as it is.

(define-library (core file)
	(import (owl toplevel) (core tactic) (core form))
	(export
		proof-file unit import-unit sort term def axiom theorem delimiter prefix infixl infixr coercion notation set-option tactic frozen generate
		lisp-step
		refine by focus have get-goals traced tac-then tac-orelse tac-bind tac-return tac-fail)
	(begin
		# --The file value

		# decls, newest first: (KIND NAME VISIBILITY TEXT PROOF), TEXT the MM0 statement or ! and an
		# error; PROOF of a theorem is (PROOF . BINDER-FORMS)
		(define (proof-file mm0)
			(list->ff (list (cons 'mm0 mm0) (cons 'decls '()))))

		(define (add-decl f kind name vis text proof)
			(put f 'decls (cons (list kind name vis text proof) (get f 'decls '()))))

		(define (unit name) (put (proof-file #f) 'name name))

		(define (with-unit f g)
			(add-decl f 'unit (get g 'name #f) #f (reverse (get g 'decls '())) g))

		(define-syntax import-unit
			(syntax-rules ()
				((import-unit f g) (define f (with-unit f g)))))

		# an option holds from here on in the unit and in the units importing it, as an MM1 global
		(define-syntax set-option
			(syntax-rules ()
				((set-option f key value) (define f (add-decl f 'option #f 'key "" value)))))

		# in scope from here on in the unit and in the units importing it, as a declaration
		(define-syntax tactic
			(syntax-rules ()
				((tactic f name value) (define f (add-decl f 'tactic #f 'name "" value)))))

		# (proof ...) is taken by its name, whatever proof is bound to: it is data, never evaluated
		(define-syntax theorem
			(syntax-rules (pub local proof)
				((theorem f pub name binders stmt (proof . items))
					(define f (add-decl f 'theorem 'name 'pub (assert-text "theorem" 'name 'binders stmt) '((:steps . items) . binders))))
				((theorem f local name binders stmt (proof . items))
					(define f (add-decl f 'theorem 'name 'local (assert-text "theorem" 'name 'binders stmt) '((:steps . items) . binders))))
				((theorem f name binders stmt (proof . items))
					(define f (add-decl f 'theorem 'name 'local (assert-text "theorem" 'name 'binders stmt) '((:steps . items) . binders))))
				((theorem f pub name binders stmt value)
					(define f (add-decl f 'theorem 'name 'pub (assert-text "theorem" 'name 'binders stmt) (cons value 'binders))))
				((theorem f local name binders stmt value)
					(define f (add-decl f 'theorem 'name 'local (assert-text "theorem" 'name 'binders stmt) (cons value 'binders))))
				((theorem f name binders stmt value)
					(define f (add-decl f 'theorem 'name 'local (assert-text "theorem" 'name 'binders stmt) (cons value 'binders))))))

		(define-syntax axiom
			(syntax-rules ()
				((axiom f name binders stmt)
					(define f (add-decl f 'axiom 'name 'pub (assert-text "axiom" 'name 'binders stmt) #f)))))

		(define-syntax def
			(syntax-rules (pub abstract local)
				((def f pub name binders ret value) (define f (add-decl f 'def 'name 'pub (def-text 'name 'binders 'ret value) #f)))
				((def f abstract name binders ret value) (define f (add-decl f 'def 'name 'abstract (def-text 'name 'binders 'ret value) #f)))
				((def f local name binders ret value) (define f (add-decl f 'def 'name 'local (def-text 'name 'binders 'ret value) #f)))
				((def f name binders ret value) (define f (add-decl f 'def 'name 'pub (def-text 'name 'binders 'ret value) #f)))
				((def f name binders ret) (define f (add-decl f 'def 'name 'pub (def-text 'name 'binders 'ret #f) #f)))))

		(define-syntax term
			(syntax-rules ()
				((term f name binders ret)
					(define f (add-decl f 'term 'name 'pub (term-text 'name 'binders 'ret) #f)))))

		(define-syntax sort
			(syntax-rules ()
				((sort f name mod ...)
					(define f (add-decl f 'sort 'name 'pub (sort-text '(mod ... sort name)) #f)))))

		(define-syntax prefix
			(syntax-rules () ((prefix f name token prec) (define f (add-decl f 'prefix 'name 'pub (notation-text "prefix" 'name token 'prec) #f)))))
		(define-syntax infixl
			(syntax-rules () ((infixl f name token prec) (define f (add-decl f 'infixl 'name 'pub (notation-text "infixl" 'name token 'prec) #f)))))
		(define-syntax infixr
			(syntax-rules () ((infixr f name token prec) (define f (add-decl f 'infixr 'name 'pub (notation-text "infixr" 'name token 'prec) #f)))))
		(define-syntax coercion
			(syntax-rules ()
				((coercion f name from to)
					(define f (add-decl f 'coercion 'name 'pub (coercion-text 'name 'from 'to) #f)))))

		(define-syntax notation
			(syntax-rules ()
				((notation f name binders ret lit ...)
					(define f (add-decl f 'notation 'name 'pub (general-notation-text 'name 'binders 'ret '(lit ...)) #f)))))

		# the declarations of an MMU file, frozen: statements read, proofs kept as text; with a .mm0,
		# their public ones must be its declarations and its notations come along
		(define-syntax frozen
			(syntax-rules ()
				((frozen f mmu) (define f (add-decl f 'frozen mmu #f "" #f)))
				((frozen f mmu mm0) (define f (add-decl f 'frozen mmu mm0 "" #f)))))

		# MM1 Lisp a file runs between its declarations (ELABORATOR.md E12.4): TACTIC on a state with
		# no goals, its Lisp world the run's from here on
		(define-syntax lisp-step
			(syntax-rules ()
				((lisp-step f tactic) (define f (add-decl f 'lisp #f #f "" tactic)))))

		# declarations as values (ELABORATOR.md E6.1): (proc ENV PARAM) gets the environment so far and --param (or #false) and returns
		# a failure message (string) or ((VIS DECL PROOF) ...), DECL as (mm0 env) has it,
		# PROOF a refine pre-expression or a tactic for a theorem, #false for a def. Items are checked
		# (check-decl) and elaborated as if written at this place; nothing is printed and re-parsed
		(define-syntax generate
			(syntax-rules ()
				((generate f proc) (define f (add-decl f 'generate #f 'pub "" proc)))))

		(define-syntax delimiter
			(syntax-rules ()
				((delimiter f left right) (define f (add-decl f 'delimiter #f 'pub (delimiter-text left right) #f)))
				((delimiter f both) (define f (add-decl f 'delimiter #f 'pub (delimiter-text both #f) #f)))))))
