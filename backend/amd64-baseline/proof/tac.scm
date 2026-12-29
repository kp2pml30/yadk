# Terms for proofs by induction over a list, and by the form of an op
(define-library (backend amd64-baseline proof tac)
	(import (owl toplevel) (only (backend object proof tac) at))
	(export by-list ih op-forms by-op)
	(begin
		# G -> sx_isList T M -> P M, from the congruence CG of P, BASE: G -> P sx_Nil, and STEP: P (sx_Cons x l) in the context
		# ((G /\ x ec. T) /\ sx_isList T l) /\ the hypothesis at l
		(define (by-list cg base step)
			`(syl6 (!! sx_abE v w ,cg) (!! rec_listIndG x l (sylc (!! sx_abI v w ,cg) (La1i sx_Nil_set) ,base)
				(exp (exp (exp (sylc (!! sx_abI v w ,cg) (Lsyl sx_indSet (sylc sx_isList_Cons (Lsyl sx_elOf ,(at 3 1)) ,(at 3 2))) ,step)))))))
		# the hypothesis, K layers over G
		(define (ih cg k) `(Lsyl (!! sx_abE v w ,cg) (Lsyl sx_elOf ,(at k 3))))
		# the ops in the order of their induction, with the numbers of their arguments
		(define op-forms '(("Const" 2) ("Addr" 1) ("Add" 3) ("Sub" 3) ("Eq" 2) ("Ltu" 2) ("Zext" 2) ("Trunc" 2) ("Shl" 3) ("Lshr" 2)
			("Mul" 3) ("Divu" 2) ("Remu" 2) ("And" 2) ("Or" 2) ("Xor" 2) ("ShlBy" 3) ("LshrBy" 3) ("AshrBy" 3) ("Ashr" 3) ("Lts" 3) ("Sext" 2) ("Divs" 3) ("Rems" 3) ("Word" 1) ("Code" 2) ("Load" 2) ("Store" 3) ("Forget" 2) ("Read" 3) ("Write" 3) ("Mmap" 1) ("FdRead" 3) ("FdWrite" 3) ("Ask" 5) ("List" 3)))
		# those that `ab_fits_op` refuses
		(define refused '("FdRead" "FdWrite"))
		# sx_isBOp F -> G -> P F, where IS says that a definition is G -> P F, CG is the congruence of that definition, which keeps
		# the terms small, and (CASE NAME TYPES) proves P for each form in the context (types of the arguments) /\ G, where TYPES
		# gives a /\ (b /\ c). FITS, if given, proves there that the op fits, so that CASE has no refused op
		(define (by-op cg is case . fits)
			(let* ((set-of (λ (n s) `(La1i ,(fold (λ (p _) `(ax_mp ws_setSet ,p)) s (iota 0 1 n)))))
					(form (λ (o)
						(let* ((name (car o)) (n (cadr o)) (ts (map (λ (k) (at (+ n 1) k)) (iota 1 1 (+ n 1))))
								(types (let nest ((ts ts)) (if (null? (cdr ts)) (car ts) `(iand ,(car ts) ,(nest (cdr ts))))))
								(case (λ (name types)
									(if (and (pair? fits) (member name refused))
										`(Lsyl abl_fitsNot (iand (La1i ,(string->symbol (string-append "abs_fop" name))) ,(car fits)))
										(case name types)))))
							`(ax_mp tru ,(fold (λ (p _) `(exp ,p)) `(sylc (!! sx_abI v w ,cg) ,(set-of n (string->symbol (string-append "sx_b" (string-append name "_set")))) (Lsyl (bi2i ,is) (exp ,(case name types))))
								(iota 0 1 n)))))))
				`(Lsyl (bi1i ,is) (Lsyl (!! sx_abE v w ,cg) (!! sx_isBOpInd a b c o4 o5 ,@(map form op-forms))))))))
