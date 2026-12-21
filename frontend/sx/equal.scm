# Structural equality of 2 trees as a function of the frontend's input, made from the constructors' numbers of fields

(define-library (frontend sx equal)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (model yair sx)
		(frontend sx ast))
	(export sx-fs-equal fs-equal fs-equal?)
	(begin
		(define-sx sx-fs-equal (sx-fs-ast)
			# fields IS as the variables B + 3 i
			(define-fn (eq-fields (is (List Nat)) (b Nat)) Pat
				(match is ('Nil 'pNil) (('Cons i r) `(pArg ,(nat-add b (nat-mul 3 i)) pAny ,(eq-fields r b)))))
			# fields IS are equal, field i being 3 i + 3 and 3 i + 4, its result 3 i + 5; the last by a tail call, so a list
			# takes no stack
			(define-fn (eq-all (is (List Nat)) (q Nat)) Expr
				(match is
					('Nil '(eLit 2 (tNode 1 tNil) (eVar 2)))
					(('Cons i r)
						(let* ((m (nat-mul 3 i)) (z (nat-add m 5)) (call `(eCall ,q (Cons ,(nat-add m 3) (Cons ,(nat-add m 4) Nil)))))
							(match r
								('Nil call)
								(('Cons _ _) `(eLet ,z ,call (eMatch ,z (pCon 1 pNil) ,(eq-all r q) (eVar ,z)))))))))
			# trees 0 and 1 of the same tag, which is not below t; NS the numbers of fields from tag t on
			(define-fn (eq-tags (ns (List Nat)) (t Nat) (q Nat)) Expr
				(match ns
					('Nil '(eLit 2 (tNode 1 tNil) (eVar 2)))
					(('Cons n r)
						(match n
							('Z (eq-tags r (nat-inc t) q))
							(_
								(let ((is (nat-range n)))
									`(eMatch 0 (pCon ,t ,(eq-fields is 3)) (eLast 1 (pCon ,t ,(eq-fields is 4)) ,(eq-all is q))
										,(eq-tags r (nat-inc t) q))))))))
			# function q
			(define-fn (fs-equal (ns (List Nat)) (q Nat)) Fun
				`(fun (Cons 0 (Cons 1 Nil)) (eSame 0 1 ,(eq-tags ns 0 q) (eLit 2 (tNode 0 tNil) (eVar 2)))))
			(define-fn (expr-equal? (e Expr)) Bool
				(match e
					((or ('eVar _) ('eCall _ _)) 'False)
					(('eEqual _ _) 'True)
					(('eCon _ _ _ a) (expr-equal? a))
					(('eLit _ _ a) (expr-equal? a))
					(('eLast _ _ a) (expr-equal? a))
					(('eLet _ a b) (bool-or (expr-equal? a) (expr-equal? b)))
					(('eMatch _ _ a b) (bool-or (expr-equal? a) (expr-equal? b)))
					(('eSame _ _ a b) (bool-or (expr-equal? a) (expr-equal? b)))))
			# some function takes structural equality
			(define-fn (fs-equal? (fs (List Fun))) Bool
				(match fs ('Nil 'False) (('Cons ('fun _ e) r) (if (expr-equal? e) 'True (fs-equal? r))))))))
