# Structural equality of 2 trees as a function of the frontend's input, made from the constructors' numbers of fields

(define-library (frontend sx equal)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (model yair sx)
		(frontend sx ast))
	(export sx-fs-equal fs-equal fs-equal?)
	(begin
		(define-sx sx-fs-equal (sx-fs-ast)
			# only the field after the fields IS, as y
			(define-fn (eq-field (is (List Nat)) (y Nat)) Pat
				(match is ('Nil `(pArg ,y pAny pNil)) (('Cons _ r) `(pSkip ,(eq-field r y)))))
			# fields IS of trees 0 and 1 of tag t are equal, field i being 3 i + 3 and 3 i + 4, its result 3 i + 5; the last by
			# a tail call, so a list takes no stack
			(define-fn (eq-all (is (List Nat)) (t Nat) (q Nat)) Expr
				(match is
					('Nil '(eLit 2 (tNode 1 tNil) (eVar 2)))
					(('Cons i r)
						(let* ((is0 (nat-range i)) (m (nat-mul 3 i)) (x (nat-add m 3)) (y (nat-add m 4)) (z (nat-add m 5)) (call `(eCall ,q (Cons ,x (Cons ,y Nil)))))
							`(eLast 0 (pCon ,t ,(eq-field is0 x)) (eLast 1 (pCon ,t ,(eq-field is0 y))
								,(match r
									('Nil call)
									(('Cons _ _) `(eLet ,z ,call (eMatch ,z (pCon 1 pNil) ,(eq-all r t q) (eVar ,z)))))))))))
			# trees 0 and 1 of the same tag, which is not below t; NS the numbers of fields from tag t on
			(define-fn (eq-tags (ns (List Nat)) (t Nat) (q Nat)) Expr
				(match ns
					('Nil '(eLit 2 (tNode 1 tNil) (eVar 2)))
					(('Cons n r)
						(match n
							('Z (eq-tags r (nat-inc t) q))
							(_ `(eMatch 0 (pCon ,t pNil) ,(eq-all (nat-range n) t q) ,(eq-tags r (nat-inc t) q)))))))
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
