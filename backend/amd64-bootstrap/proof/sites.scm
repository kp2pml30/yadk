# The code sites of a program, for its proof only: each body that may run, its address in the code, and the types of the
# names in scope there, a code value with the types of its target's parameters
(define-library (backend amd64-bootstrap proof sites)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(backend amd64-bootstrap ins) (backend amd64-bootstrap select) (backend amd64-bootstrap image))
	(export sx-ab-sites)
	(begin
		(define-sx sx-ab-sites (sx-ab-image)
			(define-type TBind (or ('tbind Nat BTy)))
			(define-type Site (or ('site BTerm Nat (List TBind))))
			(define-fn (ab-tparams (ts (List BTy)) (i Nat)) (List TBind)
				(match ts ('Nil 'Nil) (('Cons t r) `(Cons (tbind ,i ,t) ,(ab-tparams r (nat-inc i))))))
			(define-fn (ab-tlook (e (List TBind)) (y Nat)) BTy
				(match e ('Nil '(bBv 0)) (('Cons ('tbind x t) r) (if (nat-eq x y) t (ab-tlook r y)))))
			(define-fn (ab-has (e (List TBind)) (y Nat)) Bool
				(match e ('Nil 'False) (('Cons ('tbind x _) r) (if (nat-eq x y) 'True (ab-has r y)))))
			(define-fn (ab-bparams (bs (List BBlock)) (l Nat)) (List BTy)
				(match (list-nth-or bs l '(bBlock Nil (bExit 0))) (('bBlock y _) y)))
			# the type of a let's value; an op that names no width keeps that of its operand
			(define-fn (ab-lty (bs (List BBlock)) (f BOp) (e (List TBind))) BTy
				(match f
					((or ('bConst n _) ('bAdd n _ _) ('bSub n _ _) ('bZext n _) ('bTrunc n _) ('bShl n _ _) ('bMul n _ _)
						('bShlBy n _ _) ('bLshrBy n _ _) ('bAshrBy n _ _) ('bAshr n _ _) ('bSext n _) ('bDivs n _ _) ('bRems n _ _)) `(bBv ,n))
					((or ('bEq _ _) ('bLtu _ _) ('bLts _ _ _)) '(bBv 1))
					((or ('bLshr _ y) ('bDivu y _) ('bRemu y _) ('bAnd y _) ('bOr y _) ('bXor y _)) (ab-tlook e y))
					(('bLoad _ k) `(bBv ,(nat-mul 8 k)))
					((or ('bWord _) ('bRead _ _ _) ('bWrite _ _ _) ('bFdRead _ _ _) ('bFdWrite _ _ _) ('bMmap _) ('bAsk _ _ _ _ _) ('bList _ _ _))
						'(bBv 64))
					(('bAddr l) `(bCodeOf ,(ab-bparams bs l)))
					(('bCode s _) `(bCodeOf ,s))
					((or ('bStore _ _ _) ('bForget _ _)) '(bBv 0))))
			(define-fn (ab-len (is (List Ins))) Nat (list-len (ab-puts is 'noLabel 'Nil)))
			# the octets of T's 1st op, branch or end
			(define-fn (ab-first-len (t BTerm)) Nat
				(match t
					(('bLet x f _) (ab-len (ab-op x f)))
					(('bDo g _) (ab-len (ab-op 0 g)))
					(('bBranch c _ _) (ab-len (ab-branch c 0)))
					(_ (ab-len (ab-end t)))))
			# the sites of T at address Q with the names E
			(define-fn (ab-sites (bs (List BBlock)) (t BTerm) (q Nat) (e (List TBind))) (List Site)
				(match t
					(('bLet x f k) `(Cons (site ,t ,q ,e) ,(ab-sites bs k (nat-add q (ab-len (ab-op x f))) `(Cons (tbind ,x ,(ab-lty bs f e)) ,e))))
					(('bDo g m) `(Cons (site ,t ,q ,e) ,(ab-sites bs m (nat-add q (ab-len (ab-op 0 g))) e)))
					(('bBranch c u v)
						`(Cons (site ,t ,q ,e)
							,(list-append (ab-sites bs u (nat-add q 14) e) (ab-sites bs v (nat-add (nat-add q 14) (list-len (ab-code u 'noLabel))) e))))
					(_ `(Cons (site ,t ,q ,e) Nil))))
			# the sites of the blocks BS0 from address Q on
			(define-fn (ab-all-sites (bs0 (List BBlock)) (bs (List BBlock)) (q Nat)) (List Site)
				(match bs
					('Nil 'Nil)
					(('Cons ('bBlock y t) r)
						(list-append (ab-sites bs0 t q (ab-tparams y 1)) (ab-all-sites bs0 r (nat-add q (list-len (ab-code t 'noLabel)))))))))))
