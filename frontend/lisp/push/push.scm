# The datums of a text to the blocks of the dialect, as `../source/text.mm0` and the steps of `../source/machine.mm0` say. Refused,
# though they are of the language: `values`, `call-with-values`, `apply`
#
# A body is written for the environment G and the continuation K, both names, with F as the next free name. A datum D may take the
# numbers of blocks from N on, `lps-size` of them, and does not use them all

(define-library (frontend lisp push push)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (frontend lisp push datum))
	(export lisp-push lps-globals lps-push lps-word)
	(begin
		(define-sx lisp-push (lisp-datum)
			# what the first name of a list stands for: a core form, nothing, or a name with # that is none
			(define-type LWord (or 'lwNone 'lwQuote 'lwIf 'lwLambda 'lwLetrec 'lwSeq 'lwBad))
			(define-fn (lps-word (d LDatum)) LWord
				(match d
					(('ldSym ('Cons c w))
						(if (nat-eq c 35)
							# quote if lambda letrec seq
							(if (sx-equal? w '(Cons 113 (Cons 117 (Cons 111 (Cons 116 (Cons 101 Nil)))))) 'lwQuote
								(if (sx-equal? w '(Cons 105 (Cons 102 Nil))) 'lwIf
									(if (sx-equal? w '(Cons 108 (Cons 97 (Cons 109 (Cons 98 (Cons 100 (Cons 97 Nil))))))) 'lwLambda
										(if (sx-equal? w '(Cons 108 (Cons 101 (Cons 116 (Cons 114 (Cons 101 (Cons 99 Nil))))))) 'lwLetrec
											(if (sx-equal? w '(Cons 115 (Cons 101 (Cons 113 Nil)))) 'lwSeq 'lwBad)))))
							'lwNone))
					(_ 'lwNone)))
			# `define`, a word only at the start of a form of the text
			(define-fn (lps-define? (d LDatum)) Bool
				(match d (('ldSym w) (sx-equal? w '(Cons 100 (Cons 101 (Cons 102 (Cons 105 (Cons 110 (Cons 101 Nil)))))))) (_ 'False)))
			(define-fn (lps-lambda? (d LDatum)) Bool (match d (('ldPair a _) (match (lps-word a) ('lwLambda 'True) (_ 'False))) (_ 'False)))

			# the names of the primitives, in the order of their numbers from 0 on
			(define-fn (lps-bytevector (l (List Nat))) (List Nat)
				`(Cons 98 (Cons 121 (Cons 116 (Cons 101 (Cons 118 (Cons 101 (Cons 99 (Cons 116 (Cons 111 (Cons 114 ,l)))))))))))
			(define-fn (lps-globals) (List (List Nat))
				`(Cons (Cons 99 (Cons 111 (Cons 110 (Cons 115 Nil)))) # cons
					(Cons (Cons 99 (Cons 97 (Cons 114 Nil))) # car
					(Cons (Cons 99 (Cons 100 (Cons 114 Nil))) # cdr
					(Cons (Cons 110 (Cons 117 (Cons 108 (Cons 108 (Cons 63 Nil))))) # null?
					(Cons (Cons 112 (Cons 97 (Cons 105 (Cons 114 (Cons 63 Nil))))) # pair?
					(Cons (Cons 101 (Cons 113 (Cons 63 Nil))) # eq?
					(Cons (Cons 43 Nil) (Cons (Cons 45 Nil) (Cons (Cons 42 Nil) # + - *
					(Cons (Cons 113 (Cons 117 (Cons 111 (Cons 116 (Cons 105 (Cons 101 (Cons 110 (Cons 116 Nil)))))))) # quotient
					(Cons (Cons 114 (Cons 101 (Cons 109 (Cons 97 (Cons 105 (Cons 110 (Cons 100 (Cons 101 (Cons 114 Nil))))))))) # remainder
					(Cons (Cons 61 Nil) (Cons (Cons 60 Nil) # = <
					(Cons (Cons 105 (Cons 110 (Cons 116 (Cons 101 (Cons 103 (Cons 101 (Cons 114 (Cons 63 Nil)))))))) # integer?
					(Cons (Cons 115 (Cons 121 (Cons 109 (Cons 98 (Cons 111 (Cons 108 (Cons 63 Nil))))))) # symbol?
					(Cons (Cons 98 (Cons 111 (Cons 111 (Cons 108 (Cons 101 (Cons 97 (Cons 110 (Cons 63 Nil)))))))) # boolean?
					# procedure?
					(Cons (Cons 112 (Cons 114 (Cons 111 (Cons 99 (Cons 101 (Cons 100 (Cons 117 (Cons 114 (Cons 101 (Cons 63 Nil))))))))))
					(Cons ,(lps-bytevector '(Cons 63 Nil)) # bytevector?
					# list->bytevector
					(Cons (Cons 108 (Cons 105 (Cons 115 (Cons 116 (Cons 45 (Cons 62 ,(lps-bytevector 'Nil)))))))
					# bytevector-length
					(Cons ,(lps-bytevector '(Cons 45 (Cons 108 (Cons 101 (Cons 110 (Cons 103 (Cons 116 (Cons 104 Nil))))))))
					# bytevector-u8-ref
					(Cons ,(lps-bytevector '(Cons 45 (Cons 117 (Cons 56 (Cons 45 (Cons 114 (Cons 101 (Cons 102 Nil))))))))
					(Cons (Cons 116 (Cons 121 (Cons 112 (Cons 101 (Cons 100 (Cons 63 Nil)))))) # typed?
					(Cons (Cons 116 (Cons 121 (Cons 112 (Cons 101 (Cons 100 Nil))))) # typed
					(Cons (Cons 116 (Cons 121 (Cons 112 (Cons 101 (Cons 45 (Cons 110 (Cons 97 (Cons 109 (Cons 101 Nil))))))))) # type-name
					(Cons (Cons 105 (Cons 110 (Cons 110 (Cons 101 (Cons 114 Nil))))) # inner
					(Cons (Cons 101 (Cons 114 (Cons 114 (Cons 111 (Cons 114 Nil))))) # error
					(Cons (Cons 60 (Cons 60 Nil)) (Cons (Cons 62 (Cons 62 Nil)) # << >>
					(Cons (Cons 98 (Cons 97 (Cons 110 (Cons 100 Nil)))) # band
					(Cons (Cons 98 (Cons 105 (Cons 111 (Cons 114 Nil)))) # bior
					(Cons (Cons 98 (Cons 120 (Cons 111 (Cons 114 Nil)))) # bxor
					# symbol->octets
					(Cons (Cons 115 (Cons 121 (Cons 109 (Cons 98 (Cons 111 (Cons 108 (Cons 45 (Cons 62 (Cons 111 (Cons 99 (Cons 116 (Cons 101 (Cons 116 (Cons 115 Nil))))))))))))))
					# octets->symbol
					(Cons (Cons 111 (Cons 99 (Cons 116 (Cons 101 (Cons 116 (Cons 115 (Cons 45 (Cons 62 (Cons 115 (Cons 121 (Cons 109 (Cons 98 (Cons 111 (Cons 108 Nil))))))))))))))
						Nil))))))))))))))))))))))))))))))))))

			# where a name is bound: the frames, the innermost one first
			(define-type LPlace (or 'lpNone ('lpAt Nat Nat)))
			(define-fn (lps-index (w (List Nat)) (l (List (List Nat))) (j Nat)) (Option Nat)
				(match l ('Nil 'None) (('Cons x r) (if (sx-equal? x w) `(Some ,j) (lps-index w r (nat-inc j))))))
			(define-fn (lps-place (w (List Nat)) (s (List (List (List Nat)))) (i Nat)) LPlace
				(match s
					('Nil 'lpNone)
					(('Cons l r) (match (lps-index w l 0) (('Some j) `(lpAt ,i ,j)) ('None (lps-place w r (nat-inc i)))))))
			# the number of the primitive with the name W; `eqv?` is `eq?`
			(define-fn (lps-global (w (List Nat))) (Option Nat)
				(if (sx-equal? w '(Cons 101 (Cons 113 (Cons 118 (Cons 63 Nil))))) '(Some 5) (lps-index w (lps-globals) 0)))
			# is W a name of the language, which no form of a text defines
			(define-fn (lps-taken? (w (List Nat))) Bool
				(match (lps-global w)
					(('Some _) 'True)
					('None
						(match
							(lps-index w
								'(Cons (Cons 118 (Cons 97 (Cons 108 (Cons 117 (Cons 101 (Cons 115 Nil)))))) # values
									# call-with-values
									(Cons (Cons 99 (Cons 97 (Cons 108 (Cons 108 (Cons 45 (Cons 119 (Cons 105 (Cons 116 (Cons 104 (Cons 45 (Cons 118
										(Cons 97 (Cons 108 (Cons 117 (Cons 101 (Cons 115 Nil))))))))))))))))
									(Cons (Cons 97 (Cons 112 (Cons 112 (Cons 108 (Cons 121 Nil))))) # apply
										Nil)))
								0)
							(('Some _) 'True) ('None 'False)))))

			# the names of the list D behind those of L, all different
			(define-fn (lps-names (d LDatum) (l (List (List Nat)))) (Option (List (List Nat)))
				(match d
					('ldNil `(Some ,l))
					(('ldPair ('ldSym w) r)
						(match (lps-word `(ldSym ,w))
							('lwNone (match (lps-index w l 0) ('None (lps-names r (list-append l `(Cons ,w Nil)))) (('Some _) 'None)))
							(_ 'None)))
					(_ 'None)))
			# parameters: `r` and `(x . r)` as the lists `(r)` and `(x r)` of what they name, and what a lambda with them takes
			(define-fn (lps-params (d LDatum)) LDatum
				(match d (('ldPair a r) `(ldPair ,a ,(lps-params r))) (('ldSym _) `(ldPair ,d ldNil)) (_ d)))
			(define-fn (lps-count (d LDatum)) LCount
				(match d
					(('ldPair _ r) (match (lps-count r) (('lCount b n) `(lCount ,b ,(nat-inc n)))))
					(('ldSym _) '(lCount True 0))
					(_ '(lCount False 0))))
			# the first of each element of the list D
			(define-fn (lps-firsts (d LDatum)) LDatum (match d (('ldPair ('ldPair x _) r) `(ldPair ,x ,(lps-firsts r))) (_ d)))
			# may a form define the name W behind forms that bound S, in a group that has bound L
			(define-fn (lps-new? (w (List Nat)) (s (List (List (List Nat)))) (l (List (List Nat)))) Bool
				(match (lps-word `(ldSym ,w))
					('lwNone
						(match (lps-place w `(Cons ,l ,s) 0) ('lpNone (if (lps-taken? w) 'False 'True)) (('lpAt _ _) 'False)))
					(_ 'False)))
			# the names of the lambdas that the forms D define before any other form, behind those of L
			(define-fn (lps-defined (d LDatum) (s (List (List (List Nat)))) (l (List (List Nat)))) (Option (List (List Nat)))
				(match d
					(('ldPair ('ldPair h ('ldPair ('ldSym w) ('ldPair e 'ldNil))) r)
						(if (bool-and (lps-define? h) (lps-lambda? e))
							(if (lps-new? w s l) (lps-defined r s (list-append l `(Cons ,w Nil))) 'None)
							`(Some ,l)))
					(_ `(Some ,l))))
			(define-fn (lps-size (d LDatum)) Nat (match d (('ldPair a r) (nat-add 2 (nat-add (lps-size a) (lps-size r)))) (_ 1)))

			# is the expression D 1 op, and which
			(define-fn (lps-simple? (d LDatum)) Bool
				(match d (('ldPair a _) (match (lps-word a) ('lwQuote 'True) (_ 'False))) (_ 'True)))
			(define-fn (lps-simple (d LDatum) (s (List (List (List Nat)))) (g Nat)) (Option LOp)
				(match d
					(('ldPair _ ('ldPair x 'ldNil)) `(Some (loConst (lvDatum ,x))))
					(('ldSym w)
						(match (lps-word d)
							('lwNone
								(match (lps-place w s 0)
									(('lpAt i j) `(Some (loVar ,g ,i ,j)))
									('lpNone (match (lps-global w) (('Some p) `(Some (loConst (lvPrim ,p)))) ('None 'None)))))
							(_ 'None)))
					(_ 'None)))

			# what a datum is read as: an expression; the operands behind those that have the names L; the lambdas of a `#letrec`; the
			# forms of a text, whose first ones belong to a group of lambdas with bound names or not
			(define-type LMode (or 'lmExpr ('lmRest (List Nat)) 'lmGroup ('lmForms Bool)))
			(define-type LCode (or 'lNone ('lCode LTerm (List LBlock)) ('lLams (List LLam) (List LBlock))))
			# what the list with the first element A is then
			(define-type LWay (or 'lyBad 'lyQuote 'lyIf 'lyLambda 'lyLetrec 'lySeq ('lyOperands (List Nat)) 'lyGroup ('lyNamed Bool) ('lyDefine Bool)))
			(define-fn (lps-way (m LMode) (a LDatum)) LWay
				(match m
					('lmExpr
						(match (lps-word a)
							('lwNone '(lyOperands Nil)) ('lwQuote 'lyQuote) ('lwIf 'lyIf) ('lwLambda 'lyLambda) ('lwLetrec 'lyLetrec) ('lwSeq 'lySeq)
							('lwBad 'lyBad)))
					(('lmRest l) `(lyOperands ,l))
					('lmGroup 'lyGroup)
					(('lmForms b)
						(match a
							(('ldPair h ('ldPair ('ldSym _) ('ldPair e 'ldNil)))
								(if (lps-define? h) (if (lps-lambda? e) `(lyNamed ,b) `(lyDefine ,b)) 'lyBad))
							(_ 'lyBad)))))

			# -- Codes of codes

			# the value of the op O gets the name F
			(define-fn (lps-let (f Nat) (o (Option LOp)) (c LCode)) LCode
				(match o (('Some x) (match c (('lCode t bs) `(lCode (ltLet ,f ,x ,t) ,bs)) (_ 'lNone))) ('None 'lNone)))
			# the names that L has in the block that goes on, with the value itself behind them
			(define-fn (lps-saved (l (List Nat)) (i Nat)) (List Nat)
				(match l ('Nil '(Cons 0 Nil)) (('Cons _ r) `(Cons ,i ,(lps-saved r (nat-inc i))))))
			# C, whose continuation is F, then block N, whose body is B, with the names L saved behind G and K
			(define-fn (lps-then (g Nat) (k Nat) (f Nat) (n Nat) (l (List Nat)) (c LCode) (b LCode)) LCode
				(match c
					(('lCode t bs)
						(match b
							(('lCode u cs)
								`(lCode (ltLet ,f (loFrame ,n (Cons ,g (Cons ,k ,l))) ,t) (Cons (lbRest ,n ,l ,u) ,(list-append bs cs))))
							(_ 'lNone)))
					(_ 'lNone)))
			# the value named X is `#f` or not, and F is free
			(define-fn (lps-branch (x Nat) (f Nat) (yes LCode) (no LCode)) LCode
				(match yes
					(('lCode t bs)
						(match no (('lCode u cs) `(lCode (ltLet ,f (loIsFalse ,x) (ltBranch ,f ,u ,t)) ,(list-append bs cs))) (_ 'lNone)))
					(_ 'lNone)))
			# block N with the body C is a lambda that takes P, before those of R
			(define-fn (lps-lam (p LCount) (n Nat) (c LCode) (r LCode)) LCode
				(match c
					(('lCode t bs)
						(match r (('lLams ls cs) `(lLams (Cons (lLam ,p ,n) ,ls) (Cons (lbBody ,n ,t) ,(list-append bs cs)))) (_ 'lNone)))
					(_ 'lNone)))
			# F is the environment G with the lambdas R, in which C is
			(define-fn (lps-group (g Nat) (f Nat) (r LCode) (c LCode)) LCode
				(match r
					(('lLams ls bs) (match c (('lCode t cs) `(lCode (ltLet ,f (loRec ,ls ,g) ,t) ,(list-append bs cs))) (_ 'lNone)))
					(_ 'lNone)))
			# the same lambda before those of the environment that R begins with
			(define-fn (lps-joined (p LCount) (n Nat) (c LCode) (r LCode)) LCode
				(match c
					(('lCode t bs)
						(match r
							(('lCode ('ltLet f ('loRec ls g) u) cs)
								`(lCode (ltLet ,f (loRec (Cons (lLam ,p ,n) ,ls) ,g) ,u) (Cons (lbBody ,n ,t) ,(list-append bs cs))))
							(_ 'lNone)))
					(_ 'lNone)))
			# F is the closure of the block N, which takes P and has the body B, in C
			(define-fn (lps-closure (g Nat) (f Nat) (n Nat) (p LCount) (b LCode) (c LCode)) LCode
				(match b
					(('lCode t bs)
						(match c
							(('lCode u cs) `(lCode (ltLet ,f (loClosure ,p ,n ,g) ,u) (Cons (lbBody ,n ,t) ,(list-append bs cs)))) (_ 'lNone)))
					(_ 'lNone)))
			(define-fn (lps-call (l (List Nat)) (k Nat)) LCode
				(match l (('Cons f r) `(lCode (ltApply ,f ,r ,k) Nil)) ('Nil 'lNone)))
			(define-fn (lps-return (f Nat) (o (Option LOp)) (k Nat)) LCode (lps-let f o `(lCode (ltReturn ,k ,f) Nil)))
			# the names behind a group that ends here, if B: its environment F, and what is free then
			(define-fn (lps-env (b Bool) (g Nat) (f Nat)) Nat (if b f g))
			(define-fn (lps-free (b Bool) (f Nat)) Nat (if b (nat-inc f) f))
			(define-fn (lps-end (b Bool) (g Nat) (f Nat) (c LCode)) LCode (if b (lps-group g f '(lLams Nil Nil) c) c))

			(define-fn (lps-code (m LMode) (d LDatum) (s (List (List (List Nat)))) (g Nat) (k Nat) (f Nat) (n Nat)) LCode
				(match d
					(('ldPair a r)
						(match (lps-way m a)
							(('lyOperands l)
								(if (lps-simple? a)
									(lps-let f (lps-simple a s g) (lps-code `(lmRest ,(list-append l `(Cons ,f Nil))) r s g k (nat-inc f) n))
									(lps-then g k f n l
										(lps-code 'lmExpr a s g f (nat-inc f) (nat-inc n))
										(lps-code `(lmRest ,(lps-saved l 3)) r s 1 2 (nat-add 3 (list-len l)) (nat-inc (nat-add n (lps-size a)))))))
							('lyIf
								(match r
									(('ldPair e ('ldPair b ('ldPair c 'ldNil)))
										(let* ((nb (nat-inc (nat-add n (lps-size e)))) (nc (nat-add nb (lps-size b))))
											(if (lps-simple? e)
												(let ((fb (nat-add 2 f)))
													(lps-let f (lps-simple e s g)
														(lps-branch f (nat-inc f) (lps-code 'lmExpr b s g k fb nb) (lps-code 'lmExpr c s g k fb nc))))
												(lps-then g k f n 'Nil
													(lps-code 'lmExpr e s g f (nat-inc f) (nat-inc n))
													(lps-branch 0 3 (lps-code 'lmExpr b s 1 2 4 nb) (lps-code 'lmExpr c s 1 2 4 nc))))))
									(_ 'lNone)))
							('lySeq
								(match r
									(('ldPair e ('ldPair b 'ldNil))
										(let ((ns (nat-inc (nat-add n (lps-size e)))))
											(if (lps-simple? e)
												(lps-let f (lps-simple e s g) (lps-code 'lmExpr b s g k (nat-inc f) ns))
												(lps-then g k f n 'Nil (lps-code 'lmExpr e s g f (nat-inc f) (nat-inc n)) (lps-code 'lmExpr b s 1 2 3 ns)))))
									(_ 'lNone)))
							('lyLambda
								(match r
									(('ldPair ps ('ldPair b 'ldNil))
										(match (lps-names (lps-params ps) 'Nil)
											(('Some l)
												(lps-closure g f n (lps-count ps) (lps-code 'lmExpr b `(Cons ,l ,s) 0 1 2 (nat-inc n))
													`(lCode (ltReturn ,k ,f) Nil)))
											('None 'lNone)))
									(_ 'lNone)))
							('lyLetrec
								(match r
									(('ldPair bs ('ldPair b 'ldNil))
										(match (lps-names (lps-firsts bs) 'Nil)
											(('Some l)
												(let ((t `(Cons ,l ,s)))
													(lps-group g f (lps-code 'lmGroup bs t 0 1 2 n)
														(lps-code 'lmExpr b t f k (nat-inc f) (nat-add n (lps-size bs))))))
											('None 'lNone)))
									(_ 'lNone)))
							('lyGroup
								(match a
									(('ldPair _ ('ldPair ('ldPair h ('ldPair ps ('ldPair b 'ldNil))) 'ldNil))
										(match (lps-word h)
											('lwLambda
												(match (lps-names (lps-params ps) 'Nil)
													(('Some l)
														(lps-lam (lps-count ps) n (lps-code 'lmExpr b `(Cons ,l ,s) 0 1 2 (nat-inc n))
															(lps-code 'lmGroup r s 0 1 2 (nat-inc (nat-add n (lps-size b))))))
													('None 'lNone)))
											(_ 'lNone)))
									(_ 'lNone)))
							# a lambda goes to those of the group, whose first one binds the names of all
							(('lyNamed in)
								(match a
									(('ldPair _ ('ldPair _ ('ldPair ('ldPair _ ('ldPair ps ('ldPair b 'ldNil))) _)))
										(match (if in `(Some ,s) (match (lps-defined d s 'Nil) (('Some l) `(Some (Cons ,l ,s))) ('None 'None)))
											(('Some t)
												(match (lps-names (lps-params ps) 'Nil)
													(('Some l)
														(lps-joined (lps-count ps) n (lps-code 'lmExpr b `(Cons ,l ,t) 0 1 2 (nat-inc n))
															(lps-code '(lmForms True) r t g k f (nat-inc (nat-add n (lps-size b))))))
													('None 'lNone)))
											('None 'lNone)))
									(_ 'lNone)))
							# the value goes to a lambda, block N, of the forms behind it
							(('lyDefine in)
								(match a
									(('ldPair _ ('ldPair ('ldSym w) ('ldPair e _)))
										(if (lps-new? w s 'Nil)
											(let* ((h (lps-env in g f)) (x (lps-free in f)) (v (nat-inc x)) (ne (nat-add 2 n)))
												(lps-end in g f
													(lps-closure h x n '(lCount False 1) (lps-code '(lmForms False) r `(Cons (Cons ,w Nil) ,s) 0 1 2 (nat-add ne (lps-size e)))
														(if (lps-simple? e) (lps-let v (lps-simple e s h) (lps-call `(Cons ,x (Cons ,v Nil)) k))
															(lps-then h k v (nat-inc n) `(Cons ,x Nil) (lps-code 'lmExpr e s h v (nat-inc v) ne)
																'(lCode (ltApply 3 (Cons 0 Nil) 2) Nil))))))
											'lNone))
									(_ 'lNone)))
							('lyQuote (lps-return f (lps-simple d s g) k))
							('lyBad 'lNone)))
					(_
						(match m
							('lmExpr (lps-return f (lps-simple d s g) k))
							(_
								(match d
									('ldNil
										(match m
											(('lmRest l) (lps-call l k))
											('lmGroup '(lLams Nil Nil))
											# main
											(('lmForms in)
												(lps-end in g f
													(lps-return (lps-free in f) (lps-simple '(ldSym (Cons 109 (Cons 97 (Cons 105 (Cons 110 Nil))))) s (lps-env in g f)) k)))
											('lmExpr 'lNone)))
									(_ 'lNone)))))))

			# a run starts at block 0, with the empty environment
			(define-fn (lps-push (d LDatum)) (Option (List LBlock))
				(match (lps-code '(lmForms False) d 'Nil 0 1 2 1) (('lCode t bs) `(Some (Cons (lbBody 0 ,t) ,bs))) (_ 'None))))))
