# The datums of a text to the blocks of the dialect, as `../source/text.mm0` and the steps of `../source/machine.mm0` say. Refused,
# though they are ya-lisp: rest parameters, record types, `values`, `call/cc`, `call-with-values`, `apply`
#
# A body is written for the environment G and the continuation K, both names, with F as the next free name. A datum D may take the
# numbers of blocks from N on, `lps-size` of them, and does not use them all

(define-library (frontend lisp push push)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (frontend lisp push datum)
		(frontend lisp push read))
	(export lisp-push lps-globals lps-push lps-text lps-word)
	(begin
		(define-sx lisp-push (lisp-read)
			# what the first name of a list stands for
			(define-type LWord (or 'lwNone 'lwQuote 'lwIf 'lwLambda 'lwLetrec 'lwDefine 'lwRecord))
			(define-fn (lps-word (d LDatum)) LWord
				(match d
					(('ldSym w)
						# quote if lambda letrec define define-record-type
						(if (sx-equal? w '(Cons 113 (Cons 117 (Cons 111 (Cons 116 (Cons 101 Nil)))))) 'lwQuote
							(if (sx-equal? w '(Cons 105 (Cons 102 Nil))) 'lwIf
								(if (sx-equal? w '(Cons 108 (Cons 97 (Cons 109 (Cons 98 (Cons 100 (Cons 97 Nil))))))) 'lwLambda
									(if (sx-equal? w '(Cons 108 (Cons 101 (Cons 116 (Cons 114 (Cons 101 (Cons 99 Nil))))))) 'lwLetrec
										(if (sx-equal? w '(Cons 100 (Cons 101 (Cons 102 (Cons 105 (Cons 110 (Cons 101 Nil))))))) 'lwDefine
											(if (sx-equal? w '(Cons 100 (Cons 101 (Cons 102 (Cons 105 (Cons 110 (Cons 101 (Cons 45 (Cons 114 (Cons 101
												(Cons 99 (Cons 111 (Cons 114 (Cons 100 (Cons 45 (Cons 116 (Cons 121 (Cons 112 (Cons 101
													Nil))))))))))))))))))) 'lwRecord 'lwNone)))))))
					(_ 'lwNone)))
			# the names of the primitives, in the order of their numbers from 0 on
			(define-fn (lps-globals) (List (Option (List Nat)))
				'(Cons (Some (Cons 99 (Cons 111 (Cons 110 (Cons 115 Nil))))) # cons
					(Cons (Some (Cons 99 (Cons 97 (Cons 114 Nil)))) # car
					(Cons (Some (Cons 99 (Cons 100 (Cons 114 Nil)))) # cdr
					(Cons (Some (Cons 110 (Cons 117 (Cons 108 (Cons 108 (Cons 63 Nil)))))) # null?
					(Cons (Some (Cons 112 (Cons 97 (Cons 105 (Cons 114 (Cons 63 Nil)))))) # pair?
					(Cons (Some (Cons 101 (Cons 113 (Cons 63 Nil)))) # eq?
					(Cons (Some (Cons 101 (Cons 113 (Cons 118 (Cons 63 Nil))))) # eqv?
					(Cons (Some (Cons 43 Nil)) (Cons (Some (Cons 45 Nil)) (Cons (Some (Cons 42 Nil)) # + - *
					(Cons (Some (Cons 113 (Cons 117 (Cons 111 (Cons 116 (Cons 105 (Cons 101 (Cons 110 (Cons 116 Nil))))))))) # quotient
					(Cons (Some (Cons 114 (Cons 101 (Cons 109 (Cons 97 (Cons 105 (Cons 110 (Cons 100 (Cons 101 (Cons 114 Nil)))))))))) # remainder
					(Cons (Some (Cons 61 Nil)) (Cons (Some (Cons 60 Nil)) # = <
					(Cons (Some (Cons 105 (Cons 110 (Cons 116 (Cons 101 (Cons 103 (Cons 101 (Cons 114 (Cons 63 Nil))))))))) # integer?
					(Cons (Some (Cons 115 (Cons 121 (Cons 109 (Cons 98 (Cons 111 (Cons 108 (Cons 63 Nil)))))))) # symbol?
					(Cons (Some (Cons 98 (Cons 111 (Cons 111 (Cons 108 (Cons 101 (Cons 97 (Cons 110 (Cons 63 Nil))))))))) # boolean?
					# procedure?
					(Cons (Some (Cons 112 (Cons 114 (Cons 111 (Cons 99 (Cons 101 (Cons 100 (Cons 117 (Cons 114 (Cons 101 (Cons 63 Nil)))))))))))
					(Cons (Some (Cons 101 (Cons 114 (Cons 114 (Cons 111 (Cons 114 Nil)))))) # error
					(Cons (Some (Cons 101 (Cons 120 (Cons 105 (Cons 116 Nil))))) # exit
					# write-stdout
					(Cons (Some (Cons 119 (Cons 114 (Cons 105 (Cons 116 (Cons 101 (Cons 45 (Cons 115 (Cons 116 (Cons 100 (Cons 111 (Cons 117
						(Cons 116 Nil)))))))))))))
					# read-stdin
					(Cons (Some (Cons 114 (Cons 101 (Cons 97 (Cons 100 (Cons 45 (Cons 115 (Cons 116 (Cons 100 (Cons 105 (Cons 110 Nil)))))))))))
						Nil)))))))))))))))))))))))

			# where a name is bound: the frames, the innermost one first; `None` is a value without a name
			(define-type LPlace (or 'lpNone ('lpAt Nat Nat)))
			(define-fn (lps-index (w (List Nat)) (l (List (Option (List Nat)))) (j Nat)) (Option Nat)
				(match l ('Nil 'None) (('Cons x r) (if (sx-equal? x `(Some ,w)) `(Some ,j) (lps-index w r (nat-inc j))))))
			(define-fn (lps-place (w (List Nat)) (s (List (List (Option (List Nat))))) (i Nat)) LPlace
				(match s
					('Nil 'lpNone)
					(('Cons l r) (match (lps-index w l 0) (('Some j) `(lpAt ,i ,j)) ('None (lps-place w r (nat-inc i)))))))
			# the names of the list D behind those of L, all different
			(define-fn (lps-names (d LDatum) (l (List (Option (List Nat))))) (Option (List (Option (List Nat))))
				(match d
					('ldNil `(Some ,l))
					(('ldPair ('ldSym w) r)
						(match (lps-word `(ldSym ,w))
							('lwNone (match (lps-index w l 0) ('None (lps-names r (list-append l `(Cons (Some ,w) Nil)))) (('Some _) 'None)))
							(_ 'None)))
					(_ 'None)))
			# the first of each element of the list D
			(define-fn (lps-firsts (d LDatum)) LDatum (match d (('ldPair ('ldPair x _) r) `(ldPair ,x ,(lps-firsts r))) (_ d)))
			(define-fn (lps-size (d LDatum)) Nat (match d (('ldPair a r) (nat-add 2 (nat-add (lps-size a) (lps-size r)))) (_ 1)))

			# is the expression D 1 op, and which
			(define-fn (lps-simple? (d LDatum)) Bool
				(match d (('ldPair a _) (match (lps-word a) ('lwQuote 'True) (_ 'False))) (_ 'True)))
			(define-fn (lps-simple (d LDatum) (s (List (List (Option (List Nat))))) (g Nat)) (Option LOp)
				(match d
					(('ldPair _ ('ldPair x 'ldNil)) `(Some (loConst (lvDatum ,x))))
					(('ldPair _ _) 'None)
					(('ldSym w)
						(match (lps-word d)
							('lwNone
								(match (lps-place w s 0)
									(('lpAt i j) `(Some (loVar ,g ,i ,j)))
									('lpNone (match (lps-index w (lps-globals) 0) (('Some p) `(Some (loConst (lvPrim ,p)))) ('None 'None)))))
							(_ 'None)))
					(_ `(Some (loConst (lvDatum ,d))))))

			# what a datum is read as: an expression; the operands behind those that have the names L; the lambdas of a `letrec`; the
			# forms of a program
			(define-type LMode (or 'lmExpr ('lmRest (List Nat)) 'lmGroup 'lmForms))
			(define-type LCode (or 'lNone ('lCode LTerm (List LBlock)) ('lLams (List LLam) (List LBlock))))
			# what the list with the first element A is then
			(define-type LWay (or 'lyBad 'lyIf 'lyLambda 'lyLetrec ('lyOperands (List Nat)) 'lyGroup 'lyNamed 'lyDefine 'lyRun))
			(define-fn (lps-way (m LMode) (a LDatum)) LWay
				(match m
					('lmExpr
						(match (lps-word a)
							('lwNone '(lyOperands Nil)) ('lwIf 'lyIf) ('lwLambda 'lyLambda) ('lwLetrec 'lyLetrec) (_ 'lyBad)))
					(('lmRest l) `(lyOperands ,l))
					('lmGroup 'lyGroup)
					('lmForms
						(match a
							(('ldPair h ('ldPair _ ('ldPair ('ldPair l _) _)))
								(match (lps-word h) ('lwDefine (match (lps-word l) ('lwLambda 'lyNamed) (_ 'lyDefine))) (_ 'lyRun)))
							(('ldPair h _) (match (lps-word h) ('lwDefine 'lyDefine) (_ 'lyRun)))
							(_ 'lyRun)))))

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
			# block N with the body C is a lambda of P parameters, before those of R
			(define-fn (lps-lam (p Nat) (n Nat) (c LCode) (r LCode)) LCode
				(match c
					(('lCode t bs)
						(match r (('lLams ls cs) `(lLams (Cons (lLam ,p ,n) ,ls) (Cons (lbBody ,n ,t) ,(list-append bs cs)))) (_ 'lNone)))
					(_ 'lNone)))
			# F is the environment G with the lambdas R, in which C is
			(define-fn (lps-group (g Nat) (f Nat) (r LCode) (c LCode)) LCode
				(match r
					(('lLams ls bs) (match c (('lCode t cs) `(lCode (ltLet ,f (loRec ,ls ,g) ,t) ,(list-append bs cs))) (_ 'lNone)))
					(_ 'lNone)))
			# F is the closure of the block N, of P parameters and with the body B, in C
			(define-fn (lps-closure (g Nat) (f Nat) (n Nat) (p Nat) (b LCode) (c LCode)) LCode
				(match b
					(('lCode t bs)
						(match c
							(('lCode u cs) `(lCode (ltLet ,f (loClosure ,p ,n ,g) ,u) (Cons (lbBody ,n ,t) ,(list-append bs cs)))) (_ 'lNone)))
					(_ 'lNone)))
			(define-fn (lps-call (l (List Nat)) (k Nat)) LCode
				(match l (('Cons f r) `(lCode (ltApply ,f ,r ,k) Nil)) ('Nil 'lNone)))
			# `(exit sys (main sys))`; `sys` is the only name of the outermost frame, `main` is #x6d #x61 #x69 #x6e, `exit` is 19
			(define-fn (lps-exit (s (List (List (Option (List Nat))))) (g Nat) (k Nat) (f Nat) (n Nat)) LCode
				(match (lps-place '(Cons 109 (Cons 97 (Cons 105 (Cons 110 Nil)))) s 0)
					(('lpAt i j)
						(let* ((x (nat-inc f)) (c (nat-inc x)) (m (nat-inc c)) (y (nat-inc m)) (o `(Some (loVar ,g ,(nat-pred (list-len s)) 0))))
							(lps-let f '(Some (loConst (lvPrim 19)))
								(lps-let x o
									(lps-then g k c n `(Cons ,f (Cons ,x Nil))
										(lps-let m `(Some (loVar ,g ,i ,j)) (lps-let y o `(lCode (ltApply ,m (Cons ,y Nil) ,c) Nil)))
										'(lCode (ltApply 3 (Cons 4 (Cons 0 Nil)) 2) Nil))))))
					('lpNone 'lNone)))

			(define-fn (lps-code (m LMode) (d LDatum) (s (List (List (Option (List Nat))))) (g Nat) (k Nat) (f Nat) (n Nat)) LCode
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
							('lyLambda
								(match r
									(('ldPair ps ('ldPair b 'ldNil))
										(match (lps-names ps 'Nil)
											(('Some l)
												(lps-closure g f n (list-len l) (lps-code 'lmExpr b `(Cons ,l ,s) 0 1 2 (nat-inc n))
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
												(match (lps-names ps 'Nil)
													(('Some l)
														(lps-lam (list-len l) n (lps-code 'lmExpr b `(Cons ,l ,s) 0 1 2 (nat-inc n))
															(lps-code 'lmGroup r s 0 1 2 (nat-inc (nat-add n (lps-size b))))))
													('None 'lNone)))
											(_ 'lNone)))
									(_ 'lNone)))
							# a form gives its value to a lambda, block N, of the forms behind it
							('lyNamed
								(match a
									(('ldPair _ ('ldPair x ('ldPair ('ldPair _ ('ldPair ps ('ldPair b 'ldNil))) 'ldNil)))
										(match (lps-names `(ldPair ,x ldNil) 'Nil)
											(('Some l)
												(match (lps-names ps 'Nil)
													(('Some qs)
														(let* ((u `(Cons ,l ,s)) (h (nat-inc f)) (w (nat-inc h)) (nl (nat-add 2 n)))
															(lps-closure g f n 1 (lps-code 'lmForms r u 0 1 2 (nat-add nl (lps-size b)))
																(lps-group g h
																	(lps-lam (list-len qs) (nat-inc n) (lps-code 'lmExpr b `(Cons ,qs ,u) 0 1 2 nl) '(lLams Nil Nil))
																	(lps-let w `(Some (loVar ,h 0 0)) (lps-call `(Cons ,f (Cons ,w Nil)) k))))))
													('None 'lNone)))
											('None 'lNone)))
									(_ 'lNone)))
							('lyDefine
								(match a
									(('ldPair _ ('ldPair x ('ldPair e 'ldNil)))
										(match (lps-names `(ldPair ,x ldNil) 'Nil)
											(('Some l)
												(let* ((v (nat-inc f)) (ne (nat-add 2 n)))
													(lps-closure g f n 1 (lps-code 'lmForms r `(Cons ,l ,s) 0 1 2 (nat-add ne (lps-size e)))
														(if (lps-simple? e) (lps-let v (lps-simple e s g) (lps-call `(Cons ,f (Cons ,v Nil)) k))
															(lps-then g k v (nat-inc n) `(Cons ,f Nil) (lps-code 'lmExpr e s g v (nat-inc v) ne)
																'(lCode (ltApply 3 (Cons 0 Nil) 2) Nil))))))
											('None 'lNone)))
									(_ 'lNone)))
							('lyRun
								(let* ((x (nat-inc f)) (na (nat-add 2 n)))
									(lps-closure g f n 1 (lps-code 'lmForms r `(Cons (Cons None Nil) ,s) 0 1 2 (nat-add na (lps-size a)))
										(if (lps-simple? a) (lps-let x (lps-simple a s g) (lps-call `(Cons ,f (Cons ,x Nil)) k))
											(lps-then g k x (nat-inc n) `(Cons ,f Nil) (lps-code 'lmExpr a s g x (nat-inc x) na)
												'(lCode (ltApply 3 (Cons 0 Nil) 2) Nil))))))
							('lyBad (if (lps-simple? d) (lps-let f (lps-simple d s g) `(lCode (ltReturn ,k ,f) Nil)) 'lNone))))
					(_
						(match m
							('lmExpr (lps-let f (lps-simple d s g) `(lCode (ltReturn ,k ,f) Nil)))
							(_
								(match d
									('ldNil
										(match m
											(('lmRest l) (lps-call l k)) ('lmGroup '(lLams Nil Nil)) ('lmForms (lps-exit s g k f n)) ('lmExpr 'lNone)))
									(_ 'lNone)))))))

			# a run starts at block 0, with the value for `main` as the only one of the environment
			(define-fn (lps-push (d LDatum)) (Option (List LBlock))
				(match (lps-code 'lmForms d '(Cons (Cons None Nil) Nil) 0 1 2 1)
					(('lCode t bs) `(Some (Cons (lbBody 0 ,t) ,bs)))
					(_ 'None)))
			(define-fn (lps-text (text (List Nat))) (Option (List LBlock))
				(match (lps-read text) (('Some d) (lps-push d)) ('None 'None))))))
