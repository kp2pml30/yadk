# The datums of a text to its program (frontend/sx/source/syntax.scm). This is the definition of what the text of a program of
# SX functions means, given what such a program does (machine.mm0):
#   - a text is (define-type NAME (or SHAPE ...)) and (define-fn (F (X TYPE) ...) TYPE E) in any order. Function 0 gives its
#     argument to the function `main`, the others are numbered from 1 in the order of the text
#   - types mean nothing, but they say which constructors there are: a constructor's number, and how many fields it has, come
#     from there. The 8 that `ex-start` has are there without a type
#   - a variable's number is its name's, so the innermost one of a name is meant. The name of a function or a form is no
#     variable's: where a parameter, a `let` or a pattern has it, the text is refused. So is a constructor's in a pattern, where
#     it is a slip for the constructor
#   - `let` is `let*`: where they could differ, a name of a `let` again in a later binding of it, the text is refused
#   - `if` is a match on 'True, else the second branch; an `or` in a pattern is a row for each alternative, all with 1 body
# `None` for all else, among it: a function or a type defined twice, a constructor twice in a type or with 2 numbers of fields, a
# function or a constructor that is not there or has another number of arguments, a variable twice in a pattern or in the
# parameters, alternatives with different variables, a 'B0 of 0 in a pattern, `sx-equal?`, function parameters. Not looked for
# here: whether an expression has its type, a variable that is not there, a match that is not exhaustive. The compiler refuses
# the second; the third has no result where no row fits

(define-library (frontend sx text program)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (frontend sx source syntax)
		(frontend sx text datum))
	(export sx-text-program ex-program)
	(begin
		(define-sx sx-text-program (sx-datum sx-source)
			# -- What a name stands for: a form of SX, or by its number and the length of the list that uses it, 0 if it is no
			# list, a constructor or a function

			(define-type Word
				(or 'wNone 'wType 'wFn 'wQuote 'wQuasi 'wUnquote 'wLet 'wLets 'wIf 'wMatch 'wOr 'wAny ('wCon Nat Nat) ('wFun Nat Nat)))
			# by the bits of the name
			(define-type Names (or 'nNone ('nAt Word Names Names)))
			(define-fn (ex-at (g Names) (x Nat)) Word
				(match g
					('nNone 'wNone)
					(('nAt w a b) (match x ('Z w) (('B0 y) (ex-at a y)) (('B1 y) (ex-at b y))))))
			(define-fn (ex-put (g Names) (x Nat) (w Word)) Names
				(match x
					('Z (match g ('nNone `(nAt ,w nNone nNone)) (('nAt _ a b) `(nAt ,w ,a ,b))))
					(('B0 y) (match g ('nNone `(nAt wNone ,(ex-put 'nNone y w) nNone)) (('nAt u c d) `(nAt ,u ,(ex-put c y w) ,d))))
					(('B1 z) (match g ('nNone `(nAt wNone nNone ,(ex-put 'nNone z w))) (('nAt v e f) `(nAt ,v ,e ,(ex-put f z w)))))))
			# the constructor H is under the name H' and the type H under H(, which no text has
			(define-fn (ex-quoted (h Nat)) Nat (nat-add 39 (nat-mul 256 h)))
			(define-fn (ex-typed (h Nat)) Nat (nat-add 40 (nat-mul 256 h)))
			(define-fn (ex-forms) Names
				(ex-put (ex-put (ex-put (ex-put (ex-put (ex-put (ex-put (ex-put (ex-put (ex-put (ex-put 'nNone
					#x646566696e652d74797065 'wType) # define-type
					#x646566696e652d666e 'wFn) # define-fn
					#x71756f7465 'wQuote) # quote
					#x717561736971756f7465 'wQuasi) # quasiquote
					#x756e71756f7465 'wUnquote) # unquote
					#x6c6574 'wLet) # let
					#x6c65742a 'wLets) # let*
					#x6966 'wIf) # if
					#x6d61746368 'wMatch) # match
					#x6f72 'wOr) # or
					#x5f 'wAny)) # _
			# those of input and output, whose numbers machine.mm0 has, and of `if`
			(define-fn (ex-start) Names
				(ex-put (ex-put (ex-put (ex-put (ex-put (ex-put (ex-put (ex-put (ex-forms)
					#x5a27 '(wCon 0 0)) # Z
					#x423027 '(wCon 1 2)) # B0
					#x423127 '(wCon 2 2)) # B1
					#x4e696c27 '(wCon 3 0)) # Nil
					#x436f6e7327 '(wCon 4 3)) # Cons
					#x6f6b27 '(wCon 5 2)) # ok
					#x5472756527 '(wCon 6 0)) # True
					#x46616c736527 '(wCon 7 0))) # False
			(define-fn (ex-length (d Datum)) Nat (match d (('dPair _ r) (nat-inc (ex-length r))) (_ 0)))
			(define-fn (ex-has (xs (List Nat)) (x Nat)) Bool
				(match xs ('Nil 'False) (('Cons y r) (if (nat-eq x y) 'True (ex-has r x)))))
			(define-fn (ex-distinct (xs (List Nat))) Bool
				(match xs ('Nil 'True) (('Cons x r) (if (ex-has r x) 'False (ex-distinct r)))))

			# -- The names a text defines; the numbers of the next constructor and the next function

			(define-type Defined (or 'dBad ('defined Names Nat Nat)))
			(define-fn (ex-shape (h Nat) (n Nat) (s Defined)) Defined
				(match s
					(('defined g t f)
						(match (ex-at g (ex-quoted h))
							('wNone `(defined ,(ex-put g (ex-quoted h) `(wCon ,t ,n)) ,(nat-inc t) ,f))
							# another type has it too
							(('wCon _ m) (if (nat-eq m n) s 'dBad))
							(_ 'dBad)))
					('dBad 'dBad)))
			# the constructor of a shape
			(define-fn (ex-head (d Datum)) Nat
				(match d (('dPair ('dPair _ ('dPair ('dName i) _)) _) i) (('dPair _ ('dPair ('dName j) _)) j) (_ 0)))
			(define-fn (ex-heads (d Datum)) (List Nat)
				(match d (('dPair a r) `(Cons ,(ex-head a) ,(ex-heads r))) (_ 'Nil)))
			(define-fn (ex-shapes (d Datum) (g Names) (s Defined)) Defined
				(match d
					('dNil s)
					(('dPair ('dPair ('dName q) ('dPair ('dName h) 'dNil)) r)
						(match (ex-at g q) ('wQuote (ex-shapes r g (ex-shape h 0 s))) (_ 'dBad)))
					(('dPair ('dPair ('dPair ('dName p) ('dPair ('dName k) 'dNil)) ts) l)
						(match (ex-at g p) ('wQuote (ex-shapes l g (ex-shape k (nat-inc (ex-length ts)) s))) (_ 'dBad)))
					(_ 'dBad)))
			# the type of the name X
			(define-fn (ex-type (x Nat) (s Defined)) Defined
				(match s
					(('defined g t f) (match (ex-at g (ex-typed x)) ('wNone `(defined ,(ex-put g (ex-typed x) 'wType) ,t ,f)) (_ 'dBad)))
					('dBad 'dBad)))
			(define-fn (ex-define (d Datum) (s Defined)) Defined
				(match s
					(('defined g t f)
						(match d
							(('dPair ('dName w) ('dPair a ('dPair b r)))
								(match (ex-at g w)
									('wType
										(match b
											(('dPair ('dName o) l)
												(match (ex-at g o)
													('wOr
														(match r
															('dNil
																(match a
																	((or ('dName n) ('dPair ('dName n) _))
																		(if (ex-distinct (ex-heads l)) (ex-shapes l g (ex-type n s)) 'dBad))
																	(_ 'dBad)))
															(_ 'dBad)))
													(_ 'dBad)))
											(_ 'dBad)))
									('wFn
										(match a
											(('dPair ('dName x) _)
												(match (ex-at g x) ('wNone `(defined ,(ex-put g x `(wFun ,f ,(ex-length a))) ,t ,(nat-inc f))) (_ 'dBad)))
											(_ 'dBad)))
									(_ 'dBad)))
							(_ 'dBad)))
					('dBad 'dBad)))
			(define-fn (ex-defines (d Datum) (s Defined)) Defined
				(match d ('dNil s) (('dPair a r) (ex-defines r (ex-define a s))) (_ 'dBad)))

			# -- What a datum is read as: an expression or a pattern, the second element of a list, a quoted datum, a
			# quasiquoted one, the alternatives of an `or`, or a list of things

			(define-type Mode (or 'mPlain 'mSecond 'mQuote 'mQuasi 'mOr ('mAll Mode)))

			# -- Patterns: the rows of 1, `Nil` if it is refused

			(define-fn (ex-pnum (n Nat)) SPat
				(match n
					('Z '(pCon 0 pNil))
					(('B0 a) `(pCon 1 (pArg ,(ex-pnum a) pNil)))
					(('B1 b) `(pCon 2 (pArg ,(ex-pnum b) pNil)))))
			(define-fn (ex-pcon (w Word) (n Nat) (qs (List SPat))) (List SPat)
				(match w
					(('wCon t m) (if (nat-eq m n) (match qs ('Nil 'Nil) (('Cons q r) `(Cons (pCon ,t ,q) ,(ex-pcon w n r)))) 'Nil))
					(_ 'Nil)))
			(define-fn (ex-before (q SPat) (ls (List SPat)) (rest (List SPat))) (List SPat)
				(match ls ('Nil rest) (('Cons l r) `(Cons (pArg ,q ,l) ,(ex-before q r rest)))))
			# each of QS before each of LS
			(define-fn (ex-cross (qs (List SPat)) (ls (List SPat))) (List SPat)
				(match qs ('Nil 'Nil) (('Cons q r) (ex-before q ls (ex-cross r ls)))))
			(define-fn (ex-either (ps (List SPat)) (qs (List SPat))) (List SPat)
				(match ps ('Nil 'Nil) (_ (match qs ('Nil 'Nil) (_ (list-append ps qs))))))
			(define-fn (ex-pats (d Datum) (m Mode) (g Names)) (List SPat)
				(match m
					(('mAll k)
						(match d ('dNil '(Cons pNil Nil)) (('dPair p r) (ex-cross (ex-pats p k g) (ex-pats r m g))) (_ 'Nil)))
					('mOr
						(match d
							(('dPair a 'dNil) (ex-pats a 'mPlain g))
							(('dPair b s) (ex-either (ex-pats b 'mPlain g) (ex-pats s m g)))
							(_ 'Nil)))
					('mQuote
						(match d
							(('dName h) (ex-pcon (ex-at g (ex-quoted h)) 0 '(Cons pNil Nil)))
							(('dNumber n) `(Cons ,(ex-pnum n) Nil))
							(('dPair ('dName c) fs) (ex-pcon (ex-at g (ex-quoted c)) (ex-length d) (ex-pats fs '(mAll mQuote) g)))
							(_ 'Nil)))
					('mPlain
						(match d
							(('dName x)
								(match (ex-at g x)
									('wAny '(Cons pAny Nil))
									('wNone (match (ex-at g (ex-quoted x)) ('wNone `(Cons (pVar ,x) Nil)) (_ 'Nil)))
									(_ 'Nil)))
							(('dNumber i) `(Cons ,(ex-pnum i) Nil))
							(('dPair ('dName w) l)
								(match (ex-at g w)
									('wOr (ex-pats l 'mOr g))
									('wQuote (match l (('dPair e 'dNil) (ex-pats e 'mQuote g)) (_ 'Nil)))
									(_ 'Nil)))
							(('dPair ('dPair ('dName q) ('dPair ('dName j) 'dNil)) ps)
								(match (ex-at g q) ('wQuote (ex-pcon (ex-at g (ex-quoted j)) (ex-length d) (ex-pats ps '(mAll mPlain) g))) (_ 'Nil)))
							(_ 'Nil)))
					(_ 'Nil)))
			(define-fn (ex-vars (q SPat)) (List Nat)
				(match q (('pVar x) `(Cons ,x Nil)) (('pCon _ r) (ex-vars r)) (('pArg a b) (list-append (ex-vars a) (ex-vars b))) (_ 'Nil)))
			(define-fn (ex-within (xs (List Nat)) (ys (List Nat))) Bool
				(match xs ('Nil 'True) (('Cons x r) (if (ex-has ys x) (ex-within r ys) 'False))))
			# no field of a 'B0 is 'Z
			(define-fn (ex-canonical (q SPat)) Bool
				(match q
					(('pCon 1 ('pArg ('pCon 0 _) _)) 'False)
					(('pCon _ r) (ex-canonical r))
					(('pArg a b) (bool-and (ex-canonical a) (ex-canonical b)))
					(_ 'True)))
			# Q has every variable of XS once and no other
			(define-fn (ex-binds (q SPat) (xs (List Nat))) Bool
				(let ((ys (ex-vars q))) (if (ex-distinct ys) (if (ex-within xs ys) (ex-within ys xs) 'False) 'False)))
			(define-fn (ex-alike (qs (List SPat)) (xs (List Nat))) Bool
				(match qs ('Nil 'True) (('Cons q r) (if (bool-and (ex-canonical q) (ex-binds q xs)) (ex-alike r xs) 'False))))
			(define-fn (ex-good (qs (List SPat))) Bool (match qs ('Nil 'False) (('Cons q _) (ex-alike qs (ex-vars q)))))
			(define-fn (ex-goto (qs (List SPat)) (j Nat) (rest (List SRow))) (List SRow)
				(match qs ('Nil rest) (('Cons q r) `(Cons (row ,q ,j) ,(ex-goto r j rest)))))
			# those of the arms D, the first of which has body J
			(define-fn (ex-rows (d Datum) (j Nat) (g Names)) (Option (List SRow))
				(match d
					('dNil '(Some Nil))
					(('dPair ('dPair p _) r)
						(match (ex-rows r (nat-inc j) g)
							(('Some rs) (let ((qs (ex-pats p 'mPlain g))) (if (ex-good qs) `(Some ,(ex-goto qs j rs)) 'None)))
							('None 'None)))
					(_ 'None)))

			# -- Expressions, `None` if a part is

			(define-fn (ex-num (n Nat)) SExp
				(match n
					('Z '(eCon 0 eNil))
					(('B0 a) `(eCon 1 (eArg ,(ex-num a) eNil)))
					(('B1 b) `(eCon 2 (eArg ,(ex-num b) eNil)))))
			(define-fn (ex-arg (a (Option SExp)) (r (Option SExp))) (Option SExp)
				(match a (('Some x) (match r (('Some xs) `(Some (eArg ,x ,xs))) ('None 'None))) ('None 'None)))
			# the constructor or the function W of XS, in a list of length N
			(define-fn (ex-apply (w Word) (n Nat) (xs (Option SExp))) (Option SExp)
				(match xs
					(('Some es)
						(match w
							(('wCon t m) (if (nat-eq m n) `(Some (eCon ,t ,es)) 'None))
							(('wFun f k) (if (nat-eq k n) `(Some (eCall ,f ,es)) 'None))
							(_ 'None)))
					('None 'None)))
			(define-fn (ex-match (a (Option SExp)) (rows (Option (List SRow))) (bodies (Option SExp))) (Option SExp)
				(match a
					(('Some x) (match rows (('Some rs) (match bodies (('Some bs) `(Some (eMatch ,x ,rs ,bs))) ('None 'None))) ('None 'None)))
					('None 'None)))
			# the names of the bindings D, their values AS and the body
			(define-fn (ex-let (d Datum) (as SExp) (body SExp) (g Names)) (Option SExp)
				(match d
					('dNil `(Some ,body))
					(('dPair ('dPair ('dName x) _) r)
						(match (ex-at g x)
							('wNone
								(match as (('eArg a s) (match (ex-let r s body g) (('Some e) `(Some (eLet ,x ,a ,e))) ('None 'None))) (_ 'None)))
							(_ 'None)))
					(_ 'None)))
			(define-fn (ex-lets (d Datum) (vs (Option SExp)) (body (Option SExp)) (g Names)) (Option SExp)
				(match vs (('Some as) (match body (('Some e) (ex-let d as e g)) ('None 'None))) ('None 'None)))
			(define-fn (ex-mentions (d Datum) (x Nat)) Bool
				(match d (('dName y) (nat-eq x y)) (('dPair a r) (bool-or (ex-mentions a x) (ex-mentions r x))) (_ 'False)))
			# none of the bindings D has the name of one before it
			(define-fn (ex-apart (d Datum)) Bool
				(match d (('dPair ('dPair ('dName x) _) r) (if (ex-mentions r x) 'False (ex-apart r))) (_ 'True)))
			(define-fn (ex-walk (d Datum) (m Mode) (g Names)) (Option SExp)
				(match m
					(('mAll k) (match d ('dNil '(Some eNil)) (('dPair a r) (ex-arg (ex-walk a k g) (ex-walk r m g))) (_ 'None)))
					('mSecond (match d (('dPair _ ('dPair e 'dNil)) (ex-walk e 'mPlain g)) (_ 'None)))
					('mPlain
						(match d
							(('dName x) `(Some (eVar ,x)))
							(('dNumber i) `(Some ,(ex-num i)))
							(('dPair ('dName f) xs)
								(match (ex-at g f)
									('wQuote (match xs (('dPair q 'dNil) (ex-walk q 'mQuote g)) (_ 'None)))
									('wQuasi (match xs (('dPair t 'dNil) (ex-walk t 'mQuasi g)) (_ 'None)))
									('wLet
										(match xs
											(('dPair bs ('dPair b 'dNil))
												(if (ex-apart bs) (ex-lets bs (ex-walk bs '(mAll mSecond) g) (ex-walk b 'mPlain g) g) 'None))
											(_ 'None)))
									('wLets
										(match xs
											(('dPair cs ('dPair c 'dNil)) (ex-lets cs (ex-walk cs '(mAll mSecond) g) (ex-walk c 'mPlain g) g))
											(_ 'None)))
									('wIf
										(match xs
											(('dPair i s)
												(if (nat-eq (ex-length s) 2)
													(ex-match (ex-walk i 'mPlain g) '(Some (Cons (row (pCon 6 pNil) 0) (Cons (row pAny 1) Nil))) (ex-walk s '(mAll mPlain) g))
													'None))
											(_ 'None)))
									('wMatch
										(match xs
											(('dPair v arms) (ex-match (ex-walk v 'mPlain g) (ex-rows arms 0 g) (ex-walk arms '(mAll mSecond) g)))
											(_ 'None)))
									(('wFun j n) (ex-apply `(wFun ,j ,n) (ex-length d) (ex-walk xs '(mAll mPlain) g)))
									(_ 'None)))
							(_ 'None)))
					('mOr 'None)
					# a constructor with its fields, of which a quasiquote has some by expressions
					(_
						(match d
							(('dName h) (ex-apply (ex-at g (ex-quoted h)) 0 '(Some eNil)))
							(('dNumber l) `(Some ,(ex-num l)))
							(('dPair ('dName w) fs)
								(match (ex-at g w)
									('wUnquote (match m ('mQuasi (match fs (('dPair u 'dNil) (ex-walk u 'mPlain g)) (_ 'None))) (_ 'None)))
									(_ (ex-apply (ex-at g (ex-quoted w)) (ex-length d) (ex-walk fs `(mAll ,m) g)))))
							(_ 'None)))))

			# -- The functions, in the order of the text

			(define-fn (ex-params (d Datum) (g Names)) (Option SPat)
				(match d
					('dNil '(Some pNil))
					(('dPair ('dPair ('dName x) ('dPair _ 'dNil)) r)
						(match (ex-at g x)
							('wNone (match (ex-params r g) (('Some qs) `(Some (pArg (pVar ,x) ,qs))) ('None 'None)))
							(_ 'None)))
					(_ 'None)))
			(define-fn (ex-fun (params (Option SPat)) (body (Option SExp)) (rest (Option (List SFun)))) (Option (List SFun))
				(match params
					(('Some qs)
						(if (ex-distinct (ex-vars qs))
							(match body (('Some e) (match rest (('Some fs) `(Some (Cons (fun ,qs ,e) ,fs))) ('None 'None))) ('None 'None))
							'None))
					('None 'None)))
			(define-fn (ex-funs (d Datum) (g Names)) (Option (List SFun))
				(match d
					('dNil '(Some Nil))
					(('dPair ('dPair ('dName w) ('dPair a ('dPair _ e))) r)
						(match (ex-at g w)
							('wFn
								(match a
									(('dPair _ ps)
										(match e
											(('dPair b 'dNil) (ex-fun (ex-params ps g) (ex-walk b 'mPlain g) (ex-funs r g)))
											(_ 'None)))
									(_ 'None)))
							(_ (ex-funs r g))))
					(_ 'None)))
			(define-fn (ex-program (d Datum)) (Option (List SFun))
				(match (ex-defines d `(defined ,(ex-start) 8 1))
					(('defined g _ _)
						# main
						(match (ex-at g #x6d61696e)
							(('wFun j 2) (ex-fun '(Some (pArg (pVar 0) pNil)) `(Some (eCall ,j (eArg (eVar 0) eNil))) (ex-funs d g)))
							(_ 'None)))
					('dBad 'None))))))
