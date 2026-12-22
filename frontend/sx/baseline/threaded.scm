# The baseline compiler, a second one with less output: a block per step of the source's machine, that is constants and a
# jump to a routine of routines.scm. Values are as in compile.scm. The state between 2 blocks is an environment and a stack,
# both objects, as `sxm_ev` and `sxm_rt` have them; the arguments of a call are an object of constructor 0 on the stack

(define-library (frontend sx baseline threaded)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(model yair object syntax) (frontend sx source syntax) (frontend sx baseline io) (frontend sx baseline routines))
	(export sx-threaded st-compile)
	(begin
		(define-sx sx-threaded (sx-baseline-routines sx-source)
			# the names of the environment, the latest first; `vAnon` for a value without one
			(define-type SEnv (or 'vNone ('vHas Nat SEnv) ('vAnon SEnv)))
			# what the value on the stack is for: the result; a variable; a match; the last of the arguments, before the others, of
			# the object of a word, which is a value or the arguments of a function
			(define-type SKont
				(or 'kRet ('kLet Nat SExp SEnv) ('kMatch (List SRow) SExp SEnv) ('kArgs SExp SEnv Nat (Option Nat) SKont)))
			# a pattern for the first value of the environment; patterns for the fields from i on of value number l from its end
			(define-type SAt (or ('at SPat) ('fields SPat Nat Nat)))
			# what a block does. `dPats` has the numbers of values in the environment and of those bound since the row began, the
			# block for a failure and the body for a success
			(define-type SDo
				(or ('dEval SExp SEnv SKont) ('dArgs SExp SEnv Nat (Option Nat) SKont) ('dGive SKont) ('dRows (List SRow) SExp SEnv)
					('dPats (List SAt) SEnv Nat Nat Nat SExp)))
			# go on in the block, or end it; the blocks to come
			(define-type SMove (or 'mBad ('mGo SDo (List SDo)) ('mEnd OTerm (List SDo))))

			(define-fn (st-rev (l (List t)) (acc (List t))) (List t) (match l ('Nil acc) (('Cons x r) (st-rev r `(Cons ,x ,acc)))))
			(define-fn (st-index (env SEnv) (x Nat) (i Nat)) (Option Nat)
				(match env
					('vNone 'None)
					(('vHas y r) (if (nat-eq x y) `(Some ,i) (st-index r x (nat-inc i))))
					(('vAnon s) (st-index s x (nat-inc i)))))
			(define-fn (st-body (bs SExp) (j Nat)) (Option SExp)
				(match bs (('eArg b r) (match j ('Z `(Some ,b)) (_ (st-body r (nat-pred j))))) (_ 'None)))
			(define-fn (st-count (q SPat)) Nat (match q (('pArg _ r) (nat-inc (st-count r))) (_ 0)))
			(define-fn (st-count-args (e SExp)) Nat (match e (('eArg _ r) (nat-inc (st-count-args r))) (_ 0)))
			(define-fn (st-tag (t Nat) (k Nat)) (Option Nat)
				(if (bool-and (nat-lt t 65536) (nat-lt k 256)) `(Some ,(nat-add k (nat-mul 256 t))) 'None))
			# the constructors of 'B0 and 'B1 around 'Z below the highest 1, the outermost one highest
			(define-fn (st-number (e SExp) (r Nat)) (Option Nat)
				(match e
					(('eCon 0 'eNil) `(Some ,r))
					(('eCon 1 ('eArg a 'eNil)) (st-number a (nat-dbl r)))
					(('eCon 2 ('eArg b 'eNil)) (st-number b (nat-inc (nat-dbl r))))
					(_ 'None)))
			(define-fn (st-word (e SExp)) (Option Nat)
				(match (st-number e 1) (('Some r) (if (nat-lt r (nat-pow2 64)) `(Some ,r) 'None)) ('None 'None)))

			(define-fn (st-seq (n Nat) (i Nat)) (List Nat) (match n ('Z 'Nil) (_ `(Cons ,i ,(st-seq (nat-pred n) (nat-inc i))))))
			# routine G with the words WS, then the blocks LS; the name n is free
			(define-fn (st-words (ws (List Nat)) (n Nat) (t OTerm)) OTerm
				(match ws ('Nil t) (('Cons w r) (io-w n w (st-words r (nat-inc n) t)))))
			(define-fn (st-blocks (ls (List Nat)) (n Nat) (t OTerm)) OTerm
				(match ls ('Nil t) (('Cons l r) `(oLet ,n (oAddr ,l) ,(st-blocks r (nat-inc n) t)))))
			(define-fn (st-to (g Nat) (ws (List Nat)) (ls (List Nat))) OTerm
				(let ((n (list-len ws)))
					(st-words ws 3 (st-blocks ls (nat-add 3 n) `(oJump ,g ,(st-seq (nat-add 2 (nat-add n (list-len ls))) 1))))))
			(define-fn (st-one (d SDo)) (List SDo) `(Cons ,d Nil))

			# E, l the number of the next block to come and FS that of the functions
			(define-fn (st-eval (e SExp) (env SEnv) (k SKont) (l Nat) (fs Nat)) SMove
				(match e
					(('eVar x)
						(match (st-index env x 0) (('Some i) `(mEnd ,(st-to 18 `(Cons ,i Nil) `(Cons ,l Nil)) (Cons (dGive ,k) Nil))) ('None 'mBad)))
					(('eCon t xs)
						(match (st-word e)
							(('Some r) `(mEnd ,(st-to 23 `(Cons ,r Nil) `(Cons ,l Nil)) (Cons (dGive ,k) Nil)))
							('None (match (st-tag t (st-count-args xs)) (('Some w) `(mGo (dArgs ,xs ,env ,w None ,k) Nil)) ('None 'mBad)))))
					((or 'eNil ('eArg _ _)) 'mBad)
					(_
						(match k
							('kRet
								(match e
									(('eLet y a b) `(mGo (dEval ,a ,env (kLet ,y ,b ,env)) Nil))
									(('eMatch c rs bs) `(mGo (dEval ,c ,env (kMatch ,rs ,bs ,env)) Nil))
									(('eCall f ys)
										(match (st-tag 0 (st-count-args ys))
											(('Some v) (if (nat-lt f fs) `(mGo (dArgs ,ys ,env ,v (Some ,(nat-add f (st-first))) kRet) Nil) 'mBad))
											('None 'mBad)))
									(_ 'mBad)))
							# as a tail, with a frame for k
							(_ `(mEnd ,(st-to 28 'Nil `(Cons ,l (Cons ,(nat-inc l) Nil))) (Cons (dEval ,e ,env kRet) (Cons (dGive ,k) Nil))))))))
			(define-fn (st-args (es SExp) (env SEnv) (w Nat) (f (Option Nat)) (k SKont) (l Nat)) SMove
				(match es
					(('eArg e r) `(mGo (dEval ,e ,env (kArgs ,r ,env ,w ,f ,k)) Nil))
					('eNil
						(match f
							(('Some g) `(mEnd ,(st-to 20 `(Cons ,w Nil) `(Cons ,g Nil)) Nil))
							('None `(mEnd ,(st-to 20 `(Cons ,w Nil) `(Cons ,l Nil)) (Cons (dGive ,k) Nil)))))
					(_ 'mBad)))
			(define-fn (st-give (k SKont) (l Nat)) SMove
				(match k
					('kRet '(mEnd (oJump 30 (Cons 1 (Cons 2 Nil))) Nil))
					(('kLet x b env) `(mEnd ,(st-to 26 'Nil `(Cons ,l Nil)) (Cons (dEval ,b (vHas ,x ,env) kRet) Nil)))
					(('kMatch rs bs env) `(mEnd ,(st-to 26 'Nil `(Cons ,l Nil)) (Cons (dRows ,rs ,bs (vAnon ,env)) Nil)))
					(('kArgs es env w f c) `(mGo (dArgs ,es ,env ,w ,f ,c) Nil))))
			(define-fn (st-size (env SEnv)) Nat (match env ('vNone 0) ((or ('vHas _ r) ('vAnon r)) (nat-inc (st-size r)))))
			(define-fn (st-rows (rs (List SRow)) (bs SExp) (env SEnv) (l Nat)) SMove
				(match rs
					('Nil '(mEnd (oJump 1 Nil) Nil))
					(('Cons ('row q j) r)
						(match (st-body bs j)
							('None 'mBad)
							(('Some e)
								(let ((n (st-size env)))
									(match r
										('Nil `(mGo (dPats (Cons (at ,q) Nil) ,env ,n 0 16 ,e) Nil))
										(_ `(mGo (dPats (Cons (at ,q) Nil) ,env ,n 0 ,l ,e) (Cons (dRows ,r ,bs ,env) Nil))))))))))
			(define-fn (st-pats (qs (List SAt)) (env SEnv) (n Nat) (d Nat) (no Nat) (e SExp) (l Nat)) SMove
				(match qs
					('Nil `(mGo (dEval ,e ,env kRet) Nil))
					(('Cons ('at 'pAny) r) `(mGo (dPats ,r ,env ,n ,d ,no ,e) Nil))
					(('Cons ('at ('pVar x)) r) (match env (('vAnon s) `(mGo (dPats ,r (vHas ,x ,s) ,n ,d ,no ,e) Nil)) (_ 'mBad)))
					(('Cons ('at ('pCon t q)) r)
						(match (st-tag t (st-count q))
							(('Some w)
								`(mEnd ,(st-to 33 `(Cons ,w (Cons ,d Nil)) `(Cons ,l (Cons ,no Nil))) (Cons (dPats (Cons (fields ,q ,n 0) ,r) ,env ,n ,d ,no ,e) Nil)))
							('None 'mBad)))
					(('Cons ('fields 'pNil _ _) r) `(mGo (dPats ,r ,env ,n ,d ,no ,e) Nil))
					(('Cons ('fields ('pArg 'pAny s) m i) r) `(mGo (dPats (Cons (fields ,s ,m ,(nat-inc i)) ,r) ,env ,n ,d ,no ,e) Nil))
					(('Cons ('fields ('pArg q s) m i) r)
						`(mEnd ,(st-to 31 `(Cons ,(nat-sub n m) (Cons ,i Nil)) `(Cons ,l Nil))
							(Cons (dPats (Cons (at ,q) (Cons (fields ,s ,m ,(nat-inc i)) ,r)) (vAnon ,env) ,(nat-inc n) ,(nat-inc d) ,no ,e) Nil)))
					(_ 'mBad)))
			(define-fn (st-step (d SDo) (l Nat) (fs Nat)) SMove
				(match d
					(('dEval e env k) (st-eval e env k l fs))
					(('dArgs es env w f k) (st-args es env w f k l))
					(('dGive k) (st-give k l))
					(('dRows rs bs env) (st-rows rs bs env l))
					(('dPats qs env n m no e) (st-pats qs env n m no e l))))
			# D is the open block. Blocks to come are the queue FRONT, then BACK reversed; OUT has the blocks done, the last one first
			(define-fn (st-loop (fuel Nat) (d SDo) (l Nat) (fs Nat) (front (List SDo)) (back (List SDo)) (out (List OBlock))) (Option (List OBlock))
				(match fuel
					('Z 'None)
					(_
						(match (st-step d l fs)
							('mBad 'None)
							(('mGo c is) (st-loop (nat-pred fuel) c (nat-add l (list-len is)) fs front (st-rev is back) out))
							(('mEnd t js)
								(let ((o `(Cons (oBlock (Cons oAny (Cons oAny Nil)) ,t) ,out)) (b (st-rev js back)) (m (nat-add l (list-len js))))
									(match front
										(('Cons c r) (st-loop (nat-pred fuel) c m fs r b o))
										('Nil
											(match (st-rev b 'Nil)
												(('Cons a s) (st-loop (nat-pred fuel) a m fs s 'Nil o))
												('Nil `(Some ,(st-rev o 'Nil))))))))))))
			(define-fn (st-funs (fs (List SFun))) (List SDo)
				(match fs
					('Nil 'Nil)
					# the arguments are on the stack
					(('Cons ('fun q e) r) `(Cons (dGive (kMatch (Cons (row (pCon 0 ,q) 0) Nil) (eArg ,e eNil) vNone)) ,(st-funs r)))))
			# `None`: a program without functions, or with a variable, a function or a body that is not there, a spine that is
			# none, a constructor of 65536 or more or with 256 fields or more
			(define-fn (st-compile (fs (List SFun))) (Option (List OBlock))
				(match (st-funs fs)
					('Nil 'None)
					(('Cons d is)
						(let ((n (list-len fs)))
							(match (st-loop (nat-pow2 64) d (nat-add (st-first) n) n is 'Nil 'Nil)
								(('Some bs) `(Some ,(list-append (st-io) bs)))
								('None 'None)))))))))
