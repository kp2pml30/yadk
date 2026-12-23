# The baseline compiler with 1 stack for variables and values, an object: a block per step of the source's machine, that is
# constants and a jump to a routine of stack-io.scm. Values are as in compile.scm. What a block has below P is known here: the
# return block, then the variables and the values not used yet, by depth

(define-library (frontend sx baseline stack)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(model yair object syntax) (frontend sx source syntax) (frontend sx baseline io) (frontend sx baseline stack-io))
	(export sx-stack sk-compile)
	(begin
		(define-sx sx-stack (sx-baseline-stack-io sx-source)
			# what the stack has, the last first; `vAnon` for a value without a name and for a return block
			(define-type SEnv (or 'vNone ('vHas Nat SEnv) ('vAnon SEnv)))
			# what the last value is for: the result, with a number of things up to the return block; a variable; a match; the last
			# of the arguments, before the others, on the stack SEnv, of the object of a word or of a function with a number of them
			(define-type SHead (or ('hCon Nat) ('hCall Nat Nat)))
			(define-type SKont
				(or ('kRet Nat) ('kLet Nat SExp Nat) ('kMatch (List SRow) SExp Nat) ('kArgs SExp SEnv SHead SKont)))
			# a pattern for the last value; patterns for the fields from i on of value number m of the stack
			(define-type SAt (or ('at SPat) ('fields SPat Nat Nat)))
			# what a block does. `dArgs` has the stacks now and before the arguments, `dPats` the number of the return block and that
			# of values since the row began, the block for a failure and the body for a success
			(define-type SDo
				(or ('dEval SExp SEnv SKont) ('dArgs SExp SEnv SEnv SHead SKont) ('dGive SEnv SKont) ('dRows (List SRow) SExp SEnv Nat)
					('dPats (List SAt) SEnv Nat Nat Nat SExp)))
			# go on in the block, or end it; the blocks to come
			(define-type SMove (or 'mBad ('mGo SDo (List SDo)) ('mEnd OTerm (List SDo))))

			(define-fn (sk-rev (l (List t)) (acc (List t))) (List t) (match l ('Nil acc) (('Cons x r) (sk-rev r `(Cons ,x ,acc)))))
			(define-fn (sk-nth (l (List Nat)) (i Nat)) (Option Nat)
				(match l ('Nil 'None) (('Cons x r) (match i ('Z `(Some ,x)) (_ (sk-nth r (nat-pred i)))))))
			(define-fn (sk-size (env SEnv)) Nat
				(match env ('vNone 0) (('vHas _ r) (nat-inc (sk-size r))) (('vAnon r) (nat-inc (sk-size r)))))
			# how far below P, from i on
			(define-fn (sk-find (env SEnv) (x Nat) (i Nat)) (Option Nat)
				(match env
					('vNone 'None)
					(('vHas y r) (if (nat-eq x y) `(Some ,i) (sk-find r x (nat-inc i))))
					(('vAnon s) (sk-find s x (nat-inc i)))))
			(define-fn (sk-body (bs SExp) (j Nat)) (Option SExp)
				(match bs (('eArg b r) (match j ('Z `(Some ,b)) (_ (sk-body r (nat-pred j))))) (_ 'None)))
			(define-fn (sk-count (q SPat)) Nat (match q (('pArg _ r) (nat-inc (sk-count r))) (_ 0)))
			(define-fn (sk-count-args (e SExp)) Nat (match e (('eArg _ r) (nat-inc (sk-count-args r))) (_ 0)))
			(define-fn (sk-tag (t Nat) (k Nat)) (Option Nat)
				(if (bool-and (nat-lt t 65536) (nat-lt k 256)) `(Some ,(nat-add k (nat-mul 256 t))) 'None))
			# the constructors of 'B0 and 'B1 around 'Z below the highest 1, the outermost one highest
			(define-fn (sk-number (e SExp) (r Nat)) (Option Nat)
				(match e
					(('eCon 0 'eNil) `(Some ,r))
					(('eCon 1 ('eArg a 'eNil)) (sk-number a (nat-dbl r)))
					(('eCon 2 ('eArg b 'eNil)) (sk-number b (nat-inc (nat-dbl r))))
					(_ 'None)))
			(define-fn (sk-word (e SExp)) (Option Nat)
				(match (sk-number e 1) (('Some r) (if (nat-lt r (nat-pow2 64)) `(Some ,r) 'None)) ('None 'None)))

			(define-fn (sk-seq (n Nat) (i Nat)) (List Nat) (match n ('Z 'Nil) (_ `(Cons ,i ,(sk-seq (nat-pred n) (nat-inc i))))))
			(define-fn (sk-words (ws (List Nat)) (n Nat) (t OTerm)) OTerm
				(match ws ('Nil t) (('Cons w r) (io-w n w (sk-words r (nat-inc n) t)))))
			(define-fn (sk-blocks (ls (List Nat)) (n Nat) (t OTerm)) OTerm
				(match ls ('Nil t) (('Cons l r) `(oLet ,n (oAddr ,l) ,(sk-blocks r (nat-inc n) t)))))
			# to routine G with the words WS, then the blocks LS
			(define-fn (sk-to (g Nat) (ws (List Nat)) (ls (List Nat))) OTerm
				(let ((n (list-len ws)))
					(sk-words ws 3 (sk-blocks ls (nat-add 3 n) `(oJump ,g ,(sk-seq (nat-add 2 (nat-add n (list-len ls))) 1))))))
			(define-fn (sk-one (d SDo)) (List SDo) `(Cons ,d Nil))

			# E, l the number of the next block to come and AS the numbers of parameters of the functions
			(define-fn (sk-eval (e SExp) (env SEnv) (k SKont) (l Nat) (as (List Nat))) SMove
				(match e
					(('eVar x)
						(match (sk-find env x 1) (('Some i) `(mEnd ,(sk-to 17 `(Cons ,i Nil) `(Cons ,l Nil)) (Cons (dGive (vAnon ,env) ,k) Nil))) ('None 'mBad)))
					(('eCon t xs)
						(match (sk-word e)
							(('Some r) `(mEnd ,(sk-to 21 `(Cons ,r Nil) `(Cons ,l Nil)) (Cons (dGive (vAnon ,env) ,k) Nil)))
							('None (match (sk-tag t (sk-count-args xs)) (('Some w) `(mGo (dArgs ,xs ,env ,env (hCon ,w) ,k) Nil)) ('None 'mBad)))))
					((or 'eNil ('eArg _ _)) 'mBad)
					(_
						(match k
							(('kRet n)
								(match e
									(('eLet y a b) `(mGo (dEval ,a ,env (kLet ,y ,b ,n)) Nil))
									(('eMatch c rs bs) `(mGo (dEval ,c ,env (kMatch ,rs ,bs ,n)) Nil))
									(('eCall f ys)
										(match (sk-nth as f)
											(('Some a) (if (nat-eq a (sk-count-args ys)) `(mGo (dArgs ,ys ,env ,env (hCall ,f ,a) ,k) Nil) 'mBad))
											('None 'mBad)))
									(_ 'mBad)))
							# in a frame, whose block l + 1 has the value for k
							(_
								`(mEnd (oLet 3 (oAddr ,(nat-inc l)) (oLet 3 (oToAny 3) (oLet 4 (oAddr ,l) (oJump 16 (Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil))))))))
									(Cons (dEval ,e (vAnon ,env) (kRet ,(nat-inc (sk-size env)))) (Cons (dGive (vAnon ,env) ,k) Nil))))))))
			(define-fn (sk-args (es SExp) (env SEnv) (old SEnv) (h SHead) (k SKont) (l Nat)) SMove
				(match es
					(('eArg e r) `(mGo (dEval ,e ,env (kArgs ,r ,old ,h ,k)) Nil))
					('eNil
						(match h
							(('hCon w) `(mEnd ,(sk-to 18 `(Cons ,w Nil) `(Cons ,l Nil)) (Cons (dGive (vAnon ,old) ,k) Nil)))
							(('hCall f a)
								(match k
									(('kRet n)
										(let ((d (nat-sub (sk-size env) n)) (g (nat-add f (sk-first))))
											(if (nat-eq a d) `(mEnd (oJump ,g (Cons 1 (Cons 2 Nil))) Nil)
												`(mEnd ,(sk-to 27 `(Cons ,a (Cons ,d Nil)) `(Cons ,g Nil)) Nil))))
									(_ 'mBad)))))
					(_ 'mBad)))
			(define-fn (sk-give (env SEnv) (k SKont)) SMove
				(match k
					(('kRet n) `(mEnd ,(sk-to 26 `(Cons ,(nat-inc (nat-sub (sk-size env) n)) Nil) 'Nil) Nil))
					(('kLet x b m) (match env (('vAnon s) `(mGo (dEval ,b (vHas ,x ,s) (kRet ,m)) Nil)) (_ 'mBad)))
					(('kMatch rs c u) `(mGo (dRows ,rs ,c ,env ,u) Nil))
					(('kArgs es old h q) `(mGo (dArgs ,es ,env ,old ,h ,q) Nil))))
			(define-fn (sk-rows (rs (List SRow)) (bs SExp) (env SEnv) (n Nat) (l Nat)) SMove
				(match rs
					('Nil '(mEnd (oJump 1 Nil) Nil))
					(('Cons ('row q j) r)
						(match (sk-body bs j)
							('None 'mBad)
							(('Some e)
								(match r
									('Nil `(mGo (dPats (Cons (at ,q) Nil) ,env ,n 0 15 ,e) Nil))
									(_ `(mGo (dPats (Cons (at ,q) Nil) ,env ,n 0 ,l ,e) (Cons (dRows ,r ,bs ,env ,n) Nil)))))))))
			(define-fn (sk-pats (qs (List SAt)) (env SEnv) (n Nat) (d Nat) (no Nat) (e SExp) (l Nat)) SMove
				(match qs
					('Nil `(mGo (dEval ,e ,env (kRet ,n)) Nil))
					(('Cons ('at 'pAny) r) `(mGo (dPats ,r ,env ,n ,d ,no ,e) Nil))
					(('Cons ('at ('pVar x)) r) (match env (('vAnon s) `(mGo (dPats ,r (vHas ,x ,s) ,n ,d ,no ,e) Nil)) (_ 'mBad)))
					(('Cons ('at ('pCon t q)) r)
						(match (sk-tag t (sk-count q))
							(('Some w)
								`(mEnd ,(sk-to 25 `(Cons ,w (Cons ,d Nil)) `(Cons ,l (Cons ,no Nil)))
									(Cons (dPats (Cons (fields ,q ,(nat-pred (sk-size env)) 0) ,r) ,env ,n ,d ,no ,e) Nil)))
							('None 'mBad)))
					(('Cons ('fields 'pNil _ _) r) `(mGo (dPats ,r ,env ,n ,d ,no ,e) Nil))
					(('Cons ('fields ('pArg 'pAny s) m i) r) `(mGo (dPats (Cons (fields ,s ,m ,(nat-inc i)) ,r) ,env ,n ,d ,no ,e) Nil))
					(('Cons ('fields ('pArg q s) m i) r)
						`(mEnd ,(sk-to 24 `(Cons ,(nat-sub (sk-size env) m) (Cons ,i Nil)) `(Cons ,l Nil))
							(Cons (dPats (Cons (at ,q) (Cons (fields ,s ,m ,(nat-inc i)) ,r)) (vAnon ,env) ,n ,(nat-inc d) ,no ,e) Nil)))
					(_ 'mBad)))
			(define-fn (sk-step (d SDo) (l Nat) (as (List Nat))) SMove
				(match d
					(('dEval e env k) (sk-eval e env k l as))
					(('dArgs es env old h k) (sk-args es env old h k l))
					(('dGive env k) (sk-give env k))
					(('dRows rs bs env n) (sk-rows rs bs env n l))
					(('dPats qs env n m no e) (sk-pats qs env n m no e l))))
			# D is the open block. Blocks to come are the queue FRONT, then BACK reversed; OUT has the blocks done, the last one first
			(define-fn (sk-loop (fuel Nat) (d SDo) (l Nat) (as (List Nat)) (front (List SDo)) (back (List SDo)) (out (List OBlock))) (Option (List OBlock))
				(match fuel
					('Z 'None)
					(_
						(match (sk-step d l as)
							('mBad 'None)
							(('mGo c is) (sk-loop (nat-pred fuel) c (nat-add l (list-len is)) as front (sk-rev is back) out))
							(('mEnd t js)
								(let ((o `(Cons (oBlock ,(sk-state) ,t) ,out)) (b (sk-rev js back)) (m (nat-add l (list-len js))))
									(match front
										(('Cons c r) (sk-loop (nat-pred fuel) c m as r b o))
										('Nil
											(match (sk-rev b 'Nil)
												(('Cons a s) (sk-loop (nat-pred fuel) a m as s 'Nil o))
												('Nil `(Some ,(sk-rev o 'Nil))))))))))))
			# the parameters on the stack, only variables
			(define-fn (sk-params (q SPat) (env SEnv)) (Option SEnv)
				(match q
					('pNil `(Some ,env))
					(('pArg ('pVar x) r) (sk-params r `(vHas ,x ,env)))
					(('pArg 'pAny s) (sk-params s `(vAnon ,env)))
					(_ 'None)))
			(define-fn (sk-funs (fs (List SFun))) (Option (List SDo))
				(match fs
					('Nil '(Some Nil))
					(('Cons ('fun q e) r)
						(match (sk-funs r)
							('None 'None)
							(('Some is) (match (sk-params q '(vAnon vNone)) (('Some env) `(Some (Cons (dEval ,e ,env (kRet 1)) ,is))) ('None 'None)))))))
			(define-fn (sk-arities (fs (List SFun))) (List Nat) (match fs ('Nil 'Nil) (('Cons ('fun q _) r) `(Cons ,(sk-count q) ,(sk-arities r)))))
			# `None`: a function 0 not of 1 parameter, a parameter that is no variable, a variable, a function or a body that is not
			# there, a call with another number of arguments, a spine that is none, a constructor of 65536 or more or with 256 fields
			# or more
			(define-fn (sk-compile (fs (List SFun))) (Option (List OBlock))
				(match (sk-funs fs)
					(('Some ('Cons d is))
						(let ((as (sk-arities fs)))
							(match as
								(('Cons 1 _)
									(match (sk-loop (nat-pow2 64) d (nat-add (sk-first) (list-len fs)) as is 'Nil 'Nil)
										(('Some bs) `(Some ,(list-append (sk-io) bs)))
										('None 'None)))
								(_ 'None))))
					(_ 'None))))))
