# The baseline compiler: functions of frontend/sx/source to blocks of YAIR with objects, 1 block at a time, in the order of
# their numbers. A value ('T V ...) is an object with the fields in its slots and 1 word of octets, 256 T + the number of
# fields. In a block the value just made is at 1, the frame that the function returns to at 2 and the variables, by depth,
# from 3 on: the levels, n of them. A frame holds the block to return to, then the levels of the caller

(define-library (frontend sx baseline compile)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(model yair object syntax) (frontend sx source syntax) (frontend sx baseline io))
	(export sx-baseline sb-compile)
	(begin
		(define-sx sx-baseline (sx-baseline-io sx-source)
			# the names of variables, the latest first
			(define-type SEnv (or 'vNone ('vHas Nat Nat SEnv)))
			(define-type SHead (or ('hCon Nat) ('hCall Nat)))
			# what a value is for: the result; block l with n levels; a variable; the arguments after XS, which has the last one
			# first, of a head that had n levels; a match
			(define-type SKont
				(or 'kRet ('kJoin Nat Nat) ('kLet Nat SExp SEnv SKont) ('kArg SHead SExp SEnv (List Nat) Nat SKont)
					('kMatch (List SRow) SExp SEnv SKont)))
			# a pattern for the value at a name; patterns for the fields of that value from i on
			(define-type SAt (or ('at SPat Nat) ('fields SPat Nat Nat)))
			# what is next in the open block. `dArgs` has the levels before the head and now, `dPats` where a failure goes and the
			# body for a success
			(define-type SDo
				(or ('dEval SExp SEnv Nat SKont) ('dArgs SHead SExp SEnv (List Nat) Nat Nat SKont) ('dGive Nat Nat SKont)
					('dRows Nat (List SRow) SExp SEnv Nat SKont) ('dPats (List SAt) SEnv Nat OTerm SExp SKont) ('dEnd OTerm)))
			# a block to come: the number of its parameters, its first steps, the last one first, and what is next
			(define-type SItem (or ('item Nat (List OStep) SDo)))
			(define-type SMove (or 'mBad ('mGo (List OStep) SDo (List SItem))))
			# the numbers of parameters of the functions, by the bits of the function's number
			(define-type SArity (or 'aNone ('aHas (Option Nat) SArity SArity)))

			(define-fn (sb-rev (l (List t)) (acc (List t))) (List t) (match l ('Nil acc) (('Cons x r) (sb-rev r `(Cons ,x ,acc)))))
			(define-fn (sb-name (env SEnv) (x Nat)) (Option Nat)
				(match env ('vNone 'None) (('vHas y p r) (if (nat-eq x y) `(Some ,p) (sb-name r x)))))
			(define-fn (sb-body (bs SExp) (j Nat)) (Option SExp)
				(match bs (('eArg b r) (match j ('Z `(Some ,b)) (_ (sb-body r (nat-pred j))))) (_ 'None)))
			(define-fn (sb-count (q SPat)) Nat (match q (('pArg _ r) (nat-inc (sb-count r))) (_ 0)))
			(define-fn (sb-arity-put (as SArity) (f Nat) (k Nat)) SArity
				(match f
					('Z (match as ('aNone `(aHas (Some ,k) aNone aNone)) (('aHas _ a b) `(aHas (Some ,k) ,a ,b))))
					(('B0 g) (match as ('aNone `(aHas None ,(sb-arity-put 'aNone g k) aNone)) (('aHas o c d) `(aHas ,o ,(sb-arity-put c g k) ,d))))
					(('B1 h) (match as ('aNone `(aHas None aNone ,(sb-arity-put 'aNone h k))) (('aHas p u v) `(aHas ,p ,u ,(sb-arity-put v h k)))))))
			(define-fn (sb-arity (as SArity) (f Nat)) (Option Nat)
				(match as ('aNone 'None) (('aHas o a b) (match f ('Z o) (('B0 g) (sb-arity a g)) (('B1 h) (sb-arity b h))))))
			(define-fn (sb-arities (fs (List SFun)) (f Nat) (as SArity)) SArity
				(match fs ('Nil as) (('Cons ('fun q _) r) (sb-arities r (nat-inc f) (sb-arity-put as f (sb-count q))))))

			# the names from i on, n of them
			(define-fn (sb-names (n Nat) (i Nat)) (List Nat) (match n ('Z 'Nil) (_ `(Cons ,i ,(sb-names (nat-pred n) (nat-inc i))))))
			(define-fn (sb-const (x Nat) (c Nat) (os (List OStep))) (List OStep) `(Cons (sLet ,x (oB (bConst 64 ,c))) ,os))
			# XS to the slots from i on of the object at 1, by way of the name c
			(define-fn (sb-sets (xs (List Nat)) (i Nat) (c Nat) (os (List OStep))) (List OStep)
				(match xs ('Nil os) (('Cons x r) (sb-sets r (nat-inc i) c `(Cons (sDo (oSet 1 ,c ,x)) ,(sb-const c i os))))))
			# the levels n, .., 1 from the frame at 2, itself level 1
			(define-fn (sb-gets (n Nat) (c Nat) (os (List OStep))) (List OStep)
				(match n ('Z os) (_ (sb-gets (nat-pred n) c `(Cons (sLet ,(nat-inc n) (oGet 2 ,c)) ,(sb-const c n os))))))
			(define-fn (sb-tag (t Nat) (k Nat)) (Option Nat)
				(if (bool-and (nat-lt t 65536) (nat-lt k 256)) `(Some ,(nat-add k (nat-mul 256 t))) 'None))

			(define-fn (sb-eval (e SExp) (env SEnv) (n Nat) (k SKont) (os (List OStep))) SMove
				(match e
					(('eVar x) (match (sb-name env x) (('Some p) `(mGo ,os (dGive ,p ,n ,k) Nil)) ('None 'mBad)))
					(('eLet y a b) `(mGo ,os (dEval ,a ,env ,n (kLet ,y ,b ,env ,k)) Nil))
					(('eCon t xs) `(mGo ,os (dArgs (hCon ,t) ,xs ,env Nil ,n ,n ,k) Nil))
					(('eCall f ys) `(mGo ,os (dArgs (hCall ,f) ,ys ,env Nil ,n ,n ,k) Nil))
					(('eMatch c rs bs) `(mGo ,os (dEval ,c ,env ,n (kMatch ,rs ,bs ,env ,k)) Nil))
					(_ 'mBad)))
			# ref_new of r slots and b octets, then the blocks to come IS, the first with the object
			(define-fn (sb-new (r Nat) (b Nat) (n Nat) (l Nat) (os (List OStep)) (is (List SItem))) SMove
				(let* ((x (nat-add n 2)) (y (nat-add n 3)))
					`(mGo ,(sb-const y b (sb-const x r os)) (dEnd (oNew ,x ,y ,l ,(sb-names n 2) ,(sb-failed) Nil)) ,is)))
			(define-fn (sb-con (t Nat) (xs (List Nat)) (m Nat) (n Nat) (k SKont) (l Nat) (os (List OStep))) SMove
				(let ((r (list-len xs)))
					(match (sb-tag t r)
						('None 'mBad)
						(('Some w)
							(let* ((x (nat-add n 2)) (y (nat-add n 3)))
								(sb-new r 8 n l os
									`(Cons (item ,(nat-inc n) (Cons (sDo (oStore 8 1 ,x ,y)) ,(sb-const y w (sb-const x 0 (sb-sets xs 0 x 'Nil)))) (dGive 1 ,m ,k))
										Nil)))))))
			(define-fn (sb-call (f Nat) (xs (List Nat)) (m Nat) (n Nat) (k SKont) (l Nat) (os (List OStep))) SMove
				(let ((g (nat-add f (sb-first))))
					(match k
						('kRet `(mGo ,os (dEnd (oJump ,g (Cons 1 (Cons 2 ,xs)))) Nil))
						(_
							(let* ((x (nat-add n 2)) (y (nat-add n 3)) (b (nat-inc l)))
								(sb-new (nat-inc m) 0 n l os
									`(Cons
										(item ,(nat-inc n)
											,(sb-sets `(Cons ,y ,(sb-names m 2)) 0 x `(Cons (sLet ,y (oToAny ,y)) (Cons (sLet ,y (oAddr ,b)) Nil)))
											(dEnd (oJump ,g (Cons 1 (Cons 1 ,xs)))))
										(Cons (item 2 ,(sb-gets m (nat-add m 2) 'Nil) (dGive 1 ,m ,k)) Nil))))))))
			(define-fn (sb-args (h SHead) (es SExp) (env SEnv) (xs (List Nat)) (m Nat) (n Nat) (k SKont) (as SArity) (l Nat) (os (List OStep))) SMove
				(match es
					(('eArg e r) `(mGo ,os (dEval ,e ,env ,n (kArg ,h ,r ,env ,xs ,m ,k)) Nil))
					('eNil
						(let ((ys (sb-rev xs 'Nil)))
							(match h
								(('hCon t) (sb-con t ys m n k l os))
								(('hCall f)
									(match (sb-arity as f)
										(('Some a) (if (nat-eq a (list-len ys)) (sb-call f ys m n k l os) 'mBad))
										('None 'mBad))))))
					(_ 'mBad)))
			# the value at p for k. What is at 1 gets a level where it is not used up at once
			(define-fn (sb-give (p Nat) (n Nat) (k SKont) (l Nat) (os (List OStep))) SMove
				(let ((x (nat-add n 2)))
					(match k
						('kRet
							`(mGo (Cons (sLet ,x (oCast ,(sb-back) ,x)) (Cons (sLet ,x (oGet 2 ,x)) ,(sb-const x 0 os)))
								(dEnd (oJumpInd ,x (Cons ,p (Cons 2 Nil)))) Nil))
						(('kJoin b m) `(mGo ,os (dEnd (oJump ,b (Cons ,p ,(sb-names m 2)))) Nil))
						(_
							(if (nat-eq p 1) `(mGo (Cons (sLet ,x (oToAny 1)) ,os) (dGive ,x ,(nat-inc n) ,k) Nil)
								(match k
									(('kLet y e env c) `(mGo ,os (dEval ,e (vHas ,y ,p ,env) ,n ,c) Nil))
									(('kArg h r env xs j c) `(mGo ,os (dArgs ,h ,r ,env (Cons ,p ,xs) ,j ,n ,c) Nil))
									(('kMatch rs bs env c)
										(match c
											((or 'kRet ('kJoin _ _)) `(mGo ,os (dRows ,p ,rs ,bs ,env ,n ,c) Nil))
											(_ `(mGo ,os (dRows ,p ,rs ,bs ,env ,n (kJoin ,l ,n)) (Cons (item ,(nat-inc n) Nil (dGive 1 ,n ,c)) Nil)))))
									(_ 'mBad)))))))
			(define-fn (sb-rows (p Nat) (rs (List SRow)) (bs SExp) (env SEnv) (n Nat) (k SKont) (l Nat) (os (List OStep))) SMove
				(match rs
					('Nil `(mGo ,os (dEnd (oJump ,(sb-failed) Nil)) Nil))
					(('Cons ('row q j) r)
						(match (sb-body bs j)
							('None 'mBad)
							(('Some e)
								(match r
									('Nil `(mGo ,os (dPats (Cons (at ,q ,p) Nil) ,env ,n (oJump ,(sb-failed) Nil) ,e ,k) Nil))
									(_
										`(mGo ,os (dPats (Cons (at ,q ,p) Nil) ,env ,n (oJump ,l (Cons 1 ,(sb-names n 2))) ,e ,k)
											(Cons (item ,(nat-inc n) Nil (dRows ,p ,r ,bs ,env ,n ,k)) Nil)))))))))
			(define-fn (sb-pats (qs (List SAt)) (env SEnv) (n Nat) (no OTerm) (e SExp) (k SKont) (os (List OStep))) SMove
				(let* ((x (nat-add n 2)) (y (nat-add n 3)))
					(match qs
						('Nil `(mGo ,os (dEval ,e ,env ,n ,k) Nil))
						(('Cons ('at 'pAny _) r) `(mGo ,os (dPats ,r ,env ,n ,no ,e ,k) Nil))
						(('Cons ('at ('pVar v) p) r) `(mGo ,os (dPats ,r (vHas ,v ,p ,env) ,n ,no ,e ,k) Nil))
						(('Cons ('at ('pCon t fs) p) r)
							(match (sb-tag t (sb-count fs))
								('None 'mBad)
								(('Some w)
									`(mGo
										(Cons (sIf ,x ,no)
											(Cons (sLet ,x (oB (bEq ,x ,y))) ,(sb-const y w `(Cons (sLet ,x (oLoad 8 ,p ,x)) ,(sb-const x 0 os)))))
										(dPats (Cons (fields ,fs ,p 0) ,r) ,env ,n ,no ,e ,k) Nil))))
						(('Cons ('fields 'pNil _ _) r) `(mGo ,os (dPats ,r ,env ,n ,no ,e ,k) Nil))
						(('Cons ('fields ('pArg 'pAny s) p i) r) `(mGo ,os (dPats (Cons (fields ,s ,p ,(nat-inc i)) ,r) ,env ,n ,no ,e ,k) Nil))
						(('Cons ('fields ('pArg q s) p i) r)
							`(mGo (Cons (sLet ,x (oGet ,p ,x)) ,(sb-const x i os))
								(dPats (Cons (at ,q ,x) (Cons (fields ,s ,p ,(nat-inc i)) ,r)) ,env ,(nat-inc n) ,no ,e ,k) Nil))
						(_ 'mBad))))
			# 1 step in the open block, whose steps are OS; l is the number of the next block to come
			(define-fn (sb-step (d SDo) (as SArity) (l Nat) (os (List OStep))) SMove
				(match d
					(('dEval e env n k) (sb-eval e env n k os))
					(('dArgs h es env xs m n k) (sb-args h es env xs m n k as l os))
					(('dGive p n k) (sb-give p n k l os))
					(('dRows p rs bs env n k) (sb-rows p rs bs env n k l os))
					(('dPats qs env n no e k) (sb-pats qs env n no e k os))
					(('dEnd _) 'mBad)))

			# the open block has J parameters and the steps OS. Blocks to come are the queue FRONT, then BACK reversed; OUT has the
			# blocks done, the last one first
			(define-fn (sb-loop (fuel Nat) (d SDo) (j Nat) (os (List OStep)) (as SArity) (l Nat) (front (List SItem)) (back (List SItem)) (out (List OBlock)))
				(Option (List OBlock))
				(match fuel
					('Z 'None)
					(_
						(match d
							(('dEnd t)
								(let ((o `(Cons (oBlock ,(list-rep j 'oAny) ,(sb-close os t)) ,out)))
									(match front
										(('Cons ('item i ps c) r) (sb-loop (nat-pred fuel) c i ps as l r back o))
										('Nil
											(match (sb-rev back 'Nil)
												(('Cons ('item u qs a) s) (sb-loop (nat-pred fuel) a u qs as l s 'Nil o))
												('Nil `(Some ,(sb-rev o 'Nil))))))))
							(_
								(match (sb-step d as l os)
									(('mGo ws b is) (sb-loop (nat-pred fuel) b j ws as (nat-add l (list-len is)) front (sb-rev is back) out))
									('mBad 'None)))))))
			# the patterns Q of parameters, at the names from i on
			(define-fn (sb-params (q SPat) (i Nat)) (Option (List SAt))
				(match q
					('pNil '(Some Nil))
					(('pArg a r) (match (sb-params r (nat-inc i)) (('Some l) `(Some (Cons (at ,a ,i) ,l))) ('None 'None)))
					(_ 'None)))
			(define-fn (sb-funs (fs (List SFun))) (Option (List SItem))
				(match fs
					('Nil '(Some Nil))
					(('Cons ('fun q e) r)
						(match (sb-funs r)
							('None 'None)
							(('Some is)
								(match (sb-params q 3)
									('None 'None)
									(('Some qs)
										(let ((n (nat-inc (sb-count q))))
											`(Some (Cons (item ,(nat-inc n) Nil (dPats ,qs vNone ,n (oJump ,(sb-failed) Nil) ,e kRet)) ,is))))))))))
			# `None`: a program without a main of 1 parameter, or with a variable, a function or a body that is not there, a call
			# with another number of arguments than the function takes, a spine that is none, a constructor of 65536 or more or with
			# 256 fields or more
			(define-fn (sb-compile (fs (List SFun))) (Option (List OBlock))
				(let ((as (sb-arities fs 0 'aNone)))
					(match (sb-arity as 0)
						(('Some 1)
							(match (sb-funs fs)
								(('Some ('Cons ('item j os d) is))
									(match (sb-loop (nat-pow2 64) d j os as (nat-add (sb-first) (list-len fs)) is 'Nil 'Nil)
										(('Some bs) `(Some ,(list-append (sb-io) bs)))
										('None 'None)))
								(_ 'None)))
						(_ 'None)))))))
