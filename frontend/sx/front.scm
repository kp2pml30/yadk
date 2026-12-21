# The SX frontend: a program to blocks of YAIR with the dialect `sx`. The run starts in `lStart`, which calls function 0,
# and exits 0 if that is 'True, else 1

(define-library (frontend sx front)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (model yair sx)
		(frontend sx ast) (frontend sx gen) (frontend sx equal))
	(export sx-fs-front fs-blocks)
	(begin
		(define-sx sx-fs-front (sx-fs-gen sx-fs-equal)
			# A scope is the names of each value, the latest first; a word has none
			(define-fn (scope-idx (vs (List (List Nat))) (x Nat)) Idx
				(match vs ('Nil 'cz) (('Cons ns r) (if (vars-has ns x) 'cz `(s ,(scope-idx r x))))))
			# x is also the value y
			(define-fn (scope-same (vs (List (List Nat))) (x Nat) (y Nat)) (List (List Nat))
				(match vs
					('Nil 'Nil)
					(('Cons ns r) (if (vars-has ns y) `(Cons (Cons ,x ,ns) ,r) `(Cons ,ns ,(scope-same r x y))))))
			(define-fn (scope-bind (vs (List (List Nat))) (x Nat)) (List (List Nat)) `(Cons (Cons ,x Nil) ,vs))
			(define-fn (scope-binds (xs (List Nat)) (vs (List (List Nat)))) (List (List Nat))
				(match xs ('Nil vs) (('Cons x r) (scope-binds r (scope-bind vs x)))))
			(define-fn (scope-list (xs (List Nat)) (vs (List (List Nat)))) (IrList Idx)
				(match xs ('Nil 'nil) (('Cons x r) `(pair ,(scope-idx vs x) ,(scope-list r vs)))))

			(define-fn (fs-sig (xs (List Nat))) (IrList DTy) (match xs ('Nil 'nil) (('Cons _ r) `(pair dtSx ,(fs-sig r)))))
			(define-fn (fs-jump (l Lab) (xs (List Nat)) (vs (List (List Nat)))) (DTerm (SxOp Lab) (SxEff Lab))
				`(dOp (dAddr ,l ,(fs-sig xs)) nil (dJmp cz ,(scope-list xs `(Cons Nil ,vs)))))
			# the code of N; `rVar` is no operation but 1 more name
			(define-fn (fs-term (n Named) (vs (List (List Nat)))) (DTerm (SxOp Lab) (SxEff Lab))
				(match n
					(('nLet x v m)
						(match v
							(('rVar y) (fs-term m (scope-same vs x y)))
							(('rCell t xs) `(dOp (dCell ,t) ,(scope-list xs vs) ,(fs-term m (scope-bind vs x))))
							(('rField i y) `(dOp (dField ,i) (pair ,(scope-idx vs y) nil) ,(fs-term m (scope-bind vs x))))
							(('rLit t) `(dOp (dLit ,t) nil ,(fs-term m (scope-bind vs x))))))
					(('nCase x t a b)
						(let ((v3 `(Cons Nil (Cons Nil (Cons Nil ,vs)))))
							`(dOp dTag (pair ,(scope-idx vs x) nil) (dOp (dWord ,t) nil
								(dOp dEq (pair (s cz) (pair cz nil)) (dBr cz ,(fs-term a v3) ,(fs-term b v3)))))))
					(('nSame y z c d)
						(let ((w3 `(Cons Nil (Cons Nil (Cons Nil ,vs)))))
							`(dOp dTag (pair ,(scope-idx vs y) nil) (dOp dTag (pair (s ,(scope-idx vs z)) nil)
								(dOp dEq (pair (s cz) (pair cz nil)) (dBr cz ,(fs-term c w3) ,(fs-term d w3)))))))
					(('nGoto l xs) (fs-jump l xs vs))
					(('nTail f xs) (fs-jump `(lFn ,f) xs vs))
					(('nCall f xs l ys) `(dEff (dPush ,l) ,(scope-list ys vs) ,(fs-jump `(lFn ,f) xs vs)))
					(('nRet x) `(dOp dKont nil (dJmp cz (pair (s ,(scope-idx vs x)) nil))))))
			# the frame's values from i on, then the code T
			(define-fn (fs-slots (xs (List Nat)) (i Nat) (t (DTerm (SxOp Lab) (SxEff Lab)))) (DTerm (SxOp Lab) (SxEff Lab))
				(match xs ('Nil `(dEff (dDrop ,i) nil ,t)) (('Cons _ r) `(dOp (dSlot ,i) nil ,(fs-slots r (nat-inc i) t)))))
			(define-fn (fs-block (b NBlock)) (DBlock Lab DTy (DTerm (SxOp Lab) (SxEff Lab)))
				(match b
					(('nBlock l xs n) `(dBlock ,l ,(fs-sig xs) ,(fs-term n (scope-binds xs 'Nil))))
					(('nBack l x ys n)
						`(dBlock ,l (pair dtSx nil) ,(fs-slots ys 0 (fs-term n (scope-binds `(Cons ,x ,ys) 'Nil)))))))
			(define-fn (fs-irl (bs (List NBlock))) (IrList (DBlock Lab DTy (DTerm (SxOp Lab) (SxEff Lab))))
				(match bs ('Nil 'nil) (('Cons b r) `(pair ,(fs-block b) ,(fs-irl r)))))
			(define-fn (fs-start) (DTerm (SxOp Lab) (SxEff Lab)) '(dEff (dPush lDone) nil (dOp (dAddr (lFn 0) nil) nil (dJmp cz nil))))
			(define-fn (fs-done) (DTerm (SxOp Lab) (SxEff Lab))
				'(dOp dTag (pair cz nil) (dOp (dWord 1) nil (dOp dEq (pair (s cz) (pair cz nil))
					(dBr cz (dOp (dBit 0) nil (dExit cz)) (dOp (dBit 1) nil (dExit cz)))))))
			# the functions of a program, that of equality last if any function takes it
			(define-fn (fs-named (ns (List Nat)) (fs (List Fun)) (q Nat)) (List NBlock)
				(fs-funs (if (fs-equal? fs) (list-append fs `(Cons ,(fs-equal ns q) Nil)) fs) 0 q))
			(define-fn (fs-blocks (p Prog)) (IrList (DBlock Lab DTy (DTerm (SxOp Lab) (SxEff Lab))))
				(match p
					(('prog ns fs)
						`(pair (dBlock lStart nil ,(fs-start))
							(pair (dBlock lDone (pair dtSx nil) ,(fs-done)) ,(fs-irl (fs-named ns fs (list-len fs)))))))))))
