# SX functions to blocks over named variables. A block takes the variables free in it. A call that is not the last thing
# a function does saves the variables its return point needs in a frame. No label is counted: a block is named by its
# path in the function

(define-library (frontend sx gen)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (model yair sx)
		(frontend sx ast))
	(export sx-fs-gen vars-cup vars-free expr-free fs-gen fs-funs)
	(begin
		(define-sx sx-fs-gen (sx-fs-ast)
			(define-type Rhs (or ('rCell Nat (List Nat)) ('rField Nat Nat) ('rVar Nat) ('rLit Tree)))
			# `nCase x t A B`: A if x has tag t; `nSame x y A B`: A if x and y have the same; `nGoto L XS`; `nTail f XS`;
			# `nCall f XS L YS`: f at XS, returning to L with the frame YS; `nRet x`
			(define-type Named
				(or ('nLet Nat Rhs Named) ('nCase Nat Nat Named Named) ('nSame Nat Nat Named Named) ('nGoto Lab (List Nat))
					('nTail Nat (List Nat)) ('nCall Nat (List Nat) Lab (List Nat)) ('nRet Nat)))
			# `nBlock L XS T`: a block; `nBack L x YS T`: a return point, x the result and YS the frame, which it drops
			(define-type NBlock (or ('nBlock Lab (List Nat) Named) ('nBack Lab Nat (List Nat) Named)))
			# code and the blocks it jumps to
			(define-type Gen (or ('gen Named (List NBlock))))
			# where a value goes: to the caller, or as x to the block `L` of the parameters x and YS
			(define-type Kont (or 'kRet ('kGo Lab Nat (List Nat))))
			# what a pattern does in order: `pTest x t`, fail unless x has tag t; `pLoad y x i`, y is field i of x;
			# `pSame y x`, y is x
			(define-type Step (or ('pTest Nat Nat) ('pLoad Nat Nat Nat) ('pSame Nat Nat)))

			(define-fn (vars-has (l (List Nat)) (x Nat)) Bool
				(match l ('Nil 'False) (('Cons y r) (if (nat-eq x y) 'True (vars-has r x)))))
			(define-fn (vars-cut (l (List Nat)) (x Nat)) (List Nat)
				(match l ('Nil 'Nil) (('Cons y r) (if (nat-eq x y) (vars-cut r x) `(Cons ,y ,(vars-cut r x))))))
			(define-fn (vars-cup (a (List Nat)) (b (List Nat))) (List Nat)
				(match a ('Nil b) (('Cons x r) (if (vars-has b x) (vars-cup r b) `(Cons ,x ,(vars-cup r b))))))
			(define-fn (vars-minus (a (List Nat)) (b (List Nat))) (List Nat)
				(match a ('Nil 'Nil) (('Cons x r) (if (vars-has b x) (vars-minus r b) `(Cons ,x ,(vars-minus r b))))))
			(define-fn (vars-free-rhs (v Rhs)) (List Nat)
				(match v
					(('rCell _ xs) (vars-cup xs 'Nil))
					((or ('rField _ x) ('rVar x)) `(Cons ,x Nil))
					(('rLit _) 'Nil)))
			(define-fn (vars-free (n Named)) (List Nat)
				(match n
					(('nLet x v m) (vars-cup (vars-free-rhs v) (vars-cut (vars-free m) x)))
					(('nCase x _ a b) (vars-cup `(Cons ,x Nil) (vars-cup (vars-free a) (vars-free b))))
					(('nSame x y a b) (vars-cup `(Cons ,x (Cons ,y Nil)) (vars-cup (vars-free a) (vars-free b))))
					((or ('nGoto _ xs) ('nTail _ xs)) (vars-cup xs 'Nil))
					(('nCall _ xs _ ys) (vars-cup xs ys))
					(('nRet x) `(Cons ,x Nil))))
			(define-fn (pat-binds (p Pat)) (List Nat)
				(match p
					((or 'pAny 'pNil) 'Nil)
					(('pVar y) `(Cons ,y Nil))
					(('pCon _ q) (pat-binds q))
					(('pSkip q) (pat-binds q))
					(('pArg y q r) `(Cons ,y ,(list-append (pat-binds q) (pat-binds r))))
					(('pOr q r) (list-append (pat-binds q) (pat-binds r)))))
			(define-fn (expr-free (e Expr)) (List Nat)
				(match e
					(('eVar x) `(Cons ,x Nil))
					(('eCall _ xs) (vars-cup xs 'Nil))
					(('eEqual x y) (vars-cup `(Cons ,x Nil) `(Cons ,y Nil)))
					(('eLet x a b) (vars-cup (expr-free a) (vars-cut (expr-free b) x)))
					(('eCon x _ ys a) (vars-cup ys (vars-cut (expr-free a) x)))
					(('eLit x _ a) (vars-cut (expr-free a) x))
					(('eMatch x p a b) (vars-cup `(Cons ,x Nil) (vars-cup (vars-minus (expr-free a) (pat-binds p)) (expr-free b))))
					(('eLast x p a) (vars-cup `(Cons ,x Nil) (vars-minus (expr-free a) (pat-binds p))))
					(('eSame x y a b) (vars-cup `(Cons ,x (Cons ,y Nil)) (vars-cup (expr-free a) (expr-free b))))))

			(define-fn (steps-after (s (List Step)) (ls (List (List Step)))) (List (List Step))
				(match ls ('Nil 'Nil) (('Cons l r) `(Cons ,(list-append s l) ,(steps-after s r)))))
			(define-fn (steps-cross (as (List (List Step))) (bs (List (List Step)))) (List (List Step))
				(match as ('Nil 'Nil) (('Cons a r) (list-append (steps-after a bs) (steps-cross r bs)))))
			# the alternatives of P at x, a spine at x's field i on
			(define-fn (pat-alts (p Pat) (x Nat) (i Nat)) (List (List Step))
				(match p
					((or 'pAny 'pNil) '(Cons Nil Nil))
					(('pVar y) `(Cons (Cons (pSame ,y ,x) Nil) Nil))
					(('pCon t q) (steps-after `(Cons (pTest ,x ,t) Nil) (pat-alts q x 0)))
					(('pArg y q r)
						(steps-cross (steps-after `(Cons (pLoad ,y ,x ,i) Nil) (pat-alts q y 0)) (pat-alts r x (nat-inc i))))
					(('pSkip r) (pat-alts r x (nat-inc i)))
					(('pOr q r) (list-append (pat-alts q x i) (pat-alts r x i)))))
			# whether at most 1 step can fail
			(define-fn (steps-once (s (List Step)) (seen Bool)) Bool
				(match s
					('Nil 'True)
					(('Cons (or ('pLoad _ _ _) ('pSame _ _)) r) (steps-once r seen))
					(('Cons ('pTest _ _) r) (if seen 'False (steps-once r 'True)))))
			(define-fn (steps-code (s (List Step)) (yes Named) (no Named)) Named
				(match s
					('Nil yes)
					(('Cons ('pTest x t) r) `(nCase ,x ,t ,(steps-code r yes no) ,no))
					(('Cons ('pLoad y x i) r) `(nLet ,y (rField ,i ,x) ,(steps-code r yes no)))
					(('Cons ('pSame y x) r) `(nLet ,y (rVar ,x) ,(steps-code r yes no)))))
			# the steps of a pattern that matches
			(define-fn (steps-bind (s (List Step)) (yes Named)) Named
				(match s
					('Nil yes)
					(('Cons ('pTest _ _) r) (steps-bind r yes))
					(('Cons ('pLoad y x i) r) `(nLet ,y (rField ,i ,x) ,(steps-bind r yes)))
					(('Cons ('pSame y x) r) `(nLet ,y (rVar ,x) ,(steps-bind r yes)))))
			# code that may be copied: a jump to `L`, which holds N, unless N is as short
			(define-fn (fs-share (l Lab) (n Named)) Gen
				(match n
					((or ('nGoto _ _) ('nRet _)) `(gen ,n Nil))
					(_ (let ((xs (vars-free n))) `(gen (nGoto ,l ,xs) (Cons (nBlock ,l ,xs ,n) Nil))))))
			# 1 alternative before the code of the others: that code is copied per test
			(define-fn (fs-alt (s (List Step)) (l Lab) (yes Named) (rest Gen)) Gen
				(match rest
					(('gen no bs)
						(if (steps-once s 'False)
							`(gen ,(steps-code s yes no) ,bs)
							(match (fs-share l no) (('gen go cs) `(gen ,(steps-code s yes go) ,(list-append cs bs))))))))
			(define-fn (fs-alts (as (List (List Step))) (l Lab) (yes Named) (no Named)) Gen
				(match as
					('Nil `(gen ,no Nil))
					(('Cons s r) (fs-alt s l yes (fs-alts r `(lSub 0 ,l) yes no)))))
			# the last alternative is not tested
			(define-fn (fs-last (as (List (List Step))) (l Lab) (yes Named)) Gen
				(match as
					('Nil `(gen ,yes Nil))
					(('Cons s r)
						(match r
							('Nil `(gen ,(steps-bind s yes) Nil))
							(('Cons _ _) (fs-alt s l yes (fs-last r `(lSub 0 ,l) yes)))))))
			# the code of an arm for its alternatives: shared if there is more than 1
			(define-fn (fs-arm (as (List (List Step))) (l Lab) (n Named)) Gen
				(match as (('Cons _ ('Cons _ _)) (fs-share l n)) (_ `(gen ,n Nil))))

			(define-fn (kont-vars (k Kont)) (List Nat) (match k ('kRet 'Nil) (('kGo _ _ ys) ys)))
			(define-fn (fs-call (f Nat) (xs (List Nat)) (l Lab) (k Kont)) Gen
				(match k
					('kRet `(gen (nTail ,f ,xs) Nil))
					(('kGo m x ys) `(gen (nCall ,f ,xs ,l ,ys) (Cons (nBack ,l ,x ,ys (nGoto ,m (Cons ,x ,ys))) Nil)))))
			# x is the result of f at XS in the code of G
			(define-fn (fs-bind (f Nat) (xs (List Nat)) (l Lab) (x Nat) (g Gen)) Gen
				(match g
					(('gen n bs)
						(let ((ys (vars-cut (vars-free n) x))) `(gen (nCall ,f ,xs ,l ,ys) (Cons (nBack ,l ,x ,ys ,n) ,bs))))))
			(define-fn (fs-let (x Nat) (v Rhs) (g Gen)) Gen (match g (('gen n bs) `(gen (nLet ,x ,v ,n) ,bs))))
			# A's value goes to the block l of B's code
			(define-fn (fs-join (l Lab) (x Nat) (ys (List Nat)) (a Gen) (b Gen)) Gen
				(match a
					(('gen n bs) (match b (('gen m cs) `(gen ,n (Cons (nBlock ,l (Cons ,x ,ys) ,m) ,(list-append bs cs))))))))
			(define-fn (gen-code (g Gen)) Named (match g (('gen n _) n)))
			(define-fn (gen-blocks (g Gen)) (List NBlock) (match g (('gen _ bs) bs)))
			# the code of E, its value going to k, with blocks named below l; q the function of equality
			(define-fn (fs-gen (e Expr) (l Lab) (k Kont) (q Nat)) Gen
				(match e
					(('eVar x) (match k ('kRet `(gen (nRet ,x) Nil)) (('kGo m _ ys) `(gen (nGoto ,m (Cons ,x ,ys)) Nil))))
					(('eCall f xs) (fs-call f xs l k))
					(('eEqual x y) (fs-call q `(Cons ,x (Cons ,y Nil)) l k))
					(('eCon x t ys a) (fs-let x `(rCell ,t ,ys) (fs-gen a l k q)))
					(('eLit x t a) (fs-let x `(rLit ,t) (fs-gen a l k q)))
					(('eLet x a b)
						(match a
							(('eVar y) (fs-let x `(rVar ,y) (fs-gen b `(lSub 1 ,l) k q)))
							(('eCall f xs) (fs-bind f xs l x (fs-gen b `(lSub 1 ,l) k q)))
							(('eEqual y z) (fs-bind q `(Cons ,y (Cons ,z Nil)) l x (fs-gen b `(lSub 1 ,l) k q)))
							(_
								(let ((ys (vars-cut (vars-cup (expr-free b) (kont-vars k)) x)))
									(fs-join l x ys (fs-gen a `(lSub 2 ,l) `(kGo ,l ,x ,ys) q) (fs-gen b `(lSub 1 ,l) k q))))))
					(('eMatch x p a b)
						(let* ((as (pat-alts p x 0)) (ga (fs-gen a `(lSub 1 ,l) k q)) (gb (fs-gen b `(lSub 2 ,l) k q))
								(yes (fs-arm as `(lSub 3 ,l) (gen-code ga)))
								(all (fs-alts as `(lSub 4 ,l) (gen-code yes) (gen-code gb))))
							`(gen ,(gen-code all) ,(list-append (gen-blocks all)
								(list-append (gen-blocks yes) (list-append (gen-blocks ga) (gen-blocks gb)))))))
					(('eLast y s c)
						(let* ((bs (pat-alts s y 0)) (gc (fs-gen c `(lSub 1 ,l) k q))
								(arm (fs-arm bs `(lSub 3 ,l) (gen-code gc)))
								(end (fs-last bs `(lSub 4 ,l) (gen-code arm))))
							`(gen ,(gen-code end) ,(list-append (gen-blocks end) (list-append (gen-blocks arm) (gen-blocks gc))))))
					(('eSame x y a b)
						(let* ((g1 (fs-gen a `(lSub 1 ,l) k q)) (g2 (fs-gen b `(lSub 2 ,l) k q)))
							`(gen (nSame ,x ,y ,(gen-code g1) ,(gen-code g2)) ,(list-append (gen-blocks g1) (gen-blocks g2)))))))
			(define-fn (fs-fun (f Fun) (i Nat) (q Nat)) (List NBlock)
				(match f
					(('fun xs e)
						(match (fs-gen e `(lSub 5 (lFn ,i)) 'kRet q) (('gen n bs) `(Cons (nBlock (lFn ,i) ,xs ,n) ,bs))))))
			# the blocks of the functions FS, the first of number i
			(define-fn (fs-funs (fs (List Fun)) (i Nat) (q Nat)) (List NBlock)
				(match fs ('Nil 'Nil) (('Cons f r) (list-append (fs-fun f i q) (fs-funs r (nat-inc i) q))))))))
