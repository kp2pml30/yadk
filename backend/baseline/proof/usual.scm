# What the loop asks of an item of rank 0 by its op alone, from what `blt_let` and the others say it is
(define-library (backend baseline proof usual)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le add-theorem)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof bodyruns) add-closed)
		(prefix (only (backend baseline proof bodyruns) F) backend/baseline/proof/bodyruns:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/usual"))
		(import-unit F backend/baseline/proof/bodyruns:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define up (offset "blc_up"))
		(define fork (offset "blc_op-branch"))
		(define (low i) (str "((pNat " i #" /\ ~ " i #" = mz) /\ paLT " i " blc_up)"))
		(define (op i) (str "(" (low i) #" /\ ~ " i " = blc_op_branch)"))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (eexs names p) (foldr (λ (x p) `(!! eex ,x ,p)) p names))
		(def F bli_usual ((F class) (dummy i r set)) wff (str #"E. i E. r (F = pr i r /\ " (op "i") ")"))

		# --Sets
		(theorem F bli_setC ((A B class)) "A = B -> (xSet A <-> xSet B)" (proof (by congr)))
		(theorem F bli_pairC ((A B C D class)) #"A = C /\ B = D -> (xSet (pr A B) <-> xSet (pr C D))" (proof (by congr)))
		(theorem F bli_pairSet ((A B class) (bound a b set)) #"xSet A /\ xSet B -> xSet (pr A B)"
			(named `(!! opsUse a anl (!! opsUse b (Lsyl anr anl) (mpbid (Lsyl bli_pairC (iand anlr anr)) (La1i (xSetP xSetS xSetS)))))))
		(define a-set '(La1i xSetS))
		(define (pairs . xs) (foldr (λ (x r) (if r `(Lsyl bli_pairSet (iand ,x ,r)) x)) #false xs))
		(define (natv-set p) `(Lsyl blr_natSet (Lsyl natvNat ,p)))

		# --The numbers of the ops
		(theorem F bli_opC ((I J class)) (str "I = J -> (" (op "I") " <-> " (op "J") ")") (proof (by congr)))
		(define (op-lemma k) (string->symbol (str "bli_op" (number->string k))))
		(define let-ops '(1 2 3 4 5 6 7 8 9 10 11 12 13 16 17 18 23 24 25 26 27 28 29 30 31 32 33 34 35 36))
		(define F
			(fold (λ (F k)
					(add-theorem F (op-lemma k) '((I class)) (str "I = " (number-text k) " -> " (op "I"))
						`(mpbird bli_opC (La1i (iani (iani (iani ,(bkM-nat k) ,(ne k 0)) ,(bkM-lt k up)) ,(ne k fork))))))
				F (append let-ops '(14 15 20 21 22))))
		(theorem F bli_usualC ((F I R class) (i r set)) (str #"i = I /\ r = R -> ((F = pr i r /\ " (op "i") #") <-> (F = pr I R /\ " (op "I") "))") (proof (by congr)))
		(theorem F bli_usualSet ((F class) (bound i r set)) (str #"(F = pr i r /\ " (op "i") ") -> bli_usual F") (named (ex '(i r) 'Lid)))
		(theorem F bli_usualOf ((F R class) (bound i r set)) (str #"xSet R /\ (F = pr i R /\ " (op "i") ") -> bli_usual F")
			(named `(!! opsUse r anl (Lsyl (!! bli_usualSet i r) (mpbird (Lsyl bli_usualC (iand ,same anr)) anlr)))))

		# --Which op each kind of item has: a tree of the disjuncts, with the way to the equation
		(define (split tree p)
			(if (pair? (car tree))
				`(Lmpd ,p (eord (exp ,(split (car tree) 'anr)) (exp ,(split (cadr tree) 'anr))))
				`(Lsyl ,(op-lemma (cadr tree)) ,(apply pth (cons p (cddr tree))))))
		(define (chain . leaves) (foldr (λ (l r) (if r (list l r) l)) #false leaves))
		(define (is k . way) (append (list 'is k) way))
		(theorem F bli_noneOp ((I N B V G W class) (bound m k set)) (str "blt_none I N B V G W -> " (op "I"))
			(named (eexs '(m k) (split (chain (is 1 'anl) (is 2 'anl)) 'anr))))
		(theorem F bli_unaryOp ((D I N V Y G W class) (bound m k t set)) (str "blt_unary D I N V Y G W -> " (op "I"))
			(named (eexs '(m k) (split (apply chain (map (λ (k) (is k 'anl)) '(7 8 9 10 32 34 11 12 13 18))) 'anr))))
		(theorem F bli_binaryOp ((D I N Y X G W class) (bound m set)) (str "blt_binary D I N Y X G W -> " (op "I"))
			(let* ((leaf (λ (k) (is k 'anl)))
					(or-else (λ (one others) (λ (p) `(Lmpd ,p (eord (exp ,(one 'anr)) (exp ,(others 'anr)))))))
					(at (λ (tree . way) (λ (p) (split tree (apply pth (cons p way))))))
					(more (or-else (at (chain (leaf 26) (leaf 27) (leaf 28)) 'anr)
						(or-else (λ (p) ((or-else (at (chain (leaf 29) (leaf 30) (leaf 31) (leaf 35) (leaf 36)) 'anr) (at (leaf 33))) (snd p)))
							(at (chain (leaf 5) (leaf 6)))))))
				(named (eexs '(m) ((fold (λ (r k) (or-else (at (leaf k)) r)) more '(25 24 23 4 3)) 'anr)))))
		(theorem F bli_ternaryOp ((I Y X U G W class)) (str "blt_ternary I Y X U G W -> " (op "I")) (split (chain (is 16 'anl) (is 17 'anl)) 'anl))

		# --The items
		(define rest-set (pairs a-set (natv-set (on 'anl 'anr 'anl)) '(La1i (xSetP xSetS (xSetP xSetS (xSetP xSetS xSetS))))))
		(theorem F bli_letOp ((D G W I N B C E V class) (bound y x u set))
			(str "(blt_none I N B V G W \\/ E. y ((blt_isName y /\\ natv y = B) /\\ (blt_unary D I N V y G W \\/ E. x ((blt_isName x /\\ natv x = C) /\\ "
				"(blt_binary D I N y x G W \\/ E. u ((blt_isName u /\\ natv u = E) /\\ blt_ternary I y x u G W)))))) -> " (op "I"))
			(named `(eori bli_noneOp (!! eex y (Lsyl (eori bli_unaryOp (!! eex x (Lsyl (eori bli_binaryOp (!! eex u (Lsyl bli_ternaryOp anr))) anr))) anr)))))
		(define F (add-closed F 'bli_usualLet '((D F X G W class) (dummies i n b c a v y m u set)) "blt_let D F X G W -> bli_usual F"
			(named (eexs '(i n b c a v) `(Lsyl bli_usualOf (iand ,rest-set (iand ,(on 'anl 'anl) (Lsyl (!! bli_letOp y m u) anr))))))))
		(define F (add-closed F 'bli_usualDo '((F G class) (dummies i n a d v m y x set)) "blt_do F G -> bli_usual F"
			(let ((names (on 'anl 'anl 'anr)))
				(named (eexs '(i n a d v m y x) `(Lsyl bli_usualOf (iand
					,(pairs a-set a-set (natv-set (fst (fst names))) (natv-set (fst (snd names))) '(La1i (xSetP xSetS xSetS)))
					(iand ,(on 'anl 'anl 'anl) ,(split (chain (is 14 'anl) (is 15 'anl)) 'anr)))))))))
		(define F (add-closed F 'bli_usualEnd '((F E X T class) (dummies i n a b c d v m s set)) "blt_end F E X T -> bli_usual F"
			(named (eexs '(i n a b c d v m) `(Lsyl bli_usualOf (iand (La1i (xSetP xSetS (xSetP xSetS (xSetP xSetS (xSetP xSetS (xSetP xSetS xSetS)))))) (iand ,(on 'anl 'anl)
				(Lsyl (eori (!! eex s ,(split (chain (is 20 'anl) (is 21 'anl)) 'anr)) (Lsyl bli_op22 anl)) anr))))))))

		# --What follows from the op
		(define usual (str #"(F = pr i r /\ " (op "i") ")"))
		(theorem F bli_usualOut ((F class) (bound i r set)) (str "bli_usual F -> E. i E. r " usual) 'Lid)
		(define (by-op body) (named `(Lmpd (Lsyl (!! bli_usualOut i r) Lid) ,(elim '(i r) `(exp ,body)))))
		(theorem F bli_lowSet ((F class) (bound i r set)) #"F = pr i r /\ paLT i blc_up -> blt_isLow F" (named (ex '(i r) 'Lid)))
		(define F (add-closed F 'bli_usualLow '((F class) (dummies i r set)) "bli_usual F -> blt_isLow F"
			(by-op `(Lsyl (!! bli_lowSet i r) (iand ,(on 'anr 'anl) ,(on 'anr 'anr 'anl 'anr))))))
		(define (opens i) (str "(" i " = blc_op_block \\/ (" i " = blc_any_block \\/ (" i #" = blc_op_start \/ (~ paLT " i #" blc_op_program /\ ~ paLT blc_op_rest " i "))))"))
		(theorem F bli_farLess ((I class)) (str #"pNat I /\ paLT I " (number-text up) " -> paLT I " (number-text (offset "blc_op-program"))) (proof (by lia :cert ((0 1)))))
		(theorem F bli_shutOp ((I class)) (str (low "I") " -> ~ " (opens "I"))
			(let* ((above (λ (k) `(exp (sylc absurd (mpbird (noteqd ,(congr 'congr_paLT 'anr same)) (La1i ,(le up k))) ,(on 'anl 'anl 'anr))))))
				(named `(inotda (Lmpd anr (eord (exp (sylc absurd ,(on 'anl 'anl 'anl 'anr) anr))
					(eord ,(above (offset "blc_any-block")) (eord ,(above (offset "blc_op-start")) (exp (sylc absurd ,(on 'anr 'anl) (Lsyl bli_farLess (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anl 'anl 'anr)))))))))))))
		(theorem F bli_opensC ((I J class)) (str "I = J -> (~ " (opens "I") " <-> ~ " (opens "J") ")") (proof (by congr)))
		(theorem F bli_opensOut ((F class) (bound j s x set)) (str "blt_opens F -> E. j E. s E. x (F = pr (pr j s) x /\\ " (opens "j") ")") 'Lid)
		(theorem F bli_shut ((F E X I R class) (bound j s x set) (hE "xSet E") (hX "xSet X") (hI "xSet I") (hR "xSet R"))
			(str #"F = pr I R /\ " (low "I") " -> ~ blt_opens (blt_with F E X)")
			(let* ((whole `(mEqTrd (opsSym ,(congr 'congr_pr (on 'anl 'anl 'anl) same)) ,(on 'anr 'anl))) (first `(xInjD (xSetP hI hR) (xSetP hE hX) (xSetP xSetS xSetS) xSetS ,whole)))
				(named `(inotda (Lmpd (Lsyl (!! bli_opensOut j s x) anr) ,(elim '(j s x) `(exp (sylc absurd
					(mpbid (Lsyl bli_opensC ,(fst `(xInjD hI hR xSetS xSetS ,(fst first)))) (Lsyl bli_shutOp ,(on 'anl 'anl 'anr))) ,(on 'anr 'anr)))))))))
		(define F (add-closed F 'bli_usualShut '((F E X class) (dummies i r j s x set) (hE "xSet E") (hX "xSet X")) "bli_usual F -> ~ blt_opens (blt_with F E X)"
			(by-op `(Lsyl (!! bli_shut j s x hE hX xSetS xSetS) (iand ,(on 'anr 'anl) ,(on 'anr 'anr 'anl))))))
		# an item with the op K and a set as the rest
		(theorem F bli_restIs ((F K R class) (bound s set)) #"F = pr K R /\ xSet R -> E. s F = pr K s"
			(named `(Lmpd anr (!! eximd s (exp (mEqTrd ,(on 'anl 'anl) ,(congr 'congr_pr same '(opsSym anr))))))))
		(theorem F bli_forkAs ((F X class) (bound n a c d v s set)) "blt_branch F X -> E. s F = pr blc_op_branch s"
			(named `(Lmpd anr ,(elim '(n a c d v) `(exp (Lsyl (!! bli_restIs s) (iand anr
				,(pairs a-set a-set (natv-set (on 'anl 'anl 'anl)) '(La1i (xSetP xSetS (xSetP xSetS xSetS)))))))))))
		(theorem F bli_startAs ((F L class) (bound n a c d v s set) (hL "xSet L")) "blt_starts F L -> E. s F = pr blc_op_block s"
			(named (eexs '(n a c d v) `(Lsyl (!! bli_restIs s) (iand Lid (La1i (xSetP xSetS (xSetP xSetS (xSetP hL (xSetP xSetS (xSetP xSetS xSetS)))))))))))
		# an item has no other op than its own
		(theorem F bli_sameOp ((F K class) (i r set) (bound s set) (hK "xSet K")) "E. s F = pr K s -> F = pr i r -> i = K"
			(named '(!! eex s (exp (Lsyl anl (xInjD xSetS xSetS hK xSetS (mEqTrd (opsSym anr) anl)))))))
		(define (not-op set-k lemma differs)
			(by-op `(inotda (sylc absurd (Lsyl ,differs ,(on 'anl 'anr 'anr)) (Lmpd ,(on 'anl 'anr 'anl) (Lsyl (!! bli_sameOp s ,set-k) (Lsyl ,lemma anr)))))))
		(define F (add-closed F 'bli_usualRuns '((F X class) (dummies i r n a c d v s set)) "bli_usual F -> ~ blt_branch F X" (not-op (num fork) '(!! bli_forkAs n a c d v s) 'anr)))
		(define F (add-closed F 'bli_usualIn '((F L class) (dummies i r n a c d v s set) (hL "xSet L")) "bli_usual F -> ~ blt_starts F L"
			(not-op (num 0) '(!! bli_startAs n a c d v s hL) '(Lsyl anr (Lsyl anl anl)))))
		(define fork-low `(La1i (iani (iani ,(bkM-nat fork) ,(ne fork 0)) ,(bkM-lt fork up))))
		(define (as-fork body) (named `(Lmpd (!! bli_forkAs n a c d v s) (!! opsElim s (exp ,body)))))
		(theorem F bli_lowC ((F K class) (i r set)) #"i = K -> ((F = pr i r /\ paLT i blc_up) <-> (F = pr K r /\ paLT K blc_up))" (proof (by congr)))
		(define F (add-closed F 'bli_forkLow '((F X class) (dummies n a c d v s i set)) "blt_branch F X -> blt_isLow F"
			(as-fork `(!! opsUse i (La1i ,(num fork)) (Lsyl (!! bli_lowSet i s) (mpbird (Lsyl bli_lowC anr) (iand ,(on 'anl 'anr) (Lsyl anr ,fork-low))))))))
		(define F (add-closed F 'bli_forkShut '((F X E Y class) (dummies n a c d v s j r x set) (hE "xSet E") (hY "xSet Y")) "blt_branch F X -> ~ blt_opens (blt_with F E Y)"
			(as-fork `(Lsyl (!! bli_shut j r x hE hY ,(num fork) xSetS) (iand anr ,fork-low)))))
		(define F (add-closed F 'bli_forkIn '((F X L class) (dummies n a c d v s m set) (hL "xSet L")) "blt_branch F X -> ~ blt_starts F L"
			(named `(inotda (Lmpd (Lsyl (!! bli_forkAs n a c d v s) anl) (!! opsElim s (exp (Lmpd (Lsyl (!! bli_startAs n a c d v m hL) (Lsyl anr anl)) (!! opsElim m (exp
				(sylc absurd (La1i ,(ne fork 0)) ,(fst `(xInjD ,(num fork) xSetS ,(num 0) xSetS (mEqTrd (opsSym anlr) anr))))))))))))))
))
