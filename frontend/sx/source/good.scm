# What keeps runs of decoded programs functional: maps with 1 value at a name, expressions whose rows are such maps, and
# continuations of these
(define-library (frontend sx source good)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx text rules) intro)
		(frontend sx source tac)
		(prefix (only (frontend sx text rules) F) frontend/sx/text/rules:)
		(prefix (only (frontend sx source forms) F) frontend/sx/source/forms:)
		(prefix (only (frontend sx source dec) F) frontend/sx/source/dec:))
	(export F rule-at rule-mono rule-inv rule-intro)
	(begin
		(define F (unit "frontend/sx/source/good"))
		(import-unit F frontend/sx/text/rules:F)
		(import-unit F frontend/sx/source/dec:F)
		(import-unit F frontend/sx/source/forms:F)

		# -- Maps
		(def F srd_map ((G class) (dummy x v u set)) wff #"A. x A. v A. u (pr x v e. G -> pr x u e. G -> v = u)")
		(def F local srdKeys ((M class) (dummy n v set)) wff #"A. n A. v (pr n v e. M -> pNat n)")
		(def F local srdTable ((M class)) wff #"srd_map M /\ srdKeys M")
		(theorem F srdMapC ((G H class)) #"G = H -> (srd_map G <-> srd_map H)" '(!! aleqd x @ !! aleqd v @ !! aleqd u @ imeqd smElC (imeq1d smElC)))
		(theorem F srdTableC ((G H class)) #"G = H -> (srdTable G <-> srdTable H)" '(aneqd srdMapC (!! aleqd n @ !! aleqd v @ imeq1d smElC)))
		(theorem F srdMapE ((G V U class) (x set) (hv #"xSet V") (hu #"xSet U")) #"srd_map G /\ (pr x V e. G /\ pr x U e. G) -> V = U"
			(inst '(x1 v1 u1) `(x ,(the 'v 'hv) ,(the 'u 'hu)) 'anl
				(λ (p)
					(let ((in (λ (i m) `(sylc xElL (sylc xPairEq ,(sym (at 3 1)) ,(sym (at 3 i))) ,(downs 3 m)))))
						(tr (sym (at 3 2)) (tr `(Lmpd ,(in 3 (snd 'anr)) (Lmpd ,(in 2 (fst 'anr)) ,p)) (at 3 3)))))))
		(theorem F srdTableMap ((M class)) #"srdTable M -> srd_map M" 'anl)
		(theorem F srdTableNat ((M V class) (n set) (hv #"xSet V")) #"srdTable M /\ pr n V e. M -> pNat n"
			(inst '(n1 v1) `(n ,(the 'v 'hv)) '(Lsyl anr anl)
				(λ (p) `(mpbid (Lsyl bNatCong ,(at 2 1)) (Lmpd (sylc xElL (sylc xPairEq ,(sym (at 2 1)) ,(sym 'anr)) ,(downs 2 'anr)) ,p)))))
		(theorem F srdMapZ () #"srd_map mz"
			`(!! ax_gen x @ !! ax_gen v @ !! ax_gen u @ a1d (Lsyl xNone (iand ,refl Lid))))
		(theorem F srdTableZ () #"srdTable mz"
			`(ax_mp tru (iand (La1i srdMapZ) (La1i (!! ax_gen n @ !! ax_gen v @ Lsyl xNone (iand ,refl Lid))))))
		(theorem F srdMapSet ((G class) (n w set)) #"srd_map G -> srd_map (yb_set G n w)"
			(lets ((in (λ (p) `(Lsyl (bi1i (smSetAt xSetS xSetS)) ,p))))
				`(!! iald x @ !! iald v @ !! iald u @ exp @ exp
					,(cases* (in (at 2 1))
							(cases* (in (at 3 2)) (to (snd (at 2 1)) (snd 'anr)) `(sylc absurd ,(fst 'anr) ,(fst (at 2 1))))
							(cases* (in (at 3 2)) `(sylc absurd ,(fst (at 2 1)) ,(fst 'anr))
								`(Lsyl (srdMapE xSetS xSetS) (iand ,(up 4) (iand ,(snd (at 2 1)) ,(snd 'anr)))))))))
		(define (in-cons j p) `(Lsyl (bi1i (!! sxd_consAt ,j)) ,p))
		(theorem F srdTableCons ((V M class)) #"srdTable M -> srdTable (sxd_cons V M)"
			(let ((zero (λ (z s) `(sylc absurd (La1i smMsNe) ,(tr2 z s)))))
				`(iand
					(!! iald x @ !! iald v @ !! iald u @ exp @ exp
						,(open (in-cons 'j (at 2 1))
								(list '() (open (in-cons 'k (at 3 2)) (list '() (to (snd (at 2 1)) (snd 'anr))) (list '(k) (zero (fst (at 2 1)) (fst 'anr)))))
								(list '(j)
									(open (in-cons 'k (at 3 2)) (list '() (zero (fst 'anr) (fst (at 2 1))))
										(list '(k)
											`(Lsyl (srdMapE xSetS xSetS) (iand (Lsyl srdTableMap ,(up 4)) (iand ,(snd (at 2 1))
												(sylc xElL (sylc xPairEq (Lsyl srdMsInj ,(tr2 (fst 'anr) (fst (at 2 1)))) ,refl) ,(snd 'anr))))))))))
					(!! iald n @ !! iald v @ exp
						,(open (in-cons 'j 'anr)
								(list '() `(mpbird (Lsyl bNatCong ,(fst 'anr)) (La1i pZeroNat)))
								(list '(j) `(mpbird (Lsyl bNatCong ,(fst 'anr)) (Lsyl pSuccNat (Lsyl (srdTableNat xSetS) (iand ,(up 2) ,(snd 'anr)))))))))))

		# -- A rule by its cases: bound names, the premises, and the tuple. Premises are a name for `NAME e. i`, 0 for another
		# condition, pairs of these, or #false for none
		(define (rule-at cases)
			(define (cong c) (cond ((pair? c) `(aneqd ,(cong (car c)) ,(cong (cdr c)))) ((symbol? c) `(Lsyl smElC ,(eqs 'anl))) (else 'biidd)))
			(lets ((y `(Lsyl Teqeq1 ,(eqs 'anr)))
					(ps (map (λ (c) (all (car c) (if (cadr c) `(aneqd ,(cong (cadr c)) ,y) y))) cases)))
				`(!! relationAt i2 y2 @ exp ,(fold (λ (l r) `(oreqd ,l ,r)) (car ps) (cdr ps)))))
		(define (rule-mono at cases)
			(define (mono c) (cond ((pair? c) `(animd ,(mono (car c)) ,(mono (cdr c)))) ((symbol? c) '(Lsyl (!! smIn z) anl)) (else '(La1i Lid))))
			(let ((ps (map (λ (c) (foldr (λ (x p) `(!! eximd ,x ,p)) (if (cadr c) `(anim1d ,(mono (cadr c))) '(La1i Lid)) (car c))) cases)))
				`(!! ax_gen i @ !! ax_gen j @ !! iald y @ exp @ Lsyl (bi2i ,at) @ Lmpd (Lsyl (bi1i ,at) anr)
					,(fold (λ (l r) `(orimd ,l ,r)) (car ps) (cdr ps)))))
		# that the tuple T is derived gives REAL of the equations of its names, of the proof that a premise is derived, and of that
		# of the premises
		(define (rule-inv at mono cases t real)
			`(!! srdInv y j z ,mono
				,(apply open (cons `(Lsyl (bi1i ,at) (Lsyl anr anl))
						(map
							(λ (c)
								(let ((l (meet t (caddr c) (tr2 (snd (up 1)) (if (cadr c) (snd 'anr) 'anr)))))
									(list (car c)
										(or (clashed l)
											(real (at-of l) (λ (x p) `(mpbird (Lsyl sx_indCong ,(cdr (assq x l))) (Lsyl (!! smAllIn z) (iand ,(fst (fst (up 1))) ,p))))
												(fst 'anr))))))
							cases)))))

		# -- Expressions
		(def F local srdGoodRule ((dummy i y x a b r set)) class
			#"relationClass i y (E. x y = sxm_var x \/ E. x E. a E. b ((a e. i /\ b e. i) /\ y = sxm_let x a b) \/ E. x E. a (a e. i /\ y = sxm_con x a) \/ E. x E. a (a e. i /\ y = sxm_call x a) \/ E. a E. r E. b (((a e. i /\ b e. i) /\ srdTable r) /\ y = sxm_match a r b) \/ y = sxm_nil \/ E. a E. b ((a e. i /\ b e. i) /\ y = sxm_arg a b))")
		(def F local srdGood ((E class)) wff #"sx_ind srdGoodRule E")
		(define goods
			'(((x1) #false (0 . x1)) ((x1 a1 b1) (a1 . b1) (1 x1 a1 . b1)) ((x1 a1) a1 (2 x1 . a1)) ((x1 a1) a1 (3 x1 . a1))
				((a1 r1 b1) ((a1 . b1) . 0) (4 a1 r1 . b1)) (() #false (5 . 0)) ((a1 b1) (a1 . b1) (6 a1 . b1))))
		(theorem F srdGoodAt ((bound x1 a1 b1 r1 set) (i y set))
			#"iterEdge i y srdGoodRule <-> E. x1 y = sxm_var x1 \/ E. x1 E. a1 E. b1 ((a1 e. i /\ b1 e. i) /\ y = sxm_let x1 a1 b1) \/ E. x1 E. a1 (a1 e. i /\ y = sxm_con x1 a1) \/ E. x1 E. a1 (a1 e. i /\ y = sxm_call x1 a1) \/ E. a1 E. r1 E. b1 (((a1 e. i /\ b1 e. i) /\ srdTable r1) /\ y = sxm_match a1 r1 b1) \/ y = sxm_nil \/ E. a1 E. b1 ((a1 e. i /\ b1 e. i) /\ y = sxm_arg a1 b1)"
			(rule-at goods))
		(define good-at '(!! srdGoodAt x1 a1 b1 r1))
		(theorem F srdGoodMono () #"sx_mono srdGoodRule" (rule-mono good-at goods))
		(define (good-inv t real) (rule-inv good-at 'srdGoodMono goods t real))
		(define (both f derived p) `(iand ,(derived 'a (fst p)) ,(derived 'b (snd p))))
		(theorem F srdGoodLet ((x a b set)) #"srdGood (sxm_let x a b) -> srdGood a /\ srdGood b" (good-inv '(1 x a . b) both))
		(theorem F srdGoodCon ((x a set)) #"srdGood (sxm_con x a) -> srdGood a" (good-inv '(2 x . a) (λ (f derived p) (derived 'a p))))
		(theorem F srdGoodCall ((x a set)) #"srdGood (sxm_call x a) -> srdGood a" (good-inv '(3 x . a) (λ (f derived p) (derived 'a p))))
		(theorem F srdGoodMatch ((a r b set)) #"srdGood (sxm_match a r b) -> (srdGood a /\ srdGood b) /\ srdTable r"
			(good-inv '(4 a r . b) (λ (f derived p) `(iand ,(both f derived (fst p)) (mpbird (Lsyl srdTableC ,(f 'r)) ,(snd p))))))
		(theorem F srdGoodArg ((a b set)) #"srdGood (sxm_arg a b) -> srdGood a /\ srdGood b" (good-inv '(6 a . b) both))

		# case N of the 7 of a rule forwards, for classes. NAMES with the proofs of their sets, PREMS the names of the premises
		(define (rule-intro at n t names prems more)
			(lets ((cls (λ (x) (cdr (assq x names)))) (sets (map (λ (n) (list (string->symbol (str (car n) "1")) (cadr n))) names)))
				(intro n 7 at (map (λ (p) (list 'Lsyl 'Lid p)) prems)
					(let loop ((t t)) (cond ((number? t) `(La1i ,(num-set t))) ((pair? t) `(sylc sxd_prSet ,(loop (car t)) ,(loop (cdr t)))) (else (car (cls t)))))
					sets
					(λ (is mem y g)
						(let ((is (λ (x) (is (string->symbol (str x "1"))))))
							(let ((eq (y (tcong t is))) (cond* (more is mem g))) (if cond* `(iand ,cond* ,eq) eq)))))))
		(define (good-intro n t names prems more) (rule-intro good-at n t names prems more))
		(define (one x) (λ (is mem g) (mem 1 (sym (is x)))))
		(define (two is mem g) `(iand ,(mem 1 (sym (is 'a))) ,(mem 2 (sym (is 'b)))))
		(theorem F srdVarI ((G wff) (X class) (hx #"G -> xSet X")) #"G -> srdGood (sxm_var X)" (good-intro 0 '(0 . x) '((x hx)) '() (λ (is mem g) #false)))
		(define (ind-set h) `(Lsyl sx_indSet ,h))
		(theorem F srdLetI ((G wff) (X A B class) (hx #"G -> xSet X") (a #"G -> srdGood A") (b #"G -> srdGood B")) #"G -> srdGood (sxm_let X A B)"
			(good-intro 1 '(1 x a . b) `((x hx) (a ,(ind-set 'a)) (b ,(ind-set 'b))) '(a b) two))
		(theorem F srdConI ((G wff) (X A class) (hx #"G -> xSet X") (a #"G -> srdGood A")) #"G -> srdGood (sxm_con X A)"
			(good-intro 2 '(2 x . a) `((x hx) (a ,(ind-set 'a))) '(a) (one 'a)))
		(theorem F srdCallI ((G wff) (X A class) (hx #"G -> xSet X") (a #"G -> srdGood A")) #"G -> srdGood (sxm_call X A)"
			(good-intro 3 '(3 x . a) `((x hx) (a ,(ind-set 'a))) '(a) (one 'a)))
		(theorem F srdMatchI ((G wff) (A R B class) (a #"G -> srdGood A") (b #"G -> srdGood B") (r #"G -> xSet R") (t #"G -> srdTable R"))
			#"G -> srdGood (sxm_match A R B)"
			(good-intro 4 '(4 a r . b) `((a ,(ind-set 'a)) (r r) (b ,(ind-set 'b))) '(a b)
				(λ (is mem g) `(iand ,(two is mem g) (mpbird (Lsyl srdTableC ,(is 'r)) ,(g 't))))))
		(theorem F srdNilI ((G wff)) #"G -> srdGood sxm_nil" (good-intro 5 '(5 . 0) '() '() (λ (is mem g) #false)))
		(theorem F srdArgI ((G wff) (A B class) (a #"G -> srdGood A") (b #"G -> srdGood B")) #"G -> srdGood (sxm_arg A B)"
			(good-intro 6 '(6 a . b) `((a ,(ind-set 'a)) (b ,(ind-set 'b))) '(a b) two))

		# -- Decoded programs
		(define (list-ind cong at-nil at-cons)
			`(!! sx_isListInd x l (ax_mp ,at-nil (ax_mp sx_Nil_set (!! sx_abI u v ,cong)))
				(exp @ exp @ sylc (!! sx_abI u v ,cong) (sylc sx_Cons_set (La1i ws_setSet) ,(ind-set 'anlr)) ,at-cons)))
		(define (table-by elE nil cons-eq)
			(lets ((c `(Lsyl srdTableC sxb_spEq))
					(old `(Lsyl (!! sx_abE u v ,c) (Lsyl sx_elOf anr)))
					(eq `(sylc ,cons-eq (Lsyl ,elE (Lsyl sx_elOf anll)) anlr)))
				`(Lsyl (!! sx_abE u v ,c)
					,(list-ind c `(ax_mp srdTableZ (bi2i (ax_mp ,nil srdTableC)))
							`(mpbird (Lsyl srdTableC ,eq) (Lsyl srdTableCons ,old))))))
		(theorem F srdRowsTable ((R class)) #"sx_isList sxt_SRow R -> srdTable (srd_rows R)" (table-by 'sx_isSRow_elE 'srd_rowsNil 'srd_rowsCons))
		(theorem F srdProgTable ((P class)) #"sx_isList sxt_SFun P -> srdTable (srd_prog P)" (table-by 'sx_isSFun_elE 'srd_progNil 'srd_progCons))
		(theorem F srdDecGood ((X class)) #"sx_isSExp X -> srdGood (srd_exp X)"
			(lets ((c '(Lsyl sx_indCong sxb_trEq)) (nat '(La1i sxd_natvSet)) (ih (λ (p) `(Lsyl (!! sx_abE u v ,c) (Lsyl sx_elOf ,p))))
					# the constructor's facts are the premises N of `sx_isSExpInd` but for the induction hypotheses, at the places IS
					(case (λ (ctor n is good)
							(lets ((p (λ (i) (if (= i 1) (up (- n 1)) (at n i)))) (f (if (= (length is) 3) 'sxn_syl3 'sylc)) (named (λ (a b) (string->symbol (str a ctor b)))))
								(exps (- n 1) `(sylc (!! sx_abI u v ,c) (,f ,(named "sx_e" "_set") ,@(map (λ (i) (ind-set (p i))) is))
									(mpbird (Lsyl sx_indCong (,f ,(named "srd_exp" "") ,@(map p is))) ,(good p))))))))
				`(Lsyl (!! sx_abE u v ,c)
					(!! sx_isSExpInd a b c
						(ax_mp tru (sylc (!! sx_abI u v ,c) (La1i sx_eNil_set) (mpbird (La1i (ax_mp srd_expNil sx_indCong)) srdNilI)))
						(sylc (!! sx_abI u v ,c) (Lsyl sx_eVar_set sx_indSet) (mpbird (Lsyl sx_indCong srd_expVar) (srdVarI ,nat)))
						,(case "Let" 5 '(1 2 4) (λ (p) `(srdLetI ,nat ,(ih (p 3)) ,(ih (p 5)))))
						,(case "Con" 3 '(1 2) (λ (p) `(srdConI ,nat ,(ih (p 3)))))
						,(case "Call" 3 '(1 2) (λ (p) `(srdCallI ,nat ,(ih (p 3)))))
						,(case "Match" 5 '(1 3 4) (λ (p) `(srdMatchI ,(ih (p 2)) ,(ih (p 5)) (La1i srd_rowsSet) (Lsyl srdRowsTable ,(p 3)))))
						,(case "Arg" 4 '(1 3) (λ (p) `(srdArgI ,(ih (p 2)) ,(ih (p 4)))))))))
		# the entries of a program are its decoded functions
		(def F local srdIsFun ((p set) (dummy f set)) wff #"E. f (sx_isSFun f /\ p = srd_fun f)")
		(def F local srdFuns ((L class) (dummy n p set)) wff #"A. n A. p (pr n p e. srd_prog L -> srdIsFun p)")
		(theorem F srdFunsC ((K L class)) #"K = L -> (srdFuns K <-> srdFuns L)" '(!! aleqd n @ !! aleqd p @ imeq1d (Lsyl smElC sxb_spEq)))
		(theorem F srdFunsAt ((L class) (n p set)) #"srdFuns L /\ pr n p e. srd_prog L -> srdIsFun p"
			(inst '(n1 p1) '(n p) 'anl
				(λ (h)
					`(mpbid (!! exeqd f (aneq2d (Lsyl Teqeq1 anr)))
						(Lmpd (sylc xElL (sylc xPairEq ,(sym (at 2 1)) ,(sym 'anr)) ,(downs 2 'anr)) ,h)))))
		(theorem F srdProgFuns ((P class)) #"sx_isList sxt_SFun P -> srdFuns P"
			(let ((el '(Lsyl sx_isSFun_elE (Lsyl sx_elOf anll))))
				`(Lsyl (!! sx_abE u v srdFunsC)
					,(list-ind 'srdFunsC `(!! ax_gen n @ !! ax_gen p @ Lsyl xNone (iand (La1i srd_progNil) Lid))
							`(!! iald n @ !! iald p @ exp
								,(open (in-cons 'j `(mpbid (Lsyl smElC (sylc srd_progCons ,(down el) ,(down 'anlr))) anr))
										(list '() `(!! xPut f (! xSetS x) (iand (mpbird (Lsyl sx_indCong anr) ,(downs 3 el))
											,(tr (down (snd 'anr)) '(Lsyl srd_funEq (opsSym anr))))))
										(list '(j)
											`(Lsyl srdFunsAt (iand ,(downs 2 '(Lsyl (!! sx_abE u v srdFunsC) (Lsyl sx_elOf anr))) ,(snd 'anr))))))))))))
