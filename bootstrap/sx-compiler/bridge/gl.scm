# R3.1.3's `bk_gl` by its uniqueness theorem: a branch's group is the branch and its then-arm's walk up to the
# terminator, counted by SX `c_bk_glen` from 1, by term induction of the then-arm over every Nat; any other node is 1
(define-library (bootstrap sx-compiler bridge gl)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx-compiler decode nat eqs) sxn-case)
		(only (model yair irData) ir_numSet)
		(prefix (only (bootstrap sx-compiler bridge node3b) F) bootstrap/sx-compiler/bridge/node3b:)
		(prefix (only (backend amd64 block table) F) backend/amd64/block/table:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/gl"))
		(import-unit F bootstrap/sx-compiler/bridge/node3b:F)
		(import-unit F backend/amd64/block/table:F)
		(define (trl l) (if (null? (cdr l)) (car l) `(mEqTrd ,(car l) ,(trl (cdr l)))))
		(define (tr . l) (trl l))
		(define (sym h) `(Lsyl Teqcom ,h))
		(define refl '(La1i mEqId))
		(define (rep x k) (if (= k 0) '() (cons x (rep x (- k 1)))))
		(define (app thm . ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,thm) ps))
		(define (mpl thm hs) (fold (λ (acc h) `(ax_mp ,h ,acc)) thm hs))
		(define (pj n i) (cond ((= n 1) 'Lid) ((= i n) 'anr) (else `(Lsyl ,(pj (- n 1) i) anl))))
		(define (wrap n body) (if (= n 1) body `(exp ,(wrap (- n 1) body))))
		(define (base k) (if (= k 1) 'anl `(Lsyl anl ,(base (- k 1)))))
		(define (at k x) `(Lsyl ,x ,(base k)))
		(define (up x) `(Lsyl ,x anl))
		(define (node h n) `(La1i ,(mpl (string->symbol (string-append "sx_" (symbol->string h) "_set")) (rep 'ws_setSet n))))
		(define (p a b) `(sylc ir_pairEq ,a ,b))
		(define (ps a b) `(sylc ir_pairIsSet ,a ,b))
		(define hd '(mEqTrd (Lsyl sx_headEq (La1i mEqId)) (La1i sx_headNode)))
		(define (hne h k) `(mtbird (Lsyl Teqeq1 ,hd) (La1i ,(sx-sym-ne h k))))
		# `c_bk_glen` at a list cell by its head's kind
		(define (c . xs) (λ (env) (cons 'local (cdr (apply sxn-case (append (cons env xs) (list '() #t)))))))
		(define (is X s) (list 'wceq (list 'sx_head X) (list s)))
		# the head tests the cell's kind `h` passes: the kinds tested before it fail, its own holds
		(define (tests h)
			(let loop ((ks '(op eff jmp exit)))
				(cond ((null? ks) '()) ((eq? (car ks) h) (list (cons h #t))) (else (cons (cons (car ks) #f) (loop (cdr ks)))))))
		(define (sx-kind k) (string->symbol (string-append "sym_" (symbol->string k))))
		(define (gl-pre h)
			(append '((ws_isSet X) (ws_isSet R) (ws_isSet Q) (sx_sized (sx_Cons X R)))
				(map (λ (t) (if (cdr t) (is 'X (sx-kind (car t))) (list 'wn (is 'X (sx-kind (car t)))))) (tests h))))
		(define (gl-heads h) (map (λ (t) (if (cdr t) hd (hne h (car t)))) (tests h)))
		(generate F
			(λ (env m)
				(map (λ (c) (c env))
					(list
						(c 'sxbl2_glO 'c_bk_glen '((sx_Cons X R) Q) (gl-pre 'op) '(c_bk_glen R (nat_inc Q)))
						(c 'sxbl2_glE 'c_bk_glen '((sx_Cons X R) Q) (gl-pre 'eff) '(c_bk_glen R (nat_inc Q)))
						(c 'sxbl2_glB 'c_bk_glen '((sx_Cons X R) Q) (gl-pre 'br) '(sx_Z))
						(c 'sxbl2_glJ 'c_bk_glen '((sx_Cons X R) Q) (gl-pre 'jmp) '(nat_inc Q))
						(c 'sxbl2_glX 'c_bk_glen '((sx_Cons X R) Q) (gl-pre 'exit) '(nat_inc Q))))))
		(theorem F sxbl2_pNatEq ((A B class)) #"A = B -> (pNat A <-> pNat B)" '(!! exeqd n (aneq2d Teqeq2)))
		(theorem F sxbl2_z0 ((X class)) #"sx_isNat X -> pAdd mz (natv X) = natv X"
			(tr `(sylc pAddEq ,(sym '(La1i natv_Z)) ,refl) (sym '(sylc sxa_addV (La1i sx_isNat_Z) Lid)) '(Lsyl natvEq sxa_addZ)))
		# a non-branch node
		(theorem F sxbl2_nBO ((F A K class)) #"ir_isSet F -> ir_isSet A -> ir_isSet K -> ~ bk_isBr (ir_op F A K)"
			`(exp @ exp @ !! ir_use f anll @ !! ir_use a (Lsyl anlr anl) @ !! ir_use k (Lsyl anr (Lsyl anl anl)) @
				mtbird (Lsyl sxc_isBrCg (Lsyl Teqcom ,(p refl (p '(Lsyl anr (Lsyl anl anl)) (p '(Lsyl anr anl) 'anr))))) (La1i xi_nBO)))
		(theorem F sxbl2_nBE ((F A K class)) #"ir_isSet F -> ir_isSet A -> ir_isSet K -> ~ bk_isBr (ir_eff F A K)"
			`(exp @ exp @ !! ir_use f anll @ !! ir_use a (Lsyl anlr anl) @ !! ir_use k (Lsyl anr (Lsyl anl anl)) @
				mtbird (Lsyl sxc_isBrCg (Lsyl Teqcom ,(p refl (p '(Lsyl anr (Lsyl anl anl)) (p '(Lsyl anr anl) 'anr))))) (La1i xi_nBE)))
		(theorem F sxbl2_nBJ ((X A class)) #"ir_isSet X -> ir_isSet A -> ~ bk_isBr (ir_jmp X A)"
			`(exp @ !! ir_use f anl @ !! ir_use a (Lsyl anr anl) @
				mtbird (Lsyl sxc_isBrCg (Lsyl Teqcom ,(p refl (p '(Lsyl anr anl) 'anr)))) (La1i xi_nBJ)))
		(theorem F sxbl2_nBX ((X class)) #"ir_isSet X -> ~ bk_isBr (ir_exit X)"
			`(!! ir_use f Lid @ mtbird (Lsyl sxc_isBrCg (Lsyl Teqcom ,(p refl 'anr))) (La1i xi_nBX)))
		# the then-arm walk from `D`: op or eff nodes below `N`, the terminator at `N`
		(def F local sxbl2_gc ((D N class) (dummy i set)) wff
			#"bk_isEnd (sxbw_tn D N) /\ A. i (word_below N i -> bk_isOp (sxbw_tn D i) \/ bk_isEff (sxbw_tn D i))")
		(theorem F sxbl2_gcEnd ((D N class)) #"sxbl2_gc D N -> bk_isEnd (sxbw_tn D N)" (with-dummies (i) 'anl))
		(theorem F sxbl2_gcAll ((D N class) (bound i set))
			#"sxbl2_gc D N -> A. i (word_below N i -> bk_isOp (sxbw_tn D i) \/ bk_isEff (sxbw_tn D i))" 'anr)
		(define (kinds e) `(oreqd (Lsyl sxc_isOpCg ,e) (Lsyl sxbq_isEffCg ,e)))
		(define (tn-eq b m) `(sylc sxbp_tnCg ,b ,m))
		(define hinst `(bi1d (imeqd xBelowIdx ,(kinds (tn-eq refl '(bi2i mSetEq))))))
		(theorem F sxbl2_gcCg ((D E N M class)) #"D = E -> N = M -> (sxbl2_gc D N <-> sxbl2_gc E M)"
			`(exp @ aneqd (Lsyl sxc_isEndCg ,(tn-eq 'anl 'anr)) (!! aleqd i @ imeqd (Lsyl xBelowBound anr) ,(kinds (tn-eq 'anl refl)))))
		# the then-arm walk from `D`: op or eff nodes below `N`, a branch at `N`
		(def F local sxbl2_bc ((D N class) (dummy i set)) wff
			#"bk_isBr (sxbw_tn D N) /\ A. i (word_below N i -> bk_isOp (sxbw_tn D i) \/ bk_isEff (sxbw_tn D i))")
		(theorem F sxbl2_bcBr ((D N class)) #"sxbl2_bc D N -> bk_isBr (sxbw_tn D N)" (with-dummies (i) 'anl))
		(theorem F sxbl2_bcAll ((D N class) (bound i set))
			#"sxbl2_bc D N -> A. i (word_below N i -> bk_isOp (sxbw_tn D i) \/ bk_isEff (sxbw_tn D i))" 'anr)
		(theorem F sxbl2_bcCg ((D E N M class)) #"D = E -> N = M -> (sxbl2_bc D N <-> sxbl2_bc E M)"
			`(exp @ aneqd (Lsyl sxc_isBrCg ,(tn-eq 'anl 'anr)) (!! aleqd i @ imeqd (Lsyl xBelowBound anr) ,(kinds (tn-eq 'anl refl)))))
		# one op or eff node in front; `kcg`, `fst`, `all` the walk's last node's kind congruence and projections
		(define (st-pf old tag intro disj kcg fst all)
			(lets ((h (λ (i) (pj 5 i)))
					(ns (λ (h) (ps `(La1i ,(ir_numSet tag)) (ps (h 1) (ps (h 2) (h 3))))))
					(peq (λ (h pM) (app old pM (h 1) (h 2) (h 3))))
					(endp `(mpbird (Lsyl ,kcg ,(peq h (h 4))) (Lsyl ,fst ,(h 5))))
					(hs (λ (k) (at 2 (h k))))
					(e0 (tr (tn-eq refl 'anr) `(Lsyl sxbw_tn0 ,(ns hs))))
					(zero `(Lsyl ,disj (mpbird (Lsyl ,(if (eq? disj 'orl) 'sxc_isOpCg 'sxbq_isEffCg) ,e0) ,(app intro (hs 1) (hs 2) (hs 3)))))
					(fj '(Lsyl anl anr)) (ij '(Lsyl anr anr)) (wb '(Lsyl anr anl))
					(pjN `(Lsyl sxbq_pn ,fj))
					(lt `(mpbid (sylc ordSucc ,pjN ,(hs 4)) (mpbid (Lsyl sxbq_ltL ,ij) (Lsyl anr ,wb))))
					(ihj `(Lmpd (iand ,fj ,lt) (Lsyl (!! get u ,hinst) (Lsyl ,all ,(hs 5)))))
					(ej `(mEqTrd ,(tn-eq refl ij) ,(peq hs pjN)))
					(succ `(Lcom12 @ !! eex j @ Lcom12 @ exp (mpbird ,(kinds ej) ,ihj))))
				(wrap 5 `(iand ,endp (!! iald i @ exp @ Lmpd (Lsyl sxbq_nat (Lsyl anl anr)) (eord (exp ,zero) ,succ))))))
		(theorem F sxbl2_gO ((F A K N class)) #"ir_isSet F -> ir_isSet A -> ir_isSet K -> pNat N -> sxbl2_gc K N -> sxbl2_gc (ir_op F A K) (ms N)"
			(st-pf 'sxbw_tnO 0 'sxc_opI 'orl 'sxc_isEndCg 'sxbl2_gcEnd 'sxbl2_gcAll))
		(theorem F sxbl2_gE ((F A K N class)) #"ir_isSet F -> ir_isSet A -> ir_isSet K -> pNat N -> sxbl2_gc K N -> sxbl2_gc (ir_eff F A K) (ms N)"
			(st-pf 'sxbw_tnE 1 'sxbq_effI 'orr 'sxc_isEndCg 'sxbl2_gcEnd 'sxbl2_gcAll))
		(theorem F sxbl2_bO ((F A K N class)) #"ir_isSet F -> ir_isSet A -> ir_isSet K -> pNat N -> sxbl2_bc K N -> sxbl2_bc (ir_op F A K) (ms N)"
			(st-pf 'sxbw_tnO 0 'sxc_opI 'orl 'sxc_isBrCg 'sxbl2_bcBr 'sxbl2_bcAll))
		(theorem F sxbl2_bE ((F A K N class)) #"ir_isSet F -> ir_isSet A -> ir_isSet K -> pNat N -> sxbl2_bc K N -> sxbl2_bc (ir_eff F A K) (ms N)"
			(st-pf 'sxbw_tnE 1 'sxbq_effI 'orr 'sxc_isBrCg 'sxbl2_bcBr 'sxbl2_bcAll))
		# the walk's last node at node 0
		(define (end-pf n ns intro kcg)
			(lets ((h (λ (i) (pj n i)))
					(pn '(Lsyl sxbq_pn (Lsyl anl anr))))
				(wrap n `(iand (mpbird (Lsyl ,kcg (Lsyl sxbw_tn0 ,(ns h))) ,(apply app (cons intro (map h (cdr (assv n '((1 1) (2 1 2) (3 1 2 3))))))))
					(!! iald i @ exp @ Lmpd (Lsyl anr anr) (Lsyl absurd (Lsyl ordZeroLeast ,pn)))))))
		(theorem F sxbl2_gJ ((X A class)) #"ir_isSet X -> ir_isSet A -> sxbl2_gc (ir_jmp X A) mz"
			(end-pf 2 (λ (h) (ps `(La1i ,(ir_numSet 3)) (ps (h 1) (h 2)))) 'sxc_jmpI 'sxc_isEndCg))
		(theorem F sxbl2_gX ((X class)) #"ir_isSet X -> sxbl2_gc (ir_exit X) mz"
			(end-pf 1 (λ (h) (ps `(La1i ,(ir_numSet 4)) (h 1))) 'sxc_exitI 'sxc_isEndCg))
		(theorem F sxbl2_bB ((I B C class)) #"ir_isSet I -> ir_isSet B -> ir_isSet C -> sxbl2_bc (ir_br I B C) mz"
			(end-pf 3 (λ (h) (ps `(La1i ,(ir_numSet 2)) (ps (h 1) (ps (h 2) (h 3))))) 'sxc_brI 'sxc_isBrCg))
		# the count of list `X` from `Q`: `Q + K + 1` when it is not Z, the walk from `R` ending at `K`
		(def F local sxbl2_lx ((X Q R class) (dummy k set)) wff
			#"E. k (pNat k /\ (natv (c_bk_glen X Q) = pAdd (ms k) (natv Q) /\ sxbl2_gc R k))")
		(def F local sxbl2_lc ((X Q R class)) wff #"~ c_bk_glen X Q = sx_Z -> sxbl2_lx X Q R")
		(theorem F sxbl2_lcCg ((X Y Q R S class)) #"X = Y -> R = S -> (sxbl2_lc X Q R <-> sxbl2_lc Y Q S)"
			`(exp @ imeqd (noteqd (Lsyl Teqeq1 (sylc c_bk_glenEq anl ,refl)))
				(!! exeqd k @ aneq2d @ aneqd (Lsyl Teqeq1 (Lsyl natvEq (sylc c_bk_glenEq anl ,refl))) (sylc sxbl2_gcCg anr ,refl))))
		(theorem F sxbl2_lcCgQ ((X Q P R class)) #"Q = P -> (sxbl2_lc X Q R <-> sxbl2_lc X P R)"
			`(imeqd (noteqd (Lsyl Teqeq1 (sylc c_bk_glenEq ,refl Lid)))
				(!! exeqd k @ aneq2d @ aneq1d (Teqeqd (Lsyl natvEq (sylc c_bk_glenEq ,refl Lid)) (sylc pAddEq ,refl (Lsyl natvEq Lid))))))
		# a claim over every Nat at a Nat `Q`, `cj` its congruence in `Q`
		(define (inst-pf cj)
			(lets ((h `(exp @ exp @ mpbid (Lsyl ,cj (Lsyl (bi2i mSetEq) anll))
						(Lmpd (mpbird (Lsyl sx_indCong (Lsyl (bi2i mSetEq) anll)) anr) anlr)))
					(qk `(Lsyl (!! get p ,h) (Lsyl anlr anl)))
					(nk '(mpbird (Lsyl sx_indCong anr) (Lsyl anr anl))))
				`(exp @ exp @ !! opsUse k (Lsyl (!! sxb_setE k) anll) @ mpbid (Lsyl ,cj anr) (Lmpd ,nk ,qk))))
		(define (alpha-pf inst) `(!! iald q @ exp @ sxn_syl3 ,inst (La1i ws_setSet) anl anr))
		(theorem F sxbl2_inst ((X Q R class) (bound p set))
			#"ws_isSet Q -> A. p (sx_isNat p -> sxbl2_lc X p R) -> sx_isNat Q -> sxbl2_lc X Q R"
			(inst-pf 'sxbl2_lcCgQ))
		(theorem F sxbl2_alpha ((X R class) (bound p q set))
			#"A. p (sx_isNat p -> sxbl2_lc X p R) -> A. q (sx_isNat q -> sxbl2_lc X q R)"
			(alpha-pf 'sxbl2_inst))
		(theorem F sxbl2_lcB ((L Q D class)) #"c_bk_glen L Q = sx_Z -> sxbl2_lc L Q D" '(exp @ Lmpd anl (Lsyl absurd anr)))
		# an op or eff cell counts 1 more than the rest from `Q + 1`
		(define (lcs-pf g-step)
			(lets ((h (λ (i) (pj 6 i)))
					(c (λ (i) (at 1 (h i))))
					(ex `(Lmpd (mtbird (Lsyl Teqeq1 ,(sym (c 5))) anr) ,(c 6)))
					(pjj '(Lsyl anl anr))
					(e (λ (i) (at 3 (h i))))
					(pj3 (up pjj)) (eq3 (up '(Lsyl anl (Lsyl anr anr)))) (gc3 (up '(Lsyl anr (Lsyl anr anr))))
					(nQ (e 4))
					(pS `(Lsyl pSuccNat ,pj3))
					(pN `(Lsyl natvNat ,nQ))
					(pm `(mpbird (Lsyl sxbl2_pNatEq anr) ,pS))
					(eqm (tr `(Lsyl natvEq ,(e 5)) eq3 `(sylc pAddEq ,refl (Lsyl sxa_incV ,nQ)) `(sylc pAddS ,pS ,pN)
						(sym `(sylc sxb_addS1 ,pS ,pN)) `(sylc pAddEq (Lsyl Tsuceq ,(sym 'anr)) ,refl)))
					(gcm `(mpbird (sylc sxbl2_gcCg ,refl anr) ,(app g-step (e 1) (e 2) (e 3) pj3 gc3))))
				(wrap 6 `(exp @ Lmpd ,ex @ Lcom12 @ !! eex j @ Lcom12 @ exp @
					!! opsUse k (Lsyl (!! sxb_setE k) (Lsyl ws_natSet (Lsyl pSuccNat ,pjj))) @ Lsyl (!! iex k) (iand ,pm (iand ,eqm ,gcm))))))
		(theorem F sxbl2_lcO ((F A K L R Q class))
			#"ir_isSet F -> ir_isSet A -> ir_isSet K -> sx_isNat Q -> c_bk_glen L Q = c_bk_glen R (nat_inc Q) -> sxbl2_lc R (nat_inc Q) K -> sxbl2_lc L Q (ir_op F A K)"
			(lcs-pf 'sxbl2_gO))
		(theorem F sxbl2_lcE ((F A K L R Q class))
			#"ir_isSet F -> ir_isSet A -> ir_isSet K -> sx_isNat Q -> c_bk_glen L Q = c_bk_glen R (nat_inc Q) -> sxbl2_lc R (nat_inc Q) K -> sxbl2_lc L Q (ir_eff F A K)"
			(lcs-pf 'sxbl2_gE))
		# a terminator cell counts `Q + 1`
		(define (lcj-pf n g-step sets)
			(lets ((h (λ (i) (pj n i)))
					(e (λ (i) (at 2 (h i))))
					(nQ (e (- n 1)))
					(pm '(mpbird (Lsyl sxbl2_pNatEq anr) (La1i pZeroNat)))
					(eqm (tr `(Lsyl natvEq ,(e n)) `(Lsyl sxa_incV ,nQ) `(Lsyl Tsuceq ,(sym `(Lsyl sxbl2_z0 ,nQ)))
						(sym `(sylc sxb_addS1 (La1i pZeroNat) (Lsyl natvNat ,nQ))) `(sylc pAddEq (Lsyl Tsuceq ,(sym 'anr)) ,refl)))
					(gcm `(mpbird (sylc sxbl2_gcCg ,refl anr) ,(apply app (cons g-step (map e sets))))))
				(wrap n `(exp @ !! opsUse k (Lsyl (!! sxb_setE k) (La1i (ax_mp pZeroNat ws_natSet))) @
					Lsyl (!! iex k) (iand ,pm (iand ,eqm ,gcm))))))
		(theorem F sxbl2_lcJ ((X A L Q class))
			#"ir_isSet X -> ir_isSet A -> sx_isNat Q -> c_bk_glen L Q = nat_inc Q -> sxbl2_lc L Q (ir_jmp X A)"
			(lcj-pf 4 'sxbl2_gJ '(1 2)))
		(theorem F sxbl2_lcX ((X L Q class))
			#"ir_isSet X -> sx_isNat Q -> c_bk_glen L Q = nat_inc Q -> sxbl2_lc L Q (ir_exit X)"
			(lcj-pf 3 'sxbl2_gX '(1)))
		# the count of list `X` from `Q` is Z only where the walk from `R` meets a branch at some `K`
		(def F local sxbl2_lzx ((R class) (dummy k set)) wff #"E. k (pNat k /\ sxbl2_bc R k)")
		(def F local sxbl2_lz ((X Q R class)) wff #"c_bk_glen X Q = sx_Z -> sxbl2_lzx R")
		(theorem F sxbl2_lzxCg ((R S class)) #"R = S -> (sxbl2_lzx R <-> sxbl2_lzx S)"
			`(!! exeqd k @ aneq2d (sylc sxbl2_bcCg Lid ,refl)))
		(theorem F sxbl2_lzCg ((X Y Q R S class)) #"X = Y -> R = S -> (sxbl2_lz X Q R <-> sxbl2_lz Y Q S)"
			`(exp @ imeqd (Lsyl Teqeq1 (sylc c_bk_glenEq anl ,refl)) (Lsyl sxbl2_lzxCg anr)))
		(theorem F sxbl2_lzCgQ ((X Q P R class)) #"Q = P -> (sxbl2_lz X Q R <-> sxbl2_lz X P R)"
			`(imeq1d (Lsyl Teqeq1 (sylc c_bk_glenEq ,refl Lid))))
		(theorem F sxbl2_lzInst ((X Q R class) (bound p set))
			#"ws_isSet Q -> A. p (sx_isNat p -> sxbl2_lz X p R) -> sx_isNat Q -> sxbl2_lz X Q R"
			(inst-pf 'sxbl2_lzCgQ))
		(theorem F sxbl2_lzAlpha ((X R class) (bound p q set))
			#"A. p (sx_isNat p -> sxbl2_lz X p R) -> A. q (sx_isNat q -> sxbl2_lz X q R)"
			(alpha-pf 'sxbl2_lzInst))
		# an op or eff cell: the branch of the rest, 1 node further
		(define (lzs-pf b-step)
			(lets ((h (λ (i) (pj 6 i)))
					(c (λ (i) (at 1 (h i))))
					(ex `(Lmpd (mEqTrd ,(sym (c 5)) anr) ,(c 6)))
					(pjj '(Lsyl anl anr))
					(e (λ (i) (at 3 (h i))))
					(pj3 (up pjj)) (bc3 (up '(Lsyl anr anr)))
					(pm `(mpbird (Lsyl sxbl2_pNatEq anr) (Lsyl pSuccNat ,pj3)))
					(bcm `(mpbird (sylc sxbl2_bcCg ,refl anr) ,(app b-step (e 1) (e 2) (e 3) pj3 bc3))))
				(wrap 6 `(exp @ Lmpd ,ex @ Lcom12 @ !! eex j @ Lcom12 @ exp @
					!! opsUse k (Lsyl (!! sxb_setE k) (Lsyl ws_natSet (Lsyl pSuccNat ,pjj))) @ Lsyl (!! iex k) (iand ,pm ,bcm)))))
		(theorem F sxbl2_lzO ((F A K L R Q class))
			#"ir_isSet F -> ir_isSet A -> ir_isSet K -> sx_isNat Q -> c_bk_glen L Q = c_bk_glen R (nat_inc Q) -> sxbl2_lz R (nat_inc Q) K -> sxbl2_lz L Q (ir_op F A K)"
			(lzs-pf 'sxbl2_bO))
		(theorem F sxbl2_lzE ((F A K L R Q class))
			#"ir_isSet F -> ir_isSet A -> ir_isSet K -> sx_isNat Q -> c_bk_glen L Q = c_bk_glen R (nat_inc Q) -> sxbl2_lz R (nat_inc Q) K -> sxbl2_lz L Q (ir_eff F A K)"
			(lzs-pf 'sxbl2_bE))
		(theorem F sxbl2_lzB ((L Q I B C class)) #"ir_isSet I -> ir_isSet B -> ir_isSet C -> sxbl2_lz L Q (ir_br I B C)"
			(lets ((e (λ (i) (at 2 (pj 3 i))))
					(pm '(mpbird (Lsyl sxbl2_pNatEq anr) (La1i pZeroNat)))
					(bcm `(mpbird (sylc sxbl2_bcCg ,refl anr) ,(app 'sxbl2_bB (e 1) (e 2) (e 3)))))
				(wrap 3 `(exp @ !! opsUse k (Lsyl (!! sxb_setE k) (La1i (ax_mp pZeroNat ws_natSet))) @ Lsyl (!! iex k) (iand ,pm ,bcm)))))
		# a terminator cell counts `Q + 1`, never Z
		(theorem F sxbl2_lzJ ((L Q R class)) #"sx_isNat Q -> c_bk_glen L Q = nat_inc Q -> sxbl2_lz L Q R"
			(lets ((nQ '(Lsyl anl anl))
					(z (tr (sym '(Lsyl anr anl)) 'anr))
					(nz `(mtd (Lsyl pPeano1 (Lsyl natvNat ,nQ)) (exp ,(tr (sym `(Lsyl sxa_incV ,(up nQ))) '(Lsyl natvEq anr) '(La1i natv_Z))))))
				(wrap 2 `(exp (Lmpd ,z (Lsyl absurd ,nz))))))
		# the then-arm claims over every Nat `q`, by term induction
		(define (P1g claim X) (string-append "sxx_allSized T -> A. q (sx_isNat q -> " claim " (c_bk_tx " X ") q (sxb_tm G " X "))"))
		(define (P1 X) (P1g "sxbl2_lc" X))
		(theorem F sxbl2_P1Cg ((T G X Y class) (bound q set)) (string-append "X = Y -> (" (P1 "X") " <-> " (P1 "Y") ")")
			'(imeq2d @ !! aleqd q @ imeq2d (sylc sxbl2_lcCg c_bk_txEq sxb_trEq)))
		(define (P1z X) (P1g "sxbl2_lz" X))
		(theorem F sxbl2_P1zCg ((T G X Y class) (bound q set)) (string-append "X = Y -> (" (P1z "X") " <-> " (P1z "Y") ")")
			'(imeq2d @ !! aleqd q @ imeq2d (sylc sxbl2_lzCg c_bk_txEq sxb_trEq)))
		(define op-set (λ (r) `(Lsyl (!! sxc_opSet g hG) ,(r 1))))
		(define ef-set (λ (r) `(Lsyl sxc_efS ,(r 1))))
		(define (ix i) (λ (r) `(Lsyl sxb_idxSet ,(r i))))
		(define (il i) (λ (r) `(Lsyl sxb_ilSet ,(r i))))
		(define (tm i) (λ (r) `(Lsyl sxb_tmSet ,(r i))))
		# per `Term` rule: head, premises, arity, typing with its premises, the tx walk, the cell equation, the
		# continuation premise or #f, the decoding with its premises and sethoods, the claim's step with its sethoods
		# per claim: its induction congruence, alpha and instance lemmas, cell congruence, the branch cell's result, the
		# terminator cells' result or #f (then by the step), the steps per kind
		(define (ind1-pf pcg alpha inst cg br-res end-res steps)
			(define (case-pf h n ar ti tis w gl cont dec ens dsets ssets)
				(lets ((r (λ (i) (at 2 (pj n i)))) (as '(Lsyl anr anl)) (nq 'anr)
						(tX (apply app (cons ti (map r tis))))
						(weq `(sylc ,w ,as ,tX))
						(lC (and cont `(sylc c_bk_txTy ,(r cont) ,as)))
						(sC (if cont `(Lsyl sx_indSet ,lC) '(La1i sx_Nil_set)))
						(szC `(mpbid (Lsyl sx_sizedEq ,weq) (sylc sx_isListSized (Lsyl sxt_c_TermSized ,as) (sylc c_bk_txTy ,tX ,as))))
						(geq (tr `(sylc c_bk_glenEq ,weq ,refl) (apply app (append (list gl (node h ar) sC `(Lsyl sx_indSet ,nq) szC) (gl-heads h)))))
						(res (cond
							((eq? h 'br) (br-res r geq))
							((and end-res (not cont)) (end-res nq geq))
							(else
								(lets ((de (apply app (cons dec (append (map r ens) (map (λ (s) (s r)) dsets)))))
										(rest (if cont
											(lets ((ih `(Lmpd ,as (Lsyl (bi1i (!! mBeta x (Lsyl ,pcg (bi2i mSetEq)))) ,(r (+ cont 1))))))
												(list nq geq (app inst `(Lsyl sx_indSet (Lsyl nat_incTy ,nq)) ih `(Lsyl nat_incTy ,nq))))
											(list nq geq))))
									`(mpbird (sylc ,cg ,refl ,de) ,(apply app (cons (cdr (assq h steps)) (append (map (λ (s) (s r)) ssets) rest)))))))))
					(wrap n `(sylc (!! sx_abI x v ,pcg) ,(node h ar) (exp @ Lsyl ,alpha @ !! iald p @ exp ,res)))))
			`(Lsyl (!! sx_abE x v ,pcg) (!! sx_isc_TermInd a b c
				,(case-pf 'op 4 3 'sx_isc_Term_op '(1 2 3) 'sxbp_tnWop 'sxbl2_glO 3 'sxb_tmOp '(1 2 3) (list op-set) (list op-set (il 2) (tm 3)))
				,(case-pf 'eff 4 3 'sx_isc_Term_eff '(1 2 3) 'sxbp_tnWeff 'sxbl2_glE 3 'sxb_tmEff '(1 2 3) (list ef-set) (list ef-set (il 2) (tm 3)))
				,(case-pf 'br 5 3 'sx_isc_Term_br '(1 2 4) 'sxbp_tnWbr 'sxbl2_glB 2 #f '() '() '())
				,(case-pf 'jmp 2 2 'sx_isc_Term_jmp '(1 2) 'sxbp_tnWjmp 'sxbl2_glJ #f 'sxb_tmJmp '(1 2) '() (list (ix 1) (il 2)))
				,(case-pf 'exit 1 1 'sx_isc_Term_exit '(1) 'sxbp_tnWexit 'sxbl2_glX #f 'sxb_tmExit '(1) '() (list (ix 1))))))
		(theorem F sxbl2_ind ((T G X class) (bound a b c g q set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			(string-append "sx_isc_Term T X -> " (P1 "X"))
			(ind1-pf 'sxbl2_P1Cg 'sxbl2_alpha 'sxbl2_inst 'sxbl2_lcCg (λ (r geq) (app 'sxbl2_lcB geq)) #f
				'((op . sxbl2_lcO) (eff . sxbl2_lcE) (jmp . sxbl2_lcJ) (exit . sxbl2_lcX))))
		(theorem F sxbl2_indZ ((T G X class) (bound a b c g q set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			(string-append "sx_isc_Term T X -> " (P1z "X"))
			(ind1-pf 'sxbl2_P1zCg 'sxbl2_lzAlpha 'sxbl2_lzInst 'sxbl2_lzCg
				(λ (r geq) `(mpbird (sylc sxbl2_lzCg ,refl ,(app 'sxb_tmBr (r 1) (r 2) (r 4)))
					,(app 'sxbl2_lzB ((ix 1) r) ((tm 2) r) ((tm 4) r))))
				(λ (nq geq) (app 'sxbl2_lzJ nq geq))
				'((op . sxbl2_lzO) (eff . sxbl2_lzE))))
		# `bk_glen` over the walk from a decoded spine node `D`
		(def F local sxbl2_gx ((D V class) (dummy t set)) wff #"E. t (ms t = V /\ bk_isEnd (sxbw_tn D t))")
		(def F local sxbl2_gd ((D V class) (dummy t set)) wff
			#"(~ bk_isBr (sxbw_tn D mz) /\ V = u1) \/ (bk_isBr (sxbw_tn D mz) /\ ((pNat V /\ paLT u1 V) /\ (sxbl2_gx D V /\ A. t (word_below V t -> paLT mz t -> ms t = V \/ bk_isOp (sxbw_tn D t) \/ bk_isEff (sxbw_tn D t)))))")
		(define (gd-cg e0 et ev)
			`(oreqd (aneqd (noteqd (Lsyl sxc_isBrCg ,e0)) (Lsyl Teqeq1 ,ev))
				(aneqd (Lsyl sxc_isBrCg ,e0)
					(aneqd (aneqd (Lsyl sxbl2_pNatEq ,ev) (Lsyl ordLtCongR ,ev))
						(aneqd (!! exeqd t (aneqd (Lsyl Teqeq2 ,ev) (Lsyl sxc_isEndCg ,et)))
							(!! aleqd t (imeqd (Lsyl xBelowBound ,ev)
								(imeq2d (oreqd (oreqd (Lsyl Teqeq2 ,ev) (Lsyl sxc_isOpCg ,et)) (Lsyl sxbq_isEffCg ,et))))))))))
		(theorem F sxbl2_gdCg ((D E V W class)) #"D = E -> V = W -> (sxbl2_gd D V <-> sxbl2_gd E W)"
			`(exp ,(gd-cg (tn-eq 'anl refl) (tn-eq 'anl refl) 'anr)))
		(theorem F sxbl2_glenAt ((L J M V class)) #"sxbl2_gd (sxbw_sn (bk_body L J) M) V -> bk_glen L J M V"
			`(mpbird ,(gd-cg '(La1i sxbw_node) '(La1i sxbw_node) refl) Lid))
		(theorem F sxbl2_gdN ((D V class)) #"~ bk_isBr (sxbw_tn D mz) -> V = u1 -> sxbl2_gd D V" (with-dummies (t) '(exp @ Lsyl orl Lid)))
		# a branch whose then-arm ends at `K`: `K + 2` nodes
		(theorem F sxbl2_gdB ((I B C K V class))
			#"ir_isSet I -> ir_isSet B -> ir_isSet C -> pNat K -> pNat V -> V = ms (ms K) -> sxbl2_gc B K -> sxbl2_gd (ir_br I B C) V"
			(lets ((h (λ (i) (pj 7 i)))
					(brS (ps `(La1i ,(ir_numSet 2)) (ps (h 1) (ps (h 2) (h 3)))))
					(isb `(mpbird (Lsyl sxc_isBrCg (Lsyl sxbw_tn0 ,brS)) ,(app 'sxc_brI (h 1) (h 2) (h 3))))
					(lt1 (app 'ordNonzero `(Lsyl pSuccNat ,(h 4)) `(Lsyl pPeano1 ,(h 4))))
					(lt2 `(mpbird (sylc ordSucc (La1i pZeroNat) (Lsyl pSuccNat ,(h 4))) ,lt1))
					(ltV `(mpbird (Lsyl sxbq_ltL (La1i sxb_u1)) (mpbird (Lsyl ordLtCongR ,(h 6)) ,lt2)))
					(shift (λ (k px) (app 'sxbw_tnB px (k 1) (k 2) (k 3))))
					(e (λ (i) (at 1 (h i))))
					(ex `(!! opsUse t (Lsyl (!! sxb_setE t) (Lsyl ws_natSet (Lsyl pSuccNat ,(h 4)))) @ Lsyl (!! iex t)
						(iand ,(tr '(Lsyl Tsuceq anr) (sym (e 6)))
							(mpbird (Lsyl sxc_isEndCg ,(tr (tn-eq refl 'anr) (shift e (e 4)))) (Lsyl sxbl2_gcEnd ,(e 7))))))
					(zero `(Lmpd (mpbid (Lsyl ordLtCongR anr) (Lsyl anr anl)) (Lsyl absurd (La1i (ax_mp pZeroNat ordIrrefl)))))
					(wb2 '(Lsyl anr (Lsyl anl anl))) (fj '(Lsyl anl anr)) (tj '(Lsyl anr anr))
					(pt `(Lsyl sxbq_pn (Lsyl anl ,wb2)))
					(h4 (λ (i) (at 4 (h i))))
					(pj3 `(Lsyl sxbq_pn ,(up fj)))
					(l1 `(mpbid (Lsyl ordLtCongR ,(h4 6)) anr))
					(l2 `(mpbid (sylc ordSucc ,(up pt) (Lsyl pSuccNat ,(h4 4))) ,l1))
					(l3 `(mpbid (Lsyl sxbq_ltL ,(up tj)) ,l2))
					(l4 `(mpbid (sylc ordSucc ,pj3 ,(h4 4)) ,l3))
					(oe `(Lmpd (iand ,(up fj) ,l4) (Lsyl (!! get u ,hinst) (Lsyl sxbl2_gcAll ,(h4 7)))))
					(ej (tr (tn-eq refl (up tj)) (shift h4 pj3)))
					(far `(Lmpd (mpbird ,(kinds ej) ,oe) (eord (exp (Lsyl orl (Lsyl orr anr))) (exp (Lsyl orr anr)))))
					(succ `(Lcom12 @ !! eex j @ Lcom12 @ exp @
						Lmpd (sylc ordSuccBound ,pt (Lsyl anr ,wb2)) (eord (exp (Lsyl orl (Lsyl orl anr))) (exp ,far))))
					(all `(!! iald t @ exp @ exp @ Lmpd (Lsyl sxbq_nat (Lsyl anl (Lsyl anr anl))) (eord (exp ,zero) ,succ))))
				(wrap 7 `(Lsyl orr (iand ,isb (iand (iand ,(h 5) ,ltV) (iand ,ex ,all)))))))
		(define hB1 '(La1i (ax_mp sx_isNat_Z sx_isNat_B1)))
		(theorem F sxbl2_gdBr ((T G I B C class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sxx_allSized T -> sx_isc_Idx I -> sx_isc_Term T B -> sx_isc_Term T C -> ~ c_bk_gl (sx_br I B C) = sx_Z -> sxbl2_gd (sxb_tm G (sx_br I B C)) (natv (c_bk_gl (sx_br I B C)))"
			(lets ((h (λ (i) (pj 5 i)))
					(c (λ (i) (at 1 (h i))))
					(glb (tr `(Lsyl ws_ifT ,hd) '(La1i (ax_mp mEqId (ax_mp (ax_mp sx_arg2Node c_bk_txEq) c_bk_glenEq)))))
					(ex `(Lmpd (mtbird (Lsyl Teqeq1 ,(sym glb)) ,(h 5))
						,(app 'sxbl2_inst `(Lsyl sx_indSet ,hB1) `(sylc (!! sxbl2_ind a b c g q hG) ,(h 3) ,(h 1)) hB1)))
					(pk '(Lsyl anl anr))
					(pS `(Lsyl pSuccNat ,pk))
					(one (tr '(La1i (ax_mp sx_isNat_Z natv_B1)) '(La1i (ax_mp natv_Z Tb1eq)) '(La1i sxb_u1)))
					(veq (tr `(Lsyl natvEq ,glb) '(Lsyl anl (Lsyl anr anr)) `(sylc pAddEq ,refl ,one) `(sylc pAddS ,pS (La1i pZeroNat))
						`(Lsyl Tsuceq (Lsyl pAdd0 ,pS))))
					(pV `(Lsyl natvNat (sylc c_bk_glTy ,(app 'sx_isc_Term_br (c 2) (c 3) (c 4)) ,(c 1))))
					(gdb (app 'sxbl2_gdB `(Lsyl sxb_idxSet ,(c 2)) `(Lsyl sxb_tmSet ,(c 3)) `(Lsyl sxb_tmSet ,(c 4)) pk pV veq
						'(Lsyl anr (Lsyl anr anr)))))
				(wrap 5 `(mpbird (sylc sxbl2_gdCg ,(app 'sxb_tmBr (h 2) (h 3) (h 4)) ,refl)
					(Lmpd ,ex (Lcom12 @ !! eex k @ Lcom12 @ exp ,gdb))))))
		# the group claim per term, by cases on its rule
		(define (P2 X) (string-append "sxx_allSized T -> ~ c_bk_gl " X " = sx_Z -> sxbl2_gd (sxb_tm G " X ") (natv (c_bk_gl " X "))"))
		(theorem F sxbl2_P2Cg ((T G X Y class)) (string-append "X = Y -> (" (P2 "X") " <-> " (P2 "Y") ")")
			'(imeq2d @ imeqd (noteqd (Lsyl Teqeq1 c_bk_glEq)) (sylc sxbl2_gdCg sxb_trEq (Lsyl natvEq c_bk_glEq))))
		(define (ind2-pf)
			(define (case-pf h n ar tag dec ens dsets nb nsets)
				(lets ((r (λ (i) (at 2 (pj n i))))
						(res (if (eq? h 'br)
							(app '(!! sxbl2_gdBr g hG) '(Lsyl anr anl) (r 1) (r 2) (r 4) 'anr)
							(lets ((de (apply app (cons dec (append (map r ens) (map (λ (s) (s r)) dsets)))))
									(ss (map (λ (s) (s r)) nsets))
									(sD (ps `(La1i ,(ir_numSet tag)) (let ps-all ((l ss)) (if (null? (cdr l)) (car l) (ps (car l) (ps-all (cdr l)))))))
									(e0 (tr (tn-eq de refl) `(Lsyl sxbw_tn0 ,sD)))
									(nbp (apply app (cons nb ss)))
									(veq (tr `(Lsyl natvEq (Lsyl ws_ifF ,(hne h 'br))) '(La1i (ax_mp sx_isNat_Z natv_B1)) '(La1i (ax_mp natv_Z Tb1eq)))))
								(app 'sxbl2_gdN `(mtbird (Lsyl sxc_isBrCg ,e0) ,nbp) veq)))))
					(wrap n `(sylc (!! sx_abI x v sxbl2_P2Cg) ,(node h ar) (exp @ exp ,res)))))
			`(Lsyl (!! sx_abE x v sxbl2_P2Cg) (!! sx_isc_TermInd a b c
				,(case-pf 'op 4 3 0 'sxb_tmOp '(1 2 3) (list op-set) 'sxbl2_nBO (list op-set (il 2) (tm 3)))
				,(case-pf 'eff 4 3 1 'sxb_tmEff '(1 2 3) (list ef-set) 'sxbl2_nBE (list ef-set (il 2) (tm 3)))
				,(case-pf 'br 5 3 #f #f '() '() #f '())
				,(case-pf 'jmp 2 2 3 'sxb_tmJmp '(1 2) '() 'sxbl2_nBJ (list (ix 1) (il 2)))
				,(case-pf 'exit 1 1 4 'sxb_tmExit '(1) '() 'sxbl2_nBX (list (ix 1))))))
		(theorem F sxbl2_gdInd ((T G X class) (bound a b c g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			(string-append "sx_isc_Term T X -> " (P2 "X")) (ind2-pf))
		# a branch whose then-arm meets a branch before a terminator has no group length
		(theorem F sxbl2_nEB ((x y z set)) #"~ bk_isEff (ir_br x y z)"
			'(mt (!! eex f @ !! eex a @ !! eex k @ Lsyl (absurd sem_neEB) ir_eqcom) (notnot1 tru)))
		(theorem F sxbl2_brNot ((X class)) #"bk_isBr X -> ~ (bk_isOp X \/ bk_isEff X)"
			'(!! eex i @ !! eex b @ !! eex c @
				sem_orN (mtbird (Lsyl sxc_isOpCg Lid) (La1i xi_nOB)) (mtbird (Lsyl sxbq_isEffCg Lid) (La1i sxbl2_nEB))))
		(theorem F sxbl2_gdNo ((I B C K V class))
			#"ir_isSet I -> ir_isSet B -> ir_isSet C -> pNat K -> sxbl2_bc B K -> ~ sxbl2_gd (ir_br I B C) V"
			(lets ((h (λ (i) (pj 5 i)))
					(lift (λ (k x) (if (= k 0) x (at k x))))
					(g (λ (d i) (lift d (h i))))
					(brS (λ (d) (ps `(La1i ,(ir_numSet 2)) (ps (g d 1) (ps (g d 2) (g d 3))))))
					(isb (λ (d) `(mpbird (Lsyl sxc_isBrCg (Lsyl sxbw_tn0 ,(brS d))) ,(app 'sxc_brI (g d 1) (g d 2) (g d 3)))))
					(tnB (λ (d pT) (app 'sxbw_tnB pT (g d 1) (g d 2) (g d 3))))
					# under the second disjunct, then its terminator `t`
					(gx1 '(Lsyl anl (Lsyl anr (Lsyl anr anr)))) (all1 '(Lsyl anr (Lsyl anr (Lsyl anr anr))))
					(pV1 '(Lsyl anl (Lsyl anl (Lsyl anr anr))))
					(et '(Lsyl anl anr)) (en '(Lsyl anr anr))
					(pt (app 'xs_sucNat '(La1i ir_setIsSet) `(mpbird (Lsyl sxbl2_pNatEq ,et) ,(up pV1))))
					(zero (app 'xi_endNot (up en) `(Lsyl orr (mpbird (Lsyl sxc_isBrCg ,(tn-eq refl 'anr)) ,(isb 3)))))
					# `t = j + 1`, by `j` against `K`
					(fj '(Lsyl anl anr)) (tj '(Lsyl anr anr)) (pj `(Lsyl sxbq_pn ,fj))
					(endj `(mpbid (Lsyl sxc_isEndCg ,(tr (tn-eq refl tj) (tnB 3 pj))) ,(up en)))
					(eq (app 'xi_endNot (up endj) `(Lsyl orr (mpbird (Lsyl sxc_isBrCg ,(tn-eq refl 'anr)) (Lsyl sxbl2_bcBr ,(g 4 5))))))
					(lt (app 'xi_endNot (up endj)
						`(Lsyl orl (Lmpd (iand ,(up fj) anr) (Lsyl (!! get w ,hinst) (Lsyl sxbl2_bcAll ,(g 4 5)))))))
					# `K < j`: node `K + 1` is the branch, below the terminator
					(pK5 (g 5 4)) (pmK `(Lsyl pSuccNat ,pK5))
					(pu `(mpbird (Lsyl sxbl2_pNatEq anr) ,pmK))
					(pt5 (lift 3 pt)) (et5 (lift 3 et))
					(mKt `(mpbird (Lsyl ordLtCongR ,(lift 2 tj)) (mpbird (sylc ordSucc ,pK5 ,(lift 2 pj)) (Lsyl anr anl))))
					(mKV (app 'ordTrans pmK mKt `(mpbid (Lsyl ordLtCongR ,et5) (Lsyl ordLtSuccSelf ,pt5))))
					(zlu `(mpbird (Lsyl ordLtCongR anr) ,(app 'ordNonzero pmK `(Lsyl pPeano1 ,pK5))))
					(tq0 (tn-eq refl '(bi2i mSetEq)))
					(hu `(bi1d (imeqd xBelowIdx (imeqd (Lsyl ordLtCongR (bi2i mSetEq))
						(oreqd (oreqd (Lsyl Teqeq1 (Lsyl Tsuceq (bi2i mSetEq))) (Lsyl sxc_isOpCg ,tq0)) (Lsyl sxbq_isEffCg ,tq0))))))
					(disj `(Lmpd ,zlu (Lmpd (iand (Lsyl sxb_natFin ,pu) (mpbird (Lsyl sxbq_ltL anr) ,mKV)) (Lsyl (!! get w ,hu) ,(lift 4 all1)))))
					(brK `(mpbird (Lsyl sxc_isBrCg ,(tr (tn-eq refl 'anr) (tnB 5 pK5))) (Lsyl sxbl2_bcBr ,(g 5 5))))
					(ut `(mpbid (sylc pPeano2 ,(up pu) ,(up pt5)) ,(tr 'anr (sym (up et5)))))
					(msv `(Lmpd (mpbid (Lsyl sxbq_ltL ,(tr (sym '(Lsyl anr anl)) ut)) ,(up mKt)) (Lsyl absurd (Lsyl ordIrrefl ,(up pt5)))))
					(oe (λ (d) `(Lmpd (Lsyl ,d anr) (Lsyl absurd (Lsyl sxbl2_brNot ,(up brK))))))
					(gt `(!! opsUse u (Lsyl (!! sxb_setE u) (Lsyl ws_natSet (Lsyl pSuccNat ,(g 4 4))))
						(Lmpd ,disj (eord (eord (exp ,msv) (exp ,(oe 'orl))) (exp ,(oe 'orr))))))
					(succ `(Lmpd (sylc bkS_Ttri ,(g 3 4) ,pj) (eord (eord (exp ,eq) (exp ,lt)) (exp ,gt))))
					(body2 `(Lmpd (Lsyl sxbq_nat (Lsyl sxb_natFin ,pt)) (eord (exp ,zero) (Lcom12 @ !! eex j @ Lcom12 @ exp ,succ))))
					(body1 `(Lmpd ,gx1 (Lcom12 @ !! eex t @ Lcom12 @ exp ,body2))))
				(wrap 5 `(sem_orN (sem_nanl (Lsyl notnot1 ,(isb 0))) (inotda ,body1)))))
		(theorem F sxbl2_gd0Br ((T G I B C V class) (bound g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			#"sxx_allSized T -> sx_isc_Idx I -> sx_isc_Term T B -> sx_isc_Term T C -> c_bk_gl (sx_br I B C) = sx_Z -> ~ sxbl2_gd (sxb_tm G (sx_br I B C)) V"
			(lets ((h (λ (i) (pj 5 i)))
					(c (λ (i) (at 1 (h i))))
					(glb (tr `(Lsyl ws_ifT ,hd) '(La1i (ax_mp mEqId (ax_mp (ax_mp sx_arg2Node c_bk_txEq) c_bk_glenEq)))))
					(ex `(Lmpd (mEqTrd ,(sym glb) ,(h 5))
						,(app 'sxbl2_lzInst `(Lsyl sx_indSet ,hB1) `(sylc (!! sxbl2_indZ a b c g q hG) ,(h 3) ,(h 1)) hB1)))
					(gdn (app 'sxbl2_gdNo `(Lsyl sxb_idxSet ,(c 2)) `(Lsyl sxb_tmSet ,(c 3)) `(Lsyl sxb_tmSet ,(c 4)) '(Lsyl anl anr) '(Lsyl anr anr))))
				(wrap 5 `(mtbird (sylc sxbl2_gdCg ,(app 'sxb_tmBr (h 2) (h 3) (h 4)) ,refl)
					(Lmpd ,ex (Lcom12 @ !! eex k @ Lcom12 @ exp ,gdn))))))
		(define (P2z X) (string-append "sxx_allSized T -> c_bk_gl " X " = sx_Z -> ~ sxbl2_gd (sxb_tm G " X ") V"))
		(theorem F sxbl2_P2zCg ((T G V X Y class)) (string-append "X = Y -> (" (P2z "X") " <-> " (P2z "Y") ")")
			`(imeq2d @ imeqd (Lsyl Teqeq1 c_bk_glEq) (noteqd (sylc sxbl2_gdCg sxb_trEq ,refl))))
		(define b1nz `(mtd (La1i ,(sx-sym-ne 'B1 'Z)) (exp ,(tr (sym '(La1i sx_headNode)) '(Lsyl sx_headEq anr) '(La1i sx_headNode)))))
		(define (ind2z-pf)
			(define (case-pf h n ar)
				(lets ((r (λ (i) (at 2 (pj n i))))
						(res (if (eq? h 'br)
							(app '(!! sxbl2_gd0Br g hG) '(Lsyl anr anl) (r 1) (r 2) (r 4) 'anr)
							`(Lmpd anr (Lsyl absurd (mtbird (Lsyl Teqeq1 (Lsyl ws_ifF ,(hne h 'br))) ,b1nz))))))
					(wrap n `(sylc (!! sx_abI x v sxbl2_P2zCg) ,(node h ar) (exp @ exp ,res)))))
			`(Lsyl (!! sx_abE x v sxbl2_P2zCg) (!! sx_isc_TermInd a b c
				,(case-pf 'op 4 3) ,(case-pf 'eff 4 3) ,(case-pf 'br 5 3) ,(case-pf 'jmp 2 2) ,(case-pf 'exit 1 1))))
		(theorem F sxbl2_gdInd0 ((T G V X class) (bound a b c g set) (hG #"g ec. T -> ws_isSet (sxb_ap G g)"))
			(string-append "sx_isc_Term T X -> " (P2z "X")) (ind2z-pf))
		(theorem F sxbl2_glenAtR ((L J M V class)) #"bk_glen L J M V -> sxbl2_gd (sxbw_sn (bk_body L J) M) V"
			`(mpbid ,(gd-cg '(La1i sxbw_node) '(La1i sxbw_node) refl) Lid))
		# `pThe` with no witness
		(theorem F sxbl2_theEmpty ((bound n y set) (P (wff n)) (Q (wff y)) (hs #"n =s y -> (P <-> Q)"))
			#"A. y (finiteNat y -> ~ Q) -> pThe (pAb n P) = mz"
			'(Lsyl (!! pThe0 aux1) @ Lsyl notnot1 @ alimi @ exp @ mtand (Lmpd anr anl) @ mpbid
				(Lsyl (syl5bb (bitr bElCv (!! mBeta n @ aneqd bFin hs)) bian1) (Lsyl anr anl)) @ mpbird
				(sylc bPEval anr (Lsyl anr anl)) (mpbird (Lsyl bSingleAt (Lsyl anr anl)) (La1i mEqId))))
		(theorem F sxbl2_glenS ((L J M class) (n y set)) #"n =s y -> (bk_glen L J M n <-> bk_glen L J M y)"
			'(Lsyl bkL_glenC (bi2i mSetEq)))
		# `bk_glen` and `bk_gl` of the group at decoded spine node `X`
		(define gl-hyps0 "sx_isc_IrList (sxt_c_Block T) L -> sx_isNat J -> sx_isNat M -> sx_head (c_bk_body L J) = sym_Some -> list_nth_or (c_bk_opt_list (c_bk_spine (sx_arg1 (c_bk_body L J)))) M sx_None = sx_Some X -> ")
		(define gl-hyps (string-append gl-hyps0 "~ c_bk_gl X = sx_Z -> "))
		# from the first 5 premises: the spine node's typing, the decoded spine node, `c_bk_gl` of it as of `X`
		(define (glen-parts h)
			(lets ((no (λ (hs) `(Lmpd (mEqTrd (opsSym (Lsyl ,hs anl)) (mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode)))
						(La1i (ax_mp ,(sx-sym-ne 'Some 'None) absurd)))))
					(opt `(sxn_syl3 c_bk_bodyTy ,(h 1) ,(h 2) (La1i hS)))
					(el `(Lmpd (Lsyl sx_isOptionInv ,opt) (eord (exp ,(no (h 4))) (exp (Lsyl anr anr)))))
					(tA `(Lsyl sx_isc_Term_elE ,el))
					(body (tr (app '(!! sxbb_body g hS hG) (h 1) (h 2)) `(Lsyl sxbp_optS ,(h 4))
						`(sylc sxbb_tmGAt (Lsyl sx_indSet ,tA) (Lsyl sxb_tmSet ,tA))))
					(elZ (app 'list_nth_orTy `(sylc c_bk_opt_listTy (sylc c_bk_spineTy ,tA (La1i hS)) (La1i hS)) (h 3)
						'(La1i (ax_mp sx_isOption_None sx_isOption_el)) '(La1i (ax_mp (ax_mp hS sxt_c_TermSized) sxt_OptionSized))))
					(hZ `(mEqTrd (Lsyl sx_headEq ,(h 5)) (La1i sx_headNode)))
					(elA `(Lmpd (Lsyl sx_isOptionInv (Lsyl sx_isOption_elE ,elZ)) (eord (exp ,(no hZ)) (exp (Lsyl anr anr)))))
					(st `(Lsyl sxbp_someT (iand ,hZ ,elA)))
					(deq (tr `(sylc sxbp_snCg ,body ,refl) (app '(!! sxbn_spine g hG) '(La1i hS) tA (h 3)) `(Lsyl anl ,st)))
					(glZ `(Lsyl c_bk_glEq (mEqTrd (Lsyl sxx_arg1Eq ,(h 5)) (La1i sx_arg1Node)))))
				(values `(Lsyl sx_isc_Term_elE ,elA) deq glZ)))
		(theorem F pub sxbn_glen ((T K L J M X class) (bound g set) (hS #"sxx_allSized T") (hG #"g ec. T -> ws_isSet (sxb_ap (sxb_cvG K) g)"))
			(string-append gl-hyps "bk_glen (sxb_gl (sxb_blkG K) L) (natv J) (natv M) (natv (c_bk_gl X))")
			(lets ((h (λ (i) (pj 6 i)))
					(tA deq glZ (glen-parts h))
					(gdZ `(Lmpd (mtbird (Lsyl Teqeq1 ,glZ) ,(h 6)) (sylc (!! sxbl2_gdInd a b c g hG) ,tA (La1i hS))))
					(gd1 `(mpbird (sylc sxbl2_gdCg ,deq ,(sym `(Lsyl natvEq ,glZ))) ,gdZ)))
				(wrap 6 `(Lsyl sxbl2_glenAt ,gd1))))
		(theorem F pub sxbn_gl ((T K L J M X class) (bound g set) (hS #"sxx_allSized T") (hG #"g ec. T -> ws_isSet (sxb_ap (sxb_cvG K) g)"))
			(string-append gl-hyps "bk_gl (sxb_gl (sxb_blkG K) L) (natv J) (natv M) = natv (c_bk_gl X)")
			(wrap 6 `(Lsyl xi_glUniq ,(apply app (cons '(!! sxbn_glen g hS hG) (map (λ (i) (pj 6 i)) '(1 2 3 4 5 6)))))))
		# a Z group length: old `bk_gl` has no witness, its `pThe` is 0 = `natv sx_Z`
		(theorem F pub sxbn_gl0 ((T K L J M X class) (bound g set) (hS #"sxx_allSized T") (hG #"g ec. T -> ws_isSet (sxb_ap (sxb_cvG K) g)"))
			(string-append gl-hyps0 "bk_gl (sxb_gl (sxb_blkG K) L) (natv J) (natv M) = natv (c_bk_gl X)")
			(lets ((h1 (λ (i) (at 1 (pj 5 i))))
					(tA deq glZ (glen-parts h1))
					(nogd `(Lmpd (mEqTrd ,glZ anr) (sylc (!! sxbl2_gdInd0 a b c g hG) ,tA (La1i hS))))
					(noy `(!! iald y @ exp @ mtd (mtbird (sylc sxbl2_gdCg ,(up deq) ,refl) ,(up nogd)) (La1i sxbl2_glenAtR)))
					(zero (tr `(Lsyl (!! sxbl2_theEmpty n y sxbl2_glenS) ,noy) (sym '(La1i natv_Z)) (sym '(Lsyl natvEq anr))))
					(nz `(Lsyl xi_glUniq ,(apply app (cons '(!! sxbn_glen g hS hG) (append (map h1 '(1 2 3 4 5)) '(anr)))))))
				(wrap 5 `(casesd (exp ,zero) (exp ,nz)))))))
