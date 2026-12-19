# natv of the SX Nat arithmetic: the exported functions against pAdd, pMul, paLT, by binary induction
(define-library (SX bridge nat arith)
	(import (owl toplevel)
		(core file)
		(SX bridge nat tac)
		(prefix (only (SX bridge nat case) F) SX/bridge/nat/case:)
		(prefix (only (SX bridge bridge) F) SX/bridge/bridge:))
	(export F)
	(begin
		(define F (unit "SX/bridge/nat/arith"))
		(import-unit F SX/bridge/nat/case:F)
		(import-unit F SX/bridge/bridge:F)
		(define cw '(Lsyl sxx_elEq (sylc ws_prEq (La1i mEqId) Lid)))
		(define ck '(imeqd (La1i biid) sxx_elEq))
		# induction on Nat under a context G
		(theorem F pub sxa_natIndD ((G wff) (K Y class) (bound x set)
				(hz #"G -> sx_Z e. K") (h0 #"G -> sx_isNat x -> x e. K -> ~ x = sx_Z -> sx_B0 x e. K")
				(h1 #"G -> sx_isNat x -> x e. K -> sx_B1 x e. K"))
			#"G -> sx_isNat Y -> Y e. K"
			(let ((ih `(Lsyl (bi1i (!! mBeta w (Lsyl ,ck (bi2i mSetEq)))) ,(an 'l 'l 'r))))
				`(Lcom12 (Lsyl (!! sx_abE w v ,ck)
						(!! sx_isNatInd x (ax_mp hz (ax_mp sx_Z_set (!! sx_abI w v ,ck)))
							(exp @ exp @ sylc (!! sx_abI w v ,ck) (Lsyl sx_B0_set (Lsyl sx_indSet anll))
								(exp ,(mp* 'h0 'anr (an 'l 'l 'l) `(Lmpd anr ,ih) (an 'l 'r))))
							(exp @ sylc (!! sx_abI w v ,ck) (Lsyl sx_B1_set (Lsyl sx_indSet anl))
								(exp ,(mp* 'h1 'anr (an 'l 'l) `(Lmpd anr (Lsyl (bi1i (!! mBeta w (Lsyl ,ck (bi2i mSetEq)))) ,(an 'l 'r))))))))
					)))
		(theorem F sxa_qc ((P A class) (bound x y set))
			#"x = A -> (A. y (sx_isNat y -> ws_pr x y e. P) <-> A. y (sx_isNat y -> ws_pr A y e. P))"
			'(!! aleqd y (imeqd (La1i biid) (Lsyl sxx_elEq (sylc ws_prEq Lid (La1i mEqId))))))
		(theorem F sxa_qy ((P X A class) (y set))
			#"y = A -> ((sx_isNat y -> ws_pr X y e. P) <-> (sx_isNat A -> ws_pr X A e. P))"
			`(imeqd (Lsyl sx_indCong Lid) ,cw))
		(define get-at '(exp @ mpbid (Lsyl sxa_qy (Lsyl (bi2i mSetEq) anl)) anr))
		(theorem F sxa_i2s ((P X Y class) (bound y set))
			#"A. y (sx_isNat y -> ws_pr X y e. P) -> sx_isNat Y -> ws_pr X Y e. P"
			`(exp @ !! opsUse a (Lsyl sx_indSet anr) @ Lmpd ,(an 'l 'r) @ mpbid (Lsyl sxa_qy anr) @
				Lsyl (!! get y ,get-at) ,(an 'l 'l)))
		(def F local sxa_q2 ((P class) (dummy q u set)) class #"{q | A. u (sx_isNat u -> ws_pr q u e. P)}")
		(define (abI-w set q) `(sylc (!! sx_abI w v ,cw) ,set ,q))
		(define (abI-q set q) `(sylc (!! sx_abI q v (!! sxa_qc q u)) ,set ,q))
		(define (ih-at c0 ihc0 ny) `(Lmpd ,ny (Lsyl (!! get u ,get-at) (Lsyl ,ihc0 ,c0))))
		# the inner induction on y under the outer context: Z, B0 and B1 cases from the hypotheses
		(define (inner hzc h0c h1c xs0 xs1 ihc0)
			`(!! sxa_natIndD y
				(Lsyl (ax_mp sx_Z_set (!! sx_abI w v ,cw)) ,hzc)
				(exp @ exp @ exp ,(abI-w '(Lsyl sx_B0_set (Lsyl sx_indSet anllr))
					(apply mp* (cons h0c (append (map (λ (p) (list 'Lsyl p (an 'l 'l 'l))) xs0) (list 'anllr 'anr (ih-at (an 'l 'l 'l) ihc0 'anllr)))))))
				(exp @ exp ,(abI-w '(Lsyl sx_B1_set (Lsyl sx_indSet anlr))
					(apply mp* (cons h1c (append (map (λ (p) (list 'Lsyl p (an 'l 'l))) xs1) (list 'anlr (ih-at (an 'l 'l) ihc0 'anlr)))))))))
		(define (all-u in) `(!! iald u @ exp @ Lsyl (!! sx_abE w v ,cw) @ Lmpd anr @ Lsyl ,in anl))
		# induction on 2 Nats along their bits together
		(theorem F pub sxa_ind2 ((P X Y class) (bound x y set)
				(hZ #"sx_isNat y -> ws_pr sx_Z y e. P")
				(h0Z #"sx_isNat x -> ~ x = sx_Z -> ws_pr (sx_B0 x) sx_Z e. P")
				(h00 #"sx_isNat x -> ~ x = sx_Z -> sx_isNat y -> ~ y = sx_Z -> ws_pr x y e. P -> ws_pr (sx_B0 x) (sx_B0 y) e. P")
				(h01 #"sx_isNat x -> ~ x = sx_Z -> sx_isNat y -> ws_pr x y e. P -> ws_pr (sx_B0 x) (sx_B1 y) e. P")
				(h1Z #"sx_isNat x -> ws_pr (sx_B1 x) sx_Z e. P")
				(h10 #"sx_isNat x -> sx_isNat y -> ~ y = sx_Z -> ws_pr x y e. P -> ws_pr (sx_B1 x) (sx_B0 y) e. P")
				(h11 #"sx_isNat x -> sx_isNat y -> ws_pr x y e. P -> ws_pr (sx_B1 x) (sx_B1 y) e. P"))
			#"sx_isNat X -> sx_isNat Y -> ws_pr X Y e. P"
			`(exp @ sylc sxa_i2s
				(Lsyl (!! sx_abE q v (!! sxa_qc q u)) (Lsyl (ax_mp tru
					(! sxa_natIndD (wtru) (sxa_q2 P) X x
						(La1i (ax_mp (!! ax_gen u (ax_mp (!! ax_gen y hZ) (!! get y ,get-at))) (ax_mp sx_Z_set (!! sx_abI q v (!! sxa_qc q u)))))
						(La1i @ exp @ exp ,(abI-q '(Lsyl sx_B0_set (Lsyl sx_indSet anll))
							(all-u (inner '(sylc h0Z anll anr) 'h00 'h01 '(anll anr) '(anll anr) '(Lsyl (!! sx_abE q v (!! sxa_qc q u)) anlr)))))
						(La1i @ exp ,(abI-q '(Lsyl sx_B1_set (Lsyl sx_indSet anl))
							(all-u (inner '(Lsyl h1Z anl) 'h10 'h11 '(anl) '(anl) '(Lsyl (!! sx_abE q v (!! sxa_qc q u)) anr)))))))
					anl))
				anr))
		(define (nv0 nx nzx) `(sylc natv_B0 ,nx ,nzx))
		(define (nv1 nx) `(Lsyl natv_B1 ,nx))
		(define (pn nx) `(Lsyl natvNat ,nx))
		(define (nat0 nx nzx) `(sylc sx_isNat_B0 ,nx ,nzx))
		(define (nat1 nx) `(Lsyl sx_isNat_B1 ,nx))
		(define (nveq p) `(Lsyl natvEq ,p))
		(define (set-of p) `(Lsyl sx_indSet ,p))
		(define (c1 e) `(La1i ,e))
		# PHI over (cv w): G -> sx_isNat Y -> PHI at Y, from G -> PHI at Z and the steps in
		# ((G /\ nat x) /\ x e. K) /\ ~ x = Z (B0) and (G /\ nat x) /\ x e. K (B1); the IH by (ih1 path)
		(define (ind1 G phi Y pz p0 p1)
			(lets ((C (cdr (cong phi (list (cons '(cv w) (cons 'A 'Lid))))))
					(K (list 'cab 'w phi)))
				`(exp @ Lsyl (!! sx_abE w v ,C) @ Lmpd anr @ Lsyl
					(! sxa_natIndD ,G ,K ,Y x
						(Lsyl (ax_mp sx_Z_set (!! sx_abI w v ,C)) ,pz)
						(exp @ exp @ exp @ sylc (!! sx_abI w v ,C) (Lsyl sx_B0_set (Lsyl sx_indSet anllr)) ,p0)
						(exp @ exp @ sylc (!! sx_abI w v ,C) (Lsyl sx_B1_set (Lsyl sx_indSet anlr)) ,p1))
					anl)))
		(define (ih-w phi path) `(Lsyl (!! sx_abE w v ,(cdr (cong phi (list (cons '(cv w) (cons 'A 'Lid)))))) ,path))
		(define (dbl-phi) '(wceq (natv (nat_dbl (cv w))) (Tb0 (natv (cv w)))))
		(theorem F pub sxa_dblV ((X class)) #"sx_isNat X -> natv (nat_dbl X) = Tb0 (natv X)"
			`(ax_mp tru ,(ind1 '(wtru) (dbl-phi) 'X
				(tr (c1 '(ax_mp sxa_dblZ natvEq)) (c1 'natv_Z) (c1 '(ax_mp Tb00 Teqcom)) (c1 '(ax_mp (ax_mp natv_Z Tb0eq) Teqcom)))
				(tr (nveq '(sylc sxa_dbl0 anllr anr)) (nv0 (nat0 'anllr 'anr) (c1 'sxb_b0nz)))
				(tr (nveq '(Lsyl sxa_dbl1 anlr)) (nv0 (nat1 'anlr) (c1 'sxb_b1nz))))))
		(define (inc-phi) '(wceq (natv (nat_inc (cv w))) (ms (natv (cv w)))))
		(theorem F pub sxa_incV ((X class)) #"sx_isNat X -> natv (nat_inc X) = ms (natv X)"
			`(ax_mp tru ,(ind1 '(wtru) (inc-phi) 'X
				(tr (c1 '(ax_mp sxa_incZ natvEq)) (c1 '(ax_mp sx_isNat_Z natv_B1)) (c1 '(ax_mp natv_Z Tb1eq)) (c1 'Tb10)
					(c1 '(ax_mp (ax_mp natv_Z Tsuceq) Teqcom)))
				(tr (nveq '(sylc sxa_inc0 anllr anr)) (nv1 'anllr) (sym `(Lsyl Tsuceq ,(nv0 'anllr 'anr))))
				(tr (nveq '(Lsyl sxa_inc1 anlr)) (nv0 '(Lsyl nat_incTy anlr) '(Lsyl nat_incNz anlr))
					`(Lsyl Tb0eq ,(ih-w (inc-phi) 'anr)) `(Lsyl sxb_tb0S ,(pn 'anlr)) (sym `(Lsyl Tsuceq ,(nv1 'anlr)))))))
		# a relation of pairs PSI over (ws_fst (cv p)), (ws_snd (cv p)): membership of a pair from PSI and back
		(define (pr-C psi)
			(cdr (cong psi (list (cons '(ws_fst (cv p)) (cons 'A (tr '(Lsyl ws_fstEq Lid) '(La1i ws_fstPr))))
				(cons '(ws_snd (cv p)) (cons 'B (tr '(Lsyl ws_sndEq Lid) '(La1i ws_sndPr))))))))
		(define (pr-I psi sa sb q) `(sylc (!! sx_abI p v ,(pr-C psi)) (sylc ws_prSet ,sa ,sb) ,q))
		(define (pr-I psi sa sb q) `(sylc (!! sx_abI p v ,(pr-C psi)) (sylc ws_prSet ,sa ,sb) ,q))
		(define (pr-E psi path) `(Lsyl (!! sx_abE p v ,(pr-C psi)) ,path))
		# the contexts of sxa_ind2's hypotheses, by case: (nat x, x /= Z, nat y, y /= Z), #f where absent; the IH is anr
		(define ctx2
			(list (cons 'zy (list #f #f 'Lid #f)) (cons 'oz (list 'anl 'anr #f #f))
				(cons 'oo (list (an 'l 'l 'l 'l) (an 'l 'l 'l 'r) (an 'l 'l 'r) (an 'l 'r)))
				(cons 'oi (list (an 'l 'l 'l) (an 'l 'l 'r) (an 'l 'r) #f)) (cons 'iz (list 'Lid #f #f #f))
				(cons 'io (list (an 'l 'l 'l) #f (an 'l 'l 'r) (an 'l 'r))) (cons 'ii (list (an 'l 'l) #f (an 'l 'r) #f))))
		(define (cx k i) (list-ref (cdr (assq k ctx2)) i))
		(define (nat-at k s) (if (eq? s 'x) (if (cx k 1) (nat0 (cx k 0) (cx k 1)) (nat1 (cx k 0))) (if (cx k 3) (nat0 (cx k 2) (cx k 3)) (nat1 (cx k 2)))))
		# sxa_ind2 at PSI; each case K's proof of PSI at its pair, from (cx K ..) and the IH
		(define (ind2 psi X Y hZ h0Z h00 h01 h1Z h10 h11)
			(let ((I (λ (sa sb q) (pr-I psi sa sb q))))
				`(! sxa_ind2 ,(list 'cab 'p psi) ,X ,Y x y
					,(I '(La1i sx_Z_set) (set-of 'Lid) hZ)
					(exp ,(I (set-of (nat-at 'oz 'x)) '(La1i sx_Z_set) h0Z))
					(exp @ exp @ exp @ exp ,(I (set-of (nat-at 'oo 'x)) (set-of (nat-at 'oo 'y)) h00))
					(exp @ exp @ exp ,(I (set-of (nat-at 'oi 'x)) (set-of (nat-at 'oi 'y)) h01))
					,(I (set-of (nat-at 'iz 'x)) '(La1i sx_Z_set) h1Z)
					(exp @ exp @ exp ,(I (set-of (nat-at 'io 'x)) (set-of (nat-at 'io 'y)) h10))
					(exp @ exp ,(I (set-of (nat-at 'ii 'x)) (set-of (nat-at 'ii 'y)) h11)))))
		(define (nva k s) (if (eq? s 'x) (if (cx k 1) (nv0 (cx k 0) (cx k 1)) (nv1 (cx k 0))) (if (cx k 3) (nv0 (cx k 2) (cx k 3)) (nv1 (cx k 2)))))
		(define (add0l q) (tr `(Daddcom (La1i pZeroNat) ,q) `(Lsyl pAdd0 ,q)))
		(define (case-eq lemma k) (apply mp* (cons lemma (filter (λ (p) p) (cdr (assq k ctx2))))))
		(define (add-psi) '(wceq (natv (nat_add (ws_fst (cv p)) (ws_snd (cv p)))) (pAdd (natv (ws_fst (cv p))) (natv (ws_snd (cv p))))))
		(theorem F pub sxa_addV ((X Y class)) #"sx_isNat X -> sx_isNat Y -> natv (nat_add X Y) = pAdd (natv X) (natv Y)"
			(lets ((ih (pr-E (add-psi) 'anr))
					(ty (λ (k) `(sylc nat_addTy ,(cx k 0) ,(cx k 2))))
					(rest (λ (k carry) (tr carry (sym `(sylc pAddEq ,(nva k 'x) ,(nva k 'y)))))))
				`(exp @ Lsyl (!! sx_abE p v ,(pr-C (add-psi))) @ sylc ,(ind2 (add-psi) 'X 'Y
					(tr (nveq '(Lsyl sxa_addZ Lid)) (sym (add0l (pn 'Lid))) (sym '(Lsyl Taddeq1 (La1i natv_Z))))
					(tr (nveq '(sylc sxa_add0Z anl anr)) (sym `(Lsyl pAdd0 ,(pn (nat-at 'oz 'x)))) (sym '(Lsyl Taddeq2 (La1i natv_Z))))
					(tr (nveq (case-eq 'sxa_add00 'oo)) `(Lsyl sxa_dblV ,(ty 'oo)) `(Lsyl Tb0eq ,ih)
						(rest 'oo (sym `(sylc sxb_add00 ,(pn (cx 'oo 0)) ,(pn (cx 'oo 2))))))
					(tr (nveq (case-eq 'sxa_add01 'oi)) (nv1 (ty 'oi)) `(Lsyl Tb1eq ,ih)
						(rest 'oi (sym `(sylc sxb_add01 ,(pn (cx 'oi 0)) ,(pn (cx 'oi 2))))))
					(tr (nveq '(Lsyl sxa_add1Z Lid)) (sym `(Lsyl pAdd0 ,(pn (nat-at 'iz 'x)))) (sym '(Lsyl Taddeq2 (La1i natv_Z))))
					(tr (nveq (case-eq 'sxa_add10 'io)) (nv1 (ty 'io)) `(Lsyl Tb1eq ,ih)
						(rest 'io (sym `(sylc sxb_add10 ,(pn (cx 'io 0)) ,(pn (cx 'io 2))))))
					(tr (nveq (case-eq 'sxa_add11 'ii)) (nv0 `(Lsyl nat_incTy ,(ty 'ii)) `(Lsyl nat_incNz ,(ty 'ii)))
						`(Lsyl Tb0eq (Lsyl sxa_incV ,(ty 'ii))) `(Lsyl Tb0eq (Lsyl Tsuceq ,ih))
						(rest 'ii (sym `(sylc sxb_add11 ,(pn (cx 'ii 0)) ,(pn (cx 'ii 2))))))) anl anr)))
		(define (mul-phi) '(wceq (natv (nat_mul (cv w) Y)) (pMul (natv (cv w)) (natv Y))))
		(theorem F pub sxa_mulV ((X Y class)) #"sx_isNat X -> sx_isNat Y -> natv (nat_mul X Y) = pMul (natv X) (natv Y)"
			(lets ((g0 (an 'l 'l 'l)) (x0 (an 'l 'l 'r)) (g1 (an 'l 'l)) (x1 (an 'l 'r)))
				`(Lcom12 ,(ind1 '(sx_isNat Y) (mul-phi) 'X
					(tr (nveq '(Lsyl sxa_mulZ Lid)) '(La1i natv_Z) (sym `(Dmul01 ,(pn 'Lid))) (sym '(Lsyl Tmuleq1 (La1i natv_Z))))
					(tr (nveq (mp* 'sxa_mul0 x0 'anr g0)) `(Lsyl sxa_dblV (sylc nat_mulTy ,x0 ,g0)) `(Lsyl Tb0eq ,(ih-w (mul-phi) (an 'l 'r)))
						(sym `(Daddmul ,(pn x0) ,(pn x0) ,(pn g0))) (sym `(Lsyl Tmuleq1 ,(nv0 x0 'anr))))
					(tr (nveq `(sylc sxa_mul1 ,x1 ,g1)) `(sylc sxa_addV ,g1 (Lsyl nat_dblTy (sylc nat_mulTy ,x1 ,g1)))
						`(Lsyl Taddeq2 (Lsyl sxa_dblV (sylc nat_mulTy ,x1 ,g1))) `(Lsyl Taddeq2 (Lsyl Tb0eq ,(ih-w (mul-phi) 'anr)))
						`(Daddcom ,(pn g1) (Lsyl Tb0Nat (sylc pMulNat ,(pn x1) ,(pn g1))))
						(sym `(Lsyl Taddeq1 (Daddmul ,(pn x1) ,(pn x1) ,(pn g1))))
						(sym `(DmulS1 (Lsyl Tb0Nat ,(pn x1)) ,(pn g1))) (sym `(Lsyl Tmuleq1 ,(nv1 x1))))))))
		# order of numerals by witnesses
		(theorem F pub sxa_ltI ((A B D class)) #"pNat D -> pAdd (ms A) D = B -> paLT A B"
			`(exp @ !! opsUse n anl @ Lsyl (!! iex n) @ iand ,(an 'r 'l) ,(tr `(sylc pAddEq (La1i mEqId) ,(an 'r 'r)) (an 'l 'r))))
		(define (with-lt lt body) `(!! opsUse d ,lt ,body))
		(define pd `(Lsyl bNatCv ,(an 'r 'l)))
		(theorem F pub sxa_lt00 ((A B class)) #"pNat A -> pNat B -> paLT A B -> paLT (Tb0 A) (Tb0 B)"
			(lets ((pa (an 'l 'l 'l)) (pb (an 'l 'l 'r)) (b0 (λ (p) `(Lsyl Tb0Nat ,p))))
				`(exp @ exp ,(with-lt 'anr
					`(sylc sxa_ltI (Lsyl pSuccNat ,(b0 pd))
						,(tr `(DaddS2 (Lsyl pSuccNat ,(b0 pa)) ,(b0 pd)) `(Lsyl Tsuceq (DaddS1 ,(b0 pa) ,(b0 pd)))
							`(Lsyl Tsuceq (Lsyl Tsuceq (Daddb00 ,pa ,pd))) (sym `(Lsyl sxb_tb0S (sylc pAddNat ,pa ,pd)))
							`(Lsyl Tb0eq ,(sym `(DaddS1 ,pa ,pd))) `(Lsyl Tb0eq ,(an 'r 'r))))))))
		(theorem F pub sxa_lt10 ((A B class)) #"pNat A -> pNat B -> paLT B A -> paLT (Tb1 B) (Tb0 A)"
			(lets ((pb (an 'l 'l 'r)))
				`(exp @ exp ,(with-lt 'anr
					`(sylc sxa_ltI (Lsyl Tb0Nat ,pd)
						,(tr `(Lsyl Taddeq1 ,(sym `(Lsyl sxb_tb0S ,pb))) `(Daddb00 (Lsyl pSuccNat ,pb) ,pd) `(Lsyl Tb0eq ,(an 'r 'r))))))))
		(theorem F pub sxa_lt11 ((A B class)) #"pNat A -> pNat B -> paLT A B -> paLT (Tb1 A) (Tb1 B)"
			`(exp @ exp @ mpbird (sylc ordSucc (Lsyl Tb0Nat anll) (Lsyl Tb0Nat anlr)) ,(mp* 'sxa_lt00 'anll 'anlr 'anr)))
		(theorem F pub sxa_lt01 ((A B class)) #"pNat A -> pNat B -> paLT A B -> paLT (Tb0 A) (Tb1 B)"
			`(exp @ exp ,(mp* 'ordTrans '(Lsyl Tb0Nat anll) (mp* 'sxa_lt00 'anll 'anlr 'anr) '(Lsyl ordLtSuccSelf (Lsyl Tb0Nat anlr)))))
		(theorem F pub sxa_le01 ((A B class)) #"pNat A -> A = B -> paLT (Tb0 A) (Tb1 B)"
			'(exp @ mpbid (Lsyl ordLtCongR (Lsyl Tsuceq (Lsyl Tb0eq anr))) (Lsyl ordLtSuccSelf (Lsyl Tb0Nat anl))))
		# Ordering: the triple of what each value says, by cases on the value
		(define (T-w C A B) `(wa (wa (wi (wceq ,C (sx_Lt)) (paLT ,A ,B)) (wi (wceq ,C (sx_Eq)) (wceq ,A ,B))) (wi (wceq ,C (sx_Gt)) (paLT ,B ,A))))
		(theorem F pub sxa_neLE () #"~ sx_Lt = sx_Eq" '(ax_mp tru (sxx_neHead (La1i sx_headNode) (La1i sx_headNode) (La1i sym_Lt_ne_Eq))))
		(theorem F pub sxa_neLG () #"~ sx_Lt = sx_Gt" '(ax_mp tru (sxx_neHead (La1i sx_headNode) (La1i sx_headNode) (La1i sym_Lt_ne_Gt))))
		(theorem F pub sxa_neEG () #"~ sx_Eq = sx_Gt" '(ax_mp tru (sxx_neHead (La1i sx_headNode) (La1i sx_headNode) (La1i sym_Eq_ne_Gt))))
		(define (contra ne p1 p2) `(Lsyl (ax_mp ,ne absurd) ,(tr (sym p1) p2)))
		(define t-stmt "((C = sx_Lt -> paLT A B) /\\ (C = sx_Eq -> A = B)) /\\ (C = sx_Gt -> paLT B A)")
		(theorem F pub sxa_tLt ((C A B class)) #"C = sx_Lt -> paLT A B -> ((C = sx_Lt -> paLT A B) /\ (C = sx_Eq -> A = B)) /\ (C = sx_Gt -> paLT B A)"
			`(exp @ iand (iand (Lsyl ax_1 anr) (exp ,(contra 'sxa_neLE (an 'l 'l) 'anr))) (exp ,(contra 'sxa_neLG (an 'l 'l) 'anr))))
		(theorem F pub sxa_tEq ((C A B class)) #"C = sx_Eq -> A = B -> ((C = sx_Lt -> paLT A B) /\ (C = sx_Eq -> A = B)) /\ (C = sx_Gt -> paLT B A)"
			`(exp @ iand (iand (exp ,(contra '(sxn_necom sxa_neLE) (an 'l 'l) 'anr)) (Lsyl ax_1 anr)) (exp ,(contra 'sxa_neEG (an 'l 'l) 'anr))))
		(theorem F pub sxa_tGt ((C A B class)) #"C = sx_Gt -> paLT B A -> ((C = sx_Lt -> paLT A B) /\ (C = sx_Eq -> A = B)) /\ (C = sx_Gt -> paLT B A)"
			`(exp @ iand (iand (exp ,(contra '(sxn_necom sxa_neLG) (an 'l 'l) 'anr)) (exp ,(contra '(sxn_necom sxa_neEG) (an 'l 'l) 'anr))) (Lsyl ax_1 anr)))
		(theorem F pub sxa_ord3 ((G ph wff) (C class) (hT #"G -> sx_isOrdering C") (hL #"G -> C = sx_Lt -> ph")
				(hE #"G -> C = sx_Eq -> ph") (hG #"G -> C = sx_Gt -> ph"))
			#"G -> ph"
			'(Lmpd (Lsyl sx_isOrderingInv hT) (eord (eord hL hE) hG)))
		(theorem F sxa_nvz0 ((X class)) #"sx_isNat X -> natv X = mz -> X = sx_Z"
			`(exp ,(mp* 'natvInj 'anl '(La1i sx_isNat_Z) (tr 'anr (sym '(La1i natv_Z))))))
		(theorem F pub sxa_nvz ((X class)) #"sx_isNat X -> ~ X = sx_Z -> ~ natv X = mz" '(con3d sxa_nvz0))
		(theorem F pub sxa_vnz ((X class)) #"sx_isNat X -> ~ X = sx_Z -> paLT (natv sx_Z) (natv X)"
			'(exp @ mpbird (Lsyl word_ltCongL (La1i natv_Z)) (sylc ordNonzero (Lsyl natvNat anl) (sylc sxa_nvz anl anr))))
		(define (vlt e1 e2 lt) `(mpbird (bitrd (Lsyl word_ltCongL ,e1) (Lsyl ordLtCongR ,e2)) ,lt))
		(define (up p) (list 'Lsyl p 'anl))
		(define (cmp-psi) (T-w '(nat_cmp (ws_fst (cv p)) (ws_snd (cv p))) '(natv (ws_fst (cv p))) '(natv (ws_snd (cv p)))))
		(define (cmpZ-phi) (T-w '(nat_cmp (sx_Z) (cv w)) '(natv (sx_Z)) '(natv (cv w))))
		(define (sym-of k) (cdr (assq k '((oo . sxa_cmp00) (ii . sxa_cmp11) (oi . sxa_cmp01) (io . sxa_cmp10)))))
		(define cmp-proof
			(lets ((ih (pr-E (cmp-psi) 'anr))
					(ihL (up `(Lsyl anll ,ih))) (ihE (up `(Lsyl anlr ,ih))) (ihG (up `(Lsyl anr ,ih)))
					(at (λ (p) `(Lmpd anr ,p)))
					(px (λ (k) (up (pn (cx k 0))))) (py (λ (k) (up (pn (cx k 2)))))
					(vx (λ (k) (up (nva k 'x)))) (vy (λ (k) (up (nva k 'y))))
					(ty (λ (k) `(sylc nat_cmpTy ,(cx k 0) ,(cx k 2))))
					(ceq (λ (k lemma) (tr (up (case-eq (sym-of k) k)) (if lemma `(Lsyl ,lemma anr) 'anr))))
					# the diagonal cases: cmp of the parts, Tb0 or Tb1 on both sides
					(diag (λ (k lt eqb)
						`(sxa_ord3 ,(ty k)
							(exp @ sylc sxa_tLt ,(ceq k #f) ,(vlt (vx k) (vy k) (mp* lt (px k) (py k) (at ihL))))
							(exp @ sylc sxa_tEq ,(ceq k #f) ,(tr (vx k) `(Lsyl ,eqb ,(at ihE)) (sym (vy k))))
							(exp @ sylc sxa_tGt ,(ceq k #f) ,(vlt (vy k) (vx k) (mp* lt (py k) (px k) (at ihG))))))))
				`(exp @ Lsyl (!! sx_abE p v ,(pr-C (cmp-psi))) @ sylc ,(ind2 (cmp-psi) 'X 'Y
					`(Lsyl (ax_mp tru ,(ind1 '(wtru) (cmpZ-phi) 'y
						'(sylc sxa_tEq (La1i sxa_cmpZZ) (La1i mEqId))
						`(sylc sxa_tLt (sylc sxa_cmpZ0 ,(an 'l 'l 'r) anr) (sylc sxa_vnz ,(nat0 (an 'l 'l 'r) 'anr) (La1i sxb_b0nz)))
						`(sylc sxa_tLt (Lsyl sxa_cmpZ1 ,(an 'l 'r)) (sylc sxa_vnz ,(nat1 (an 'l 'r)) (La1i sxb_b1nz))))) Lid)
					`(sylc sxa_tGt (sylc sxa_cmp0Z anl anr) (sylc sxa_vnz ,(nat0 'anl 'anr) (La1i sxb_b0nz)))
					(diag 'oo 'sxa_lt00 'Tb0eq)
					`(sxa_ord3 ,(ty 'oi)
						(exp @ sylc sxa_tLt ,(ceq 'oi 'sxa_cmp1Lt) ,(vlt (vx 'oi) (vy 'oi) (mp* 'sxa_lt01 (px 'oi) (py 'oi) (at ihL))))
						(exp @ sylc sxa_tLt ,(ceq 'oi 'sxa_cmp1Eq) ,(vlt (vx 'oi) (vy 'oi) `(sylc sxa_le01 ,(px 'oi) ,(at ihE))))
						(exp @ sylc sxa_tGt ,(ceq 'oi 'sxa_cmp1Gt) ,(vlt (vy 'oi) (vx 'oi) (mp* 'sxa_lt10 (px 'oi) (py 'oi) (at ihG)))))
					`(sylc sxa_tGt (Lsyl sxa_cmp1Z Lid) (sylc sxa_vnz ,(nat1 'Lid) (La1i sxb_b1nz)))
					`(sxa_ord3 ,(ty 'io)
						(exp @ sylc sxa_tLt ,(ceq 'io 'sxa_cmp2Lt) ,(vlt (vx 'io) (vy 'io) (mp* 'sxa_lt10 (py 'io) (px 'io) (at ihL))))
						(exp @ sylc sxa_tGt ,(ceq 'io 'sxa_cmp2Eq) ,(vlt (vy 'io) (vx 'io) `(sylc sxa_le01 ,(py 'io) ,(sym (at ihE)))))
						(exp @ sylc sxa_tGt ,(ceq 'io 'sxa_cmp2Gt) ,(vlt (vy 'io) (vx 'io) (mp* 'sxa_lt01 (py 'io) (px 'io) (at ihG)))))
					(diag 'ii 'sxa_lt11 'Tb1eq))
					anl anr)))
		(theorem F pub sxa_cmpT ((X Y class))
			#"sx_isNat X -> sx_isNat Y -> ((nat_cmp X Y = sx_Lt -> paLT (natv X) (natv Y)) /\ (nat_cmp X Y = sx_Eq -> natv X = natv Y)) /\ (nat_cmp X Y = sx_Gt -> paLT (natv Y) (natv X))"
			cmp-proof)
		# T of nat_cmp X Y in a context where X, Y are Nats at paths px py
		(define (cT px py) `(sylc sxa_cmpT ,px ,py))
		(define (tL t) `(Lsyl anll ,t)) (define (tE t) `(Lsyl anlr ,t)) (define (tG t) `(Lsyl anr ,t))
		(define (irr pa lt) `(sylc absurd (Lsyl ordIrrefl ,pa) ,lt))
		(theorem F pub sxa_cmpLtI ((X Y class)) #"sx_isNat X -> sx_isNat Y -> paLT (natv X) (natv Y) -> nat_cmp X Y = sx_Lt"
			(lets ((t (up (cT (an 'l 'l) (an 'l 'r)))) (pa (up (pn (an 'l 'l)))) (lt (up 'anr)))
				`(exp @ exp @ sxa_ord3 (sylc nat_cmpTy anll anlr) (exp anr)
					(exp ,(irr pa `(mpbid (Lsyl ordLtCongR ,(sym `(Lmpd anr ,(tE t)))) ,lt)))
					(exp ,(irr pa (mp* 'ordTrans pa lt `(Lmpd anr ,(tG t))))))))
		(theorem F pub sxa_neTF () #"~ sx_True = sx_False" '(ax_mp tru (sxx_neHead (La1i sx_headNode) (La1i sx_headNode) (La1i sym_True_ne_False))))
		# in ((X, Y Nats /\ H) /\ cmp = K): T, the Nats, H
		(define t3 (cT (an (quote l) (quote l) (quote l)) (an (quote l) (quote l) (quote r))))
		(define pa3 (pn (an (quote l) (quote l) (quote l))))
		(theorem F pub sxa_ltV ((X Y class)) #"sx_isNat X -> sx_isNat Y -> (nat_lt X Y = sx_True <-> paLT (natv X) (natv Y))"
			`(exp @ ibid
				(exp @ sxa_ord3 (sylc nat_cmpTy anll anlr) (exp @ Lmpd anr ,(tL t3))
					(exp ,(contra 'sxa_neTF (up 'anr) '(Lsyl sxa_ltEq anr)))
					(exp ,(contra 'sxa_neTF (up 'anr) '(Lsyl sxa_ltGt anr))))
				(exp @ Lsyl sxa_ltLt ,(mp* 'sxa_cmpLtI (an 'l 'l) (an 'l 'r) 'anr))))
		(theorem F pub sxa_leV ((X Y class)) #"sx_isNat X -> sx_isNat Y -> (nat_le X Y = sx_True <-> ~ paLT (natv Y) (natv X))"
			`(exp @ ibid
				(exp @ sxa_ord3 (sylc nat_cmpTy anll anlr)
					(exp @ mtd (Lsyl ordIrrefl ,pa3) @ exp ,(mp* 'ordTrans (up pa3) `(Lmpd ,(an 'l 'r) ,(up (tL t3))) 'anr))
					(exp @ mtd (Lsyl ordIrrefl ,pa3) @ exp @ mpbid (Lsyl word_ltCongL ,(sym `(Lmpd ,(an 'l 'r) ,(up (tE t3))))) anr)
					(exp ,(contra 'sxa_neTF (up 'anr) '(Lsyl sxa_leGt anr))))
				(exp @ sxa_ord3 (sylc nat_cmpTy anll anlr) (exp @ Lsyl sxa_leLt anr) (exp @ Lsyl sxa_leEq anr)
					(exp @ sylc absurd ,(up 'anr) (Lmpd anr ,(tG t3))))))
		(theorem F pub sxa_b0inj ((A B class)) #"A = B <-> sx_B0 A = sx_B0 B"
			'(ibii (sylc sx_nodeEq (La1i mEqId) (sylc ws_prEq Lid (La1i mEqId)))
				(mEqTrd (La1i (ax_mp sx_arg1Node Teqcom)) (mEqTrd (Lsyl sxx_arg1Eq Lid) (La1i sx_arg1Node)))))
		(theorem F pub sxa_b1inj ((A B class)) #"A = B <-> sx_B1 A = sx_B1 B"
			'(ibii (sylc sx_nodeEq (La1i mEqId) (sylc ws_prEq Lid (La1i mEqId)))
				(mEqTrd (La1i (ax_mp sx_arg1Node Teqcom)) (mEqTrd (Lsyl sxx_arg1Eq Lid) (La1i sx_arg1Node)))))
		(define (both-true p q) `(ibid (Lsyl ax_1 ,q) (Lsyl ax_1 ,p)))
		(define (both-false np nq) `(ibid (Lsyl absurd ,np) (Lsyl absurd ,nq)))
		(define (not-true p) `(mtbird (Lsyl Teqeq1 ,p) (La1i (sxn_necom sxa_neTF))))
		(define (ne-heads s t) `(sxx_neHead (La1i sx_headNode) (La1i sx_headNode) (La1i ,(if (pair? s) s (list 'ax_mp 'tru (list 'La1i s))))))
		(define (eq-psi) '(wb (wceq (nat_eq (ws_fst (cv p)) (ws_snd (cv p))) (sx_True)) (wceq (ws_fst (cv p)) (ws_snd (cv p)))))
		(define (eqZ-phi) '(wb (wceq (nat_eq (sx_Z) (cv w)) (sx_True)) (wceq (sx_Z) (cv w))))
		(define (nh s) `(sxx_neHead (La1i sx_headNode) (La1i sx_headNode) (La1i ,s)))
		(theorem F pub sxa_eqV ((X Y class)) #"sx_isNat X -> sx_isNat Y -> (nat_eq X Y = sx_True <-> X = Y)"
			(lets ((ih (pr-E (eq-psi) 'anr))
					(diag (λ (k lemma inj) `(bitrd (Lsyl Teqeq1 ,(case-eq lemma k)) (bitrd ,ih (La1i ,inj))))))
				`(exp @ Lsyl (!! sx_abE p v ,(pr-C (eq-psi))) @ sylc ,(ind2 (eq-psi) 'X 'Y
					`(Lsyl (ax_mp tru ,(ind1 '(wtru) (eqZ-phi) 'y
						(both-true '(La1i sxa_eqZZ) '(La1i mEqId))
						(both-false (not-true `(sylc sxa_eqZ0 ,(an 'l 'l 'r) anr)) (nh 'sym_Z_ne_B0))
						(both-false (not-true `(Lsyl sxa_eqZ1 ,(an 'l 'r))) (nh 'sym_Z_ne_B1)))) Lid)
					(both-false (not-true '(sylc sxa_eq0Z anl anr)) '(La1i sxb_b0nz))
					(diag 'oo 'sxa_eq00 'sxa_b0inj)
					(both-false (not-true (case-eq 'sxa_eq01 'oi)) (nh 'sym_B0_ne_B1))
					(both-false (not-true '(Lsyl sxa_eq1Z Lid)) '(La1i sxb_b1nz))
					(both-false (not-true (case-eq 'sxa_eq10 'io)) (nh '(sxn_necom sym_B0_ne_B1)))
					(diag 'ii 'sxa_eq11 'sxa_b1inj))
					anl anr)))))
