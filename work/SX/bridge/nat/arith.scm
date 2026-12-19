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
			'(exp @ mpbid (Lsyl ordLtCongR (Lsyl Tsuceq (Lsyl Tb0eq anr))) (Lsyl ordLtSuccSelf (Lsyl Tb0Nat anl))))))
