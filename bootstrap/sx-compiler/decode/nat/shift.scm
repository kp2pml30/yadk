# natv of nat_pow2, nat_shr, nat_shl, nat_mod2k, nat_lo8 and nat_hi8: powers by their recursion, shifts as
# word_div and paRem
(define-library (bootstrap sx-compiler decode nat shift)
	(import (owl toplevel)
		(core file)
		(bootstrap sx lib context)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(only (bootstrap sx-compiler decode nat arith) ind1 ih-w pr-C pr-I pr-E nv0 nv1 pn nat0 nat1 nveq set-of up)
		(prefix (only (bootstrap sx-compiler decode nat demo) F) bootstrap/sx-compiler/decode/nat/demo:))
	(export F p2-d)
	(begin
		(define F (unit "bootstrap/sx-compiler/decode/nat/shift"))
		(import-unit F bootstrap/sx-compiler/decode/nat/demo:F)
		(define refl '(La1i mEqId))
		(define (mul0L pa pb) `(Daddmul ,pa ,pa ,pb))
		(define (mul0R pa pb) `(Dmuladd ,pa ,pb ,pb))
		(theorem F pub sxa_divEq ((X K Q Y L R class)) #"X = Y -> K = L -> Q = R -> (word_div X K Q <-> word_div Y L R)"
			`(exp @ exp @ !! exeqd r ,(cdr (cong '(wa (wa (finiteNat (cv r)) (paLT (cv r) K)) (wceq (pAdd (pMul Q K) (cv r)) X))
				(list (cons 'X (cons 'Y (an 'l 'l))) (cons 'K (cons 'L (an 'l 'r))) (cons 'Q (cons 'R 'anr)))))))
		(theorem F pub sxa_divI ((X K Q R class)) #"pNat R -> paLT R K -> pAdd (pMul Q K) R = X -> word_div X K Q"
			`(exp @ exp @ !! opsUse r ,(an 'l 'l) @ Lsyl (!! iex r) @
				iand (iand ,(an 'r 'l) (mpbid (Lsyl word_ltCongL ,(sym (an 'r 'r))) ,(an 'l 'l 'r)))
					,(tr `(sylc pAddEq ,refl ,(an 'r 'r)) (an 'l 'r))))
		(theorem F pub sxa_remI ((T M R Q class)) #"pNat Q -> paLT R M -> pAdd (pMul Q M) R = T -> paRem T M R"
			`(exp @ exp @ iand ,(an 'l 'r) @ !! opsUse q ,(an 'l 'l) @ Lsyl (!! iex q) @
				iand ,(an 'r 'l) ,(tr `(sylc pAddEq (sylc pMulEq ,(an 'r 'r) ,refl) ,refl) (an 'l 'r))))
		(theorem F pub sxa_mulNz ((A B class)) #"pNat A -> pNat B -> ~ A = mz -> ~ B = mz -> ~ pMul A B = mz"
			(lets ((pd `(Lsyl bNatCv ,(an 'r 'l)))
					(pb (up (an 'l 'l 'r)))
					(pm `(sylc pMulNat (sylc pAddNat (La1i pZeroNat) ,pd) ,pb))
					(e (tr `(sylc pMulEq ,(sym (an 'r 'r)) ,refl) `(sylc pMulEq (DaddS1 (La1i pZeroNat) ,pd) ,refl)
						`(DmulS1 (sylc pAddNat (La1i pZeroNat) ,pd) ,pb))))
				`(exp @ exp @ exp @ !! opsUse d (sylc ordNonzero ,(an 'l 'l 'l) ,(an 'l 'r)) @
					mtd ,(an 'l 'r) (exp ,(mp* 'bkP4_add0 (up pm) (up pb) (tr (sym (up e)) 'anr))))))
		(define one (tr '(La1i sxa_p2Z) '(La1i (ax_mp Tb00 Tsuceq))))
		(theorem F pub sxa_p2Z () #"natv (nat_pow2 sx_Z) = u1"
			'(ax_mp tru (mEqTrd (Lsyl natvEq (La1i sxa_pow2Z)) (mEqTrd (La1i (ax_mp sx_isNat_Z natv_B1)) (Lsyl Tb1eq (La1i natv_Z))))))
		(define (p2S-phi) '(wceq (natv (nat_pow2 (nat_inc (cv w)))) (Tb0 (natv (nat_pow2 (cv w))))))
		(define p2S-proof
			(lets ((np '(La1i (ax_mp sx_isNat_Z nat_pow2Ty)))
					(x0 (an 'l 'l 'r)) (nq0 `(Lsyl nat_pow2Ty ,x0))
					(x1 (an 'l 'r)) (nq1 `(Lsyl nat_pow2Ty ,x1)) (ni1 `(Lsyl nat_incTy ,x1)) (nr1 `(Lsyl nat_pow2Ty ,ni1))
					(ih (ih-w (p2S-phi) 'anr)) (pq (pn nq1)))
				`(ax_mp tru ,(ind1 '(wtru) (p2S-phi) 'K
					(tr (nveq (tr '(Lsyl nat_pow2Eq (La1i sxa_incZ)) '(La1i (ax_mp sx_isNat_Z sxa_pow21))))
						`(Lsyl sxa_dblV (sylc nat_mulTy ,np ,np))
						`(Lsyl Tb0eq ,(tr `(sylc sxa_mulV ,np ,np) `(sylc pMulEq ,one ,refl) `(Dmul11 ,(pn np)))))
					(tr (nveq (tr `(Lsyl nat_pow2Eq (sylc sxa_inc0 ,x0 anr)) `(Lsyl sxa_pow21 ,x0)))
						`(Lsyl sxa_dblV (sylc nat_mulTy ,nq0 ,nq0))
						`(Lsyl Tb0eq ,(nveq (sym `(sylc sxa_pow20 ,x0 anr)))))
					(tr (nveq (tr `(Lsyl nat_pow2Eq (Lsyl sxa_inc1 ,x1)) `(sylc sxa_pow20 ,ni1 (Lsyl nat_incNz ,x1))))
						`(sylc sxa_mulV ,nr1 ,nr1) `(sylc pMulEq ,ih ,ih)
						(mul0L pq `(Lsyl Tb0Nat ,pq)) `(Lsyl Tb0eq ,(mul0R pq pq))
						`(Lsyl Tb0eq ,(sym (tr (nveq `(Lsyl sxa_pow21 ,x1)) `(Lsyl sxa_dblV (sylc nat_mulTy ,nq1 ,nq1))
							`(Lsyl Tb0eq (sylc sxa_mulV ,nq1 ,nq1))))))))))
		(theorem F pub sxa_p2S ((K class)) #"sx_isNat K -> natv (nat_pow2 (nat_inc K)) = Tb0 (natv (nat_pow2 K))" p2S-proof)
		(theorem F pub sxa_p2P ((K class)) #"sx_isNat K -> ~ K = sx_Z -> natv (nat_pow2 K) = Tb0 (natv (nat_pow2 (nat_pred K)))"
			(lets ((npk '(Lsyl nat_predTy anl))
					(ip (mp* 'natvInj `(Lsyl nat_incTy ,npk) 'anl (tr `(Lsyl sxa_incV ,npk) '(sylc sxa_predV anl anr)))))
				`(exp ,(tr (nveq `(Lsyl nat_pow2Eq ,(sym ip))) `(Lsyl sxa_p2S ,npk)))))
		(define (lt-ne lt) `(mtd (La1i (ax_mp pZeroNat ordIrrefl)) (exp @ mpbid (Lsyl ordLtCongR anr) ,(up lt))))
		(define (p2N-phi) '(paLT mz (natv (nat_pow2 (cv w)))))
		(theorem F pub sxa_p2N ((K class)) #"sx_isNat K -> paLT mz (natv (nat_pow2 K))"
			(lets ((x0 (an 'l 'l 'r)) (nq0 `(Lsyl nat_pow2Ty ,x0)) (q0 (pn nq0)) (ih0 (ih-w (p2N-phi) (an 'l 'r)))
					(x1 (an 'l 'r)) (nq1 `(Lsyl nat_pow2Ty ,x1)) (q1 (pn nq1)) (ih1 (ih-w (p2N-phi) 'anr))
					(pm (λ (q) `(sylc pMulNat ,q ,q))))
				`(ax_mp tru ,(ind1 '(wtru) (p2N-phi) 'K
					`(mpbird (Lsyl ordLtCongR ,one) (La1i (ax_mp pZeroNat ordLtSuccSelf)))
					`(mpbird (Lsyl ordLtCongR ,(tr (nveq `(sylc sxa_pow20 ,x0 anr)) `(sylc sxa_mulV ,nq0 ,nq0)))
						(sylc ordNonzero ,(pm q0) ,(mp* 'sxa_mulNz q0 q0 (lt-ne ih0) (lt-ne ih0))))
					`(mpbird (Lsyl ordLtCongR ,(tr (nveq `(Lsyl sxa_pow21 ,x1)) `(Lsyl sxa_dblV (sylc nat_mulTy ,nq1 ,nq1))
							`(Lsyl Tb0eq (sylc sxa_mulV ,nq1 ,nq1))))
						(mpbid (Lsyl word_ltCongL (La1i Tb00))
							,(mp* 'sxa_lt00 '(La1i pZeroNat) (pm q1)
								`(sylc ordNonzero ,(pm q1) ,(mp* 'sxa_mulNz q1 q1 (lt-ne ih1) (lt-ne ih1))))))))))
		# nat_shr of a nonzero shift drops 1 bit
		(define (shrS-phi h) `(wi (wn (wceq (cv w) (sx_Z))) (wceq (nat_shr (,h A) (cv w)) (nat_shr A (nat_pred (cv w))))))
		(define vac '(exp @ sylc absurd anr (La1i mEqId)))
		(theorem F pub sxa_shrS0 ((A B class)) #"sx_isNat A -> ~ A = sx_Z -> sx_isNat B -> ~ B = sx_Z -> nat_shr (sx_B0 A) B = nat_shr A (nat_pred B)"
			(lets ((g0 (an 'l 'l 'l 'l)) (g1 (an 'l 'l 'l)))
				`(exp @ exp @ exp @ Lmpd anr @ Lmpd ,(an 'l 'r) @ Lsyl
					,(ind1 '(wa (sx_isNat A) (wn (wceq A (sx_Z)))) (shrS-phi 'sx_B0) 'B vac
						`(exp ,(mp* 'sxa_shr00 `(Lsyl anl ,g0) `(Lsyl anr ,g0) (an 'l 'l 'l 'r) (an 'l 'r)))
						`(exp ,(mp* 'sxa_shr01 `(Lsyl anl ,g1) `(Lsyl anr ,g1) (an 'l 'l 'r))))
					,(an 'l 'l))))
		(theorem F pub sxa_shrS1 ((A B class)) #"sx_isNat A -> sx_isNat B -> ~ B = sx_Z -> nat_shr (sx_B1 A) B = nat_shr A (nat_pred B)"
			`(exp @ exp @ Lmpd anr @ Lmpd ,(an 'l 'r) @ Lsyl
				,(ind1 '(sx_isNat A) (shrS-phi 'sx_B1) 'B vac
					`(exp ,(mp* 'sxa_shr10 (an 'l 'l 'l 'l) (an 'l 'l 'l 'r) (an 'l 'r)))
					`(exp ,(mp* 'sxa_shr11 (an 'l 'l 'l) (an 'l 'l 'r))))
				,(an 'l 'l)))
		# induction on X for all Y
		(theorem F sxa_qcA ((P A class) (bound x y set))
			#"x = A -> (A. y (sx_isNat y -> ws_pr x y e. P) <-> A. y (sx_isNat y -> ws_pr A y e. P))"
			'(!! aleqd y (imeqd (La1i biid) (Lsyl sxx_elEq (sylc ws_prEq Lid (La1i mEqId))))))
		(theorem F sxa_qyA ((P X A class) (y set))
			#"y = A -> ((sx_isNat y -> ws_pr X y e. P) <-> (sx_isNat A -> ws_pr X A e. P))"
			'(imeqd (Lsyl sx_indCong Lid) (Lsyl sxx_elEq (sylc ws_prEq (La1i mEqId) Lid))))
		(theorem F pub sxa_allAt ((P X Y class) (bound y set))
			#"A. y (sx_isNat y -> ws_pr X y e. P) -> sx_isNat Y -> ws_pr X Y e. P"
			`(exp @ !! opsUse a (Lsyl sx_indSet anr) @ Lmpd ,(an 'l 'r) @ mpbid (Lsyl sxa_qyA anr) @
				Lsyl (!! get y (exp @ mpbid (Lsyl sxa_qyA (Lsyl (bi2i mSetEq) anl)) anr)) ,(an 'l 'l)))
		(def F local sxa_qA ((P class) (dummy q y set)) class #"{q | A. y (sx_isNat y -> ws_pr q y e. P)}")
		(define abE-q '(!! sx_abE q v (!! sxa_qcA q y)))
		(define (abI-q set p) `(sylc (!! sx_abI q v (!! sxa_qcA q y)) ,set ,p))
		(define (to-u ih) `(!! iald u (exp @ sylc sxa_allAt ,(up ih) anr)))
		(theorem F pub sxa_indAll ((P X Y class) (bound x y u set)
				(hZ #"sx_isNat y -> ws_pr sx_Z y e. P")
				(h0 #"sx_isNat x -> ~ x = sx_Z -> A. u (sx_isNat u -> ws_pr x u e. P) -> sx_isNat y -> ws_pr (sx_B0 x) y e. P")
				(h1 #"sx_isNat x -> A. u (sx_isNat u -> ws_pr x u e. P) -> sx_isNat y -> ws_pr (sx_B1 x) y e. P"))
			#"sx_isNat X -> sx_isNat Y -> ws_pr X Y e. P"
			`(exp @ sylc sxa_allAt
				(Lsyl ,abE-q (Lsyl (ax_mp tru
					(! sxa_natIndD (wtru) (sxa_qA P) X x
						(La1i (ax_mp (!! ax_gen y hZ) (ax_mp sx_Z_set (!! sx_abI q v (!! sxa_qcA q y)))))
						(La1i @ exp @ exp ,(abI-q '(Lsyl sx_B0_set (Lsyl sx_indSet anll))
							`(!! iald y (exp ,(mp* 'h0 (an 'l 'l 'l) (an 'l 'r) (to-u `(Lsyl ,abE-q ,(an 'l 'l 'r))) 'anr)))))
						(La1i @ exp ,(abI-q '(Lsyl sx_B1_set (Lsyl sx_indSet anl))
							`(!! iald y (exp ,(mp* 'h1 (an 'l 'l) (to-u `(Lsyl ,abE-q ,(an 'l 'r))) 'anr)))))))
					anl))
				anr))
		(define (shr-psi)
			(lets ((A '(ws_fst (cv p))) (B '(ws_snd (cv p))))
				`(word_div (natv ,A) (natv (nat_pow2 ,B)) (natv (nat_shr ,A ,B)))))
		# the B0/B1 step at y: y = Z, else the IH at nat_pred y
		(define (shr-step nx nzx all ny b0)
			(lets ((x0 (if b0 (nat0 nx nzx) (nat1 nx)))
					(zc (lets ((nx (up nx)) (nzx (and nzx (up nzx))) (ny (up ny)) (x0 (up x0)))
						(mp* 'sxa_divI '(La1i pZeroNat) `(Lsyl sxa_p2N ,ny)
							(tr `(Lsyl pAdd0 (sylc pMulNat ,(pn `(sylc nat_shrTy ,x0 ,ny)) ,(pn `(Lsyl nat_pow2Ty ,ny))))
								`(sylc pMulEq ,(nveq (tr `(sylc nat_shrEq ,refl anr) (if b0 `(sylc sxa_shr0Z ,nx ,nzx) `(Lsyl sxa_shr1Z ,nx))))
									,(tr (nveq '(Lsyl nat_pow2Eq anr)) one))
								`(Dmul12 ,(pn x0))))))
					(nc (lets ((u2 (λ (p) (and p (up (up p)))))
							(nx2 (u2 nx)) (nzx2 (u2 nzx)) (ny2 (u2 ny)) (nzy2 (up 'anr)) (x02 (u2 x0))
							(npy `(Lsyl nat_predTy ,ny2))
							(pr `(Lsyl bNatCv ,(an 'r 'l 'l)))
							(pp (pn `(Lsyl nat_pow2Ty ,npy))) (pq (pn `(sylc nat_shrTy ,nx2 ,npy)))
							(ke `(sylc sxa_p2P ,ny2 ,nzy2))
							(qe (nveq (if b0 (mp* 'sxa_shrS0 nx2 nzx2 ny2 nzy2) (mp* 'sxa_shrS1 nx2 ny2 nzy2)))))
						`(!! opsUse r ,(pr-E (shr-psi) `(sylc (!! sxa_allAt u) ,(up all) (Lsyl nat_predTy ,(up ny))))
							,(mp* 'sxa_divI (if b0 `(Lsyl Tb0Nat ,pr) `(Lsyl pSuccNat (Lsyl Tb0Nat ,pr)))
								`(mpbird (Lsyl ordLtCongR ,ke) ,(if b0 (mp* 'sxa_lt00 pr pp (an 'r 'l 'r)) (mp* 'sxa_lt10 pp pr (an 'r 'l 'r))))
								(tr `(sylc pAddEq (sylc pMulEq ,qe ,ke) ,refl) `(sylc pAddEq ,(mul0R pq pp) ,refl)
									(if b0 `(Daddb00 (sylc pMulNat ,pq ,pp) ,pr) `(Daddb01 (sylc pMulNat ,pq ,pp) ,pr))
									`(Lsyl ,(if b0 'Tb0eq 'Tb1eq) ,(an 'r 'r))
									(sym (if b0 (nv0 nx2 nzx2) (nv1 nx2)))))))))
				(pr-I (shr-psi) (set-of x0) (set-of ny) `(casesd (exp ,zc) (exp ,nc)))))
		(theorem F pub sxa_shrV ((X K class)) #"sx_isNat X -> sx_isNat K -> word_div (natv X) (natv (nat_pow2 K)) (natv (nat_shr X K))"
			`(exp @ Lsyl (!! sx_abE p v ,(pr-C (shr-psi))) @ sylc
				(! sxa_indAll ,(list 'cab 'p (shr-psi)) X K x y u
					,(pr-I (shr-psi) '(La1i sx_Z_set) (set-of 'Lid)
						(mp* 'sxa_divI '(La1i pZeroNat) '(Lsyl sxa_p2N Lid)
							(tr `(Lsyl pAdd0 (sylc pMulNat ,(pn '(sylc nat_shrTy (La1i sx_isNat_Z) Lid)) ,(pn '(Lsyl nat_pow2Ty Lid))))
								`(sylc pMulEq ,(tr (nveq '(Lsyl sxa_shrZ Lid)) '(La1i natv_Z)) ,refl)
								`(Dmul01 ,(pn '(Lsyl nat_pow2Ty Lid))) (sym '(La1i natv_Z)))))
					(exp @ exp @ exp ,(shr-step (an 'l 'l 'l) (an 'l 'l 'r) (an 'l 'r) 'anr #t))
					(exp @ exp ,(shr-step (an 'l 'l) #f (an 'l 'r) 'anr #f)))
				anl anr))
		(theorem F pub sxa_shlV ((X K class)) #"sx_isNat X -> sx_isNat K -> natv (nat_shl X K) = pMul (natv X) (natv (nat_pow2 K))"
			'(exp @ sylc sxa_mulV anl (Lsyl nat_pow2Ty anr)))
		(theorem F pub sxa_modV ((X K class)) #"sx_isNat X -> sx_isNat K -> paRem (natv X) (natv (nat_pow2 K)) (natv (nat_mod2k X K))"
			(lets ((nx (an 'l 'l)) (nk (an 'l 'r))
					(ns `(sylc nat_shrTy ,nx ,nk)) (np `(Lsyl nat_pow2Ty ,nk)) (nl `(sylc nat_shlTy ,ns ,nk))
					(pr `(Lsyl bNatCv ,(an 'r 'l 'l)))
					(ve `(sylc sxa_shlV ,ns ,nk))
					(e (an 'r 'r))
					(nlt `(mtbird (Lsyl ordLtCongR ,ve)
						(mtbird (Lsyl word_ltCongL ,(sym e)) (sylc bkS_fnlt (sylc pMulNat ,(pn ns) ,(pn np)) ,pr))))
					(sv (mp* 'sxa_subV nx nl nlt))
					(vr (mp* 'word_cancel (pn `(sylc nat_mod2kTy ,nx ,nk)) pr `(sylc pMulNat ,(pn ns) ,(pn np))
						(tr `(sylc pAddEq ,(sym ve) ,refl) sv (sym e)))))
				`(exp @ !! opsUse r (sylc sxa_shrV anl anr) ,(mp* 'sxa_remI (pn ns)
					`(mpbird (Lsyl word_ltCongL ,vr) ,(an 'r 'l 'r))
					(tr `(sylc pAddEq ,refl ,vr) e)))))
		(theorem F pub sxa_remEqM ((T M N R class)) #"M = N -> (paRem T M R <-> paRem T N R)"
			'(aneqd (Lsyl ordLtCongR Lid)
				(!! exeqd q (aneqd (La1i biid) (Teqeqd (sylc pAddEq (sylc pMulEq (La1i mEqId) Lid) (La1i mEqId)) (La1i mEqId))))))
		# literals: nat_inc of N is N + 1, natv of nat_pow2 of N is 2^N (in any context)
		(define (lit-nz h) (if (odd? h) 'sxb_b1nz 'sxb_b0nz))
		(define (inc-d n)
			(let ((h (quotient n 2)))
				(cond ((= n 0) '(La1i sxa_incZ))
					((even? n) `(La1i (ax_mp ,(lit-nz h) (ax_mp ,(sxb-isnat h) sxa_inc0))))
					(else `(mEqTrd (La1i (ax_mp ,(sxb-isnat h) sxa_inc1)) (Lsyl sx_B0_eq ,(inc-d h)))))))
		(define (p2-d n)
			(if (= n 0) '(La1i sxa_p2Z)
				(tr `(Lsyl natvEq (Lsyl nat_pow2Eq ,(sym (inc-d (- n 1))))) `(La1i (ax_mp ,(sxb-isnat (- n 1)) sxa_p2S))
					`(Lsyl Tb0eq ,(p2-d (- n 1))))))
		(theorem F pub sxa_p2_8 () #"natv (nat_pow2 (sx_B0 (sx_B0 (sx_B0 (sx_B1 sx_Z))))) = u100" `(ax_mp tru ,(p2-d 8)))
		(theorem F pub sxa_lo8V ((X class)) #"sx_isNat X -> paRem (natv X) word_mod8 (natv (nat_lo8 X))"
			`(mpbid (La1i (ax_mp sxa_p2_8 sxa_remEqM)) (sylc sxa_modV Lid (La1i ,(sxb-isnat 8)))))
		(theorem F pub sxa_hi8V ((X class)) #"sx_isNat X -> word_div (natv X) word_mod8 (natv (nat_hi8 X))"
			`(mpbid (La1i (ax_mp mEqId (ax_mp sxa_p2_8 (ax_mp mEqId sxa_divEq)))) (sylc sxa_shrV Lid (La1i ,(sxb-isnat 8)))))))
