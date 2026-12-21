# Wave 3a: the writer's octet halves, nat_half, powers against a64_pow2, lengths and list sums
(define-library (bootstrap sx-compiler decode nat w3)
	(import (owl toplevel)
		(core file)
		(bootstrap sx lib context)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-pnat)
		(only (bootstrap sx-compiler decode nat arith) ind1 pn nv0 nv1 nat0 nveq up)
		(prefix (only (bootstrap sx-compiler decode nat shift) F) bootstrap/sx-compiler/decode/nat/shift:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/decode/nat/w3"))
		(import-unit F bootstrap/sx-compiler/decode/nat/shift:F)
		(define refl '(La1i mEqId))
		(define (pnum n) `(La1i ,(sxb-pnat n)))
		(define tb00s '(La1i (ax_mp Tb00 Tsuceq)))
		(define (mul1 pa) (tr `(sylc pMulEq ,refl ,tb00s) `(Dmul12 ,pa)))
		# pMul A (2^K) = Tb0^K A
		(define (mulpow pa k)
			(if (= k 0) (mul1 pa)
				(tr `(Dmuladd ,pa ,(pnum (expt 2 (- k 1))) ,(pnum (expt 2 (- k 1)))) `(Lsyl Tb0eq ,(mulpow pa (- k 1))))))
		(define (tb0n p k) (if (= k 0) p `(Lsyl Tb0Nat ,(tb0n p (- k 1)))))
		(define (b0inj k pa pb e) (if (= k 0) e (b0inj (- k 1) pa pb (mp* 'bkL_b0inj (tb0n pa (- k 1)) (tb0n pb (- k 1)) e))))
		(theorem F pub sxa_m256inj ((A B class)) #"pNat A -> pNat B -> pMul word_mod8 A = pMul word_mod8 B -> A = B"
			(lets ((pa (an 'l 'l)) (pb (an 'l 'r)) (pm (pnum 256)))
				`(exp @ exp ,(b0inj 8 pa pb (tr (sym (mulpow pa 8)) `(Dmulcom ,pa ,pm) 'anr `(Dmulcom ,pm ,pb) (mulpow pb 8))))))
		(define lt01 `(mpbird (Lsyl ordLtCongR ,tb00s) (La1i (ax_mp pZeroNat ordLtSuccSelf))))
		(define lt02 `(mpbid (Lsyl word_ltCongL (La1i Tb00)) ,(mp* 'sxa_lt00 '(La1i pZeroNat) (pnum 1) lt01)))
		(define lt12 `(mpbird (Lsyl ordLtCongR (La1i sxb_u2)) (La1i (ax_mp ,(sxb-pnat 1) ordLtSuccSelf))))
		(define (mul2 pa) (tr `(Dmuladd ,pa ,(pnum 1) ,(pnum 1)) `(Lsyl Tb0eq ,(mul1 pa))))
		(define (half-phi) '(word_div (natv (cv w)) u2 (natv (nat_half (cv w)))))
		(theorem F pub sxa_halfV ((X class)) #"sx_isNat X -> word_div (natv X) u2 (natv (nat_half X))"
			(lets ((x0 (an 'l 'l 'r)) (x1 (an 'l 'r)) (nh0 `(Lsyl nat_halfTy ,(nat0 x0 'anr))) (nh1 `(Lsyl nat_halfTy (Lsyl sx_isNat_B1 ,x1)))
					(hz '(La1i (ax_mp sx_isNat_Z nat_halfTy))))
				`(ax_mp tru ,(ind1 '(wtru) (half-phi) 'X
					(mp* 'sxa_divI '(La1i pZeroNat) lt02
						(tr `(Lsyl pAdd0 (sylc pMulNat ,(pn hz) ,(pnum 2))) `(sylc pMulEq ,(tr (nveq '(La1i sxa_halfZ)) '(La1i natv_Z)) ,refl)
							`(Dmul01 ,(pnum 2)) (sym '(La1i natv_Z))))
					(mp* 'sxa_divI '(La1i pZeroNat) lt02
						(tr `(Lsyl pAdd0 (sylc pMulNat ,(pn nh0) ,(pnum 2))) `(sylc pMulEq ,(nveq `(Lsyl sxa_half0 ,x0)) ,refl)
							(mul2 (pn x0)) (sym (nv0 x0 'anr))))
					(mp* 'sxa_divI (pnum 1) lt12
						(tr `(sylc pAddEq ,(tr `(sylc pMulEq ,(nveq `(Lsyl sxa_half1 ,x1)) ,refl) (mul2 (pn x1))) ,refl)
							`(Daddb01 ,(pn x1) (La1i pZeroNat)) `(Lsyl Tb1eq (Lsyl pAdd0 ,(pn x1))) (sym (nv1 x1))))))))
		(define p256 (pnum 256))
		(define (lo-v g) `(Lsyl sxa_lo8V ,g))
		(define (plo g) (pn `(Lsyl nat_lo8Ty ,g)))
		(theorem F pub sxa_wrLoV ((X class)) #"sx_isNat X -> natv (c_wr_lo X) = wr_lo (natv X)"
			(sym `(Lmpd ,(lo-v (quote Lid)) (Lmpd ,(plo (quote Lid)) (!! sxb_theI r y (Lsyl word_remCongR (bi2i mSetEq)) word_remCongR
					(exp @ exp ,(mp* 'word_remUnique p256 `(Lsyl bNatCv ,(an 'l 'r)) (plo (an 'l 'l)) 'anr (lo-v (an 'l 'l)))))
				))))
		# x_digit (wr_lo g) (hi8 g) = g, at G -> sx_isNat X
		(define (hi-ex g)
			(lets ((ph (pn `(Lsyl nat_hi8Ty ,g))) (pr `(Lsyl bNatCv ,(an 'r 'l 'l))) (e (an 'r 'r))
					(lr (mp* 'word_remUnique p256 (up (plo g)) pr (up (lo-v g)) (mp* 'sxa_remI (up ph) (an 'r 'l 'r) e))))
				`(!! opsUse r (Lsyl sxa_hi8V ,g)
					,(tr `(sylc pAddEq ,(tr (sym `(Lsyl sxa_wrLoV ,(up g))) lr) (Dmulcom ,p256 ,(up ph)))
						`(Daddcom ,pr (sylc pMulNat ,(up ph) ,p256)) e))))
		(theorem F pub sxa_wrHiEx ((X class)) #"sx_isNat X -> x_digit (wr_lo (natv X)) (natv (nat_hi8 X)) = natv X" (hi-ex 'Lid))
		(theorem F pub sxa_wrHiV ((X class)) #"sx_isNat X -> natv (c_wr_hi X) = wr_hi (natv X)"
			(lets ((g (an 'l 'l)) (py `(Lsyl bNatCv ,(an 'l 'r))) (ph (pn `(Lsyl nat_hi8Ty ,g)))
					(pl `(mpbid (Lsyl bNatCong (Lsyl sxa_wrLoV ,g)) ,(plo g)))
					(c (mp* (quote word_cancel) `(sylc pMulNat ,p256 ,py) `(sylc pMulNat ,p256 ,ph) pl
						(tr 'anr (sym `(Lsyl sxa_wrHiEx ,g))))))
				(sym `(Lmpd (Lsyl sxa_wrHiEx Lid) (Lmpd ,(pn (quote (Lsyl nat_hi8Ty Lid))) (!! sxb_theI q y (Lsyl Teqeq1 (x_digitEq (La1i mEqId) (Lsyl (bi2i mSetEq) Lid)))
						(Lsyl Teqeq1 (x_digitEq (La1i mEqId) Lid))
						(exp @ exp ,(mp* 'sxa_m256inj py ph c)))
					)))))
		(theorem F pub sxa_arg2Node ((S A B L class)) #"sx_arg2 (sx_node S (ws_pr A (ws_pr B L))) = B"
			'(ax_mp tru (mEqTrd (Lsyl ws_fstEq (Lsyl ws_sndEq (La1i sx_argsNode))) (mEqTrd (Lsyl ws_fstEq (La1i ws_sndPr)) (La1i ws_fstPr)))))
		(theorem F pub sxa_nilSized () #"sx_sized sx_Nil"
			'(ax_mp (ax_mp sx_lsizedZ (ax_mp (ax_mp pZeroNat ws_natSet) (ax_mp (ax_mp sym_Nil_nat ws_natSet) sx_sizedNode))) anl))))
