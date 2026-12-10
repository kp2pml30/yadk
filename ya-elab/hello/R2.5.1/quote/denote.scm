# Transpiled from R2.5.1/quote/denote.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 quote denote)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.5.1 quote progress) F) R2.5.1/quote/progress:))
	(export F)
	(begin
		(define F (unit "R2.5.1/quote/denote.mm1"))
		(import-unit F R2.5.1/quote/progress:F)
		(theorem F quote_exitCong ((o b t t2 set)) #"t =s t2 -> (src_exit o b t <-> src_exit o b t2)"
			'(aneq1d emptyCong))
		(theorem F quote_runListCong ((Hc M G class) (s h d l tr tr2 o b set))
			#"tr =s tr2 -> (quote_runList Hc M G s h d l tr o b <-> quote_runList Hc M G s h d l tr2 o b)"
			(fresh '(!! exeqd u @ !! exeqd v @ !! exeqd z @ aneq1d @ aneq1d @ aneq1d opCongB)))
		(theorem F quote_execCong
			((P wff) (Hc M G class) (s h d w w2 t t3 t2 t4 set) (hw #"P -> w =s w2") (ht #"P -> t =s t3")
				(hu #"P -> t2 =s t4"))
			#"P -> (quote_exec Hc M G s h d w t t2 <-> quote_exec Hc M G s h d w2 t3 t4)"
			(fresh
				'(!! exeqd k @ !! exeqd x @ !! exeqd y @ aneqd (Lsyl Teqeq1 @ Lsyl (bi2i mSetEq) hw) @ aneq2d
					@ !! exeqd a @ aneq2d @ !! exeqd n @ aneq2d @ !! exeqd r @ !! exeqd l @ !! exeqd e @
					aneq2d @ bitrd (Lsyl opCongB hu) (Lsyl opCongP ht))))
		(theorem F quote_eqNil ((l set)) #"l = mz -> zEmpty l"
			(fresh
				'(!! iald i @ mtbid (bitr3d (Lsyl (!! eal i) (bi1i df_cleq)) (La1i mMember))
					(La1i @ mtbir mEmptyBit (notnot1 tru)))))
		# An empty statement list just exits
		(theorem F quote_runNil ((Hc M G class) (s h d l tr o b set))
			#"zEmpty l -> (quote_runList Hc M G s h d l tr o b <-> src_exit o b tr)"
			(fresh
				(let*
					((zu '(Lsyl an3l anr)) (ru '(Lsyl anllr anr)) (zz '(Lsyl anlr anr)) (sx '(Lsyl anr anr)))
					`(ibid
						(exp
							(!! quote_use3 u v z anr
								(Lmpd (Lsyl quote_reachCases ,ru) (eord (exp (mpbid (Lsyl quote_exitCong (Lsyl anr (sylc opInject (mpbid (Lsyl opCongP anr) (Lsyl ,zz anl)) (Lsyl ,zu anl)))) (Lsyl ,sx anl))) (Lcom12 (!! eex w2 (Lcom12 (exp (!! quote_use5 l1 t1 l3 t3 w1 (Lsyl (bi1i quote_stepAt) anrl) (sylc absurd (Lsyl opNonEmpty (mpbid (Lsyl opCongP (Lsyl anl (sylc opInject (Lsyl an3l anr) (Lsyl ,zu (Lsyl anl anl))))) (Lsyl anlr anr))) (Lsyl anll (Lsyl anl anl))))))))))))
						(exp
							(!! opsUse p (La1i orderedPairExists)
								(Lsyl (!! put u (bi2d (!! exeqd v (!! exeqd z (aneq1d (aneq1d (aneqd opCongP quote_reachEqL))))))) (Lsyl (!! put v (bi2d (!! exeqd z (aneq1d (aneqd (aneq2d quote_reachEqR) opCongP))))) (Lsyl (!! put z (bi2d (aneqd (aneq2d (Lsyl word_opBoth (iand Lid Lid))) quote_exitCong))) (iand (iand (iand anr (La1i quote_reachRefl)) (mpbid (Lsyl opCongB (eqcomd (sylc zEmptyUnique (Lsyl anl anl) (Lsyl anl (Lsyl anr anl))))) anr)) (mpbid (Lsyl quote_exitCong (eqcomd (sylc zEmptyUnique (Lsyl anl anl) (Lsyl anl (Lsyl anr anl))))) (Lsyl anr anl))))))))))))
		# A non-empty statement list runs its first statement, then the rest
		(theorem F quote_runCons ((Hc M G class) (s h d o b set) (bound w l l2 tr t2 set))
			#"zOp w l2 l -> (quote_runList Hc M G s h d l tr o b <-> E. t2 (quote_exec Hc M G s h d w tr t2 /\ quote_runList Hc M G s h d l2 t2 o b))"
			(fresh
				(let*
					((zu '(Lsyl an3l anr)) (ru '(Lsyl anllr anr)) (zz '(Lsyl anlr anr)) (sx '(Lsyl anr anr))
						(c '(Lsyl anl anl)) (inj1 `(sylc opInject (Lsyl an3l anr) (Lsyl ,zu ,c)))
						(inj2
							`(sylc opInject (mpbid (Lsyl opCongP (Lsyl anl ,inj1)) (Lsyl anlr anr))
								(Lsyl anll ,c))) (f2 '(Lsyl anr anl)))
					`(ibid
						(exp
							(!! quote_use3 u v z anr
								(Lmpd (Lsyl quote_reachCases ,ru) (eord (exp (sylc absurd (Lsyl opNonEmpty (mpbird (Lsyl opCongP (Lsyl anl (sylc opInject (mpbid (Lsyl opCongP anr) (Lsyl ,zz anl)) (Lsyl ,zu anl)))) (Lsyl anll anl))) (Lsyl anl (Lsyl ,sx anl)))) (Lcom12 (!! eex w2 (Lcom12 (exp (!! quote_use5 l1 t1 l3 t3 w1 (Lsyl (bi1i quote_stepAt) anrl) (Lsyl (!! put t2 (bi2d (aneqd (quote_execCong eqidd eqidd Lid) quote_runListCong))) (iand (mpbid (quote_execCong (Lsyl anl ,inj2) (Lsyl anr ,inj1) eqidd) (Lsyl anr anr)) (Lsyl (!! iex w2) (Lsyl (!! iex v) (Lsyl (!! iex z) (iand (iand (iand (mpbid (Lsyl opCongA (Lsyl anr ,inj2)) (Lsyl anllr anr)) (Lsyl anr (Lsyl anr anl))) (Lsyl ,zz ,c)) (Lsyl ,sx ,c))))))))))))))))
						(Lcom12
							(!! eex t2
								(Lcom12 (exp (!! quote_use3 u2 v z (Lsyl anr anr) (!! opsUse p (La1i orderedPairExists) (Lsyl (!! iex p) (Lsyl (!! iex v) (Lsyl (!! iex z) (iand (iand (iand anr (sylc quote_reachCons (Lmpd (Lsyl anl (Lsyl anr (Lsyl anl anl))) (Lmpd (Lsyl anl (Lsyl anl anl)) (Lmpd (Lsyl an3l ,f2) (Lsyl quote_stepI anr)))) (Lsyl anllr ,f2))) (Lsyl anlr ,f2)) (Lsyl anr ,f2)))))))))))))))
		(theorem F quote_onePtD
			((P wff) (bound x set) (A class) (Q (wff x)) (R wff) (h #"P /\ x = A -> (Q <-> R)")
				(hs #"P -> quote_isSet A"))
			#"P -> (E. x (x = A /\ Q) <-> R)"
			'(ibid (Lcom12 @ !! eex x @ Lcom12 @ exp @ mpbid (Lsyl h @ iand anl anrl) anrr)
				(exp @ Lmpd (Lsyl hs anl) @ !! eximd x @ exp @ iand anr
					(mpbird (Lsyl h @ iand (Lsyl anl anl) anr) (Lsyl anr anl)))))
		(theorem F quote_onePt3D
			((P wff) (bound k x y set) (H A N class) (Q (wff k x y)) (R wff)
				(h #"P /\ (k = H /\ x = A /\ y = N) -> (Q <-> R)") (hH #"P -> quote_isSet H")
				(hA #"P -> quote_isSet A") (hN #"P -> quote_isSet N"))
			#"P -> (E. k E. x E. y ((k = H /\ x = A /\ y = N) /\ Q) <-> R)"
			'(ibid
				(Lcom12 @ !! eex k @ !! eex x @ !! eex y @ Lcom12 @ exp @ mpbid (Lsyl h @ iand anl anrl) anrr)
				(exp @ Lmpd (Lsyl hH anl) @ !! eximd k @ exp @ Lmpd (Lsyl hA @ Lsyl anl anl) @ !! eximd x @
					exp @ Lmpd (Lsyl hN an3l) @ !! eximd y @ exp @ iand (iand (iand anllr anlr) anr)
					(mpbird (Lsyl h @ iand (Lsyl anl an3l) (iand (iand anllr anlr) anr)) (Lsyl anr an3l)))))
		(theorem F quote_eqComb ((A B class)) #"A = B <-> B = A"
			'(ibii Teqcom Teqcom))
		(theorem F quote_zeroIsSet () #"quote_isSet mz"
			'(quote_natIsSet pZeroNat))
		(theorem F quote_writeEq ((k x y set) (H A N class))
			#"quote_isSet H -> quote_isSet A -> quote_isSet N -> (quote_write1 k x y = quote_write1 H A N <-> k = H /\ x = A /\ y = N)"
			(fresh
				(let*
					((sk '(La1i (! quote_setIsSet k))) (sx '(La1i (! quote_setIsSet x)))
						(sy '(La1i (! quote_setIsSet y))) (sH '(Lsyl anll anl)) (sA '(Lsyl anlr anl))
						(sN '(Lsyl anr anl))
						(in1
							`(Lsyl anr
								(Lmpd anr (Lmpd (sylc quote_pairIsSet ,sH (sylc quote_pairIsSet ,sA ,sN)) (Lmpd (La1i quote_zeroIsSet) (Lmpd (sylc quote_pairIsSet ,sk (sylc quote_pairIsSet ,sx ,sy)) (La1i (quote_pairInjC quote_zeroIsSet))))))))
						(in2
							`(Lmpd ,in1
								(Lmpd (sylc quote_pairIsSet ,sA ,sN) (Lmpd ,sH (Lmpd (sylc quote_pairIsSet ,sx ,sy) (Lsyl quote_pairInjC ,sk))))))
						(in3
							`(Lmpd (Lsyl anr ,in2) (Lmpd ,sN (Lmpd ,sA (Lmpd ,sy (Lsyl quote_pairInjC ,sx)))))))
					`(exp
						(exp
							(ibid (exp (iand (iand (Lsyl anl ,in2) (Lsyl anl ,in3)) (Lsyl anr ,in3)))
								(exp (sylc quote_pairEq (La1i mEqId) (sylc quote_pairEq (Lsyl anll anr) (sylc quote_pairEq (Lsyl anlr anr) (Lsyl anr anr)))))))))))
		(theorem F quote_valCong ((G X Y T class) (v set))
			#"X = Y -> (quote_val G X T v <-> quote_val G Y T v)"
			(fresh '(aneq2d @ bitrd (oreq1d Teqeq1) (oreq2d @ !! exeqd i @ aneq1d Teqeq1))))
		# A step of a concrete `sys_write1(H, A, N)` statement
		(theorem F quote_execAt
			((P wff) (Hc M G class) (s h d w t t2 set) (H A N class) (bound a n r l e set)
				(hw #"P -> w = quote_write1 H A N") (hH #"P -> quote_isSet H") (hA #"P -> quote_isSet A")
				(hN #"P -> quote_isSet N"))
			#"P -> (quote_exec Hc M G s h d w t t2 <-> H = M /\ E. a (quote_val G A quote_tyWord a /\ E. n (quote_val G N quote_tyWord n /\ E. r E. l E. e (sys_write1 s h a n s (bytes_slice d a n) r l e /\ e ec. Hc /\ zOp e t2 t))))"
			(fresh
				'(bitrd
					(!! exeqd k @ !! exeqd x @ !! exeqd y @ aneq1d @ bitrd (Lsyl Teqeq1 hw) @ bitrd
						(La1i quote_eqComb) @ Lmpd hN (sylc quote_writeEq hH hA))
					(quote_onePt3D
						(aneqd (Lsyl Teqeq1 @ Lsyl anll anr) @ !! exeqd a @ aneqd
							(Lsyl quote_valCong @ Lsyl anlr anr) @ !! exeqd n @ aneq1d @ Lsyl quote_valCong @
							Lsyl anr anr) hH hA hN))))
		(theorem F quote_exAnR ((bound x set) (P wff) (Q (wff x))) #"E. x (Q /\ P) <-> E. x Q /\ P"
			'(bitr (exeqi ancomb) @ bitr word_exAn ancomb))
		(theorem F quote_exSwapAn ((bound t x set) (Q (wff t x)) (K (wff t)))
			#"E. t (E. x Q /\ K) <-> E. x E. t (Q /\ K)"
			'(bitr (exeqi @ bicom quote_exAnR) excomb))
		(theorem F quote_pushA ((bound t a set) (A (wff a)) (Y (wff t a)) (K (wff t)))
			#"E. t (E. a (A /\ Y) /\ K) <-> E. a (A /\ E. t (Y /\ K))"
			'(bitr quote_exSwapAn @ exeqi @ bitr (exeqi anass) word_exAn))
		(theorem F quote_dropEq ((bound x set) (r set) (P Z K wff))
			#"E. x (P /\ x = r /\ Z /\ K) <-> P /\ Z /\ K"
			(fresh
				'(ibii (!! eex x @ iand (iand an3l anlr) anr)
					(!! put x @ exp @ iand
						(iand (iand (Lsyl anll anr) (Lsyl (bi2i mSetEq) anl)) (Lsyl anlr anr)) (Lsyl anr anr)))))
		(theorem F quote_anyIn ((e set)) #"e ec. quote_anyHost"
			(fresh '(bi2i (clabE @ La1i Lbiid) tru)))
		# One unrestricted-host step of the quoted semantics is R2.3.2-hello's returning write
		(theorem F pub quote_srcWrite ((bound t r l e x set) (s h a n tr set) (B class) (K (wff t)))
			#"E. t (E. r E. l E. e (sys_write1 s h a n s B r l e /\ e ec. quote_anyHost /\ zOp e t tr) /\ K) <-> E. r E. l src_write s h a n tr B r l x t K"
			'(bitr quote_exSwapAn @ exeqi @ bitr quote_exSwapAn @ exeqi @ bitr quote_exSwapAn @ exeqi @ bitr
				(exeqi @ aneq1i @ aneq1i @ bian2 (! quote_anyIn e)) @ bitr (exeqi @ bicom quote_dropEq) excomb))))
