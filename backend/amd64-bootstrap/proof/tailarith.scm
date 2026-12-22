# The shifts left and right of rax by counts that sum to 64 keep the low bits
(define-library (backend amd64-bootstrap proof tailarith)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-add)
		(prefix (only (backend amd64-bootstrap proof tailsh) F) backend/amd64-bootstrap/proof/tailsh:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/tailarith"))
		(import-unit F backend/amd64-bootstrap/proof/tailsh:F)
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		# the pAb of a64_pow2 and pow2 are equal when their bodies agree on the finite numbers
		(theorem F abp_theT ((bound r set) (P Q (wff r)) (G wff) (h #"(G /\ finiteNat r) -> (P <-> Q)"))
			#"G -> pThe (pAb r P) = pThe (pAb r Q)"
			'(Lsyl bkM_the @ !! mAbsCond r @ aneq2da h))
		# Q * K has the remainder 0 by K
		(theorem F abp_zeroEx ((G wff) (Q K class) (bound e set) (nx #"G -> pNat (pMul Q K)") (pos #"G -> paLT mz K"))
			#"G -> E. e (finiteNat e /\ paLT e K /\ pAdd (pMul Q K) e = pMul Q K)"
			`(Lmpd (La1i emptySet) (!! eximd e (exp
				(iand (iand (Lsyl finiteZero anr)
						(mpbird (Lsyl word_ltCongL (Lsyl mZeroBridge anr)) (Lsyl pos anl)))
					(mEqTrd (Lsyl Taddeq2 (Lsyl mZeroBridge anr)) (Lsyl (Dadd02 nx) anl)))))))
		# the deduction form of gLt
		(theorem F abp_ltD ((G wff) (A B D class) (bound w set) (n #"G -> pNat D") (h #"G -> pAdd (ms A) D = B"))
			#"G -> paLT A B"
			`(!! opsUseNat w n
				(Lsyl (!! iex w) (iand ,(fst 'anr)
					(mEqTrd (Lsyl Taddeq2 ,(snd 'anr)) (Lsyl h anl))))))
		# B * P is below P * M, when B is below M and P is positive
		(theorem F abp_ltMulD ((G wff) (B P M D P0 class) (bound w set) (nb #"G -> pNat B") (nP #"G -> pNat P")
				(nd #"G -> pNat D") (n0 #"G -> pNat P0") (hp #"G -> ms P0 = P") (hd #"G -> pAdd (ms B) D = M"))
			#"G -> paLT (pMul B P) (pMul P M)"
			(proof
				(nX #"G -> pNat (pMul B P)" (sylc pMulNat nb nP))
				(nsb #"G -> pNat (ms B)" (Lsyl pSuccNat nb))
				(nQ #"G -> pNat (pMul P D)" (sylc pMulNat nP nd))
				(nD0 #"G -> pNat (pAdd P0 (pMul P D))" (sylc pAddNat n0 nQ))
				(e1 #"G -> pMul P M = pMul P (pAdd (ms B) D)" (Lsyl Tmuleq2 (opsSym hd)))
				(e2 #"G -> pMul P (pAdd (ms B) D) = pAdd (pMul P (ms B)) (pMul P D)" (Dmuladd nP nsb nd))
				(e3 #"G -> pMul P (ms B) = pAdd (pMul P B) P" (DmulS2 nP nb))
				(e4 #"G -> pMul P B = pMul B P" (Dmulcom nP nb))
				(e5 #"G -> pAdd (pMul P (ms B)) (pMul P D) = pAdd (pAdd (pMul B P) P) (pMul P D)"
					(Lsyl Taddeq1 (mEqTrd e3 (Lsyl Taddeq1 e4))))
				(e6 #"G -> pAdd (pMul B P) P = pAdd (pMul B P) (ms P0)" (Lsyl Taddeq2 (opsSym hp)))
				(e7 #"G -> pAdd (pMul B P) (ms P0) = ms (pAdd (pMul B P) P0)" (DaddS2 nX n0))
				(e8 #"G -> pAdd (ms (pAdd (pMul B P) P0)) (pMul P D) = ms (pAdd (pAdd (pMul B P) P0) (pMul P D))"
					(DaddS1 (sylc pAddNat nX n0) nQ))
				(e9 #"G -> pAdd (pAdd (pMul B P) P0) (pMul P D) = pAdd (pMul B P) (pAdd P0 (pMul P D))" (Daddass nX n0 nQ))
				(e10 #"G -> pAdd (ms (pMul B P)) (pAdd P0 (pMul P D)) = ms (pAdd (pMul B P) (pAdd P0 (pMul P D)))"
					(DaddS1 nX nD0))
				(e11 #"G -> pAdd (pAdd (pMul B P) P) (pMul P D) = ms (pAdd (pMul B P) (pAdd P0 (pMul P D)))"
					(mEqTrd (Lsyl Taddeq1 e6) (mEqTrd (Lsyl Taddeq1 e7) (mEqTrd e8 (Lsyl Tsuceq e9)))))
				(!! abp_ltD w nD0 (mEqTrd e10 (opsSym (mEqTrd e1 (mEqTrd e2 (mEqTrd e5 e11))))))))
		(theorem F abp_ltMul ((G wff) (B P M class) (bound d p set) (nb #"G -> pNat B") (nP #"G -> pNat P")
				(pos #"G -> paLT mz P") (lt #"G -> paLT B M"))
			#"G -> paLT (pMul B P) (pMul P M)"
			(let* ((lift (λ (h) (list 'Lsyl h (fst 'anl)))) (xd (snd 'anl))
					(nd (list 'Lsyl 'bNatCv (fst xd))) (np (list 'Lsyl 'bNatCv (fst 'anr)))
					(hp `(mEqTrd (opsSym (Dadd11 ,np)) ,(snd 'anr))))
				`(!! opsUse d lt (!! opsUse p (Lsyl pos anl)
					(!! abp_ltMulD w ,(lift 'nb) ,(lift 'nP) ,nd ,np ,hp ,(snd xd))))))
		# V by M has the quotient Q and the remainder b, V * P wraps to S * P + T, and P * M is 2^64
		(theorem F abp_remG ((G wff) (V P M S Q T class) (b set) (bound d p q2 t2 set) (nq #"G -> pNat Q") (fb #"G -> finiteNat b")
				(nT #"G -> pNat T") (nP #"G -> pNat P") (nM #"G -> pNat M") (nS #"G -> pNat S")
				(pos #"G -> paLT mz P") (ht #"G -> paLT T P") (lb #"G -> paLT b M") (hq #"G -> pAdd (pMul Q M) b = V")
				(hPM #"G -> pMul P M = word_mod64") (he #"G -> a64_wrap (pMul V P) = pAdd (pMul S P) T"))
			#"G -> paRem V M S"
			(proof
				(nb #"G -> pNat b" (Lsyl bNatCv fb))
				(nbP #"G -> pNat (pMul b P)" (sylc pMulNat nb nP))
				(nqM #"G -> pNat (pMul Q M)" (sylc pMulNat nq nM))
				(s1 #"G -> pMul V P = pAdd (pMul (pMul Q M) P) (pMul b P)"
					(mEqTrd (Lsyl Tmuleq1 (opsSym hq)) (Daddmul nqM nb nP)))
				(s2 #"G -> pMul (pMul Q M) P = pMul Q word_mod64"
					(mEqTrd (Dmulass nq nM nP) (Lsyl Tmuleq2 (mEqTrd (Dmulcom nM nP) hPM))))
				(s3 #"G -> pMul V P = pAdd (pMul Q word_mod64) (pMul b P)" (mEqTrd s1 (Lsyl Taddeq1 s2)))
				(lt0 #"G -> paLT (pMul b P) (pMul P M)" (!! abp_ltMul d p nb nP pos lb))
				(lt1 #"G -> paLT (pMul b P) word_mod64" (mpbid (Lsyl ordLtCongR hPM) lt0))
				(rem1 #"G -> paRem (pMul V P) word_mod64 (pMul b P)"
					(iand lt1 (Lmpd nq (!! eximd q2 (exp (iand (Lsyl anl anr)
						(mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 (Lsyl anr anr))) (opsSym (Lsyl s3 anl)))))))))
				(rem2 #"G -> paRem (pMul V P) (pow2 u40) (pMul b P)"
					(mpbid (Lsyl abp_remC (La1i (Teqcom abp_pow64))) rem1))
				(wr #"G -> a64_wrap (pMul V P) = pMul b P" (Lmpd rem2 (Lsyl abp_remWrap nbP)))
				(eq #"G -> pMul b P = pAdd (pMul S P) T" (mEqTrd (opsSym wr) he))
				(za #"G -> E. e (finiteNat e /\ paLT e P /\ pAdd (pMul b P) e = pMul b P)" (abp_zeroEx nbP pos))
				(zb #"G -> E. t2 (finiteNat t2 /\ paLT t2 P /\ pAdd (pMul S P) t2 = pMul b P)"
					(Lmpd nT (!! eximd t2 (exp (iand (iand (Lsyl anl anr)
							(mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (Lsyl ht anl)))
						(mEqTrd (Lsyl Taddeq2 (Lsyl anr anr)) (opsSym (Lsyl eq anl))))))))
				(uq #"G -> b = S" (word_quoUniqueD nP nb nS za zb))
				(iand (mpbid (Lsyl word_ltCongL uq) lb)
					(Lmpd nq (!! eximd q2 (exp (iand (Lsyl anl anr)
						(mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 (Lsyl anr anr)))
							(mEqTrd (Lsyl Taddeq2 (opsSym (Lsyl uq anl))) (Lsyl hq anl))))))))))
		(theorem F abp_dblEdge ((v w set)) #"iterEdge v w a64_dbl <-> w = pAdd v v"
			'(!! relationAt a b @ exp @ Teqeqd (Lsyl (bi2i mSetEq) anr)
				(sylc pAddEq (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anl))))
		(theorem F abp_nat1 () #"pNat u1" `,(bkM-nat 1))
		(theorem F abp_add11 () #"pAdd u1 u1 = u2" `,(bkM-add 1 1))
		# doubling and scaling by 2 are the same edge on a number
		(theorem F abp_edgeEq ((G wff) (v w set) (hv #"G -> pNat v"))
			#"G -> (iterEdge v w a64_dbl <-> iterEdge v w (word_scaleGraph u2))"
			(proof
				(n1 #"G -> pNat u1" (La1i abp_nat1))
				(m1 #"G -> pMul v u1 = v" (mEqTrd (La1i (Tmuleq2 Tb10)) (Dmul12 hv)))
				(m2 #"G -> pMul v u2 = pAdd v v"
					(mEqTrd (La1i (Tmuleq2 (Teqcom abp_add11)))
						(mEqTrd (Dmuladd hv n1 n1) (mEqTrd (Lsyl Taddeq1 m1) (Lsyl Taddeq2 m1)))))
				(bitrd (La1i abp_dblEdge) (bitrd (Lsyl Teqeq2 (opsSym m2)) (La1i (bicom word_scaleEdge))))))
		(theorem F abp_nat2 () #"pNat u2" `,(bkM-nat 2))
		# a value of the fold of scaling by 2 is a number
		(theorem F abp_foldFin ((z set) (bound a v o set))
			#"z = ms mz -> foldVal z (word_scaleGraph u2) a v -> pNat v"
			'(exp (!! opsUseNat o (La1i powOneNat)
				(Lsyl bNatCv (Lmpd
					(sylc (!! powSeedI o) (Lsyl anr anr)
						(mpbid (Lsyl foldInit (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anl anl) (opsSym (Lsyl anr anr)))))
							(Lsyl anr anl)))
					(Lsyl word_powerFinite (La1i abp_nat2)))))))
		(def F local abpFP ((z a set) (dummy v set)) wff
			#"A. v (foldVal z a64_dbl a v <-> foldVal z (word_scaleGraph u2) a v)")
		# the folds of doubling and of scaling by 2 agree at the next step if they agree at the step
		(theorem F abp_feStep ((z set) (bound a b w u o set))
			#"z = ms mz -> zSucc a b -> abpFP z a -> (foldVal z a64_dbl b w <-> foldVal z (word_scaleGraph u2) b w)"
			(let* ((hz '(Lsyl anl anl)) (zs '(Lsyl anr anl))
					(iu '(Lsyl (!! eal u) anr))
					(lift (λ (h) (list 'Lsyl h 'anl)))
					(fin (λ (f) `(Lmpd ,f (Lmpd ,(lift hz) (La1i (!! abp_foldFin a u o))))))
					(fD '(Lsyl anl anr)) (eD '(Lsyl anr anr))
					(fS1 `(mpbid ,(lift iu) ,fD))
					(h `(ibid
						(exp (iand ,fS1 (mpbid (abp_edgeEq ,(fin fS1)) ,eD)))
						(exp (iand (mpbird ,(lift iu) ,fD) (mpbird (abp_edgeEq ,(fin fD)) ,eD)))))
					(s `(Lmpd ,zs (La1i foldSuccEq))))
				`(exp (exp (bitrd ,s (bitrd (!! exeqd u ,h) (bicomd ,s)))))))
		(def F local abpFE ((z set) (dummy n set)) class #"{n | z = ms mz -> abpFP z n}")
		(theorem F abp_fpC ((z a c set) (bound v set)) #"a =s c -> (abpFP z a <-> abpFP z c)"
			'(!! aleqd v @ bieqd foldL foldL))
		(theorem F abp_feAt ((z i set) (bound n v set))
			#"i ec. abpFE z <-> (z = ms mz -> abpFP z i)"
			'(!! foldBeta n @ imeq2d (!! abp_fpC v)))
		(theorem F abp_feInd ((z set) (bound n a b e x u o set))
			#"finiteNat n -> z = ms mz -> abpFP z n"
			'(Lsyl (bi1i (!! abp_feAt u o)) @ ax_mp
				(ax_mp
					(!! ax_gen a @ !! ax_gen b @ exp @ Lsyl (bi2i (!! abp_feAt u o)) @ exp @ !! iald x @
						Lmpd (Lmpd anr (Lsyl (bi1i (!! abp_feAt u o)) (Lsyl anl anl)))
							(Lmpd (Lsyl anr anl) (Lmpd anr (La1i (!! abp_feStep a b x u o)))))
					(ax_mp
						(!! ax_gen e @ Lsyl (bi2i (!! abp_feAt u o)) @ exp @ !! iald x @
							bitr4d (Lsyl foldZeroEq anl) (Lsyl foldZeroEq anl))
						ian))
				finiteInduction))
		(def F local abpA ((K class) (r set) (dummy z n set)) wff #"E. z E. n ((z = u1 /\ n = K) /\ foldVal z a64_dbl n r)")
		(def F local abpB ((K class) (r set) (dummy n set)) wff #"E. n (n = K /\ word_power u2 n r)")
		# the bodies of a64_pow2 and pow2 agree on a natural number
		(theorem F abp_AB ((K class) (bound r z n a b e x u o set))
			#"pNat K -> (abpA K r <-> abpB K r)"
			(let* ((hz (λ (h) `(mEqTrd ,h (La1i Tb10))))
					(fe (λ (hz pn) `(Lmpd ,hz (Lmpd (Lsyl powFin ,pn) (La1i (!! abp_feInd n a b e x u o))))))
					(pn (λ (hn gp) `(mpbird (Lsyl bNatCong ,hn) ,gp)))
					(fwd (let* ((hz1 '(Lsyl anl (Lsyl anl anr))) (hn '(Lsyl anr (Lsyl anl anr))) (fd '(Lsyl anr anr))
							(hz2 (hz hz1)) (fe1 (fe hz2 (pn hn 'anl)))
							(fs `(mpbid (Lsyl (!! eal r) ,fe1) ,fd)))
						`(Lcom12 (!! eex z (Lcom12 (!! eximd n (exp (iand ,hn (sylc (!! powSeedI z) ,hz2 ,fs)))))))))
					(bwd (let* ((hz1 '(Lsyl anr anr)) (hn '(Lsyl anl (Lsyl anr anl))) (wp '(Lsyl anr (Lsyl anr anl)))
							(gp '(Lsyl anl anl)) (hz2 (hz hz1)) (fe1 (fe hz2 (pn hn gp)))
							(fs `(mpbid (Lsyl (!! powSeed z) ,hz2) ,wp)))
						`(syl6 excom (!! eximd n (exp (Lmpd (La1i abp_nat1)
							(!! eximd z (exp (iand (iand ,hz1 ,hn) (mpbird (Lsyl (!! eal r) ,fe1) ,fs)))))))))))
				`(ibid ,fwd ,bwd)))
		(theorem F abp_pow2A ((C class) (bound r set)) #"a64_pow2 C = pThe (pAb r (abpA C r))" 'mEqId)
		(theorem F abp_pow2B ((C class) (bound r set)) #"pow2 C = pThe (pAb r (abpB C r))" 'mEqId)
		(theorem F pub abp_pow2Eq ((C class))
			#"pNat C -> a64_pow2 C = pow2 C"
			(with-dummies (r z n a b e x u o)
				'(mEqTrd (La1i abp_pow2A)
					(mEqTrd (abp_theT (Lsyl abp_AB anl)) (La1i (Teqcom abp_pow2B))))))
		(theorem F abp_m64nz () #"~ word_mod64 = mz"
			'(mt2 (mtbird ordLtCongR (La1i (ax_mp pZeroNat ordIrrefl)))
				(ordTrans pZeroNat (ordLtSuccSelf pZeroNat) word_bound1w64)))
		# a factor of 2^64 is positive
		(theorem F abp_pos ((G wff) (A B class) (nB #"G -> pNat B") (nA #"G -> pNat A") (h #"G -> pMul A B = word_mod64"))
			#"G -> paLT mz A"
			'(sylc ordNonzero nA (mtd (La1i abp_m64nz)
				(exp (mEqTrd (opsSym (Lsyl h anl)) (mEqTrd (Lsyl Tmuleq1 anr) (Dmul01 (Lsyl nB anl))))))))
		# the remainder of V by 2^N is S, when V * 2^C wraps to S * 2^C + T
		(theorem F abp_remW ((G wff) (V C N S T class) (bound b q d p q2 t2 set) (nV #"G -> pNat V") (nC #"G -> pNat C")
				(nN #"G -> pNat N") (hCN #"G -> pAdd C N = u40") (nS #"G -> pNat S") (nT #"G -> pNat T")
				(ht #"G -> paLT T (a64_pow2 C)") (he #"G -> a64_wrap (pMul V (a64_pow2 C)) = pAdd (pMul S (a64_pow2 C)) T"))
			#"G -> paRem V (pow2 N) S"
			(proof
				(pe #"G -> a64_pow2 C = pow2 C" (Lmpd nC (La1i abp_pow2Eq)))
				(nP2 #"G -> pNat (pow2 C)" (La1i word_powNat))
				(nP #"G -> pNat (a64_pow2 C)" (mpbird (Lsyl bNatCong pe) nP2))
				(nM #"G -> pNat (pow2 N)" (La1i word_powNat))
				(pa #"G -> pow2 (pAdd C N) = pMul (pow2 C) (pow2 N)"
					(Lmpd nN (Lmpd nC (Lmpd (La1i abp_nat2) (La1i word_powAdd)))))
				(hPM0 #"G -> pMul (pow2 C) (pow2 N) = word_mod64"
					(mEqTrd (opsSym pa) (mEqTrd (Lsyl word_powIdx hCN) (La1i abp_pow64))))
				(hPM #"G -> pMul (a64_pow2 C) (pow2 N) = word_mod64" (mEqTrd (Lsyl Tmuleq1 pe) hPM0))
				(pos #"G -> paLT mz (a64_pow2 C)" (abp_pos nM nP hPM))
				(posM #"G -> paLT mz (pow2 N)" (abp_pos nP nM (mEqTrd (Dmulcom nM nP) hPM)))
				(!! opsUse b (Lmpd nV (Lmpd posM (Lmpd nM (La1i word_remTotal))))
					(!! opsUse q (Lsyl anr (Lsyl anr anr))
						(!! abp_remG d p q2 t2 (Lsyl bNatCv (Lsyl anl anr)) (Lsyl anl (Lsyl anr anl))
							(Lsyl nT (Lsyl anl anl)) (Lsyl nP (Lsyl anl anl)) (Lsyl nM (Lsyl anl anl))
							(Lsyl nS (Lsyl anl anl)) (Lsyl pos (Lsyl anl anl)) (Lsyl ht (Lsyl anl anl))
							(Lsyl anl (Lsyl anr (Lsyl anr anl))) (Lsyl anr anr)
							(Lsyl hPM (Lsyl anl anl)) (Lsyl he (Lsyl anl anl)))))))
		(theorem F abp_m64pos () #"paLT mz word_mod64" '(ordTrans pZeroNat (ordLtSuccSelf pZeroNat) word_bound1w64))
		# the wrap of U is the remainder of U by 2^64
		(theorem F abp_wrapOk ((G wff) (U class) (bound r q set) (nU #"G -> pNat U"))
			#"G -> pNat (a64_wrap U) /\ paRem U word_mod64 (a64_wrap U)"
			(let* ((rem '(Lsyl anr anr)) (fr '(Lsyl anl anr)) (nr `(Lsyl bNatCv ,fr))
					(wr `(Lmpd (Lsyl (bi2i (abp_remC abp_pow64)) ,rem) (Lsyl abp_remWrap ,nr))))
				`(!! opsUse r (Lmpd nU (Lmpd (La1i abp_m64pos) (Lmpd (La1i word_mod64Nat) (La1i word_remTotal))))
					(iand (mpbird (Lsyl bNatCong ,wr) ,nr)
						(iand (mpbird (Lsyl word_ltCongL ,wr) (Lsyl anl ,rem))
							(Lmpd (Lsyl anr ,rem) (!! eximd q (exp (iand (Lsyl anl anr)
								(mEqTrd (Lsyl Taddeq2 (Lsyl ,wr anl)) (Lsyl anr anr)))))))))))
		(theorem F abp_shD ((V C S class) (bound t set))
			#"abp_shDown V C S -> pNat S /\ E. t ((pNat t /\ paLT t (a64_pow2 C)) /\ a64_wrap (pMul V (a64_pow2 C)) = pAdd (pMul S (a64_pow2 C)) t)"
			'Lid)
		(theorem F pub abp_shDownRem ((V C N S class))
			#"pNat V -> pNat C -> pNat N -> pAdd C N = u40 -> abp_shDown V C S -> paRem V (pow2 N) S"
			(with-dummies (w1 w2 w3 w4 w5 w6 w7 w8) '(exp (exp (exp (exp (opsUse (Lsyl anr (Lsyl abp_shD anr))
				(abp_remW
					(Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))) (Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl))))
					(Lsyl anr (Lsyl anl (Lsyl anl anl))) (Lsyl anr (Lsyl anl anl))
					(Lsyl anl (Lsyl abp_shD (Lsyl anr anl)))
					(Lsyl anl (Lsyl anl anr)) (Lsyl anr (Lsyl anl anr)) (Lsyl anr anr)))))))))
		# 2^C * 2^N is 2^64, when C + N is 64
		(theorem F abp_pm ((G wff) (C N class) (nC #"G -> pNat C") (nN #"G -> pNat N") (hCN #"G -> pAdd C N = u40"))
			#"G -> pMul (pow2 C) (pow2 N) = word_mod64"
			(proof
				(pa #"G -> pow2 (pAdd C N) = pMul (pow2 C) (pow2 N)"
					(Lmpd nN (Lmpd nC (Lmpd (La1i abp_nat2) (La1i word_powAdd)))))
				(mEqTrd (opsSym pa) (mEqTrd (Lsyl word_powIdx hCN) (La1i abp_pow64)))))
		# Q1 * 2^64 + R is U and Q2 * M + S is R, so U has the remainder S by M
		(theorem F abp_composeRem ((G wff) (Q1 Q2 P M S R U class) (bound q3 set) (n1 #"G -> pNat Q1") (n2 #"G -> pNat Q2")
				(nP #"G -> pNat P") (nM #"G -> pNat M") (nS #"G -> pNat S") (hPM #"G -> pMul P M = word_mod64")
				(hU #"G -> pAdd (pMul Q1 word_mod64) R = U") (hR #"G -> pAdd (pMul Q2 M) S = R") (lt #"G -> paLT S M"))
			#"G -> paRem U M S"
			(proof
				(nA #"G -> pNat (pMul Q1 P)" (sylc pMulNat n1 nP))
				(n3 #"G -> pNat (pAdd (pMul Q1 P) Q2)" (sylc pAddNat nA n2))
				(e1 #"G -> pMul (pAdd (pMul Q1 P) Q2) M = pAdd (pMul (pMul Q1 P) M) (pMul Q2 M)" (Daddmul nA n2 nM))
				(e2 #"G -> pMul (pMul Q1 P) M = pMul Q1 word_mod64" (mEqTrd (Dmulass n1 nP nM) (Lsyl Tmuleq2 hPM)))
				(e3 #"G -> pAdd (pMul (pMul Q1 P) M) (pMul Q2 M) = pAdd (pMul Q1 word_mod64) (pMul Q2 M)" (Lsyl Taddeq1 e2))
				(nW1 #"G -> pNat (pMul Q1 word_mod64)" (sylc pMulNat n1 (La1i word_mod64Nat)))
				(nQ2M #"G -> pNat (pMul Q2 M)" (sylc pMulNat n2 nM))
				(e4 #"G -> pAdd (pAdd (pMul Q1 word_mod64) (pMul Q2 M)) S = pAdd (pMul Q1 word_mod64) (pAdd (pMul Q2 M) S)"
					(Daddass nW1 nQ2M nS))
				(e5 #"G -> pAdd (pMul Q1 word_mod64) (pAdd (pMul Q2 M) S) = U" (mEqTrd (Lsyl Taddeq2 hR) hU))
				(e6 #"G -> pAdd (pMul (pAdd (pMul Q1 P) Q2) M) S = U" (mEqTrd (Lsyl Taddeq1 (mEqTrd e1 e3)) (mEqTrd e4 e5)))
				(iand lt (Lmpd n3 (!! eximd q3 (exp (iand (Lsyl anl anr)
					(mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 (Lsyl anr anr))) (Lsyl e6 anl)))))))))
		(theorem F abp_addW ((G wff) (x y C N S class) (bound q1 q2 q3 r q t set) (nx #"G -> pNat x") (ny #"G -> pNat y")
				(nC #"G -> pNat C") (nN #"G -> pNat N") (hCN #"G -> pAdd C N = u40")
				(hSD #"G -> abp_shDown (a64_wrap (pAdd x y)) C S"))
			#"G -> paRem (pAdd x y) (pow2 N) S"
			(proof
				(nU #"G -> pNat (pAdd x y)" (sylc pAddNat nx ny))
				(wk #"G -> pNat (a64_wrap (pAdd x y)) /\ paRem (pAdd x y) word_mod64 (a64_wrap (pAdd x y))" (!! abp_wrapOk r q nU))
				(nV #"G -> pNat (a64_wrap (pAdd x y))" (Lsyl anl wk))
				(rem1 #"G -> paRem (pAdd x y) word_mod64 (a64_wrap (pAdd x y))" (Lsyl anr wk))
				(RV #"G -> paRem (a64_wrap (pAdd x y)) (pow2 N) S"
					(Lmpd hSD (Lmpd hCN (Lmpd nN (Lmpd nC (Lmpd nV (La1i abp_shDownRem)))))))
				(nS #"G -> pNat S" (Lsyl anl (Lsyl (!! abp_shD t) hSD)))
				(nP #"G -> pNat (pow2 C)" (La1i word_powNat))
				(nM #"G -> pNat (pow2 N)" (La1i word_powNat))
				(hPM #"G -> pMul (pow2 C) (pow2 N) = word_mod64" (abp_pm nC nN hCN))
				(!! opsUse q1 (Lsyl anr rem1)
					(!! opsUse q2 (Lsyl (Lsyl anr RV) anl)
						(!! abp_composeRem q3 (Lsyl bNatCv (Lsyl anl (Lsyl anr anl))) (Lsyl bNatCv (Lsyl anl anr))
							(Lsyl nP (Lsyl anl anl)) (Lsyl nM (Lsyl anl anl)) (Lsyl nS (Lsyl anl anl))
							(Lsyl hPM (Lsyl anl anl)) (Lsyl anr (Lsyl anr anl)) (Lsyl anr anr)
							(Lsyl (Lsyl anl RV) (Lsyl anl anl)))))))
		# the remainder of X by M is the same for equal remainders
		(theorem F abp_remEq3 ((G wff) (X M A B class) (bound q set) (h #"G -> A = B") (r #"G -> paRem X M A"))
			#"G -> paRem X M B"
			'(iand (mpbid (Lsyl word_ltCongL h) (Lsyl anl r))
				(Lmpd (Lsyl anr r) (!! eximd q (exp (iand (Lsyl anl anr)
					(mEqTrd (Lsyl Taddeq2 (opsSym (Lsyl h anl))) (Lsyl anr anr))))))))
		# X below 2^64 by 2^64 has the remainder x below M by M, when x is below M
		(theorem F abp_remLow ((G wff) (X M P x class) (bound q1 q3 set) (nP #"G -> pNat P") (nM #"G -> pNat M")
				(nx #"G -> pNat x") (hPM #"G -> pMul P M = word_mod64") (hr #"G -> paRem X word_mod64 x")
				(lt #"G -> paLT x M"))
			#"G -> paRem X M x"
			(proof
				(hz #"G -> pAdd (pMul mz M) x = x" (mEqTrd (Lsyl Taddeq1 (Dmul01 nM)) (Dadd01 nx)))
				(!! opsUse q1 (Lsyl anr hr)
					(!! abp_composeRem q3 (Lsyl bNatCv (Lsyl anl anr)) (La1i pZeroNat) (Lsyl nP anl) (Lsyl nM anl)
						(Lsyl nx anl) (Lsyl hPM anl) (Lsyl anr anr) (Lsyl hz anl) (Lsyl lt anl)))))
		# Q2 * M + S is s0 and Q3 * M + R is S + Y, so s0 + Y has the remainder R by M
		(theorem F abp_addCore ((G wff) (Q2 Q3 M S Y R s0 class) (bound q4 set) (n2 #"G -> pNat Q2") (n3 #"G -> pNat Q3")
				(nM #"G -> pNat M") (nS #"G -> pNat S") (ny #"G -> pNat Y") (nR #"G -> pNat R")
				(hRV #"G -> pAdd (pMul Q2 M) S = s0") (hQ3 #"G -> pAdd (pMul Q3 M) R = pAdd S Y") (lt #"G -> paLT R M"))
			#"G -> paRem (pAdd s0 Y) M R"
			(proof
				(nA #"G -> pNat (pMul Q2 M)" (sylc pMulNat n2 nM))
				(nB #"G -> pNat (pMul Q3 M)" (sylc pMulNat n3 nM))
				(n4 #"G -> pNat (pAdd Q2 Q3)" (sylc pAddNat n2 n3))
				(f1 #"G -> pAdd (pMul (pAdd Q2 Q3) M) R = pAdd (pAdd (pMul Q2 M) (pMul Q3 M)) R"
					(Lsyl Taddeq1 (Daddmul n2 n3 nM)))
				(f2 #"G -> pAdd (pAdd (pMul Q2 M) (pMul Q3 M)) R = pAdd (pMul Q2 M) (pAdd (pMul Q3 M) R)" (Daddass nA nB nR))
				(f3 #"G -> pAdd (pMul Q2 M) (pAdd (pMul Q3 M) R) = pAdd (pMul Q2 M) (pAdd S Y)" (Lsyl Taddeq2 hQ3))
				(f4 #"G -> pAdd (pAdd (pMul Q2 M) S) Y = pAdd (pMul Q2 M) (pAdd S Y)" (Daddass nA nS ny))
				(f5 #"G -> pAdd (pAdd (pMul Q2 M) S) Y = pAdd s0 Y" (Lsyl Taddeq1 hRV))
				(f6 #"G -> pAdd (pMul (pAdd Q2 Q3) M) R = pAdd s0 Y" (mEqTrd f1 (mEqTrd f2 (mEqTrd f3 (mEqTrd (opsSym f4) f5)))))
				(iand lt (Lmpd n4 (!! eximd q4 (exp (iand (Lsyl anl anr)
					(mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 (Lsyl anr anr))) (Lsyl f6 anl)))))))))
		(theorem F abp_remAdd ((G wff) (s0 Y M S R class) (bound q2 q3 q4 set) (nM #"G -> pNat M") (nS #"G -> pNat S")
				(ny #"G -> pNat Y") (nR #"G -> pNat R") (hA #"G -> paRem s0 M S") (hB #"G -> paRem (pAdd S Y) M R"))
			#"G -> paRem (pAdd s0 Y) M R"
			(proof
				(!! opsUse q2 (Lsyl anr hA)
					(!! opsUse q3 (Lsyl (Lsyl anr hB) anl)
						(!! abp_addCore q4 (Lsyl bNatCv (Lsyl anl (Lsyl anr anl))) (Lsyl bNatCv (Lsyl anl anr))
							(Lsyl nM (Lsyl anl anl)) (Lsyl nS (Lsyl anl anl)) (Lsyl ny (Lsyl anl anl)) (Lsyl nR (Lsyl anl anl))
							(Lsyl anr (Lsyl anr anl)) (Lsyl anr anr) (Lsyl (Lsyl anl hB) (Lsyl anl anl)))))))
		(theorem F pub abp_shDownAdd ((x y C N S class))
			#"pNat x -> pNat y -> pNat C -> pNat N -> pAdd C N = u40 -> abp_shDown (a64_wrap (pAdd x y)) C S -> paRem (pAdd x y) (pow2 N) S"
			(with-dummies (w1 w2 w3 w4 w5 w6)
				'(exp (exp (exp (exp (exp (abp_addW
					(Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))) (Lsyl anr (Lsyl anl (Lsyl anl (Lsyl anl anl))))
					(Lsyl anr (Lsyl anl (Lsyl anl anl))) (Lsyl anr (Lsyl anl anl)) (Lsyl anr anl) anr))))))))
		(theorem F abp_subW ((G wff) (x y s0 C N S class) (bound wr wq e1 e2 l1 l3 a2 a3 a4 t r1 q5 set) (nx #"G -> pNat x")
				(ny #"G -> pNat y") (nC #"G -> pNat C") (nN #"G -> pNat N") (hCN #"G -> pAdd C N = u40")
				(xw #"G -> x_word s0") (hw #"G -> a64_wrap (pAdd s0 y) = x") (hSD #"G -> abp_shDown s0 C S")
				(lt #"G -> paLT x (pow2 N)"))
			#"G -> paRem (pAdd S y) (pow2 N) x"
			(proof
				(ns0 #"G -> pNat s0" (Lsyl anl xw))
				(nX #"G -> pNat (pAdd s0 y)" (sylc pAddNat ns0 ny))
				(wk #"G -> pNat (a64_wrap (pAdd s0 y)) /\ paRem (pAdd s0 y) word_mod64 (a64_wrap (pAdd s0 y))"
					(!! abp_wrapOk wr wq nX))
				(remX #"G -> paRem (pAdd s0 y) word_mod64 x" (!! abp_remEq3 e1 hw (Lsyl anr wk)))
				(nP #"G -> pNat (pow2 C)" (La1i word_powNat))
				(nM #"G -> pNat (pow2 N)" (La1i word_powNat))
				(hPM #"G -> pMul (pow2 C) (pow2 N) = word_mod64" (abp_pm nC nN hCN))
				(remM #"G -> paRem (pAdd s0 y) (pow2 N) x" (!! abp_remLow l1 l3 nP nM nx hPM remX lt))
				(RV #"G -> paRem s0 (pow2 N) S" (Lmpd hSD (Lmpd hCN (Lmpd nN (Lmpd nC (Lmpd ns0 (La1i abp_shDownRem)))))))
				(nS #"G -> pNat S" (Lsyl anl (Lsyl (!! abp_shD t) hSD)))
				(nSy #"G -> pNat (pAdd S y)" (sylc pAddNat nS ny))
				(posM #"G -> paLT mz (pow2 N)" (!! abp_pos nP nM (mEqTrd (Dmulcom nM nP) hPM)))
				(!! opsUse r1 (Lmpd nSy (Lmpd posM (Lmpd nM (La1i word_remTotal))))
					(!! abp_remEq3 q5
						(opsSym (Lmpd (!! abp_remAdd a2 a3 a4 (Lsyl nM anl) (Lsyl nS anl) (Lsyl ny anl)
									(Lsyl bNatCv (Lsyl anl anr)) (Lsyl RV anl) (Lsyl anr anr))
							(Lmpd (Lsyl remM anl) (Lmpd (Lsyl bNatCv (Lsyl anl anr)) (Lmpd (Lsyl nx anl)
								(Lmpd (Lsyl nM anl) (La1i word_remUnique)))))))
						(Lsyl anr anr)))))
		(define (anls k) (if (= k 1) 'anl (list 'Lsyl 'anl (anls (- k 1)))))
		(theorem F pub abp_shDownSub ((x y s0 C N S class))
			#"pNat x -> pNat y -> pNat C -> pNat N -> pAdd C N = u40 -> x_word s0 -> a64_wrap (pAdd s0 y) = x -> abp_shDown s0 C S -> paLT x (pow2 N) -> paRem (pAdd S y) (pow2 N) x"
			(with-dummies (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12)
				`(exp (exp (exp (exp (exp (exp (exp (exp (abp_subW
					,(anls 8) (Lsyl anr ,(anls 7)) (Lsyl anr ,(anls 6)) (Lsyl anr ,(anls 5)) (Lsyl anr ,(anls 4))
					(Lsyl anr ,(anls 3)) (Lsyl anr ,(anls 2)) (Lsyl anr anl) anr)))))))))))
		))
