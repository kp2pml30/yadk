# The counts of the shifts: the rest by 32 or 64, and those from 64 on
(define-library (backend amd64-baseline proof countnum)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth at up)
		(only (model amd64 mem sem) bkM-ne)
		(only (bootstrap sx lib context) tr mp* sym)
		(only (backend amd64-bootstrap proof sx lits) nat lt add mul suc)
		(prefix (only (backend amd64-baseline proof bitnum) F) backend/amd64-baseline/proof/bitnum:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/countnum"))
		(import-unit F backend/amd64-baseline/proof/bitnum:F)
		(define same '(La1i mEqId))
		(define (st . xs) (apply string-append xs))
		(define (n k) `(La1i ,(nat k)))
		(define (binds rule vs e) (foldr (λ (v e) `(!! ,rule ,v ,e)) e vs))
		(define (cases-ex p xs body) `(Lmpd ,p (Lcom12 ,(binds 'eex xs `(Lcom12 (exp ,body))))))
		(define (split p l r) `(Lmpd ,p (eorda ,l ,r)))
		(define pow-nat '(La1i word_powNat))
		(define d5 "(Tb1 u2)")
		(define d31 "(Tb1 (Tb1 (Tb1 (Tb1 u1))))")
		(define d63 "(Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))")

		# -- The bits of a rest by 2^5

		(theorem F abl_mulSum ((A S P class)) #"(pNat A /\ pNat S) /\ pNat P -> pMul (pAdd A S) P = pAdd (pMul A P) (pMul S P)"
			(let ((a '(Lsyl anl anl)) (s '(Lsyl anr anl)))
				(tr `(Dmulcom (sylc pAddNat ,a ,s) anr) `(Dmuladd anr ,a ,s) `(sylc pAddEq (Dmulcom anr ,a) (Dmulcom anr ,s)))))
		(theorem F abl_lowSum ((Q H S T P class))
			#"((pNat Q /\ pNat H) /\ (pNat S /\ pNat T)) /\ pNat P -> pAdd (pMul Q (pMul (pMul H u2) P)) (pAdd (pMul S P) T) = pAdd (pMul (pAdd (pMul (pMul Q H) u2) S) P) T"
			(let* ((q (pth 'anl 'anl 'anl)) (h (pth 'anl 'anl 'anr)) (s (pth 'anl 'anr 'anl)) (t (pth 'anl 'anr 'anr)) (h2 `(sylc pMulNat ,h ,(n 2))) (a `(sylc pMulNat (sylc pMulNat ,q ,h) ,(n 2))))
				(tr `(sylc pAddEq ,(tr (sym `(Dmulass ,q ,h2 anr)) `(Lsyl Tmuleq1 ,(sym `(Dmulass ,q ,h ,(n 2))))) ,same)
					(sym `(Daddass (sylc pMulNat ,a anr) (sylc pMulNat ,s anr) ,t))
					`(Lsyl Taddeq1 ,(sym `(Lsyl abl_mulSum (iand (iand ,a ,s) anr)))))))
		(theorem F abl_parity ((K S class) (bound r set)) #"pNat K /\ pNat S -> (paRem (pAdd (pMul K u2) S) u2 u1 <-> paRem S u2 u1)"
			`(ibid
				(exp ,(cases-ex `(Lsyl (ax_mp ,(lt 0 2) (ax_mp ,(nat 2) (!! word_remTotal r))) (Lsyl anr anl)) '(r)
					(let* ((g '(Lsyl anl anl)) (nr '(Lsyl indNatCv (Lsyl anl anr))) (k `(Lsyl anl ,g)) (s `(Lsyl anr ,g)))
						`(mpbid (Lsyl abw_restBy ,(mp* 'word_remUnique (n 2) nr (n 1) `(Lsyl abw_remPlus (iand (iand ,k (iand ,(n 2) ,nr)) (Lsyl anr anr))) '(Lsyl anr anl))) (Lsyl anr anr)))))
				(exp (Lsyl abw_remPlus (iand (iand (Lsyl anl anl) (iand ,(n 2) ,(n 1))) anr)))))
		(theorem F abl_diffTo ((I D class)) (st "(pNat I /\\ pNat D) /\\ pAdd (ms I) D = " d5 " -> pAdd (ms D) I = " d5) (proof (by lia :cert ((0 1)))))
		(define five (st "(pNat I /\\ paLT I " d5 ")"))
		# 2^5 by the difference d of 5 and I + 1
		(theorem F abl_pow5 ((I D class)) (st "(pNat I /\\ pNat D) /\\ pAdd (ms I) D = " d5 " -> pow2 " d5 " = pMul (pMul (pow2 D) u2) (pow2 I)")
			(let ((i '(Lsyl anl anl)) (d '(Lsyl anr anl)))
				(tr (sym '(Lsyl word_powIdx (Lsyl abl_diffTo Lid))) (mp* 'word_powAdd (n 2) `(Lsyl pSuccNat ,d) i) `(Lsyl Tmuleq1 ,(mp* 'word_powSucc (n 2) d)))))
		(theorem F abl_lowSame ((X R I class) (bound q d t s set))
			(st "(pNat X /\\ pNat R) /\\ (" five " /\\ paRem X (pow2 " d5 ") R) -> (yb_bit X I <-> yb_bit R I)")
			(cases-ex (pth 'anr 'anr 'anr) '(q) (cases-ex `(Lsyl ,(pth 'anr 'anl 'anr) anl) '(d)
				(cases-ex (mp* '(!! abpT_divEx t s) pow-nat `(Lsyl abpT_pwPos ,(pth 'anl 'anl 'anr 'anl 'anl)) (pth 'anl 'anl 'anl 'anr)) '(t s)
					(let* ((g (λ path `(Lsyl ,(apply pth path) ,(up 3)))) (i (g 'anr 'anl 'anl)) (d `(Lsyl indNatCv (Lsyl anl ,(at 3 2)))) (q `(Lsyl indNatCv (Lsyl anl ,(at 3 1))))
							(p5 `(Lsyl abl_pow5 (iand (iand ,i ,d) (Lsyl anr ,(at 3 2))))) (s (pth 'anr 'anl 'anl)) (t (pth 'anr 'anl 'anr 'anl)) (low (pth 'anr 'anl 'anr 'anr))
							(qh `(sylc pMulNat ,q ,pow-nat)) (r-is (sym '(Lsyl anr anr))))
						`(bitrd (Lsyl abw_bitAt (iand (iand (sylc pAddNat (sylc pMulNat ,qh ,(n 2)) ,s) ,t) (iand ,low
								,(tr (sym `(Lsyl abl_lowSum (iand (iand (iand ,q ,pow-nat) (iand ,s ,t)) ,pow-nat)))
									`(sylc pAddEq (sylc pMulEq ,same ,(sym p5)) ,r-is) `(Lsyl anr ,(at 3 1))))))
							(bitrd (Lsyl (!! abl_parity r)(iand ,qh ,s)) (bicomd (Lsyl abw_bitAt (iand (iand ,s ,t) (iand ,low ,r-is)))))))))))

		# -- 31 has all of the 5 bits

		(theorem F abl_predOf ((P class) (bound p set)) #"paLT mz P -> E. p (finiteNat p /\ ms p = P)"
			(cases-ex 'Lid '(e) (let ((e '(Lsyl indNatCv (Lsyl anl anr))))
				`(!! abl_put p (Lsyl abl_natSet ,e) (iand (Lsyl powFin (mpbird (Lsyl bNatCong anr) (Lsyl ,e anl)))
					,(tr '(Lsyl Tsuceq anr) `(Lsyl (Lsyl abw_oneLess (iand ,e (Lsyl anr anr))) anl)))))))
		(theorem F abl_onesSum ((Z P Q class)) (st #"((pNat Z /\ pNat P) /\ pNat Q) /\ (ms Q = P /\ pAdd Z (pMul u2 P) = u20) -> pAdd (pAdd Z P) Q = " d31) (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F abl_onesAt ((H K P Q class))
			(st #"((pNat H /\ pNat K) /\ (pNat P /\ pNat Q)) /\ ((ms K = H /\ ms Q = P) /\ pMul (pMul H u2) P = u20) -> pAdd (pMul (ms (pMul u2 K)) P) Q = " d31)
			(let* ((k (pth 'anl 'anl 'anr)) (p (pth 'anl 'anr 'anl)) (k2 `(sylc pMulNat ,(n 2) ,k)))
				(tr `(Lsyl Taddeq1 (DmulS1 ,k2 ,p))
					`(Lsyl abl_onesSum (iand (iand (iand (sylc pMulNat ,k2 ,p) ,p) ,(pth 'anl 'anr 'anr)) (iand ,(pth 'anr 'anl 'anr)
						,(tr (sym `(Lsyl abl_mulSum (iand (iand ,k2 ,(n 2)) ,p)))
							`(Lsyl Tmuleq1 ,(tr `(Lsyl Taddeq1 (Dmulcom ,(n 2) ,k)) (sym `(DmulS1 ,k ,(n 2))) `(Lsyl Tmuleq1 ,(pth 'anr 'anl 'anl))))
							(pth 'anr 'anr))))))))
		(define (pow-double n p)
			`(Teqtr (word_powAdd ,(nat 2) ,(nat n) ,(nat n)) (Teqtr (Tmuleq1 ,p) (Teqtr (Tmuleq2 ,p) ,(mul (expt 2 n) (expt 2 n))))))
		# 2^(N + 1) from 2^N
		(define (pow-next n p) `(Teqtr (Teqtr (Teqcom (ax_mp ,(suc n) word_powIdx)) (ax_mp ,(nat n) (ax_mp ,(nat 2) word_powSucc))) (Teqtr (Tmuleq1 ,p) ,(mul (expt 2 n) 2))))
		(theorem F abl_pow5Is () (st "pow2 " d5 " = u20") (pow-next 4 (pow-double 2 (pow-double 1 'abp_pow1))))
		(theorem F abl_ones ((I class) (bound d k p set)) (st five " -> yb_bit " d31 " I")
			(cases-ex 'anr '(d) (let ((pos (λ (at-n) `(Lsyl abpT_pwPos ,at-n))) (nat-d '(Lsyl indNatCv (Lsyl anl anr))))
				(cases-ex `(Lsyl (!! abl_predOf k) ,(pos nat-d)) '(k) (cases-ex `(Lsyl (!! abl_predOf p) ,(pos (pth 'anl 'anl 'anl))) '(p)
					(let* ((d `(Lsyl ,nat-d ,(up 2))) (k '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl)))) (p '(Lsyl indNatCv (Lsyl anl anr))) (pk `(sylc pMulNat ,(n 2) ,k)))
						`(mpbird (Lsyl abw_bitAt (iand (iand (Lsyl pSuccNat ,pk) ,p) (iand (mpbid (Lsyl ordLtCongR (Lsyl anr anr)) (Lsyl ordLtSuccSelf ,p))
								(Lsyl abl_onesAt (iand (iand (iand ,pow-nat ,k) (iand ,pow-nat ,p)) (iand (iand (Lsyl anr (Lsyl anr anl)) (Lsyl anr anr))
									,(tr (sym `(Lsyl abl_pow5 (iand (iand (Lsyl ,(pth 'anl 'anl) ,(up 2)) ,d) (Lsyl (Lsyl anr anr) ,(up 2))))) '(La1i abl_pow5Is))))))))
							(Lsyl abw_oddRem ,k))))))))

		# -- AND of 31

		(theorem F abl_not5 () (st "~ paLT u40 " d5) (proof (by lia)))
		(theorem F abl_bits5 ((X class)) (st #"pNat X /\ paLT X (pow2 " d5 ") -> yb_bits " d5 " X") `(iand (La1i (iani (iani ,(nat 5) ,(lt 0 5)) abl_not5)) Lid))
		(theorem F abl_below32 ((X class)) #"pNat X /\ paLT X u20 -> paLT X word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F pub abl_and31 ((B R class)) (st #"(pNat B /\ pNat R) /\ paRem B u20 R -> abp_isAnd u40 B " d31 " R")
			(let* ((g (λ (p) `(Lsyl ,p ,(up 2)))) (rem `(mpbird (La1i (ax_mp abl_pow5Is abw_modBy)) ,(g 'anr))) (ni '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl))))
					(high (λ (x-nat x-low) `(Lsyl (!! abl_bitHigh e) (iand (Lsyl abl_bits5 (iand ,x-nat ,x-low)) (iand ,ni anr))))))
				`(!! ialda i (casesda
					(bitrd (bicomd (Lsyl (!! abl_lowSame q d t s) (iand ,(g 'anl) (iand (iand ,ni anr) ,rem))))
						(ibid (exp (iand anr (Lsyl (Lsyl (!! abl_ones d k p) (iand ,ni anr)) anl))) (La1i anl)))
					(binthd ,(high (g '(Lsyl anr anl)) `(Lsyl anl ,rem))
						(mtd ,(high (n 31) `(La1i (mpbir (ax_mp abl_pow5Is ordLtCongR) ,(lt 31 32)))) (exp (Lsyl anr anr))))))))

		# -- The count in rcx

		(def F abl_countAs ((W B V class)) wff #"pNat V /\ (W = u20 /\ paRem B u20 V \/ W = u40 /\ V = B)")
		(theorem F pub abl_count32 ((B class) (bound r set)) (st #"pNat B -> E. r (x_word r /\ (abp_isAnd u40 B " d31 #" r /\ abl_countAs u20 B r))")
			(let ((nr '(Lsyl indNatCv (Lsyl anl anr))) (rem '(Lsyl anr anr)))
				`(Lmpd ,(mp* '(!! word_remTotal r) (n 32) `(La1i ,(lt 0 32)) 'Lid) (!! eximd r (exp
					(iand (iand ,nr (Lsyl abl_below32 (iand ,nr (Lsyl anl ,rem)))) (iand (Lsyl abl_and31 (iand (iand anl ,nr) ,rem)) (iand ,nr (orld (iand ,same ,rem))))))))))
		(theorem F abl_belowWide ((X class)) #"pNat X /\ paLT X u20 -> paLT X u40" (proof (by lia :cert ((0 1)))))
		(theorem F pub abl_countIs ((W B V C class)) #"pNat B /\ (abl_countAs W B V /\ (pNat C /\ paRem V u40 C)) -> paRem B W C"
			(let ((c (λ (p) `(Lsyl ,(pth 'anr 'anr p) anl))) (nv `(Lsyl ,(pth 'anr 'anl 'anl) anl)) (rem '(Lsyl anr anr)))
				(split (pth 'anr 'anl 'anr)
					`(mpbird (Lsyl abw_modBy (Lsyl anl anr))
						(mpbird (Lsyl abw_restBy ,(mp* 'word_remUnique (n 64) (c 'anl) nv (c 'anr) (mp* 'word_remSmall (n 64) nv `(Lsyl abl_belowWide (iand ,nv (Lsyl anl ,rem)))))) ,rem))
					`(mpbird (Lsyl abw_modBy (Lsyl anl anr)) (mpbid (Lsyl abw_remBy (Lsyl anr anr)) ,(c 'anr))))))

		(theorem F pub abl_countBy ((W B V K class)) #"pNat B /\ (abl_countAs W B V /\ (pNat K /\ paRem B W K)) -> paRem V u40 K"
			(let* ((as (λ (d) `(Lsyl ,(pth 'anr 'anl) ,(up d)))) (nw `(Lmpd (Lsyl anr ,(as 1)) (eord (exp (mpbird (Lsyl bNatCong (Lsyl anl anr)) ,(n 32))) (exp (mpbird (Lsyl bNatCong (Lsyl anl anr)) ,(n 64)))))))
				(cases-ex (mp* '(!! word_remTotal r) (n 64) `(La1i ,(lt 0 64)) `(Lsyl anl ,(as 0))) '(r)
					`(mpbid (Lsyl abw_restBy ,(mp* 'word_remUnique nw '(Lsyl indNatCv (Lsyl anl anr)) (pth 'anl 'anr 'anr 'anl)
						`(Lsyl abl_countIs (iand (Lsyl anl anl) (iand ,(as 1) (iand (Lsyl indNatCv (Lsyl anl anr)) (Lsyl anr anr))))) (pth 'anl 'anr 'anr 'anr))) (Lsyl anr anr)))))

		# -- SAR

		(theorem F abl_quoLow ((V S T X class)) #"((pNat V /\ pNat S) /\ pNat T) /\ (~ paLT S V /\ (X = pAdd S T /\ paLT X word_mod64)) -> paLT V word_mod64" (proof (by lia :cert ((1 1) (0 -1) (2 1)))))
		(theorem F abl_sumLow ((Y V class)) #"(pNat Y /\ pNat V) /\ ms (pAdd Y V) = word_mod64 -> paLT Y word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F abl_sumSet ((A B class) (bound a b c i set)) #"~ pAdd A B = mz -> xSet (pAdd A B)"
			`(Lsyl (!! eex i (Lsyl (!! eex a (!! eex b (!! eex c (!! xPut z xSetS (mEqTrd anr
				(Lsyl (!! opsAddPick a b c ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr) (Lsyl finiteAddend (Lsyl anr anl)) (Lsyl anr anl)) anl)))))) (bi1i (!! opsBit a b c)))) (!! someBit i)))
		(theorem F abl_predNat ((A class) (bound x n i set)) #"xSet A /\ pNat (ms A) -> pNat A"
			'(!! opsUse x anl (mpbid (Lsyl bNatCong anr) (Lsyl (!! abp_msNat x n i) (mpbird (Lsyl bNatCong (Lsyl Tsuceq anr)) (Lsyl anr anl))))))
		(theorem F pub abl_sarWord ((X C Y class)) #"(x_word X /\ pNat C) /\ cpu_sar X C Y -> x_word Y"
			(cases-ex 'anr '(t u v)
				(let* ((g (λ path (apply pth (append '(anl anr anl) path)))) (nv (g 'anl 'anl)) (np '(La1i abl_pow2Nat)))
					(split '(Lsyl anr anr)
						`(mpbird (Lsyl abl_wordIs (Lsyl anr (Lsyl anr anr))) (iand ,nv (Lsyl abl_quoLow (iand (iand (iand ,nv (sylc pMulNat ,nv ,np)) ,(g 'anl 'anr 'anl))
							(iand ,(mp* 'abpT_mulGe nv np `(abpT_aPow ,(pth 'anl 'anl 'anl 'anr) (Lsyl abp_pow2Eq ,(pth 'anl 'anl 'anl 'anr))))
								(iand ,(tr '(Lsyl anl (Lsyl anr anr)) (g 'anr)) ,(pth 'anl 'anl 'anl 'anl 'anr)))))))
						(let* ((sum '(Lsyl anr (Lsyl anr anr))) (some `(mtd (La1i ,(bkM-ne 1 (expt 2 64))) (exp ,(tr (sym `(La1i ,(suc 0))) (sym '(Lsyl Tsuceq anr)) `(Lsyl ,sum anl)))))
								(ny (mp* 'pAddNatL some nv `(Lsyl (!! abl_predNat x n i) (iand (Lsyl (!! abl_sumSet a b c i) ,some) (mpbird (Lsyl bNatCong ,sum) ,(n (expt 2 64))))))))
							`(iand ,ny (Lsyl abl_sumLow (iand (iand ,ny ,nv) ,sum))))))))
		(theorem F abl_halfUp ((A class)) #"pNat A /\ paLT A u8000000000000000 -> paLT (pMul A u2) word_mod64" (proof (by lia :cert ((0 2)))))
		(theorem F abl_halfDown ((A class)) #"pNat A /\ paLT u8000000000000000 A -> paLT word_mod64 (pMul A u2)" (proof (by lia :cert ((0 2)))))
		(theorem F abl_halfOf ((A class)) #"pNat A /\ pMul A u2 = word_mod64 -> A = u8000000000000000"
			(let ((no (λ (cong lemma) `(mtd (La1i (ax_mp ,(nat (expt 2 64)) ordIrrefl)) (exp (mpbid (Lsyl ,cong (Lsyl anr anl)) (Lsyl ,lemma (iand (Lsyl anl anl) anr))))))))
				`(Lsyl abw_antisym (iand (iand anl ,(n (expt 2 63))) (iand ,(no 'word_ltCongL 'abl_halfUp) ,(no 'ordLtCongR 'abl_halfDown))))))
		(theorem F abl_pow63 () (st "pow2 " d63 " = u8000000000000000")
			`(ax_mp (iani word_powNat (Teqtr (Teqcom (Teqtr (Teqcom (ax_mp ,(suc 63) word_powIdx)) (ax_mp ,(nat 63) (ax_mp ,(nat 2) word_powSucc)))) abp_pow64)) abl_halfOf))
		(theorem F abl_no64 ((K class)) (st #"pNat K /\ ~ paLT K u40 -> ~ paLT K " d63) (proof (by lia :cert ((0 1)))))
		(theorem F abl_belowPow ((X W I class) (bound d set)) #"((pNat X /\ pNat W) /\ paLT X (pow2 W)) /\ (pNat I /\ ~ paLT I W) -> paLT X (pow2 I)"
			(let ((nx (pth 'anl 'anl 'anl)) (nw (pth 'anl 'anl 'anr)))
				(cases-ex `(Lsyl (!! abl_someDiff d) (iand (iand (Lsyl anl anr) ,nw) (Lsyl anr anr))) '(d)
					(let* ((l (λ (p) `(Lsyl ,p anl))) (nd '(Lsyl anl anr)))
						`(mpbird (Lsyl ordLtCongR ,(tr `(Lsyl word_powIdx ,(sym '(Lsyl anr anr))) (mp* 'word_powAdd (n 2) nd (l nw))))
							(Lsyl (!! abl_belowTimes e) (iand (iand (iand ,(l nx) ,pow-nat) ,pow-nat) (iand ,(l '(Lsyl anr anl)) (Lsyl abpT_pwPos ,nd)))))))))
		(theorem F abl_divNone ((X P class)) #"(pNat X /\ pNat P) /\ paLT X P -> word_div X P mz"
			`(Lsyl abw_divI (iand (Lsyl anl anl) (iand anr ,(tr '(Lsyl Taddeq1 (Dmul01 (Lsyl anr anl))) '(Dadd01 (Lsyl anl anl)))))))
		(theorem F abl_quotIs ((X P V Q class)) #"V = Q -> (word_div X P V <-> word_div X P Q)" (proof (by congr)))
		(theorem F abl_divCap ((X K V class))
			(st #"((pNat X /\ pNat V) /\ (pNat K /\ ~ paLT K u40)) /\ (paLT X u8000000000000000 /\ word_div X (pow2 K) V) -> word_div X (pow2 " d63 ") V")
			(let* ((nx (pth 'anl 'anl 'anl)) (nv (pth 'anl 'anl 'anr)) (low '(mpbird (La1i (ax_mp abl_pow63 ordLtCongR)) (Lsyl anl anr)))
					(deep `(Lsyl (!! abl_belowPow d) (iand (iand (iand ,nx ,(n 63)) ,low) (iand ,(pth 'anl 'anr 'anl) (Lsyl abl_no64 (Lsyl anr anl)))))))
				`(mpbird (Lsyl abl_quotIs (Lsyl abw_divOne (iand (iand ,pow-nat (iand ,nv (La1i pZeroNat))) (iand (Lsyl anr anr) (Lsyl abl_divNone (iand (iand ,nx ,pow-nat) ,deep))))))
					(Lsyl abl_divNone (iand (iand ,nx ,pow-nat) ,low)))))
		(theorem F abl_upsideLow ((X U class)) #"(pNat X /\ pNat U) /\ (~ paLT X u8000000000000000 /\ pAdd (ms X) U = word_mod64) -> paLT U u8000000000000000" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub abl_sarDeep ((X K Y class))
			(st #"((x_word X /\ pNat Y) /\ (pNat K /\ ~ paLT K u40)) /\ yb_sar u40 K X Y -> yb_sar u40 " d63 " X Y")
			(let* ((g (λ (p) `(Lsyl ,p anl))) (nx (pth 'anl 'anl 'anl)) (neg (λ (d) `(Lsyl abl_negIs (Lsyl ,(pth 'anl 'anl 'anl 'anl) ,(up d))))))
				(split '(Lsyl abw_sarCases anr)
					`(Lsyl abw_sarUp (orld (iand (Lsyl anl anr) (Lsyl abl_divCap (iand (iand (iand ,(g (pth 'anl 'anl 'anl 'anl)) ,(g (pth 'anl 'anl 'anr))) ,(g '(Lsyl anr anl)))
						(iand (Lsyl dne (mtbird ,(neg 1) (Lsyl anl anr))) (Lsyl anr anr)))))))
					(cases-ex '(Lsyl anr anr) '(u v)
						(let* ((g2 (λ (p) `(Lsyl ,p ,(up 2)))) (nu (pth 'anr 'anl 'anl 'anl)) (nv (pth 'anr 'anl 'anl 'anr)))
							`(Lsyl (!! abw_sarI u v) (iand ,(g '(Lsyl anl anr)) (iand (Lsyl anl anr)
								(Lsyl abl_divCap (iand (iand (iand ,nu ,nv) ,(g2 '(Lsyl anr anl)))
									(iand (Lsyl abl_upsideLow (iand (iand ,(g2 (pth 'anl 'anl 'anl 'anl)) ,nu)
											(iand (mpbird ,(neg 2) ,(g '(Lsyl anl anr))) ,(tr (pth 'anr 'anl 'anr 'anl) '(La1i abp_pow64)))))
										(Lsyl anr anr))))))))))))
))
