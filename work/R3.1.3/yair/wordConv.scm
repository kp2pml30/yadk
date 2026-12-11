# Transpiled once from R3.1.3/yair/wordConv.mm1 at 2e9842bb916d; this is the source
(define-library (R3.1.3 yair wordConv)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 yair wordCmp) F) R3.1.3/yair/wordCmp:)
		(prefix (only (R3.1.3 stage R2.3.2b yair irSem) F) R3.1.3/stage/R2.3.2b/yair/irSem:))
	(export F pw tpw chain kk onesNat ones cjn exps ltuLit)
	(begin
		(define F (unit "R3.1.3/yair/wordConv"))
		(import-unit F R3.1.3/yair/wordCmp:F)
		(import-unit F R3.1.3/stage/R2.3.2b/yair/irSem:F)
		# Powers of two `2^0 .. 2^64` as R1.1.1 literals
		(define pw
			'(u1 u2 u4 u8 u10 u20 u40 u80 u100 u200 u400 u800 u1000 u2000 u4000 u8000 u10000 u20000 u40000
				u80000 u100000 u200000 u400000 u800000 u1000000 u2000000 u4000000 u8000000 u10000000 u20000000
				u40000000 u80000000 u100000000 u200000000 u400000000 u800000000 u1000000000 u2000000000
				u4000000000 u8000000000 u10000000000 u20000000000 u40000000000 u80000000000 u100000000000
				u200000000000 u400000000000 u800000000000 u1000000000000 u2000000000000 u4000000000000
				u8000000000000 u10000000000000 u20000000000000 u40000000000000 u80000000000000
				u100000000000000 u200000000000000 u400000000000000 u800000000000000 u1000000000000000
				u2000000000000000 u4000000000000000 u8000000000000000 u10000000000000000))
		(define (tpw j) (string->symbol (string-append "t" (mm1-string (mm1-nth j pw)))))
		(theorem F cv_ltDbl
			((G wff) (A B class) (na #"G -> pNat A") (nb #"G -> pNat B") (lt #"G -> paLT A B"))
			#"G -> paLT A (Tb0 B)"
			(fresh
				'(!! opsUse k lt @ word_ltI (sylc pAddNat (Lsyl indNatCv anrl) (anwl nb)) @ mEqTrd
					(opsSym (Daddass (Lsyl pSuccNat (anwl na)) (Lsyl indNatCv anrl) (anwl nb)))
					(Lsyl Taddeq1 anrr))))
		(theorem F cv_dbl ((A B class) (na #"pNat A") (nb #"pNat B") (lt #"paLT A B")) #"paLT A (Tb0 B)"
			'(ax_mp tru (cv_ltDbl (La1i na) (La1i nb) (La1i lt))))
		# `A < A + A` for a nonzero `A`
		(theorem F cv_ltSelf ((A class) (na #"pNat A") (pos #"paLT mz A")) #"paLT A (Tb0 A)"
			(fresh
				'(ax_mp tru @ !! opsUse k (La1i pos) @ word_ltI (Lsyl indNatCv anrl) @ mEqTrd
					(DaddSass (La1i na) (Lsyl indNatCv anrl)) @ Lsyl Taddeq2 @ mEqTrd
					(opsSym (Dadd11 (Lsyl indNatCv anrl))) anrr)))
		# `paLT A 2^j` from `prf: paLT A 2^i`, doubling the bound
		(define (chain na prf i j) (if (= i j) prf (chain na `(cv_dbl ,na ,(tpw i) ,prf) (+ i 1) j)))
		(theorem F cv_zeroK () #"paLT mz u100000000"
			(chain 'pZeroNat 'word_bound0w1 1 32))
		(theorem F cv_kM () #"paLT u100000000 word_mod64"
			(chain 'tu100000000 '(cv_ltSelf tu100000000 cv_zeroK) 33 64))
		(theorem F cv_k2M () #"paLT u200000000 word_mod64"
			(chain 'tu200000000
				'(cv_ltSelf tu200000000 (ordTrans pZeroNat cv_zeroK (cv_ltSelf tu100000000 cv_zeroK))) 34 64))
		(theorem F cv_kHigh () #"paLT u100000000 u8000000000000000"
			(chain 'tu100000000 '(cv_ltSelf tu100000000 cv_zeroK) 33 63))
		(theorem F cv_m8K () #"paLT word_mod8 u100000000"
			(chain 'tu100 '(cv_ltSelf tu100 (ordTrans pZeroNat word_bound0w1 word_bound2w8)) 9 32))
		(theorem F cv_mulDbl ((A B T class) (na #"pNat A") (nb #"pNat B") (h #"pMul A B = T"))
			#"pMul A (Tb0 B) = Tb0 T"
			'(Teqtr (Tmuladd na nb nb) (Tb0eq h)))
		(define (kk i)
			(if (= i 0) '(Teqtr (Tmuleq2 Tb10) (Tmul12 tu100000000))
				`(cv_mulDbl tu100000000 ,(tpw (- i 1)) ,(kk (- i 1)))))
		# `2^32 * 2^32 = 2^64`
		(theorem F cv_kk () #"pMul u100000000 u100000000 = word_mod64"
			(kk 32))
		(theorem F cv_trD
			((G wff) (A B C class) (na #"G -> pNat A") (x #"G -> paLT A B") (y #"G -> paLT B C"))
			#"G -> paLT A C"
			'(Lmpd y @ Lmpd x @ Lmpd na @ La1i ordTrans))
		(theorem F cv_ltPlus
			((G wff) (A B C class) (na #"G -> pNat A") (nc #"G -> pNat C") (lt #"G -> paLT A B"))
			#"G -> paLT A (pAdd B C)"
			(fresh
				'(!! opsUse k lt @ word_ltI (sylc pAddNat (Lsyl indNatCv anrl) (anwl nc)) @ mEqTrd
					(opsSym (Daddass (Lsyl pSuccNat (anwl na)) (Lsyl indNatCv anrl) (anwl nc)))
					(Lsyl Taddeq1 anrr))))
		(theorem F cv_ltAdd ((G wff) (A B class) (na #"G -> pNat A") (pos #"G -> paLT mz B"))
			#"G -> paLT A (pAdd A B)"
			(fresh
				'(!! opsUse k pos @ word_ltI (Lsyl indNatCv anrl) @ mEqTrd
					(DaddSass (anwl na) (Lsyl indNatCv anrl)) @ Lsyl Taddeq2 @ mEqTrd
					(opsSym (Dadd11 (Lsyl indNatCv anrl))) anrr)))
		(theorem F cv_ltAddR
			((G wff) (A B C class) (na #"G -> pNat A") (nb #"G -> pNat B") (lt #"G -> paLT A C"))
			#"G -> paLT (pAdd A B) (pAdd C B)"
			(fresh
				'(!! opsUse k lt @ word_ltI (Lsyl indNatCv anrl) @ mEqTrd
					(Lsyl Taddeq1 (opsSym (DaddS1 (anwl na) (anwl nb)))) @ mEqTrd
					(Daddrass (Lsyl pSuccNat (anwl na)) (anwl nb) (Lsyl indNatCv anrl)) (Lsyl Taddeq1 anrr))))
		(theorem F cv_ltAddL
			((G wff) (A B C class) (na #"G -> pNat A") (nb #"G -> pNat B") (nc #"G -> pNat C")
				(lt #"G -> paLT B C"))
			#"G -> paLT (pAdd A B) (pAdd A C)"
			'(mpbid (bitrd (Lsyl word_ltCongL (Daddcom nb na)) (Lsyl ordLtCongR (Daddcom nc na)))
				(cv_ltAddR nb na lt)))
		# Two numbers below `2^32` sum below `2^64`: their sum is at most `2^33 - 2`
		(theorem F cv_addLtD
			((G wff) (A B class) (na #"G -> pNat A") (nb #"G -> pNat B") (la #"G -> paLT A u100000000")
				(lb #"G -> paLT B u100000000"))
			#"G -> paLT (pAdd A B) word_mod64"
			'(cv_trD (sylc pAddNat na nb) (cv_ltAddR na nb la)
				(cv_trD (sylc pAddNat (La1i tu100000000) nb)
					(cv_ltAddL (La1i tu100000000) nb (La1i tu100000000) lb) (La1i cv_k2M))))
		# `A < B` and `K > 0` give `A * K < B * K`
		(theorem F cv_mulMonoD
			((G wff) (A B K class) (na #"G -> pNat A") (nk #"G -> pNat K") (pos #"G -> paLT mz K")
				(lt #"G -> paLT A B"))
			#"G -> paLT (pMul A K) (pMul B K)"
			(fresh
				'(!! opsUse d lt @ mpbid
					(Lsyl ordLtCongR @ mEqTrd
						(opsSym (Daddmul (Lsyl pSuccNat (anwl na)) (Lsyl indNatCv anrl) (anwl nk)))
						(Lsyl Tmuleq1 anrr)) @ cv_ltPlus (sylc pMulNat (anwl na) (anwl nk))
					(sylc pMulNat (Lsyl indNatCv anrl) (anwl nk)) @ mpbid
					(Lsyl ordLtCongR (opsSym (DmulS1 (anwl na) (anwl nk)))) @ cv_ltAdd
					(sylc pMulNat (anwl na) (anwl nk)) (anwl pos))))
		# `X < 2^32` gives `X * 2^32 < 2^64`
		(theorem F cv_mulLtD ((G wff) (X class) (nx #"G -> pNat X") (lt #"G -> paLT X u100000000"))
			#"G -> paLT (pMul X u100000000) word_mod64"
			'(mpbid (La1i (ordLtCongR cv_kk)) (cv_mulMonoD nx (La1i tu100000000) (La1i cv_zeroK) lt)))
		# `A * K = B * K` with `B = A + d` and `K > 0` forces `d = 0`
		(theorem F cv_mulCanLe
			((G wff) (A B K class) (na #"G -> pNat A") (nk #"G -> pNat K") (pos #"G -> paLT mz K")
				(e #"G -> pMul A K = pMul B K") (le #"G -> word_le A B"))
			#"G -> A = B"
			(fresh
				'(!! opsUse d le @ Lmpd (Lsyl word_splitNat (Lsyl indNatCv anrl)) @ eord
					(exp @ opsSym @ mEqTrd (opsSym (anwl anrr)) @ mEqTrd (Lsyl Taddeq2 anr)
						(Dadd02 (anwll na)))
					(!! opsElim k @ exp @ !! opsUse j (anwll pos) @ sylc absurd
						(Lsyl pPeano1
							(sylc pAddNat (sylc pMulNat (Lsyl indNatCv (Lsyl anl anlr)) (anw3l nk))
								(Lsyl indNatCv anrl)))
						(opsSym @ mEqTrd
							(anwll
								(Lmpd (mEqTrd (Dadd02 (sylc pMulNat (anwl na) (anwl nk))) @ mEqTrd (anwl e) @ mEqTrd (Lsyl Tmuleq1 (opsSym anrr)) (Daddmul (anwl na) (Lsyl indNatCv anrl) (anwl nk))) @ Lmpd (sylc pMulNat (anwl na) (anwl nk)) @ sylc word_cancel (La1i pZeroNat) (sylc pMulNat (Lsyl indNatCv anrl) (anwl nk))))
							@ mEqTrd (Lsyl Tmuleq1 (Lsyl anr anlr)) @ mEqTrd
							(DmulS1 (Lsyl indNatCv (Lsyl anl anlr)) (anw3l nk)) @ mEqTrd
							(Lsyl Taddeq2 (mEqTrd (opsSym anrr) (Dadd11 (Lsyl indNatCv anrl))))
							(DaddS2 (sylc pMulNat (Lsyl indNatCv (Lsyl anl anlr)) (anw3l nk))
								(Lsyl indNatCv anrl)))))))
		(theorem F cv_mulCan
			((G wff) (A B K class) (na #"G -> pNat A") (nb #"G -> pNat B") (nk #"G -> pNat K")
				(pos #"G -> paLT mz K") (e #"G -> pMul A K = pMul B K"))
			#"G -> A = B"
			'(Lmpd (sylc word_cmpLe na nb) @ eorda
				(opsSym (cv_mulCanLe (anwl nb) (anwl nk) (anwl pos) (opsSym (anwl e)) anr))
				(cv_mulCanLe (anwl na) (anwl nk) (anwl pos) (anwl e) anr)))
		# Quotient uniqueness: `A * K + R = B * K + S` with `R, S < K` gives `A = B`
		(theorem F cv_quo
			((G wff) (A B R S K class) (na #"G -> pNat A") (nb #"G -> pNat B") (nr #"G -> pNat R")
				(ns #"G -> pNat S") (nk #"G -> pNat K") (lr #"G -> paLT R K") (ls #"G -> paLT S K")
				(e #"G -> pAdd (pMul A K) R = pAdd (pMul B K) S"))
			#"G -> A = B"
			'(cv_mulCan na nb nk (word_posFromBound nr lr) @ Lmpd
				(mEqTrd (Daddcom nr (sylc pMulNat na nk)) @ mEqTrd e @ mEqTrd
					(Lsyl Taddeq2 (opsSym (word_canonW nk nr ns na nb lr ls e)))
					(Daddcom (sylc pMulNat nb nk) nr)) @ Lmpd nr @ sylc word_cancel (sylc pMulNat na nk)
				(sylc pMulNat nb nk)))
		(theorem F cv_leLt
			((G wff) (A B C E class) (na #"G -> pNat A") (ne #"G -> pNat E") (e #"G -> pAdd A E = B")
				(lt #"G -> paLT B C"))
			#"G -> paLT A C"
			(fresh
				'(!! opsUse d lt @ word_ltI (sylc pAddNat (anwl ne) (Lsyl indNatCv anrl)) @ mEqTrd
					(opsSym (Daddass (Lsyl pSuccNat (anwl na)) (anwl ne) (Lsyl indNatCv anrl))) @ mEqTrd
					(Lsyl Taddeq1 (mEqTrd (DaddS1 (anwl na) (anwl ne)) (Tsuceqd (anwl e)))) anrr)))
		(theorem F cv_divCongQ ((X K Q R class)) #"Q = R -> (word_div X K Q <-> word_div X K R)"
			(fresh '(!! exeqd r @ aneq2d @ Teqeq1d @ Lsyl Taddeq1 Tmuleq1)))
		(theorem F cv_bLit
			((G wff) (A M class) (x set) (na #"G -> pNat A") (lt #"G -> paLT A M") (e #"G -> x = A"))
			#"G -> word_below M x"
			'(iand (sylc word_tcFin e na) (mpbird (Lsyl word_ltCongL e) lt)))
		(theorem F cv_wLit
			((G wff) (A class) (x set) (na #"G -> pNat A") (lt #"G -> paLT A word_mod64") (e #"G -> x = A"))
			#"G -> wW word_V c64 x"
			'(sylibr word_W64 (cv_bLit na lt e)))
		(theorem F cv_natW ((G wff) (x set) (h #"G -> wW word_V c64 x")) #"G -> pNat x"
			'(word_belowNat (Lsyl (bi1i word_W64) h)))
		# `shr32` in the word model: the result is the 64-bit input divided by `2^32`
		(theorem F pub word_shrVal ((f q a w x set))
			#"f = ir_fShr32 -> q = ir_l2 a w -> (ir_opR word_V f q x <-> wW word_V c64 a /\ wW word_V c64 x /\ word_div a u100000000 x)"
			(fresh
				'(exp @ bitrd (Lsyl anr @ sylc ir_semShr32 anl anr) @ La1i @ ibii
					(eex @ eex @ iand
						(iand (sylibr word_W64 @ Lsyl anl @ Lsyl (bi1i word_Num64) anll)
							(sylibr word_W64 @ Lsyl anl @ Lsyl (bi1i word_Num64) anlr))
						(mpbid
							(bitrd (Lsyl word_divCong @ Lsyl Teqcom @ Lsyl anr @ Lsyl (bi1i word_Num64) anll)
								(Lsyl cv_divCongQ @ Lsyl Teqcom @ Lsyl anr @ Lsyl (bi1i word_Num64) anlr)) anr))
					(!! put l @ exp @ !! put k @ exp @ iand
						(iand
							(sylibr word_Num64 @ iand (Lsyl (bi1i word_W64) @ Lsyl anll anrr)
								(opsSym @ Lsyl (bi2i mSetEq) anrl))
							(sylibr word_Num64 @ iand (Lsyl (bi1i word_W64) @ Lsyl anlr anrr)
								(opsSym @ Lsyl (bi2i mSetEq) anl)))
						(mpbird
							(bitrd (Lsyl word_divCong @ Lsyl (bi2i mSetEq) anrl)
								(Lsyl cv_divCongQ @ Lsyl (bi2i mSetEq) anl)) (Lsyl anr anrr))))))
		# `shl32` in the word model: the result is the 64-bit input times `2^32`, modulo `2^64`
		(theorem F pub word_shlVal ((f q a w x set))
			#"f = ir_fShl32 -> q = ir_l2 a w -> (ir_opR word_V f q x <-> wW word_V c64 a /\ wW word_V c64 x /\ paRem (pMul a u100000000) word_mod64 x)"
			(fresh
				'(exp @ bitrd (Lsyl anr @ sylc ir_semShl32 anl anr) @ La1i @ ibii
					(eex @ eex @ iand
						(iand (sylibr word_W64 @ Lsyl anl @ Lsyl (bi1i word_Num64) anll)
							(sylibr word_W64 @ Lsyl anl @ Lsyl (bi1i word_Num64) anlr))
						(mpbid
							(bitrd
								(Lsyl word_remCongT @ Lsyl Tmuleq1 @ Lsyl Teqcom @ Lsyl anr @ Lsyl (bi1i word_Num64) anll)
								(Lsyl word_remCongR @ Lsyl Teqcom @ Lsyl anr @ Lsyl (bi1i word_Num64) anlr))
							anr))
					(!! put l @ exp @ !! put k @ exp @ iand
						(iand
							(sylibr word_Num64 @ iand (Lsyl (bi1i word_W64) @ Lsyl anll anrr)
								(opsSym @ Lsyl (bi2i mSetEq) anrl))
							(sylibr word_Num64 @ iand (Lsyl (bi1i word_W64) @ Lsyl anlr anrr)
								(opsSym @ Lsyl (bi2i mSetEq) anl)))
						(mpbird
							(bitrd (Lsyl word_remCongT @ Lsyl Tmuleq1 @ Lsyl (bi2i mSetEq) anrl)
								(Lsyl word_remCongR @ Lsyl (bi2i mSetEq) anl)) (Lsyl anr anrr))))))
		(theorem F cv_shrEx ((bound x set) (a set))
			#"wW word_V c64 a -> E. x (wW word_V c64 a /\ wW word_V c64 x /\ word_div a u100000000 x)"
			(fresh
				'(!! opsUse r (Lmpd (cv_natW Lid) @ La1i @ ax_mp cv_zeroK @ ax_mp tu100000000 word_remTotal) @
					!! opsUse q (Lsyl anr anrr) @ !! opsUse j (La1i cv_zeroK) @ !! put x @ exp @ iand
					(iand (Lsyl an3l anr)
						(cv_wLit (Lsyl indNatCv @ Lsyl anl @ Lsyl anlr anr)
							(cv_leLt (Lsyl indNatCv @ Lsyl anl @ Lsyl anlr anr)
								(sylc pAddNat (sylc pMulNat (Lsyl indNatCv @ Lsyl anl @ Lsyl anlr anr) (Lsyl indNatCv @ Lsyl anl @ Lsyl anr anr)) (Lsyl indNatCv @ Lsyl anl @ Lsyl anllr anr))
								(mEqTrd (opsSym (Daddass (Lsyl indNatCv @ Lsyl anl @ Lsyl anlr anr) (sylc pMulNat (Lsyl indNatCv @ Lsyl anl @ Lsyl anlr anr) (Lsyl indNatCv @ Lsyl anl @ Lsyl anr anr)) (Lsyl indNatCv @ Lsyl anl @ Lsyl anllr anr))) @ mEqTrd (Lsyl Taddeq1 (Daddcom (Lsyl indNatCv @ Lsyl anl @ Lsyl anlr anr) (sylc pMulNat (Lsyl indNatCv @ Lsyl anl @ Lsyl anlr anr) (Lsyl indNatCv @ Lsyl anl @ Lsyl anr anr)))) @ mEqTrd (Lsyl Taddeq1 (opsSym (DmulS2 (Lsyl indNatCv @ Lsyl anl @ Lsyl anlr anr) (Lsyl indNatCv @ Lsyl anl @ Lsyl anr anr)))) @ mEqTrd (Lsyl Taddeq1 @ Lsyl Tmuleq2 @ mEqTrd (opsSym (Dadd11 (Lsyl indNatCv @ Lsyl anl @ Lsyl anr anr))) (Lsyl anr @ Lsyl anr anr)) (Lsyl anr @ Lsyl anlr anr))
								(Lsyl anr @ Lsyl (bi1i word_W64) @ Lsyl an3l anr)) (Lsyl (bi2i mSetEq) anl)))
					(mpbid (Lsyl cv_divCongQ @ opsSym @ Lsyl (bi2i mSetEq) anl) @ Lsyl (!! iex r) @ iand
						(iand (Lsyl anl @ Lsyl anllr anr) (Lsyl anl @ Lsyl anr @ Lsyl anllr anr))
						(Lsyl anr @ Lsyl anlr anr)))))
		# `shr32` in the word model has a result on any 64-bit word
		(theorem F pub word_shrTotal ((bound x set) (f q a w set))
			#"f = ir_fShr32 -> q = ir_l2 a w -> wW word_V c64 a -> E. x ir_opR word_V f q x"
			'(exp @ exp @ Lmpd (Lsyl cv_shrEx anr) @ !! eximd x @ exp @ mpbird
				(anwl @ sylc word_shrVal anll anlr) anr))
		(theorem F cv_shlEx ((bound x set) (a set))
			#"wW word_V c64 a -> E. x (wW word_V c64 a /\ wW word_V c64 x /\ paRem (pMul a u100000000) word_mod64 x)"
			'(Lmpd
				(Lmpd (sylc pMulNat (cv_natW Lid) (La1i tu100000000))
					(La1i (ax_mp word_m64Positive @ ax_mp word_mod64Nat (!! word_remTotal x)))) @ !! eximd x @
				exp @ iand (iand anl (sylibr word_W64 @ iand anrl (Lsyl anl anrr))) anrr))
		# `shl32` in the word model has a result on any 64-bit word
		(theorem F pub word_shlTotal ((bound x set) (f q a w set))
			#"f = ir_fShl32 -> q = ir_l2 a w -> wW word_V c64 a -> E. x ir_opR word_V f q x"
			'(exp @ exp @ Lmpd (Lsyl cv_shlEx anr) @ !! eximd x @ exp @ mpbird
				(anwl @ sylc word_shlVal anll anlr) anr))
		(theorem F cv_shrCore
			((G wff) (X class) (f q a w x set) (nx #"G -> pNat X") (lx #"G -> paLT X u100000000")
				(hf #"G -> f = ir_fShr32") (hq #"G -> q = ir_l2 a w") (ha #"G -> a = pMul X u100000000"))
			#"G -> (ir_opR word_V f q x <-> x = X)"
			(fresh
				'(bitrd (sylc word_shrVal hf hq) @ ibid
					(exp @ !! opsUse r (Lsyl anr anr) @ cv_quo (cv_natW @ Lsyl anlr @ Lsyl anr anl) (anwll nx)
						(Lsyl indNatCv @ Lsyl anll anr) (La1i pZeroNat) (La1i tu100000000) (Lsyl anlr anr)
						(La1i cv_zeroK)
						(mEqTrd (Lsyl anr anr) @ mEqTrd (anwll ha)
							(opsSym (Dadd02 (sylc pMulNat (anwll nx) (La1i tu100000000))))))
					(exp @ iand
						(iand
							(cv_wLit (sylc pMulNat (anwl nx) (La1i tu100000000))
								(cv_mulLtD (anwl nx) (anwl lx)) (anwl ha))
							(cv_wLit (anwl nx) (cv_trD (anwl nx) (anwl lx) (La1i cv_kM)) anr))
						(!! opsUseNat r (La1i pZeroNat) @ Lsyl (!! iex r) @ iand
							(iand anrl (mpbird (Lsyl word_ltCongL anrr) (La1i cv_zeroK)))
							(mEqTrd (sylc pAddEq (Lsyl Tmuleq1 anlr) anrr) @ mEqTrd
								(Dadd02 (sylc pMulNat (anwll nx) (La1i tu100000000))) (opsSym (anwll ha))))))))
		(theorem F cv_shlCore
			((G wff) (B class) (f q a w x set) (nb #"G -> pNat B") (lb #"G -> paLT B u100000000")
				(hf #"G -> f = ir_fShl32") (hq #"G -> q = ir_l2 a w") (ha #"G -> a = B"))
			#"G -> (ir_opR word_V f q x <-> x = pMul B u100000000)"
			'(bitrd (sylc word_shlVal hf hq) @ ibid
				(exp @ word_uniqueD (La1i word_mod64Nat) (cv_natW @ Lsyl anlr anr)
					(sylc pMulNat (anwl nb) (La1i tu100000000))
					(mpbid (Lsyl word_remCongT @ Lsyl Tmuleq1 @ anwl ha) (Lsyl anr anr))
					(word_remSelfD (sylc pMulNat (anwl nb) (La1i tu100000000)) (La1i word_mod64Nat)
						(cv_mulLtD (anwl nb) (anwl lb))))
				(exp @ iand
					(iand (cv_wLit (anwl nb) (cv_trD (anwl nb) (anwl lb) (La1i cv_kM)) (anwl ha))
						(cv_wLit (sylc pMulNat (anwl nb) (La1i tu100000000)) (cv_mulLtD (anwl nb) (anwl lb))
							anr))
					(mpbird (bitrd (Lsyl word_remCongT @ Lsyl Tmuleq1 @ anwl ha) (Lsyl word_remCongR anr))
						(word_remSelfD (sylc pMulNat (anwl nb) (La1i tu100000000)) (La1i word_mod64Nat)
							(cv_mulLtD (anwl nb) (anwl lb)))))))
		(theorem F cv_addCore
			((G wff) (A B class) (f q b a w x set) (na #"G -> pNat A") (nb #"G -> pNat B")
				(la #"G -> paLT A u100000000") (lb #"G -> paLT B u100000000") (hf #"G -> f = ir_fAdd64")
				(hq #"G -> q = ir_l3 b a w") (ha #"G -> a = A") (hb #"G -> b = B"))
			#"G -> (ir_opR word_V f q x <-> x = pAdd A B)"
			'(bitrd (Lsyl anr (sylc ir_semAdd64 hf hq)) @ bitrd (La1i word_Add64) @ ibid
				(exp @ word_uniqueD (La1i word_mod64Nat) (word_belowNat @ Lsyl anlr anr)
					(sylc pAddNat (anwl na) (anwl nb))
					(mpbid (Lsyl word_remCongT (sylc pAddEq (anwl ha) (anwl hb))) (Lsyl anr anr))
					(word_remSelfD (sylc pAddNat (anwl na) (anwl nb)) (La1i word_mod64Nat)
						(cv_addLtD (anwl na) (anwl nb) (anwl la) (anwl lb))))
				(exp @ iand
					(iand
						(iand (cv_bLit (anwl na) (cv_trD (anwl na) (anwl la) (La1i cv_kM)) (anwl ha))
							(cv_bLit (anwl nb) (cv_trD (anwl nb) (anwl lb) (La1i cv_kM)) (anwl hb)))
						(cv_bLit (sylc pAddNat (anwl na) (anwl nb))
							(cv_addLtD (anwl na) (anwl nb) (anwl la) (anwl lb)) anr))
					(mpbird
						(bitrd (Lsyl word_remCongT (sylc pAddEq (anwl ha) (anwl hb))) (Lsyl word_remCongR anr))
						(word_remSelfD (sylc pAddNat (anwl na) (anwl nb)) (La1i word_mod64Nat)
							(cv_addLtD (anwl na) (anwl nb) (anwl la) (anwl lb)))))))
		(theorem F cv_zextAt ((f p b v a set))
			#"f = ir_fZext8 -> p = ir_l2 b v -> ir_opR word_V f p a -> word_zextAt word_mod8 word_mod64 b a"
			'(exp @ exp @ Lsyl (bi1i word_Zext8To64) @ mpbid (Lsyl anr @ sylc ir_semZext8 anll anlr) anr))
		(theorem F cv_zextAt3 ((f p b v a set))
			#"f = ir_fZext8 /\ p = ir_l2 b v /\ ir_opR word_V f p a -> word_zextAt word_mod8 word_mod64 b a"
			'(Lmpd anr @ Lmpd anlr @ Lsyl cv_zextAt anll))
		# `2^8 - 1` and `2^32 - 1`
		(def F conv_byte255 () class #"Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))")
		(def F conv_i32max () class
			#"Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))")
		(define (onesNat n) (if (= n 0) 'pZeroNat `(gd1 ,(onesNat (- n 1)))))
		# `ms (Tb1^n mz) = Tb0^n (Tb1 mz)`
		(define (ones n)
			(if (= n 0) '(Teqcom Tb10) `(Teqtr (Tsucb1 ,(onesNat (- n 1))) (Tb0eq ,(ones (- n 1))))))
		(theorem F cv_n255 () #"pNat conv_byte255"
			(onesNat 8))
		(theorem F cv_lt255 () #"paLT conv_byte255 u100000000"
			`(ordTrans cv_n255 (ax_mp (ordLtSuccSelf cv_n255) (bi1i (ordLtCongR ,(ones 8)))) cv_m8K))
		(theorem F cv_nMax () #"pNat conv_i32max"
			(onesNat 32))
		(theorem F cv_ltMax () #"paLT conv_i32max u100000000"
			`(ax_mp (ordLtSuccSelf cv_nMax) (bi1i (ordLtCongR ,(ones 32)))))
		(theorem F cv_n63 () #"pNat u8000000000000000"
			'tu8000000000000000)
		(theorem F cv_lt63 () #"paLT u8000000000000000 word_mod64"
			'(cv_ltSelf tu8000000000000000 (ordTrans pZeroNat cv_zeroK cv_kHigh)))
		# conjunct `k` of a left-nested conjunction of `n`
		(define (cjn n k) (if (= k n) (if (= n 1) 'Lid 'anr) `(Lsyl ,(cjn (- n 1) k) anl)))
		(define (exps n p) (if (= n 0) p `(exp ,(exps (- n 1) p))))
		# Decode: `shr32` of an i32 `X` on the stack, `X * 2^32`, is `X`
		(theorem F pub word_shrEnc ((X class) (f q a w x set))
			#"pNat X -> paLT X u100000000 -> f = ir_fShr32 -> q = ir_l2 a w -> a = pMul X u100000000 -> (ir_opR word_V f q x <-> x = X)"
			(exps 4 `(cv_shrCore ,(cjn 5 1) ,(cjn 5 2) ,(cjn 5 3) ,(cjn 5 4) ,(cjn 5 5))))
		# Truncation after decode: `trunc8 (shr32 (X * 2^32))` is `X` modulo 256
		(theorem F pub word_shrTrunc ((X class) (f q a w x g p v z set))
			#"pNat X -> paLT X u100000000 -> f = ir_fShr32 -> q = ir_l2 a w -> a = pMul X u100000000 -> ir_opR word_V f q x -> g = ir_fTrunc8 -> p = ir_l2 x v -> (ir_opR word_V g p z <-> wW word_V c8 z /\ paRem X word_mod8 z)"
			(exps 7
				`(bitrd (sylc word_truncVal ,(cjn 8 7) ,(cjn 8 8))
					(bitrd (La1i anass)
						(bitrd
							(Lsyl bian1
								(cv_wLit ,(cjn 8 1) (cv_trD ,(cjn 8 1) ,(cjn 8 2) (La1i cv_kM)) (mpbid (cv_shrCore ,(cjn 8 1) ,(cjn 8 2) ,(cjn 8 3) ,(cjn 8 4) ,(cjn 8 5)) ,(cjn 8 6))))
							(aneq2d
								(Lsyl word_remCongT (mpbid (cv_shrCore ,(cjn 8 1) ,(cjn 8 2) ,(cjn 8 3) ,(cjn 8 4) ,(cjn 8 5)) ,(cjn 8 6)))))))))
		# Re-encode: `shl32` of a number `B < 2^32` is the stack i32 `B * 2^32`
		(theorem F pub word_shlEnc ((B class) (f q a w x set))
			#"pNat B -> paLT B u100000000 -> f = ir_fShl32 -> q = ir_l2 a w -> a = B -> (ir_opR word_V f q x <-> x = pMul B u100000000)"
			(exps 4 `(cv_shlCore ,(cjn 5 1) ,(cjn 5 2) ,(cjn 5 3) ,(cjn 5 4) ,(cjn 5 5))))
		# Re-encode a loaded byte: `shl32 (zext8 b)` is the stack i32 `b * 2^32`
		(theorem F pub word_shlZext ((f1 p b v a f q w x set))
			#"f1 = ir_fZext8 -> p = ir_l2 b v -> ir_opR word_V f1 p a -> f = ir_fShl32 -> q = ir_l2 a w -> (ir_opR word_V f q x <-> x = pMul b u100000000)"
			'(exp @ exp @ exp @ exp @ cv_shlCore (word_belowNat @ Lsyl anll @ Lsyl cv_zextAt3 anll)
				(cv_trD (word_belowNat @ Lsyl anll @ Lsyl cv_zextAt3 anll)
					(Lsyl anr @ Lsyl anll @ Lsyl cv_zextAt3 anll) (La1i cv_m8K)) anlr anr
				(Lsyl Teqcom @ Lsyl (bi2i mSetEq) @ Lsyl anr @ Lsyl cv_zextAt3 anll)))
		# A loaded 255 re-encodes as `255 * 2^32`
		(theorem F pub word_shl255 ((f1 p b v a f q w x set))
			#"f1 = ir_fZext8 -> p = ir_l2 b v -> ir_opR word_V f1 p a -> b = conv_byte255 -> f = ir_fShl32 -> q = ir_l2 a w -> (ir_opR word_V f q x <-> x = pMul conv_byte255 u100000000)"
			(exps 5
				`(bitrd
					(Lmpd ,(cjn 6 6)
						(Lmpd ,(cjn 6 5)
							(Lmpd ,(cjn 6 3) (Lmpd ,(cjn 6 2) (Lmpd ,(cjn 6 1) (La1i word_shlZext))))))
					(Lsyl Teqeq2 (Lsyl Tmuleq1 ,(cjn 6 4))))))
		# Exact unsigned add: below `2^32` each, `add64` does not wrap
		(theorem F pub word_addExact ((A B class) (f q b a w x set))
			#"pNat A -> pNat B -> paLT A u100000000 -> paLT B u100000000 -> f = ir_fAdd64 -> q = ir_l3 b a w -> a = A -> b = B -> (ir_opR word_V f q x <-> x = pAdd A B)"
			(exps 7
				`(cv_addCore ,(cjn 8 1) ,(cjn 8 2) ,(cjn 8 3) ,(cjn 8 4) ,(cjn 8 5) ,(cjn 8 6) ,(cjn 8 7)
					,(cjn 8 8))))
		# `(2^32 - 1) + (2^32 - 1) = 2^33 - 2`, without wrap
		(theorem F pub word_addMax ((f q b a w x set))
			#"f = ir_fAdd64 -> q = ir_l3 b a w -> a = conv_i32max -> b = conv_i32max -> (ir_opR word_V f q x <-> x = pAdd conv_i32max conv_i32max)"
			'(ax_mp cv_ltMax @ ax_mp cv_ltMax @ ax_mp cv_nMax @ ax_mp cv_nMax word_addExact))
		(theorem F cv_ord ((A B class) (a b set))
			#"wNum word_V c64 A a /\ wNum word_V c64 B b -> (wLt word_V c64 a b <-> paLT A B)"
			'(bitrd (La1i word_Lt64) @ bitrd
				(Lsyl bian1 (iand (Lsyl word_numBound64 anl) (Lsyl word_numBound64 anr)))
				(bitrd (Lsyl word_ltCongL @ Lsyl (sylbi word_Num64 anr) anl)
					(Lsyl ordLtCongR @ Lsyl (sylbi word_Num64 anr) anr))))
		# Compare: `ltu64` of the 64-bit words of values `A` and `B` is 1 iff `A < B`, else 0
		(theorem F pub word_ltuNum ((A B class) (f q b a w x set))
			#"f = ir_fLtU64 -> q = ir_l3 b a w -> wNum word_V c64 A a -> wNum word_V c64 B b -> (ir_opR word_V f q x <-> paLT A B /\ x = c1 \/ ~ paLT A B /\ x = cz)"
			'(exp @ exp @ exp @ bitrd (sylc word_ltuVal an3l anllr) @ oreqd
				(aneq1d @ Lsyl cv_ord @ iand anlr anr) (aneq1d @ noteqd @ Lsyl cv_ord @ iand anlr anr)))
		(theorem F cv_num
			((G wff) (A class) (x set) (na #"G -> pNat A") (lt #"G -> paLT A word_mod64") (e #"G -> x = A"))
			#"G -> wNum word_V c64 A x"
			'(sylibr word_Num64 @ iand (cv_bLit na lt e) e))
		# `ltu64` on the literal words `A` (`na`, `ma`: below 2^64) and `B`, with the closed fact `lt` or `nl`
		(define (ltuLit na ma nb mb sel)
			`(exp
				(exp
					(exp
						(bitrd
							(Lmpd (cv_num (La1i ,nb) (La1i ,mb) anr)
								(Lmpd (cv_num (La1i ,na) (La1i ,ma) anlr) (sylc word_ltuNum an3l anllr)))
							,(let ((%m0 sel))
								(cond ((and (pair? %m0) (equal? (car %m0) 'lt) (pair? (cdr %m0)) (null? (cdr (cdr %m0)))) (let* ((h (car (cdr %m0)))) `(bitrd (sem_orF (sem_nanl (La1i (notnot1 ,h)))) (sem_anTl (La1i ,h))))) ((and (pair? %m0) (equal? (car %m0) 'nl) (pair? (cdr %m0)) (null? (cdr (cdr %m0)))) (let* ((h (car (cdr %m0)))) `(bitrd (sem_orFl (sem_nanl (La1i ,h))) (sem_anTl (La1i ,h))))) (else (error "match: no arm matches" %m0)))))))))
		# `ltu64 (2^32 - 1) 2^32 = 1`
		(theorem F pub word_ltuBelow ((f q b a w x set))
			#"f = ir_fLtU64 -> q = ir_l3 b a w -> a = conv_i32max -> b = u100000000 -> (ir_opR word_V f q x <-> x = c1)"
			(ltuLit 'cv_nMax '(ordTrans cv_nMax cv_ltMax cv_kM) 'tu100000000 'cv_kM '(lt cv_ltMax)))
		# `ltu64 2^32 2^32 = 0`
		(theorem F pub word_ltuEq ((f q b a w x set))
			#"f = ir_fLtU64 -> q = ir_l3 b a w -> a = u100000000 -> b = u100000000 -> (ir_opR word_V f q x <-> x = cz)"
			(ltuLit 'tu100000000 'cv_kM 'tu100000000 'cv_kM '(nl (ordIrrefl tu100000000))))
		# `ltu64 2^63 2^32 = 0`: the high bit is magnitude, not sign
		(theorem F pub word_ltuHigh ((f q b a w x set))
			#"f = ir_fLtU64 -> q = ir_l3 b a w -> a = u8000000000000000 -> b = u100000000 -> (ir_opR word_V f q x <-> x = cz)"
			(ltuLit 'cv_n63 'cv_lt63 'tu100000000 'cv_kM
				'(nl (mt (ax_mp cv_kHigh (Lcom12 (ax_mp cv_n63 ordTrans))) (ordIrrefl cv_n63)))))
		# `ltu64 2^32 2^63 = 1`
		(theorem F pub word_ltuCross ((f q b a w x set))
			#"f = ir_fLtU64 -> q = ir_l3 b a w -> a = u100000000 -> b = u8000000000000000 -> (ir_opR word_V f q x <-> x = c1)"
			(ltuLit 'tu100000000 'cv_kM 'cv_n63 'cv_lt63 '(lt cv_kHigh)))))
