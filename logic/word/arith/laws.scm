# Transpiled once from R1.1.1/arith/laws.mm1 at a6fb92bbe262; this is the source
(define-library (logic word arith laws)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic word order order) F) logic/word/order/order:))
	(export F)
	(begin
		(define F (unit "logic/word/arith/laws"))
		(import-unit F logic/word/order/order:F)
		(def F word_modEq ((M A B class) (dummy k l set)) wff
			#"E. k E. l (finiteNat k /\ finiteNat l /\ pAdd (pMul k M) A = pAdd (pMul l M) B)")
		(theorem F word_cancelCong ((A B X Y class))
			#"X = Y -> ((pAdd X A = pAdd X B -> A = B) <-> (pAdd Y A = pAdd Y B -> A = B))"
			'(imeq1d @ Teqeqd Taddeq1 Taddeq1))
		(theorem F word_cancel0 ((G wff) (A B class) (na #"G -> pNat A") (nb #"G -> pNat B"))
			#"G -> (pAdd mz A = pAdd mz B -> A = B)"
			'(bi1d @ Teqeqd (Dadd01 na) (Dadd01 nb)))
		(theorem F word_cancelS
			((G wff) (A B X class) (na #"G -> pNat A") (nb #"G -> pNat B") (nx #"G -> pNat X")
				(old #"G -> (pAdd X A = pAdd X B -> A = B)"))
			#"G -> (pAdd (ms X) A = pAdd (ms X) B -> A = B)"
			'(syld
				(syld (bi1d (Teqeqd (DaddS1 nx na) (DaddS1 nx nb)))
					(bi1d (sylc pPeano2 (sylc pAddNat nx na) (sylc pAddNat nx nb)))) old))
		(theorem F word_cancel ((A B X class)) #"pNat A -> pNat B -> pNat X -> (pAdd X A = pAdd X B -> A = B)"
			'(exp @ !! interpIndD x y word_cancelCong word_cancelCong word_cancelCong word_cancelCong
				(word_cancel0 anl anr) (exp @ word_cancelS an3l anllr anlr anr)))
		(theorem F word_modI
			((G wff) (M A B K L class) (nk #"G -> pNat K") (nl #"G -> pNat L")
				(e #"G -> pAdd (pMul K M) A = pAdd (pMul L M) B"))
			#"G -> word_modEq M A B"
			'(!! opsUseNat k nk @ !! opsUseNat l (anwl nl) @ Lsyl (!! iex k) @ Lsyl (!! iex l) @ iand
				(iand (anwl anrl) anrl) @ mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 (anwl anrr))) @ mEqTrd
				(anwll e) (opsSym (Lsyl Taddeq1 (Lsyl Tmuleq1 anrr)))))
		(theorem F word_modRefl ((G wff) (M A B class) (e #"G -> A = B")) #"G -> word_modEq M A B"
			'(word_modI (La1i pZeroNat) (La1i pZeroNat) (Lsyl Taddeq2 e)))
		(theorem F word_modElim
			((bound k l set) (G H wff) (M A B class) (m #"G -> word_modEq M A B")
				(p #"(G /\ (finiteNat k /\ finiteNat l /\ pAdd (pMul k M) A = pAdd (pMul l M) B)) -> H"))
			#"G -> H"
			'(Lmpd m @ !! opsElim k @ !! opsElim l @ exp p))
		(theorem F word_modSym ((G wff) (M A B class) (m #"G -> word_modEq M A B")) #"G -> word_modEq M B A"
			'(!! word_modElim k l m @ word_modI (Lsyl indNatCv (Lsyl anlr anr))
				(Lsyl indNatCv (Lsyl anll anr)) (opsSym anrr)))
		(theorem F word_modRem
			((G wff) (T M R class) (nm #"G -> pNat M") (nt #"G -> pNat T") (h #"G -> paRem T M R"))
			#"G -> word_modEq M R T"
			'(!! opsUse q (Lsyl anr h) @ word_modI (Lsyl indNatCv anrl) (La1i pZeroNat) @ mEqTrd anrr
				(opsSym (mEqTrd (Lsyl Taddeq1 (Dmul01 (anwl nm))) (Dadd01 (anwl nt))))))
		(theorem F word_modShift
			((G wff) (M A B C class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nc #"G -> pNat C") (m #"G -> word_modEq M A B"))
			#"G -> word_modEq M (pAdd A C) (pAdd B C)"
			'(!! word_modElim k l m @ word_modI (Lsyl indNatCv (Lsyl anll anr))
				(Lsyl indNatCv (Lsyl anlr anr)) @ mEqTrd
				(opsSym
					(Daddass (sylc pMulNat (Lsyl indNatCv (Lsyl anll anr)) (anwl nm)) (anwl na) (anwl nc)))
				@ mEqTrd (Lsyl Taddeq1 anrr)
				(Daddass (sylc pMulNat (Lsyl indNatCv (Lsyl anlr anr)) (anwl nm)) (anwl nb) (anwl nc))))
		(theorem F word_mulSum
			((G wff) (M A K L class) (nm #"G -> pNat M") (na #"G -> pNat A") (nk #"G -> pNat K")
				(nl #"G -> pNat L"))
			#"G -> pAdd (pMul (pAdd K L) M) A = pAdd (pMul K M) (pAdd (pMul L M) A)"
			'(mEqTrd (Lsyl Taddeq1 (Daddmul nk nl nm)) (Daddass (sylc pMulNat nk nm) (sylc pMulNat nl nm) na)))
		(theorem F word_modTrW
			((G wff) (M A B C K L U V class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nc #"G -> pNat C") (nk #"G -> pNat K") (nl #"G -> pNat L") (nu #"G -> pNat U")
				(nv #"G -> pNat V") (e #"G -> pAdd (pMul K M) A = pAdd (pMul L M) B")
				(f #"G -> pAdd (pMul U M) B = pAdd (pMul V M) C"))
			#"G -> word_modEq M A C"
			'(word_modI (sylc pAddNat nu nk) (sylc pAddNat nl nv) @ mEqTrd (word_mulSum nm na nu nk) @ mEqTrd
				(Lsyl Taddeq2 e) @ mEqTrd (Daddlass (sylc pMulNat nu nm) (sylc pMulNat nl nm) nb) @ mEqTrd
				(Lsyl Taddeq2 f) (opsSym (word_mulSum nm nc nl nv))))
		(theorem F word_modTr
			((G wff) (M A B C class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nc #"G -> pNat C") (e #"G -> word_modEq M A B") (f #"G -> word_modEq M B C"))
			#"G -> word_modEq M A C"
			'(!! word_modElim k l e @ !! word_modElim u v (anwl f) @ word_modTrW (anwll nm) (anwll na)
				(anwll nb) (anwll nc) (anwl (Lsyl indNatCv (Lsyl anll anr)))
				(anwl (Lsyl indNatCv (Lsyl anlr anr))) (Lsyl indNatCv (Lsyl anll anr))
				(Lsyl indNatCv (Lsyl anlr anr)) (anwl anrr) anrr))
		(theorem F word_ltLe ((G wff) (A B class) (na #"G -> pNat A") (lt #"G -> paLT A B"))
			#"G -> word_le A B"
			'(!! opsUse k lt @ word_leI (Lsyl pSuccNat (Lsyl indNatCv anrl)) @ mEqTrd
				(opsSym (DaddSass (anwl na) (Lsyl indNatCv anrl))) anrr))
		(theorem F word_cmpLe ((A B class)) #"pNat A -> pNat B -> (word_le B A \/ word_le A B)"
			'(exp @ Lmpd (sylc word_compare anl anr) @ orim2d @ exp @ word_ltLe anll anr))
		(theorem F word_canonReduce
			((G wff) (M A B K L D class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nk #"G -> pNat K") (nd #"G -> pNat D") (e #"G -> pAdd (pMul K M) A = pAdd (pMul L M) B")
				(h #"G -> pAdd K D = L"))
			#"G -> A = pAdd (pMul D M) B"
			'(Lmpd (mEqTrd e (mEqTrd (Lsyl Taddeq1 (Lsyl Tmuleq1 (opsSym h))) (word_mulSum nm nb nk nd))) @
				Lmpd (sylc pMulNat nk nm) @ sylc word_cancel na (sylc pAddNat (sylc pMulNat nd nm) nb)))
		(theorem F word_noUp
			((G H wff) (A M V class) (na #"G -> pNat A") (nv #"G -> pNat V") (lt #"G -> paLT A M")
				(e #"G -> pAdd M V = A"))
			#"G -> H"
			'(!! opsUse y lt @ Lmpd
				(word_ltI (sylc pAddNat (Lsyl indNatCv anrl) (anwl nv))
					(mEqTrd (opsSym (Daddass (Lsyl pSuccNat (anwl na)) (Lsyl indNatCv anrl) (anwl nv)))
						(mEqTrd (Lsyl Taddeq1 anrr) (anwl e)))) (Lsyl absurd (Lsyl ordIrrefl (anwl na)))))
		(theorem F word_canonPos
			((G wff) (M A B D class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nd #"G -> pNat D") (lt #"G -> paLT A M") (e #"G -> A = pAdd (pMul (ms D) M) B"))
			#"G -> A = B"
			'(word_noUp na (sylc pAddNat (sylc pMulNat nd nm) nb) lt @ mEqTrd
				(opsSym (Daddass nm (sylc pMulNat nd nm) nb)) @ mEqTrd
				(Lsyl Taddeq1 (mEqTrd (Daddcom nm (sylc pMulNat nd nm)) (opsSym (DmulS1 nd nm)))) (opsSym e)))
		(theorem F word_canonDiff
			((G wff) (M A B D class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nd #"G -> pNat D") (lt #"G -> paLT A M") (e #"G -> A = pAdd (pMul D M) B"))
			#"G -> A = B"
			'(Lmpd (Lsyl word_splitNat nd) @ eord
				(exp @ mEqTrd (anwl e) @ mEqTrd
					(Lsyl Taddeq1 (mEqTrd (Lsyl Tmuleq1 anr) (Dmul01 (anwl nm)))) (Dadd01 (anwl nb))) @ !!
				opsElim d @ exp @ word_canonPos (anwl nm) (anwl na) (anwl nb) (Lsyl indNatCv anrl)
				(anwl lt) (mEqTrd (anwl e) (Lsyl Taddeq1 (Lsyl Tmuleq1 anrr)))))
		(theorem F word_canonLe
			((G wff) (M A B K L class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nk #"G -> pNat K") (lt #"G -> paLT A M") (e #"G -> pAdd (pMul K M) A = pAdd (pMul L M) B")
				(le #"G -> word_le K L"))
			#"G -> A = B"
			'(!! opsUse d le @ word_canonDiff (anwl nm) (anwl na) (anwl nb) (Lsyl indNatCv anrl) (anwl lt)
				(word_canonReduce (anwl nm) (anwl na) (anwl nb) (anwl nk) (Lsyl indNatCv anrl) (anwl e)
					anrr)))
		(theorem F word_canonW
			((G wff) (M A B K L class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nk #"G -> pNat K") (nl #"G -> pNat L") (la #"G -> paLT A M") (lb #"G -> paLT B M")
				(e #"G -> pAdd (pMul K M) A = pAdd (pMul L M) B"))
			#"G -> A = B"
			'(Lmpd (sylc word_cmpLe nl nk) @ eorda
				(word_canonLe (anwl nm) (anwl na) (anwl nb) (anwl nk) (anwl la) (anwl e) anr)
				(opsSym (word_canonLe (anwl nm) (anwl nb) (anwl na) (anwl nl) (anwl lb) (opsSym (anwl e)) anr))))
		(theorem F word_canon
			((G wff) (M A B class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(la #"G -> paLT A M") (lb #"G -> paLT B M") (m #"G -> word_modEq M A B"))
			#"G -> A = B"
			'(!! word_modElim k l m @ word_canonW (anwl nm) (anwl na) (anwl nb)
				(Lsyl indNatCv (Lsyl anll anr)) (Lsyl indNatCv (Lsyl anlr anr)) (anwl la) (anwl lb) anrr))
		(theorem F word_uniqueD
			((G wff) (T M A B class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(a #"G -> paRem T M A") (b #"G -> paRem T M B"))
			#"G -> A = B"
			'(!! opsUse k (Lsyl anr a) @ !! opsUse l (anwl (Lsyl anr b)) @ word_canonW (anwll nm)
				(anwll na) (anwll nb) (anwl (Lsyl indNatCv anrl)) (Lsyl indNatCv anrl)
				(anwll (Lsyl anl a)) (anwll (Lsyl anl b)) (mEqTrd (anwl anrr) (opsSym anrr))))
		(theorem F pub word_remUnique ((T M A B class))
			#"pNat M -> pNat A -> pNat B -> paRem T M A -> paRem T M B -> A = B"
			'(exp @ exp @ exp @ exp @ word_uniqueD an4l an3lr anllr anlr anr))
		(theorem F pub word_remSmall ((T M class)) #"pNat M -> pNat T -> paLT T M -> paRem T M T"
			'(exp @ exp @ iand anr
				(word_quoI (La1i pZeroNat) (mEqTrd (Lsyl Taddeq1 (Dmul01 anll)) (Dadd01 anlr)))))
		# Cancellation of an addend mod M, and with it the subtraction mod M has 1 result
		(theorem F word_modCancel
			((G wff) (M A B C class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B") (nc #"G -> pNat C")
				(m #"G -> word_modEq M (pAdd A C) (pAdd B C)"))
			#"G -> word_modEq M A B"
			(let* ((nk '(Lsyl indNatCv (Lsyl anll anr))) (nl '(Lsyl indNatCv (Lsyl anlr anr)))
					(km `(sylc pMulNat ,nk (anwl nm))) (lm `(sylc pMulNat ,nl (anwl nm)))
					(nx `(sylc pAddNat ,km (anwl na))) (ny `(sylc pAddNat ,lm (anwl nb))))
				`(!! word_modElim k l m @ word_modI ,nk ,nl @
					Lmpd
						(mEqTrd (Daddcom (anwl nc) ,nx)
							(mEqTrd (Daddass ,km (anwl na) (anwl nc))
								(mEqTrd anrr (mEqTrd (opsSym (Daddass ,lm (anwl nb) (anwl nc))) (Daddcom ,ny (anwl nc))))))
						(Lmpd (anwl nc) (Lmpd ,ny (Lsyl word_cancel ,nx))))))
		(theorem F pub word_subUniqueD
			((G wff) (M X A B C class) (nm #"G -> pNat M") (nx #"G -> pNat X") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nc #"G -> pNat C") (la #"G -> paLT A M") (lb #"G -> paLT B M") (ra #"G -> paRem (pAdd A C) M X")
				(rb #"G -> paRem (pAdd B C) M X"))
			#"G -> A = B"
			'(word_canon nm na nb la lb
				(word_modCancel nm na nb nc
					(word_modTr nm (sylc pAddNat na nc) nx (sylc pAddNat nb nc)
						(word_modSym (word_modRem nm (sylc pAddNat na nc) ra)) (word_modRem nm (sylc pAddNat nb nc) rb)))))
		# The quotient by M has 1 value
		(theorem F word_quoPos
			((G H wff) (M A B D class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nd #"G -> pNat D") (lt #"G -> paLT A M") (e #"G -> A = pAdd (pMul (ms D) M) B"))
			#"G -> H"
			'(word_noUp na (sylc pAddNat (sylc pMulNat nd nm) nb) lt @ mEqTrd
				(opsSym (Daddass nm (sylc pMulNat nd nm) nb)) @ mEqTrd
				(Lsyl Taddeq1 (mEqTrd (Daddcom nm (sylc pMulNat nd nm)) (opsSym (DmulS1 nd nm)))) (opsSym e)))
		(theorem F word_quoDiff
			((G wff) (M A B D K L class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nd #"G -> pNat D") (nk #"G -> pNat K") (lt #"G -> paLT A M") (e #"G -> A = pAdd (pMul D M) B")
				(h #"G -> pAdd K D = L"))
			#"G -> K = L"
			'(Lmpd (Lsyl word_splitNat nd) @ eord
				(exp @ opsSym @ mEqTrd (opsSym (anwl h)) @ mEqTrd (Lsyl Taddeq2 anr) (Dadd02 (anwl nk))) @ !!
				opsElim d @ exp @ word_quoPos (anwl nm) (anwl na) (anwl nb) (Lsyl indNatCv anrl)
				(anwl lt) (mEqTrd (anwl e) (Lsyl Taddeq1 (Lsyl Tmuleq1 anrr)))))
		(theorem F word_quoLe
			((G wff) (M A B K L class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nk #"G -> pNat K") (lt #"G -> paLT A M") (e #"G -> pAdd (pMul K M) A = pAdd (pMul L M) B")
				(le #"G -> word_le K L"))
			#"G -> K = L"
			'(!! opsUse d le @ word_quoDiff (anwl nm) (anwl na) (anwl nb) (Lsyl indNatCv anrl) (anwl nk) (anwl lt)
				(word_canonReduce (anwl nm) (anwl na) (anwl nb) (anwl nk) (Lsyl indNatCv anrl) (anwl e) anrr) anrr))
		(theorem F word_quoW
			((G wff) (M A B K L class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nk #"G -> pNat K") (nl #"G -> pNat L") (la #"G -> paLT A M") (lb #"G -> paLT B M")
				(e #"G -> pAdd (pMul K M) A = pAdd (pMul L M) B"))
			#"G -> K = L"
			'(Lmpd (sylc word_cmpLe nl nk) @ eorda
				(word_quoLe (anwl nm) (anwl na) (anwl nb) (anwl nk) (anwl la) (anwl e) anr)
				(opsSym (word_quoLe (anwl nm) (anwl nb) (anwl na) (anwl nl) (anwl lb) (opsSym (anwl e)) anr))))
		(theorem F pub word_quoUniqueD
			((G wff) (X K Q R class) (bound r s set) (nk #"G -> pNat K") (nq #"G -> pNat Q") (nr #"G -> pNat R")
				(a #"G -> E. r (finiteNat r /\ paLT r K /\ pAdd (pMul Q K) r = X)")
				(b #"G -> E. s (finiteNat s /\ paLT s K /\ pAdd (pMul R K) s = X)"))
			#"G -> Q = R"
			'(!! opsUse r a @ !! opsUse s (Lsyl b anl) @
				word_quoW (Lsyl nk (Lsyl anl anl)) (Lsyl indNatCv (Lsyl anl (Lsyl anl (Lsyl anr anl))))
					(Lsyl indNatCv (Lsyl anl (Lsyl anl anr))) (Lsyl nq (Lsyl anl anl)) (Lsyl nr (Lsyl anl anl))
					(Lsyl anr (Lsyl anl (Lsyl anr anl))) (Lsyl anr (Lsyl anl anr))
					(mEqTrd (Lsyl anr (Lsyl anr anl)) (opsSym (Lsyl anr anr)))))
		(theorem F word_posFromBound ((G wff) (A M class) (na #"G -> pNat A") (lt #"G -> paLT A M"))
			#"G -> paLT mz M"
			'(!! opsUse d lt @ word_ltI (sylc pAddNat (anwl na) (Lsyl indNatCv anrl)) @ mEqTrd
				(Dadd11 (sylc pAddNat (anwl na) (Lsyl indNatCv anrl))) @ mEqTrd
				(opsSym (DaddS1 (anwl na) (Lsyl indNatCv anrl))) anrr))
		(theorem F word_modToRem
			((G wff) (M T R class) (nm #"G -> pNat M") (nt #"G -> pNat T") (nr #"G -> pNat R")
				(lt #"G -> paLT R M") (mod #"G -> word_modEq M T R"))
			#"G -> paRem T M R"
			'(!! opsUse s (Lmpd nt (sylc word_remTotal nm (word_posFromBound nr lt))) @ mpbid
				(Lsyl word_remCongR
					(word_canon (anwl nm) (Lsyl indNatCv anrl) (anwl nr) (Lsyl anl anrr) (anwl lt)
						(word_modTr (anwl nm) (Lsyl indNatCv anrl) (anwl nt) (anwl nr)
							(word_modRem (anwl nm) (anwl nt) anrr) (anwl mod)))) anrr))
		(theorem F word_modCongD ((G wff) (M A B X Y class) (e #"G -> A = X") (f #"G -> B = Y"))
			#"G -> (word_modEq M A B <-> word_modEq M X Y)"
			'(!! exeqd k @ !! exeqd l @ aneq2d @ Teqeqd (Lsyl Taddeq2 e) (Lsyl Taddeq2 f)))
		(theorem F word_modRot
			((G wff) (M P U S D V class) (nm #"G -> pNat M") (np #"G -> pNat P") (nu #"G -> pNat U")
				(ns #"G -> pNat S") (nd #"G -> pNat D") (nv #"G -> pNat V")
				(a #"G -> word_modEq M S (pAdd P U)") (b #"G -> word_modEq M (pAdd D U) V"))
			#"G -> word_modEq M (pAdd S D) (pAdd P V)"
			'(word_modTr nm (sylc pAddNat ns nd) (sylc pAddNat (sylc pAddNat np nu) nd) (sylc pAddNat np nv)
				(word_modShift nm ns (sylc pAddNat np nu) nd a)
				(mpbid
					(word_modCongD
						(mEqTrd (Daddrass nd nu np)
							(mEqTrd (Lsyl Taddeq1 (Daddcom nd np)) (Daddrass np nd nu))) (Daddcom nv np))
					(word_modShift nm (sylc pAddNat nd nu) nv np b))))
		(theorem F word_cycleRem
			((G wff) (M P U S D Q V class) (nm #"G -> pNat M") (np #"G -> pNat P") (nu #"G -> pNat U")
				(ns #"G -> pNat S") (nd #"G -> pNat D") (nq #"G -> pNat Q") (nv #"G -> pNat V")
				(a #"G -> paRem (pAdd P U) M S") (b #"G -> paRem (pAdd S D) M Q")
				(c #"G -> paRem (pAdd D U) M V"))
			#"G -> paRem (pAdd P V) M Q"
			'(word_modToRem nm (sylc pAddNat np nv) nq (Lsyl anl b) @ word_modSym @ word_modTr nm nq
				(sylc pAddNat ns nd) (sylc pAddNat np nv) (word_modRem nm (sylc pAddNat ns nd) b)
				(word_modRot nm np nu ns nd nv (word_modRem nm (sylc pAddNat np nu) a)
					(word_modSym (word_modRem nm (sylc pAddNat nd nu) c)))))
		(theorem F word_cycleD
			((G wff) (M class) (p u p2 d q d2 set) (nm #"G -> pNat M") (a #"G -> word_addAt M p u p2")
				(b #"G -> word_subAt M q p2 d") (c #"G -> word_addAt M d u d2"))
			#"G -> word_subAt M q p d2"
			'(iand (iand (iand (Lsyl an3l a) (Lsyl anlr c)) (Lsyl anlr b)) @ word_cycleRem nm
				(word_belowNat (Lsyl an3l a)) (word_belowNat (Lsyl anllr a)) (word_belowNat (Lsyl anlr a))
				(word_belowNat (Lsyl an3l c)) (word_belowNat (Lsyl anlr b)) (word_belowNat (Lsyl anlr c))
				(Lsyl anr a) (Lsyl anr b) (Lsyl anr c)))
		(theorem F pub word_addCycle ((M class) (p u p2 d q d2 set))
			#"pNat M -> word_addAt M p u p2 -> word_subAt M q p2 d -> word_addAt M d u d2 -> word_subAt M q p d2"
			'(exp @ exp @ exp @ word_cycleD an3l anllr anlr anr))))
