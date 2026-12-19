# Binary numerals `Tb0`/`Tb1` over `mz`: naturality and the lemmas that decide `~ A = B` for distinct canonical numerals
(define-library (SX enc num)
	(import (owl toplevel)
		(core file)
		(prefix (only (R3.1.1 stage R2.2-zf.1b core pair) F) R3.1.1/stage/R2.2-zf.1b/core/pair:))
	(export F)
	(begin
		(define F (unit "SX/enc/num"))
		(import-unit F R3.1.1/stage/R2.2-zf.1b/core/pair:F)
		(theorem F sxn_syl3 ((a b c d e wff) (h #"b -> c -> d -> e") (h1 #"a -> b") (h2 #"a -> c") (h3 #"a -> d"))
			#"a -> e"
			'(Lmpd h3 (sylc h h1 h2)))
		(theorem F sxn_b1NatI ((A class)) #"pNat A -> pNat (Tb1 A)"
			'(Lsyl pSuccNat Tb0Nat))
		(theorem F sxn_ltAddL ((A B C class)) #"pNat A -> pNat C -> paLT A B -> paLT (pAdd C A) (pAdd C B)"
			'(exp @ exp @ !! opsUse d anr @ word_ltI (Lsyl indNatCv anrl) @ mEqTrd
				(Lsyl Taddeq1 @ opsSym @ DaddS2 (anwl anlr) (anwl anll)) @ mEqTrd
				(Daddass (anwl anlr) (Lsyl pSuccNat (anwl anll)) (Lsyl indNatCv anrl)) (Lsyl Taddeq2 anrr)))
		(theorem F sxn_b0lt ((A B class)) #"pNat A -> pNat B -> paLT A B -> paLT (Tb0 A) (Tb0 B)"
			'(exp @ exp @ sxn_syl3 ordTrans (sylc pAddNat anll anll) (sxn_syl3 sxn_ltAddL anll anll anr)
				(mpbird (Lsyl word_ltCongL (Daddcom anll anlr)) (sxn_syl3 sxn_ltAddL anll anlr anr))))
		(theorem F sxn_zeroLe ((B class)) #"pNat B -> mz = B \/ paLT mz B"
			'(casesd (exp @ orld @ Lsyl Teqcom anr) (exp @ orrd @ sylc ordNonzero anl anr)))
		(def F local sxn_trw ((A B class)) wff #"(A = B \/ paLT A B) \/ paLT B A")
		(theorem F sxn_trCong ((A C B class)) #"A = C -> (sxn_trw A B <-> sxn_trw C B)"
			'(oreqd (oreqd Teqeq1 word_ltCongL) ordLtCongR))
		(theorem F sxn_tri ((A B class)) #"pNat B -> pNat A -> (A = B \/ paLT A B) \/ paLT B A"
			'(!! interpIndD x y sxn_trCong sxn_trCong sxn_trCong sxn_trCong (Lsyl orl sxn_zeroLe)
				(eord
					(eord (exp @ orrd @ mpbid (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf anlr))
						(exp @ Lsyl orl @ sylc ordSuccBound anlr anr))
					(exp @ orrd @ Lmpd (Lsyl ordLtSuccSelf anlr) @ Lmpd anr @ Lsyl ordTrans anll))))
		(theorem F sxn_ltNe ((X Y class)) #"pNat Y -> paLT X Y -> ~ X = Y"
			'(exp @ mtd (Lsyl ordIrrefl anl) (exp @ mpbid (Lsyl word_ltCongL anr) (Lsyl anr anl))))
		(theorem F pub sxn_b0inj ((A B class)) #"pNat A -> pNat B -> Tb0 A = Tb0 B -> A = B"
			'(exp @ exp @ Lmpd (sylc sxn_tri anlr anll) @ eord
				(eord (exp anr)
					(exp @ sylc absurd (Lsyl ordIrrefl (Lsyl Tb0Nat (Lsyl anlr anl)))
						(mpbid (Lsyl word_ltCongL (Lsyl anr anl)) (sxn_syl3 sxn_b0lt (Lsyl anll anl) (Lsyl anlr anl) anr))))
				(exp @ sylc absurd (Lsyl ordIrrefl (Lsyl Tb0Nat (Lsyl anll anl)))
					(mpbid (Lsyl word_ltCongL (opsSym (Lsyl anr anl))) (sxn_syl3 sxn_b0lt (Lsyl anlr anl) (Lsyl anll anl) anr)))))
		(theorem F pub sxn_b1inj ((A B class)) #"pNat A -> pNat B -> Tb1 A = Tb1 B -> A = B"
			'(exp @ exp @ sxn_syl3 sxn_b0inj anll anlr
				(mpbid (sylc pPeano2 (Lsyl Tb0Nat anll) (Lsyl Tb0Nat anlr)) anr)))
		(theorem F sxn_lt01 ((A class)) #"pNat A -> paLT (Tb0 A) (Tb1 A)"
			'(mpbid (Lsyl ordLtCongR (Dsucb0 Lid)) (Lsyl ordLtSuccSelf (Lsyl Tb0Nat Lid))))
		(theorem F sxn_lt10 ((A class)) #"pNat A -> paLT (Tb1 A) (Tb0 (ms A))"
			'(mpbid (Lsyl ordLtCongR (Dsucb1 Lid)) (Lsyl ordLtSuccSelf (Lsyl sxn_b1NatI Lid))))
		(theorem F pub sxn_par ((A B class)) #"pNat A -> pNat B -> ~ Tb1 A = Tb0 B"
			'(exp @ Lmpd (sylc sxn_tri anl anr) @ eord
				(eord
					(exp @ Lsyl (ax_mp Teqcom con3) @ sylc sxn_ltNe (Lsyl sxn_b1NatI (Lsyl anl anl))
						(mpbird (Lsyl word_ltCongL (Lsyl Tb0eq anr)) (Lsyl sxn_lt01 (Lsyl anl anl))))
					(exp @ Lsyl (ax_mp Teqcom con3) @ sylc sxn_ltNe (Lsyl sxn_b1NatI (Lsyl anl anl))
						(sxn_syl3 ordTrans (Lsyl Tb0Nat (Lsyl anr anl))
							(sxn_syl3 sxn_b0lt (Lsyl anr anl) (Lsyl anl anl) anr) (Lsyl sxn_lt01 (Lsyl anl anl)))))
				(exp @ sylc sxn_ltNe (Lsyl Tb0Nat (Lsyl anr anl)) @ Lmpd (sylc ordSuccBound (Lsyl anl anl) anr) @ eord
					(exp @ mpbid (Lsyl ordLtCongR (Lsyl Tb0eq anr)) (Lsyl sxn_lt10 (Lsyl anl (Lsyl anl anl))))
					(exp @ sxn_syl3 ordTrans (Lsyl sxn_b1NatI (Lsyl anl (Lsyl anl anl))) (Lsyl sxn_lt10 (Lsyl anl (Lsyl anl anl)))
						(sxn_syl3 sxn_b0lt (Lsyl pSuccNat (Lsyl anl (Lsyl anl anl))) (Lsyl anr (Lsyl anl anl)) anr)))))
		# The decision lemmas: naturality and inequality of numerals, by their lowest bits
		(theorem F pub sxn_nat_b0 ((A class) (h #"pNat A")) #"pNat (Tb0 A)"
			'(ax_mp h Tb0Nat))
		(theorem F pub sxn_nat_b1 ((A class) (h #"pNat A")) #"pNat (Tb1 A)"
			'(ax_mp h sxn_b1NatI))
		(theorem F pub sxn_necom ((A B class) (h #"~ A = B")) #"~ B = A"
			'(ax_mp h (ax_mp Teqcom con3)))
		(theorem F pub sxn_ne_b1z ((A class) (h #"pNat A")) #"~ Tb1 A = mz"
			'(ax_mp (ax_mp h Tb0Nat) pPeano1))
		(theorem F pub sxn_ne_b0z ((A class) (h #"pNat A") (k #"~ A = mz")) #"~ Tb0 A = mz"
			'(mt (Lsyl (ax_mp pZeroNat (ax_mp h sxn_b0inj)) (ax_mp Tb00 (Lcom12 Teqtr4))) k))
		(theorem F pub sxn_ne_10 ((A B class) (ha #"pNat A") (hb #"pNat B")) #"~ Tb1 A = Tb0 B"
			'(ax_mp hb (ax_mp ha sxn_par)))
		(theorem F pub sxn_ne_01 ((A B class) (ha #"pNat A") (hb #"pNat B")) #"~ Tb0 A = Tb1 B"
			'(sxn_necom (sxn_ne_10 hb ha)))
		(theorem F pub sxn_ne_00 ((A B class) (ha #"pNat A") (hb #"pNat B") (k #"~ A = B")) #"~ Tb0 A = Tb0 B"
			'(mt (ax_mp hb (ax_mp ha sxn_b0inj)) k))
		(theorem F pub sxn_ne_11 ((A B class) (ha #"pNat A") (hb #"pNat B") (k #"~ A = B")) #"~ Tb1 A = Tb1 B"
			'(mt (ax_mp hb (ax_mp ha sxn_b1inj)) k))
		# the linear decision: `pNat A /\ (pNat B /\ ~ A = B)` from the bits below
		(theorem F sxn_b0z ((A class)) #"pNat A -> Tb0 A = mz -> A = mz"
			'(exp @ sylc (ax_mp pZeroNat (Lcom12 sxn_b0inj)) anl (Lsyl (ax_mp Tb00 (Lcom12 Teqtr4)) anr)))
		(theorem F sxn_t00 ((A B class)) #"pNat A /\ (pNat B /\ ~ A = B) -> pNat (Tb0 A) /\ (pNat (Tb0 B) /\ ~ Tb0 A = Tb0 B)"
			'(iand (Lsyl Tb0Nat anl) @ iand (Lsyl Tb0Nat anrl) (mtd anrr (sylc sxn_b0inj anl anrl))))
		(theorem F sxn_t11 ((A B class)) #"pNat A /\ (pNat B /\ ~ A = B) -> pNat (Tb1 A) /\ (pNat (Tb1 B) /\ ~ Tb1 A = Tb1 B)"
			'(iand (Lsyl sxn_b1NatI anl) @ iand (Lsyl sxn_b1NatI anrl) (mtd anrr (sylc sxn_b1inj anl anrl))))
		(theorem F sxn_t01 ((A B class)) #"pNat A -> pNat B -> pNat (Tb0 A) /\ (pNat (Tb1 B) /\ ~ Tb0 A = Tb1 B)"
			'(exp @ iand (Lsyl Tb0Nat anl) @ iand (Lsyl sxn_b1NatI anr) (Lsyl (ax_mp Teqcom con3) (sylc sxn_par anr anl))))
		(theorem F sxn_t10 ((A B class)) #"pNat A -> pNat B -> pNat (Tb1 A) /\ (pNat (Tb0 B) /\ ~ Tb1 A = Tb0 B)"
			'(exp @ iand (Lsyl sxn_b1NatI anl) @ iand (Lsyl Tb0Nat anr) (sylc sxn_par anl anr)))
		(theorem F sxn_t1z ((A class)) #"pNat A -> pNat (Tb1 A) /\ (pNat mz /\ ~ Tb1 A = mz)"
			'(iand sxn_b1NatI @ iand (La1i pZeroNat) (Lsyl pPeano1 Tb0Nat)))
		(theorem F sxn_t0z ((A class)) #"pNat A /\ (pNat mz /\ ~ A = mz) -> pNat (Tb0 A) /\ (pNat mz /\ ~ Tb0 A = mz)"
			'(iand (Lsyl Tb0Nat anl) @ iand anrl (mtd anrr (Lsyl sxn_b0z anl))))
		(theorem F sxn_tcom ((A B class)) #"pNat A /\ (pNat B /\ ~ A = B) -> pNat B /\ (pNat A /\ ~ B = A)"
			'(iand anrl @ iand anl (Lsyl (ax_mp Teqcom con3) anrr)))))
