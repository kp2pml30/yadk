# Transpiled once from R3.2.1/stage/R2.1.1/cpu/rip.mm1 at 970aedb02225; this is the source
(define-library (R3.2.1 stage R2.1.1 cpu rip)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.1 stage R2.1.1 loader span) F) R3.2.1/stage/R2.1.1/loader/span:))
	(export F)
	(begin
		(define F (unit "R3.2.1/stage/R2.1.1/cpu/rip"))
		(import-unit F R3.2.1/stage/R2.1.1/loader/span:F)
		(theorem F ripAddrNat ((P class)) #"pNat (x_addr (x_offset P))"
			'(pAddNat tu400000 pTheNat))
		(theorem F ripNat ((M P class)) #"x_rx M P -> pNat P"
			'(mpbid (Lsyl bNatCong anl) (La1i ripAddrNat)))
		(theorem F ripCanonical ((G wff) (M P class) (elf #"G -> x_elf M") (rx #"G -> x_rx M P"))
			#"G -> paLT P u800000000000"
			'(mpbid (Lsyl word_ltCongL (Lsyl anl rx)) @ spanLtLE (La1i ripAddrNat)
				(bytes_shiftLt (La1i tu400000) (La1i pTheNat) (Lsyl anr rx))
				(Lsyl (eori orr orl) (Lsyl (anwll anrr) elf))))
		(theorem F pub x_rxWord ((M P class)) #"x_elf M -> x_rx M P -> x_word P"
			'(exp @ iand (Lsyl ripNat anr) (spanCanonical64 (Lsyl ripNat anr) (ripCanonical anl anr))))
		(theorem F ripLtDouble
			((G wff) (X Y class) (nx #"G -> pNat X") (ny #"G -> pNat Y") (lt #"G -> paLT X Y"))
			#"G -> paLT Y (Tb0 Y)"
			'(mpbid (Lsyl word_ltCongL (Dadd02 ny)) @ bytes_shiftLt ny (La1i pZeroNat) @ sylc ordNonzero ny @
				mtand (Lsyl ordZeroLeast nx) (mpbid (Lsyl ordLtCongR anr) (anwl lt))))
		(theorem F ripSuccLtDouble
			((G wff) (X Y class) (nx #"G -> pNat X") (ny #"G -> pNat Y") (lt #"G -> paLT X Y"))
			#"G -> paLT (ms X) (Tb0 Y)"
			'(Lmpd (sylc ordSuccBound nx lt) @ eorda
				(mpbird (Lsyl word_ltCongL anr) (anwl (ripLtDouble nx ny lt)))
				(spanBump (Lsyl pSuccNat (anwl nx)) (anwl ny) anr)))
		(theorem F ripFetchSucc ((G wff) (M Q class) (elf #"G -> x_elf M") (rx #"G -> x_rx M Q"))
			#"G -> x_word (ms Q)"
			'(iand (Lsyl pSuccNat (Lsyl ripNat rx)) @ Lsyl anr @ spanWiden4 (Lsyl pSuccNat (Lsyl ripNat rx)) @
				spanWiden4 (Lsyl pSuccNat (Lsyl ripNat rx)) @ spanWiden4 (Lsyl pSuccNat (Lsyl ripNat rx)) @
				spanWiden4 (Lsyl pSuccNat (Lsyl ripNat rx)) @ iand (La1i tu1000000000000)
				(ripSuccLtDouble (Lsyl ripNat rx) (La1i tu800000000000) (ripCanonical elf rx))))
		(theorem F ripAfterByte
			((G wff) (M P K L N class) (elf #"G -> x_elf M") (two #"G -> x_fetchTwo M P")
				(last #"G -> x_fetchAt M P K") (nk #"pNat K") (inc #"ms K = L") (eq #"G -> N = pAdd P L"))
			#"G -> x_word N"
			'(mpbird
				(Lsyl hWordCong
					(mEqTrd eq
						(mEqTrd (La1i (Taddeq2 (Teqcom inc)))
							(DaddS2 (Lsyl ripNat (Lsyl anll (Lsyl anl two))) (La1i nk)))))
				(ripFetchSucc elf (Lsyl anll last))))
		(theorem F ripMove
			((G wff) (M P I N class) (elf #"G -> x_elf M") (mov #"G -> x_movPrefix M P I")
				(eq #"G -> N = pAdd P x_lenMov"))
			#"G -> x_word N"
			'(ripAfterByte elf (Lsyl an3l mov) (Lsyl anrr (Lsyl anllr mov)) (gd1 tu4)
				(Teqtr (Tsucb1 tu4) (Tb0eq (Tsucb0 tu2))) eq))
		(theorem F ripCall
			((G wff) (M P N class) (elf #"G -> x_elf M") (sys #"G -> x_sysPrefix M P")
				(eq #"G -> N = pAdd P u2"))
			#"G -> x_word N"
			'(ripAfterByte elf (Lsyl anl sys) (Lsyl anlr sys) tu1
				(Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))) eq))
		(theorem F pub x_decodeNextWord ((M P I V L N class)) #"x_elf M -> x_decode M P I V L N -> x_word N"
			'(eorda (ripMove anl anrl (Lsyl anrr anrr)) (ripCall anl anrl (Lsyl anrr anrr))))))
