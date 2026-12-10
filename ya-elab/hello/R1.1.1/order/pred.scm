# Transpiled from R1.1.1/order/pred.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R1.1.1 order pred)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R1.1.1 arith laws) F) R1.1.1/arith/laws:))
	(export F)
	(begin
		(define F (unit "R1.1.1/order/pred.mm1"))
		(import-unit F R1.1.1/arith/laws:F)
		(theorem F ordSmallExact
			((G wff) (M X R class) (nm #"G -> pNat M") (nx #"G -> pNat X") (nr #"G -> pNat R")
				(lt #"G -> paLT X M") (rem #"G -> paRem X M R"))
			#"G -> R = X"
			'(Lmpd (Lmpd lt (sylc word_remSmall nm nx)) (Lmpd rem (Lmpd nx (sylc word_remUnique nm nr)))))
		(theorem F ordSuccWrap
			((G wff) (M A R class) (nm #"G -> pNat M") (na #"G -> pNat A") (nr #"G -> pNat R")
				(rem #"G -> paRem (ms A) M R") (eq #"G -> ms A = M"))
			#"G -> R = mz"
			'(Lmpd
				(iand (word_ltI na (mEqTrd (Dadd11 na) eq))
					(word_quoI (La1i (pSuccNat pZeroNat))
						(mEqTrd (Lsyl Taddeq1 (Dmul11 nm)) (mEqTrd (Dadd02 nm) (opsSym eq)))))
				(Lmpd rem (Lmpd (La1i pZeroNat) (sylc word_remUnique nm nr)))))
		(theorem F ordSuccExact
			((G wff) (M A R class) (nm #"G -> pNat M") (na #"G -> pNat A") (nr #"G -> pNat R")
				(lt #"G -> paLT A M") (rem #"G -> paRem (ms A) M R") (nz #"G -> ~ R = mz"))
			#"G -> R = ms A"
			'(Lmpd (sylc ordSuccBound na lt) @ eord
				(exp @ sylc absurd (anwl nz) (ordSuccWrap (anwl nm) (anwl na) (anwl nr) (anwl rem) anr))
				(exp @ ordSmallExact (anwl nm) (Lsyl pSuccNat (anwl na)) (anwl nr) anr (anwl rem))))
		(theorem F ordPredFinish
			((G wff) (M N D E class) (nm #"G -> pNat M") (nd #"G -> pNat D") (ne #"G -> pNat E")
				(nw #"G -> paLT N M") (e #"G -> paRem (ms D) M E") (sd #"G -> paLT (ms D) N"))
			#"G -> paLT E N"
			'(mpbird
				(Lsyl word_ltCongL
					(ordSmallExact nm (Lsyl pSuccNat nd) ne (Lmpd nw (sylc ordTrans (Lsyl pSuccNat nd) sd)) e))
				sd))
		(theorem F ordPredBelow
			((G wff) (M N P D E class) (nm #"G -> pNat M") (nn #"G -> pNat N") (np #"G -> pNat P")
				(nd #"G -> pNat D") (ne #"G -> pNat E") (nw #"G -> paLT N M") (pw #"G -> paLT P M")
				(nz #"G -> ~ N = mz") (p #"G -> paRem (ms P) M N") (dp #"G -> paLT D P")
				(e #"G -> paRem (ms D) M E"))
			#"G -> paLT E N"
			'(ordPredFinish nm nd ne nw e
				(mpbird (Lsyl ordLtCongR (ordSuccExact nm np nn pw p nz)) (ordSuccUp nd dp))))
		(theorem F ordPredAtD
			((G wff) (M class) (u n n2 d d2 set) (nm #"G -> pNat M") (one #"G -> u = ms mz")
				(nz #"G -> ~ n = mz") (sub #"G -> word_subAt M n u n2") (dp #"G -> paLT d n2")
				(add #"G -> word_addAt M d u d2"))
			#"G -> paLT d2 n"
			'(ordPredBelow nm (word_belowNat (Lsyl anlr sub)) (word_belowNat (Lsyl anllr sub))
				(word_belowNat (Lsyl an3l add)) (word_belowNat (Lsyl anlr add)) (Lsyl anr (Lsyl anlr sub))
				(Lsyl anr (Lsyl anllr sub)) nz
				(mpbid
					(Lsyl word_remCongT (mEqTrd (Lsyl Taddeq1 one) (Dadd11 (word_belowNat (Lsyl anllr sub)))))
					(Lsyl anr sub)) dp
				(mpbid
					(Lsyl word_remCongT (mEqTrd (Lsyl Taddeq2 one) (Dadd12 (word_belowNat (Lsyl an3l add)))))
					(Lsyl anr add))))
		(theorem F pub word_predAt ((M class) (u n n2 d d2 set))
			#"pNat M -> u = ms mz -> ~ n = mz -> word_subAt M n u n2 -> paLT d n2 -> word_addAt M d u d2 -> paLT d2 n"
			'(exp @ exp @ exp @ exp @ exp @ ordPredAtD an5l an4lr an3lr anllr anlr anr))))
