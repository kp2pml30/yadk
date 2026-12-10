# Transpiled from R3.2.1/lower/arith.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R3.2.1 lower arith)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R3.2.1 lower defs) F) R3.2.1/lower/defs:))
	(export F)
	(begin
		(define F (unit "R3.2.1/lower/arith.mm1"))
		(import-unit F R3.2.1/lower/defs:F)
		# Index arithmetic for `lw_idx J Q = 5 J + Q`
		(theorem F lw_fiveNat () #"pNat lw_five"
			'(gd1 tu2))
		(theorem F lw_litNat () #"((pNat mz /\ pNat u1) /\ (pNat u2 /\ pNat (Tb1 u1))) /\ pNat u4"
			'(iani (iani (iani pZeroNat tu1) (iani tu2 (gd1 tu1))) tu4))
		(theorem F lw_s0 () #"ms mz = u1"
			'wrW_s0)
		(theorem F lw_s1 () #"ms u1 = u2"
			'wrW_s1)
		(theorem F lw_s2 () #"ms u2 = Tb1 u1"
			'wrW_s2)
		(theorem F lw_s3 () #"ms (Tb1 u1) = u4"
			'wrW_s3)
		(theorem F lw_s4 () #"ms u4 = lw_five"
			'wrW_s4)
		(theorem F lwA_fivePos () #"paLT mz lw_five"
			'(gLt tu4 (Teqtr (Tadd11 tu4) lw_s4)))
		(theorem F lw_ltSucc ((A Q class)) #"pNat A -> pNat Q -> (paLT A (ms Q) <-> paLT A Q \/ A = Q)"
			'(exp @ ibid
				(exp @ Lmpd (sylc ordSuccBound anll anr) @ eord
					(exp @ orrd @ mpbid (sylc pPeano2 an3l anllr) anr)
					(exp @ orld @ ordSuccDown an3l anllr anr))
				(eord (exp @ word_cmpLtStep anll anr)
					(exp @ mpbird (Lsyl word_ltCongL anr) (Lsyl ordLtSuccSelf anlr)))))
		# One step down a successor bound
		(theorem F lwA_step ((Q B C class) (nb #"pNat B") (e #"ms B = C"))
			#"pNat Q -> paLT Q C -> paLT Q B \/ Q = B"
			'(exp @ mpbid (sylc lw_ltSucc anl (La1i nb)) (mpbird (La1i (ordLtCongR e)) anr)))
		(theorem F lw_lt5 ((Q class))
			#"pNat Q -> paLT Q lw_five -> ((Q = mz \/ Q = u1) \/ (Q = u2 \/ Q = Tb1 u1)) \/ Q = u4"
			'(exp @ Lmpd (sylc (lwA_step tu4 lw_s4) anl anr) @ eord
				(exp @ Lmpd (sylc (lwA_step (gd1 tu1) lw_s3) anll anr) @ eord
					(exp @ Lmpd (sylc (lwA_step tu2 lw_s2) an3l anr) @ eord
						(exp @ Lmpd (sylc (lwA_step tu1 lw_s1) an4l anr) @ eord
							(exp @ Lmpd (sylc (lwA_step pZeroNat lw_s0) an5l anr) @ eord
								(exp @ sylc absurd (Lsyl ordZeroLeast an6l) anr)
								(exp @ orld @ orld @ orld anr)) (exp @ orld @ orld @ orrd anr))
						(exp @ orld @ orrd @ orld anr)) (exp @ orld @ orrd @ orrd anr)) (exp @ orrd anr)))
		(theorem F lw_lt3 ((Q class)) #"pNat Q -> paLT Q (Tb1 u1) -> (Q = mz \/ Q = u1) \/ Q = u2"
			'(exp @ Lmpd (sylc (lwA_step tu2 lw_s2) anl anr) @ eord
				(exp @ Lmpd (sylc (lwA_step tu1 lw_s1) anll anr) @ eord
					(exp @ Lmpd (sylc (lwA_step pZeroNat lw_s0) an3l anr) @ eord
						(exp @ sylc absurd (Lsyl ordZeroLeast an4l) anr) (exp @ orld @ orld anr))
					(exp @ orld @ orrd anr)) (exp @ orrd anr)))
		(theorem F lw_idxNat ((J Q class)) #"pNat J -> pNat Q -> pNat (lw_idx J Q)"
			'(exp @ sylc pAddNat (sylc pMulNat anl (La1i lw_fiveNat)) anr))
		(theorem F lwA_syl3
			((a b c d e wff) (h #"b -> c -> d -> e") (h1 #"a -> b") (h2 #"a -> c") (h3 #"a -> d"))
			#"a -> e"
			'(Lmpd h3 (sylc h h1 h2)))
		# Quotient uniqueness (after R1.2.1 leQuotW)
		(theorem F lwA_quoGap
			((G H wff) (R K B D class) (nr #"G -> pNat R") (nk #"G -> pNat K") (nb #"G -> pNat B")
				(nd #"G -> pNat D") (lt #"G -> paLT R K") (e #"G -> R = pAdd (pMul (ms D) K) B"))
			#"G -> H"
			'(word_noUp nr (sylc pAddNat (sylc pMulNat nd nk) nb) lt @ mEqTrd
				(opsSym (Daddass nk (sylc pMulNat nd nk) nb)) @ mEqTrd
				(Lsyl Taddeq1 (mEqTrd (Daddcom nk (sylc pMulNat nd nk)) (opsSym (DmulS1 nd nk)))) (opsSym e)))
		(theorem F lwA_quoLe
			((G wff) (M A B K L class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nk #"G -> pNat K") (la #"G -> paLT A M") (e #"G -> pAdd (pMul K M) A = pAdd (pMul L M) B")
				(le #"G -> word_le K L"))
			#"G -> K = L"
			(mm1-proof
				(let*
					((red
							'(word_canonReduce (anwl nm) (anwl na) (anwl nb) (anwl nk) (Lsyl indNatCv anrl)
								(anwl e) anrr)))
					(fresh
						`(!! opsUse d le
							(mEqTrd (opsSym (Dadd02 (anwl nk)))
								(mEqTrd (Lsyl Taddeq2 (opsSym (Lmpd (Lsyl word_splitNat (Lsyl indNatCv anrl)) (eord (La1i Lid) (!! opsElim c (exp (lwA_quoGap (anwll na) (anwll nm) (anwll nb) (Lsyl indNatCv anrl) (anwll la) (mEqTrd (anwl ,red) (Lsyl Taddeq1 (Lsyl Tmuleq1 anrr)))))))))) anrr)))))))
		(theorem F lwA_quoW
			((G wff) (M A B K L class) (nm #"G -> pNat M") (na #"G -> pNat A") (nb #"G -> pNat B")
				(nk #"G -> pNat K") (nl #"G -> pNat L") (la #"G -> paLT A M") (lb #"G -> paLT B M")
				(e #"G -> pAdd (pMul K M) A = pAdd (pMul L M) B"))
			#"G -> K = L"
			'(Lmpd (sylc word_cmpLe nl nk) @ eorda
				(lwA_quoLe (anwl nm) (anwl na) (anwl nb) (anwl nk) (anwl la) (anwl e) anr)
				(opsSym (lwA_quoLe (anwl nm) (anwl nb) (anwl na) (anwl nl) (anwl lb) (opsSym (anwl e)) anr))))
		(theorem F lwA_injD
			((G wff) (J Q K R class) (nj #"G -> pNat J") (nq #"G -> pNat Q") (nk #"G -> pNat K")
				(nr #"G -> pNat R") (lq #"G -> paLT Q lw_five") (lr #"G -> paLT R lw_five")
				(e #"G -> lw_idx J Q = lw_idx K R"))
			#"G -> J = K /\ Q = R"
			(let* ((jk '(lwA_quoW (La1i lw_fiveNat) nq nr nj nk lq lr e)))
				`(iand ,jk
					(wrLe_cancelD nq nr (sylc pMulNat nj (La1i lw_fiveNat))
						(mEqTrd e (Lsyl Taddeq1 (Lsyl Tmuleq1 (opsSym ,jk))))))))
		(theorem F lw_idxInj ((J Q K R class))
			#"pNat J -> pNat Q -> pNat K -> pNat R -> paLT Q lw_five -> paLT R lw_five -> lw_idx J Q = lw_idx K R -> J = K /\ Q = R"
			'(exp @ exp @ exp @ exp @ exp @ exp @ lwA_injD an6l an5lr an4lr an3lr anllr anlr anr))
		(theorem F lw_idxSucc ((J Q class)) #"pNat J -> pNat Q -> ms (lw_idx J Q) = lw_idx J (ms Q)"
			'(exp @ opsSym @ sylc pAddS (sylc pMulNat anl (La1i lw_fiveNat)) anr))
		(theorem F lw_idxWrap ((J class)) #"pNat J -> ms (lw_idx J u4) = lw_idx (ms J) mz"
			'(mEqTrd (opsSym @ sylc pAddS (sylc pMulNat Lid (La1i lw_fiveNat)) (La1i tu4)) @ mEqTrd
				(La1i (Taddeq2 lw_s4)) @ mEqTrd (opsSym @ DmulS1 Lid (La1i lw_fiveNat))
				(opsSym @ Dadd02 (sylc pMulNat (Lsyl pSuccNat Lid) (La1i lw_fiveNat)))))
		# `5 A + (5 D + R) = 5 B + R` when `A + D = B`
		(theorem F lwA_mulGap
			((G wff) (A B D R class) (na #"G -> pNat A") (nd #"G -> pNat D") (nr #"G -> pNat R")
				(e #"G -> pAdd A D = B"))
			#"G -> pAdd (pMul A lw_five) (pAdd (pMul D lw_five) R) = pAdd (pMul B lw_five) R"
			'(mEqTrd
				(opsSym @ Daddass (sylc pMulNat na (La1i lw_fiveNat)) (sylc pMulNat nd (La1i lw_fiveNat)) nr)
				@ Lsyl Taddeq1 @ mEqTrd (opsSym @ Daddmul na nd (La1i lw_fiveNat)) (Lsyl Tmuleq1 e)))
		(theorem F lwA_ltCancel
			((G wff) (A B C class) (na #"G -> pNat A") (nb #"G -> pNat B") (nc #"G -> pNat C")
				(lt #"G -> paLT (pAdd A B) (pAdd A C)"))
			#"G -> paLT B C"
			(fresh
				'(Lmpd (sylc word_compare nb nc) @ eord
					(exp @ !! opsUse d anr @ word_noUp (anwll (sylc pAddNat na nb)) (Lsyl indNatCv anrl)
						(anwll lt) @ mEqTrd (Daddass (anwll na) (anwll nc) (Lsyl indNatCv anrl))
						(Lsyl Taddeq2 anrr)) idd)))
		(theorem F lwA_lenNat ((L class)) #"pNat (lw_len L)"
			(fresh 'pTheNat))
		(theorem F lwA_lt35 () #"paLT (Tb1 u1) lw_five"
			'(gLt tu1 (Teqtr (Taddeq1 lw_s3) wrW_a41)))
		# `5 J + Q < 5 K + R` with `R < 5` forces `J <= K`
		(theorem F lwA_quoLt
			((G wff) (J Q K R class) (nj #"G -> pNat J") (nq #"G -> pNat Q") (nk #"G -> pNat K")
				(nr #"G -> pNat R") (lr #"G -> paLT R lw_five") (lt #"G -> paLT (lw_idx J Q) (lw_idx K R)"))
			#"G -> paLT J (ms K)"
			(mm1-proof
				(let* ((nA '(sylc pAddNat (sylc pMulNat nj (La1i lw_fiveNat)) nq)))
					(fresh
						`(Lmpd (sylc word_compare nj (Lsyl pSuccNat nk))
							(eord
								(exp (!! opsUse d anr (sylc absurd (Lsyl ordIrrefl (anwll ,nA)) (lwA_syl3 wrW_ltLe (anwll ,nA) (lwA_syl3 ordTrans (anwll ,nA) (anwll lt) (mpbird (Lsyl ordLtCongR (DmulS1 (anwll nk) (La1i lw_fiveNat))) (lwA_syl3 wrW_ltAddL (anwll nr) (sylc pMulNat (anwll nk) (La1i lw_fiveNat)) (anwll lr)))) (word_leI (sylc pAddNat (sylc pMulNat (Lsyl indNatCv anrl) (La1i lw_fiveNat)) (anwll nq)) (lwA_mulGap (Lsyl pSuccNat (anwll nk)) (Lsyl indNatCv anrl) (anwll nq) anrr))))))
								idd))))))
		(theorem F lwA_segOf
			((G wff) (L J Q class) (nj #"G -> pNat J") (nq #"G -> pNat Q") (lq #"G -> paLT Q lw_five")
				(lt #"G -> paLT (lw_idx J Q) (lw_N L)"))
			#"G -> lw_seg L J Q"
			'(Lmpd
				(mpbid (sylc lw_ltSucc nj (La1i lwA_lenNat))
					(lwA_quoLt nj nq (La1i lwA_lenNat) (La1i (gd1 tu1)) (La1i lwA_lt35) lt)) @ eord
				(exp @ orld @ iand (iand (anwl nj) anr) (iand (anwl nq) (anwl lq)))
				(exp @ orrd @ iand anr @ iand (anwl nq) @ lwA_ltCancel
					(sylc pMulNat (anwl nj) (La1i lw_fiveNat)) (anwl nq) (La1i (gd1 tu1)) @ mpbird
					(Lsyl ordLtCongR @ Lsyl Taddeq1 @ Lsyl Tmuleq1 anr) (anwl lt))))
		(theorem F lw_idxSplit ((L I class) (bound j q set))
			#"pNat I -> paLT I (lw_N L) -> E. j E. q (I = lw_idx j q /\ lw_seg L j q)"
			'(exp @ Lsyl excom @ Lmpd (Lsyl (ax_mp lwA_fivePos @ ax_mp lw_fiveNat (!! word_remTotal q)) anl) @
				!! eximd q @ exp @ Lmpd (Lsyl anrr anr) @ !! eximd j @ exp @ iand (opsSym anrr) @ lwA_segOf
				(Lsyl indNatCv anrl) (Lsyl indNatCv (Lsyl anl anlr)) (Lsyl anrl anlr)
				(mpbird (Lsyl word_ltCongL anrr) (Lsyl anr anll))))
		(theorem F lw_segBound ((L J Q class))
			#"lw_seg L J Q -> pNat (lw_idx J Q) /\ paLT (lw_idx J Q) (lw_N L)"
			(mm1-proof
				(let* ((nA '(sylc pAddNat (sylc pMulNat anll (La1i lw_fiveNat)) anrl)))
					(fresh
						`(eori
							(!! opsUse d anlr
								(iand (anwl (sylc lw_idxNat anll anrl)) (lwA_syl3 wrW_ltLe (anwl ,nA) (anwl (mpbird (Lsyl ordLtCongR (DmulS1 anll (La1i lw_fiveNat))) (lwA_syl3 wrW_ltAddL anrl (sylc pMulNat anll (La1i lw_fiveNat)) anrr))) (word_leI (sylc pAddNat (sylc pMulNat (Lsyl indNatCv anrl) (La1i lw_fiveNat)) (La1i (gd1 tu1))) (lwA_mulGap (Lsyl pSuccNat (anwl anll)) (Lsyl indNatCv anrl) (La1i (gd1 tu1)) anrr)))))
							(iand (sylc lw_idxNat (mpbird (Lsyl bNatCong anl) (La1i lwA_lenNat)) anrl)
								(mpbird (Lsyl word_ltCongL (Lsyl Taddeq1 (Lsyl Tmuleq1 anl))) (lwA_syl3 wrW_ltAddL anrl (sylc pMulNat (La1i lwA_lenNat) (La1i lw_fiveNat)) anrr))))))))))
