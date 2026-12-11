# Transpiled once from R3.1.1/fe/runKit.mm1 at 2b1af38; this is the source
(define-library (R3.1.1 fe runKit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.1 fe kit) F) R3.1.1/fe/kit:)
		(only (R3.1.1 stage R2.2-zf.1b example states) ws-natp)
		(only (R3.1.1 stage R2.3.2b yair sumDen) codePf mp2 mp3 nS nth pS pth)
		(only (R3.2.2 stage R2.3.2b yair irSem) sem-app sem-unfold)
		(only (R3.2.2 stage R2.3.2b yair sumValid) sv-deref))
	(export F fer-rr fer-P fer-g fer-feq fer-qeq fer-q2 fer-exitEq fer-wExit fer-tab fer-ul fer-mem fer-any fer-hasmv fer-h fer-exps fer-lift fer-depth fer-stop fer-isdef fer-whnf fer-find fer-entry fer-set fer-pop fer-user fer-sts fer-pool fer-nst fer-st fer-mkpool fer-exv fer-step fer-cnt fer-max fer-loop fer-by)
	(begin
		(define F (unit "R3.1.1/fe/runKit"))
		(import-unit F R3.1.1/fe/kit:F)
		# States of a block run given by class literals: code phase (body `B`, environment `G`, world `w`) and argument
		# phase (also the argument list `Q`, last first, ending in the world). The code phase ignores its argument list
		(def F fer_c ((B G class) (w s set) (dummy b g p q set)) wff
			#"E. p E. b E. g E. q (ir_state p b g w q s /\ zEmpty p /\ b = B /\ g = G)")
		(def F fer_a ((B G Q class) (w s set) (dummy b g p q set)) wff
			#"E. p E. b E. g E. q (ir_state p b g w q s /\ yT1 p /\ b = B /\ g = G /\ q = Q)")
		# Word facts at naturals below 2^64 in `word_V`
		(theorem F fer_finOf ((x set)) #"pNat x -> finiteNat x"
			(fresh '(!! eex n @ mpbid (Lsyl opsFiniteEq (sylib mSetEq anr)) anl)))
		(theorem F fer_finEq ((A class) (x set)) #"x = A -> (finiteNat x <-> pNat A)"
			'(ibid (exp @ mpbid (Lsyl bNatCong anl) (Lsyl indNatCv anr))
				(exp @ Lsyl fer_finOf (mpbird (Lsyl bNatCong anl) anr))))
		(theorem F fer_belowEq ((M A class) (x set)) #"x = A -> (word_below M x <-> pNat A /\ paLT A M)"
			'(aneqd fer_finEq word_ltCongL))
		(theorem F fer_below ((G wff) (A class) (x set) (h #"G -> x = A") (w #"G -> ws_w64 A"))
			#"G -> word_below word_mod64 x"
			'(mpbird (Lsyl fer_belowEq h) w))
		(theorem F fer_remC ((G wff) (C class) (w #"G -> ws_w64 C")) #"G -> paRem C word_mod64 C"
			'(Lmpd (Lsyl anr w) @ sylc word_remSmall (La1i word_mod64Nat) (Lsyl anl w)))
		(theorem F fer_twoEq () #"c2 = word_mod1"
			(fresh '(Teqtr (Tsuceq (Teqcom Tb10)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))
		# Cancel a common summand `B` under multiples of `M`
		(theorem F fer_cancel
			((G wff) (M B C X K L class) (nm #"G -> pNat M") (nb #"G -> pNat B") (nc #"G -> pNat C")
				(nx #"G -> pNat X") (nk #"G -> pNat K") (nl #"G -> pNat L")
				(e #"G -> pAdd (pMul K M) (pAdd B C) = pAdd (pMul L M) (pAdd B X)"))
			#"G -> pAdd (pMul K M) C = pAdd (pMul L M) X"
			'(Lmpd
				(mEqTrd (opsSym (Daddlass (sylc pMulNat nk nm) nb nc))
					(mEqTrd e (Daddlass (sylc pMulNat nl nm) nb nx))) @ Lmpd nb @ sylc word_cancel
				(sylc pAddNat (sylc pMulNat nk nm) nc) (sylc pAddNat (sylc pMulNat nl nm) nx)))
		(theorem F fer_addD
			((G wff) (A B C class) (a b x set) (ha #"G -> a = A") (hb #"G -> b = B") (wa #"G -> ws_w64 A")
				(wb #"G -> ws_w64 B") (e #"G -> pAdd A B = C") (wc #"G -> ws_w64 C"))
			#"G -> (word_addAt word_mod64 a b x <-> x = C)"
			'(ibida
				(Lmpd (anwl (fer_remC wc)) @ Lmpd
					(mpbid (Lsyl word_remCongT (anwl (mEqTrd (Lsyl Taddeq1 ha) (mEqTrd (Lsyl Taddeq2 hb) e))))
						(Lsyl anr anr)) @ Lmpd (anwl (Lsyl anl wc)) @ Lmpd (word_belowNat (Lsyl anlr anr)) @
					Lmpd (La1i word_mod64Nat) (La1i word_remUnique))
				(iand
					(iand (iand (anwl (fer_below ha wa)) (anwl (fer_below hb wb))) (fer_below anr (anwl wc)))
					@ mpbird (Lsyl word_remCongR anr) @ mpbird
					(Lsyl word_remCongT (anwl (mEqTrd (Lsyl Taddeq1 ha) (mEqTrd (Lsyl Taddeq2 hb) e))))
					(anwl (fer_remC wc)))))
		(theorem F fer_sumSub
			((G wff) (A B C class) (a b set) (ha #"G -> a = A") (hb #"G -> b = B") (wb #"G -> ws_w64 B")
				(wc #"G -> ws_w64 C") (e #"G -> pAdd C B = A"))
			#"G -> pAdd b C = a"
			'(mEqTrd (Lsyl Taddeq1 hb) @ mEqTrd (Daddcom (Lsyl anl wb) (Lsyl anl wc)) @ mEqTrd e (opsSym ha)))
		(theorem F fer_subD
			((G wff) (A B C class) (a b x set) (ha #"G -> a = A") (hb #"G -> b = B") (wa #"G -> ws_w64 A")
				(wb #"G -> ws_w64 B") (wc #"G -> ws_w64 C") (e #"G -> pAdd C B = A"))
			#"G -> (word_subAt word_mod64 a b x <-> x = C)"
			(fresh
				'(ibida
					(!! word_modElim k l
						(word_modRem (La1i word_mod64Nat)
							(sylc pAddNat (word_belowNat (Lsyl an3l anr)) (word_belowNat (Lsyl anllr anr)))
							(Lsyl anr anr)) @ opsSym @ word_canonW (La1i word_mod64Nat) (anwll (Lsyl anl wc))
						(anwl (word_belowNat (Lsyl anllr anr))) (Lsyl indNatCv (Lsyl anll anr))
						(Lsyl indNatCv (Lsyl anlr anr)) (anwll (Lsyl anr wc))
						(anwl (Lsyl anr (Lsyl anllr anr))) @ fer_cancel (La1i word_mod64Nat)
						(anwl (word_belowNat (Lsyl an3l anr))) (anwll (Lsyl anl wc))
						(anwl (word_belowNat (Lsyl anllr anr))) (Lsyl indNatCv (Lsyl anll anr))
						(Lsyl indNatCv (Lsyl anlr anr)) @ mEqTrd
						(Lsyl Taddeq2 (anwll (fer_sumSub ha hb wb wc e))) anrr)
					(iand
						(iand (iand (anwl (fer_below hb wb)) (fer_below anr (anwl wc)))
							(anwl (fer_below ha wa))) @ mpbird (Lsyl word_remCongR (anwl ha)) @ mpbird
						(Lsyl word_remCongT
							(mEqTrd (Lsyl Taddeq2 anr) (anwl (mEqTrd (fer_sumSub ha hb wb wc e) ha))))
						(anwl (fer_remC wa))))))
		(theorem F fer_w64Set ((A class)) #"ws_w64 A -> ir_isSet A"
			(fresh '(Lsyl (!! eximi a anr) anl)))
		(theorem F fer_w64W ((A class) (x set)) #"x = A -> (wW word_V c64 x <-> ws_w64 A)"
			'(bitrd (La1i word_W64) fer_belowEq))
		(theorem F fer_num64 ((L class) (x set)) #"ws_w64 L -> (wNum word_V c64 L x <-> x = L)"
			'(bitrd (La1i word_Num64) (ibid (La1i anr) (exp @ iand (fer_below anr anl) anr))))
		(theorem F fer_num1z ((x set)) #"wNum word_V c1 cz x <-> x = cz"
			(fresh
				'(ibii (sylbi word_Num1 anr)
					(sylibr word_Num1 (iand (mpbird fer_belowEq (La1i (iani word_tag0Nat word_bound0w1))) Lid)))))
		(theorem F fer_num1u ((x set)) #"wNum word_V c1 c1 x <-> x = c1"
			(fresh
				'(ibii (sylbi word_Num1 anr)
					(sylibr word_Num1 (iand (mpbird fer_belowEq (La1i (iani word_tag1Nat word_bound1w1))) Lid)))))
		(theorem F fer_w1z ((x set)) #"x = cz -> wW word_V c1 x"
			(fresh '(sylibr word_W1 (mpbird fer_belowEq (La1i (iani word_tag0Nat word_bound0w1))))))
		(theorem F fer_w1u ((x set)) #"x = c1 -> wW word_V c1 x"
			(fresh '(sylibr word_W1 (mpbird fer_belowEq (La1i (iani word_tag1Nat word_bound1w1))))))
		(theorem F fer_ne10 () #"~ c1 = cz"
			'(mt Teqcom word_width0Ne1))
		(theorem F fer_w64z () #"ws_w64 cz"
			(fresh '(iani word_tag0Nat word_m64Positive)))
		(theorem F fer_w64u () #"ws_w64 c1"
			(fresh '(iani word_tag1Nat word_bound1w64)))
		(theorem F fer_w64two () #"ws_w64 c2"
			'(iani word_tag2Nat
				(mpbir (word_ltCongL fer_twoEq) (ordTrans word_mod1Nat word_bound2w8 word_bound256w64))))
		(theorem F fer_add64 ((A B C class) (a b x set))
			#"a = A -> b = B -> ws_w64 A -> ws_w64 B -> pAdd A B = C -> ws_w64 C -> (wAdd word_V c64 a b x <-> x = C)"
			'(exp @ exp @ exp @ exp @ exp @ bitrd (La1i word_Add64) (fer_addD an5l an4lr an3lr anllr anlr anr)))
		(theorem F fer_sub64 ((A B C class) (a b x set))
			#"a = A -> b = B -> ws_w64 A -> ws_w64 B -> ws_w64 C -> pAdd C B = A -> (wSub word_V c64 a b x <-> x = C)"
			'(exp @ exp @ exp @ exp @ exp @ bitrd (La1i word_Sub64) (fer_subD an5l an4lr an3lr anllr anlr anr)))
		# `eff` analog of `den_rCode`
		(theorem F fer_effEq ((f a k set) (F A K class))
			#"f = F -> a = A -> k = K -> ir_eff f a k = ir_eff F A K"
			'(exp @ exp @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq anll @ sylc ir_pairEq anlr anr))
		(theorem F fer_kEffEq ((f a k set) (F A K class))
			#"f = F -> a = A -> k = K -> ir_pair a (ir_kEff f k) = ir_pair A (ir_kEff F K)"
			'(exp @ exp @ sylc ir_pairEq anlr @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq anll anr))
		(theorem F fer_rCodeE
			((bound y c m n d set) (V P F A K class) (G R wff) (p b g w q s o set) (hF #"ir_isSet F")
				(hA #"ir_isSet A") (hK #"ir_isSet K")
				(h
					#"G /\ zEmpty n /\ zOp w n m -> yT1 y -> c = ir_pair A (ir_kEff F K) -> ir_state y c g w m d -> (ir_out V P d o <-> R)"))
			#"G -> zEmpty p -> b = ir_eff F A K -> ir_state p b g w q s -> (ir_out V P s o <-> R)"
			(fresh
				(codePf 'fer_effEq 'fer_kEffEq 'ir_stepEff 'ir_termEff
					(pS 'ir_setIsSet (pS (nS 1) (pS 'ir_setIsSet 'ir_setIsSet))))))
		# Code phase to argument phase: `op`, `eff`, `jump`
		(theorem F fer_wOp
			((bound t set) (V P F A K G class) (H R wff) (w s o set) (hF #"H -> ir_isSet F")
				(hA #"H -> ir_isSet A") (hK #"H -> ir_isSet K")
				(h #"H -> fer_a (ir_pair A (ir_kOp F K)) G (ir_l1 w) w t -> (ir_out V P t o <-> R)"))
			#"H -> fer_c (ir_op F A K) G w s -> (ir_out V P s o <-> R)"
			(fresh
				'(exp @ !! ir_use f (Lsyl hF anl) @ !! ir_use a (Lsyl hA (Lsyl anl anl)) @ !! ir_use k
					(Lsyl hK (Lsyl anl (Lsyl anl anl))) @ Lmpd (Lsyl anr an3l) @ Lcom12 @ !! eex p @ !! eex b
					@ !! eex g @ !! eex q @ Lcom12 @ exp @ Lmpd (Lsyl an3l anr) @ Lmpd
					(sylc den_eqR (Lsyl anlr anr)
						(Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anlr anl) @ Lsyl den_opEq (Lsyl anllr anl))) @ Lmpd
					(Lsyl anllr anr) @ den_rCode ir_setIsSet ir_setIsSet ir_setIsSet @ exp @ exp @ exp @ Lmpd
					(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
						(iand
							(iand (iand anr anllr)
								(sylc ir_eqtr anlr @ Lsyl (Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anlr anl) @ Lsyl den_kOpEq (Lsyl anllr anl)) (Lsyl anll an3l)))
							(Lsyl (Lsyl anr anr) (Lsyl anll an3l)))
						(sylc den_l1 (Lsyl anlr an3l) (Lsyl anr an3l))) @ Lsyl h
					(Lsyl (Lsyl anl an4l) (Lsyl anll an3l)))))
		(theorem F fer_wEff
			((bound t set) (V P F A K G class) (H R wff) (w s o set) (hF #"H -> ir_isSet F")
				(hA #"H -> ir_isSet A") (hK #"H -> ir_isSet K")
				(h #"H -> fer_a (ir_pair A (ir_kEff F K)) G (ir_l1 w) w t -> (ir_out V P t o <-> R)"))
			#"H -> fer_c (ir_eff F A K) G w s -> (ir_out V P s o <-> R)"
			(fresh
				'(exp @ !! ir_use f (Lsyl hF anl) @ !! ir_use a (Lsyl hA (Lsyl anl anl)) @ !! ir_use k
					(Lsyl hK (Lsyl anl (Lsyl anl anl))) @ Lmpd (Lsyl anr an3l) @ Lcom12 @ !! eex p @ !! eex b
					@ !! eex g @ !! eex q @ Lcom12 @ exp @ Lmpd (Lsyl an3l anr) @ Lmpd
					(sylc den_eqR (Lsyl anlr anr)
						(Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anlr anl) @ Lsyl fer_effEq (Lsyl anllr anl))) @ Lmpd
					(Lsyl anllr anr) @ fer_rCodeE ir_setIsSet ir_setIsSet ir_setIsSet @ exp @ exp @ exp @ Lmpd
					(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
						(iand
							(iand (iand anr anllr)
								(sylc ir_eqtr anlr @ Lsyl (Lmpd (Lsyl anr anl) @ Lmpd (Lsyl anlr anl) @ Lsyl fer_kEffEq (Lsyl anllr anl)) (Lsyl anll an3l)))
							(Lsyl (Lsyl anr anr) (Lsyl anll an3l)))
						(sylc den_l1 (Lsyl anlr an3l) (Lsyl anr an3l))) @ Lsyl h
					(Lsyl (Lsyl anl an4l) (Lsyl anll an3l)))))
		(theorem F fer_wJmp
			((bound t set) (V P I A G class) (H R wff) (w s o set) (hI #"H -> ir_isSet I")
				(hA #"H -> ir_isSet A")
				(h #"H -> fer_a (ir_pair A (ir_kJmp I)) G (ir_l1 w) w t -> (ir_out V P t o <-> R)"))
			#"H -> fer_c (ir_jmp I A) G w s -> (ir_out V P s o <-> R)"
			(fresh
				'(exp @ !! ir_use i (Lsyl hI anl) @ !! ir_use a (Lsyl hA (Lsyl anl anl)) @ Lmpd
					(Lsyl anr anll) @ Lcom12 @ !! eex p @ !! eex b @ !! eex g @ !! eex q @ Lcom12 @ exp @ Lmpd
					(Lsyl an3l anr) @ Lmpd
					(sylc den_eqR (Lsyl anlr anr) (Lmpd (Lsyl anr anl) @ Lsyl den_jmpEq (Lsyl anlr anl))) @
					Lmpd (Lsyl anllr anr) @ den_rJmp ir_setIsSet ir_setIsSet @ exp @ exp @ exp @ Lmpd
					(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
						(iand
							(iand (iand anr anllr)
								(sylc ir_eqtr anlr @ Lsyl (Lmpd (Lsyl anr anl) @ Lsyl den_kJmpEq (Lsyl anlr anl)) (Lsyl anll an3l)))
							(Lsyl (Lsyl anr anr) (Lsyl anll an3l)))
						(sylc den_l1 (Lsyl anlr an3l) (Lsyl anr an3l))) @ Lsyl h
					(Lsyl (Lsyl anl an3l) (Lsyl anll an3l)))))
		# An argument: look it up in the environment literal and push it onto the argument list
		(theorem F fer_lkUse ((bound g i x set) (G I X class) (v set))
			#"sv_lk G I X -> g = G -> v = X -> (i = I -> (ir_look g i x <-> x =s v))"
			'(exp @ exp @ exp @ bitrd
				(Lmpd anr @ Lmpd (Lsyl anlr anl) @ Lsyl eal @ Lsyl eal @ Lsyl eal (Lsyl anll anl))
				(bitrd (Lsyl ir_eqeq2 (Lsyl ir_eqcom (Lsyl anr anl))) (La1i mSetEq))))
		(theorem F fer_wArg
			((bound t set) (V P I A K G Q X class) (H R wff) (w s o set) (hI #"H -> ir_isSet I")
				(hA #"H -> ir_isSet A") (hK #"H -> ir_isSet K") (hX #"H -> ir_isSet X")
				(hl #"H -> sv_lk G I X")
				(h #"H -> fer_a (ir_pair A K) G (ir_pair X Q) w t -> (ir_out V P t o <-> R)"))
			#"H -> fer_a (ir_pair (ir_pair I A) K) G Q w s -> (ir_out V P s o <-> R)"
			(fresh
				'(exp @ !! ir_use i (Lsyl hI anl) @ !! ir_use a (Lsyl hA (Lsyl anl anl)) @ !! ir_use k
					(Lsyl hK (Lsyl anl (Lsyl anl anl))) @ !! ir_use v (Lsyl hX (Lsyl anl an3l)) @ Lmpd
					(Lsyl anr an4l) @ Lcom12 @ !! eex p @ !! eex b @ !! eex g @ !! eex q @ Lcom12 @ exp @ Lmpd
					(Lsyl an4l anr) @ Lmpd
					(sylc den_eqR (Lsyl anllr anr)
						(Lmpd (Lsyl anlr anl) @ Lmpd (Lsyl anllr anl) @ Lsyl den_argEq (Lsyl an3lr anl))) @
					Lmpd (Lsyl an3lr anr) @ den_rArg ir_setIsSet ir_setIsSet ir_setIsSet
					(exp @ Lmpd (sylc ir_eqtr anr (Lsyl an3lr (Lsyl anl anl))) @ Lmpd
						(Lsyl anr (Lsyl anl anl)) @ Lmpd (Lsyl anlr (Lsyl anr anl)) @ Lsyl fer_lkUse
						(Lsyl hl (Lsyl anl (Lsyl an4l anll)))) @ exp @ exp @ exp @ Lmpd
					(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
						(iand
							(iand (iand anr anllr)
								(sylc ir_eqtr anlr @ Lsyl (sylc ir_pairEq anllr anlr) (Lsyl anl (Lsyl anl an3l))))
							(Lsyl (Lsyl anlr anr) (Lsyl anl an3l)))
						(sylc ir_eqtr (Lsyl (bi1i ir_pairOp) (Lsyl anr an3l))
							(sylc ir_pairEq (Lsyl (Lsyl anr anl) (Lsyl anl an3l))
								(Lsyl (Lsyl anr anr) (Lsyl anl an3l))))) @ Lsyl h
					(Lsyl anl @ Lsyl an5l @ Lsyl anl an3l))))
		# The evaluated operation: `F` on `Q` is defined and has exactly the result `X`
		(def F fer_op ((V P F Q X class) (dummy f q x set)) wff
			#"A. f A. q (f = F -> q = Q -> ir_opG V f q /\ A. x (ir_opR V f q x /\ ir_gate V P f x <-> x = X))")
		(theorem F fer_wKOp
			((bound t set) (V P F K G Q X class) (H R wff) (w s o set) (hF #"H -> ir_isSet F")
				(hK #"H -> ir_isSet K") (hX #"H -> ir_isSet X") (hs #"H -> fer_op V P F Q X")
				(h #"H -> fer_c K (ir_pair X G) w t -> (ir_out V P t o <-> R)"))
			#"H -> fer_a (ir_pair cz (ir_kOp F K)) G Q w s -> (ir_out V P s o <-> R)"
			(fresh
				'(exp @ !! ir_use f (Lsyl hF anl) @ !! ir_use k (Lsyl hK (Lsyl anl anl)) @ !! ir_use v
					(Lsyl hX (Lsyl anl anll)) @ Lmpd (Lsyl anr an3l) @ Lcom12 @ !! eex p @ !! eex b @ !! eex g
					@ !! eex q @ Lcom12 @ exp @ bitrd
					(Lmpd (Lsyl an4l anr) @ Lmpd
						(sylc den_eqR (Lsyl anllr anr)
							(Lmpd (Lsyl anlr anl) @ Lsyl den_kopEq (Lsyl anllr anl))) @ Lmpd (Lsyl an3lr anr)
						@ den_rKop ir_setIsSet ir_setIsSet
						(exp @ bithd
							(Lsyl anl @ Lmpd (Lsyl anr (Lsyl anr anl)) @ Lmpd
								(sylc ir_eqtr anr (Lsyl (Lsyl anllr anl) anl)) @ Lsyl eal @ Lsyl eal @ Lsyl hs
								@ Lsyl anl @ Lsyl an4l anl) (La1i tru))
						(exp @ bitrd
							(Lsyl eal @ Lsyl anr @ Lmpd (Lsyl anr (Lsyl anr anl)) @ Lmpd
								(sylc ir_eqtr anr (Lsyl (Lsyl anllr anl) anl)) @ Lsyl eal @ Lsyl eal @ Lsyl hs
								@ Lsyl anl @ Lsyl an4l anl)
							(bitrd (Lsyl ir_eqeq2 @ Lsyl ir_eqcom @ Lsyl (Lsyl anr anl) anl) (La1i mSetEq)))
						Lid @ exp @ exp @ exp @ Lmpd
						(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
							(iand (iand anr anllr) (sylc ir_eqtr anlr (Lsyl (Lsyl anlr anl) (Lsyl anll an3l))))
							(sylc ir_eqtr (Lsyl (bi1i ir_pairOp) (Lsyl anr an3l)) @ sylc ir_pairEq
								(sylc ir_eqtr (Lsyl (bi2i mSetEq) (Lsyl anlr an3l)) (Lsyl (Lsyl anr anl) (Lsyl anll an3l)))
								(Lsyl (Lsyl anlr anr) (Lsyl anll an3l)))) @ Lsyl h
						(Lsyl anl @ Lsyl an4l @ Lsyl anll an3l)) (La1i den_resEq))))
		# The jump: the outcome enters the configuration of the target and the argument list
		(theorem F fer_wKJmp
			((V P I G Q X class) (H wff) (w s o set) (hI #"H -> ir_isSet I") (hX #"H -> ir_isSet X")
				(hl #"H -> sv_lk G I X"))
			#"H -> fer_a (ir_pair cz (ir_kJmp I)) G Q w s -> (ir_out V P s o <-> fe_go o (ir_pair X Q))"
			(fresh
				'(exp @ !! ir_use i (Lsyl hI anl) @ !! ir_use v (Lsyl hX (Lsyl anl anl)) @ Lmpd
					(Lsyl anr anll) @ Lcom12 @ !! eex p @ !! eex b @ !! eex g @ !! eex q @ Lcom12 @ exp @
					bitrd
					(Lmpd (Lsyl an4l anr) @ Lmpd
						(sylc den_eqR (Lsyl anllr anr) (Lsyl den_kJmpEq2 (Lsyl anlr anl))) @ Lmpd
						(Lsyl an3lr anr) @ den_rKJmp ir_setIsSet
						(exp @ Lmpd (sylc ir_eqtr anr (Lsyl (Lsyl anlr anl) anl)) @ Lmpd
							(Lsyl (Lsyl anr anl) anl) @ Lmpd (Lsyl (Lsyl anlr anr) anl) @ Lsyl fer_lkUse @
							Lsyl hl @ Lsyl anl @ Lsyl anll @ Lsyl anl anl))
					(exeqd @ aneq1d @ bitrd (La1i ir_pairOp) @ Lsyl ir_eqeq2 @ sylc ir_pairEq (Lsyl anr anl)
						(Lsyl anr anr)))))
		# A branch on a literal bit
		(theorem F fer_stFun ((p b g w q s s2 set))
			#"ir_state p b g w q s -> ir_state p b g w q s2 -> s =s s2"
			(fresh
				'(!! eex x @ !! eex y @ !! eex z @ Lcom12 @ !! eex x2 @ !! eex y2 @ !! eex z2 @ Lcom12 @ exp @
					!! ir_use e (Lsyl (!! iex e) @ sylc opUnique (Lsyl an3l anl) (Lsyl an3l anr)) @ !! ir_use
					e2
					(Lsyl (!! iex e2) @ sylc opUnique (Lsyl anllr (Lsyl anl anl))
						(mpbird (Lsyl opCongB anr) (Lsyl anllr (Lsyl anr anl)))) @ !! ir_use e3
					(Lsyl (!! iex e3) @ sylc opUnique (Lsyl anlr (Lsyl anl anll))
						(mpbird (Lsyl opCongB anr) (Lsyl anlr (Lsyl anr anll)))) @ sylc opUnique
					(Lsyl anr (Lsyl anl an3l)) (mpbird (Lsyl opCongB anr) (Lsyl anr (Lsyl anr an3l))))))
		(theorem F fer_outCong ((V P class) (s s2 o set)) #"s =s s2 -> (ir_out V P s o <-> ir_out V P s2 o)"
			(fresh '(exeqd @ aneq1d reachCongL)))
		(theorem F fer_stPick ((bound e set) (V P class) (p b g w q d o set))
			#"ir_state p b g w q d -> (E. e (ir_state p b g w q e /\ ir_out V P e o) <-> ir_out V P d o)"
			'(ibid (Lcom12 @ eex @ Lcom12 @ exp @ mpbird (Lsyl fer_outCong @ sylc fer_stFun anl anrl) anrr)
				(exp @ put @ exp @ iand (mpbird (Lsyl sem_stCs anl) (Lsyl anl anr))
					(mpbird (Lsyl fer_outCong anl) (Lsyl anr anr)))))
		(theorem F fer_brT ((V class) (o u set) (K1 K2 wff))
			#"wNum V c1 c1 u -> ~ wNum V c1 cz u -> (yBr V o u K1 K2 <-> K1)"
			'(exp @ bitrd (sem_orF @ sem_nanl @ sem_nanl @ Lsyl notnot1 anl) @ bitrd (sem_orF @ sem_nanl anr)
				(sem_anTl anl)))
		(theorem F fer_brF ((V class) (o u set) (K1 K2 wff))
			#"wNum V c1 cz u -> ~ wNum V c1 c1 u -> (yBr V o u K1 K2 <-> K2)"
			'(exp @ bitrd (sem_orF @ sem_nanl @ sem_nanr @ Lsyl notnot1 anl) @ bitrd (sem_orFl @ sem_nanl anr)
				(sem_anTl anl)))
		# The branch value `X` is the bit 1, or the bit 0
		(def F fer_bt ((V X class) (dummy v set)) wff #"A. v (v = X -> wNum V c1 c1 v /\ ~ wNum V c1 cz v)")
		(def F fer_bf ((V X class) (dummy v set)) wff #"A. v (v = X -> wNum V c1 cz v /\ ~ wNum V c1 c1 v)")
		(theorem F fer_wBrT
			((bound t set) (V P I K1 K2 G X class) (H R wff) (w s o set) (hI #"H -> ir_isSet I")
				(hK1 #"H -> ir_isSet K1") (hK2 #"H -> ir_isSet K2") (hX #"H -> ir_isSet X")
				(hl #"H -> sv_lk G I X") (hv #"H -> fer_bt V X")
				(h #"H -> fer_c K1 G w t -> (ir_out V P t o <-> R)"))
			#"H -> fer_c (ir_br I K1 K2) G w s -> (ir_out V P s o <-> R)"
			(fresh
				'(exp @ !! ir_use i (Lsyl hI anl) @ !! ir_use k1 (Lsyl hK1 (Lsyl anl anl)) @ !! ir_use k2
					(Lsyl hK2 (Lsyl anl anll)) @ !! ir_use v (Lsyl hX (Lsyl anl an3l)) @ Lmpd (Lsyl anr an4l)
					@ Lcom12 @ !! eex p @ !! eex b @ !! eex g @ !! eex q @ Lcom12 @ exp @ bitrd
					(Lmpd (Lsyl an3l anr) @ Lmpd
						(sylc den_eqR (Lsyl anlr anr)
							(Lmpd (Lsyl anlr anl) @ Lmpd (Lsyl anllr anl) @ Lsyl den_brEq (Lsyl an3lr anl))) @
						Lmpd (Lsyl anllr anr) @ den_rBr ir_setIsSet ir_setIsSet ir_setIsSet
						(exp @ Lmpd (sylc ir_eqtr anr (Lsyl (Lsyl an3lr anl) anl)) @ Lmpd
							(Lsyl (Lsyl anr anl) anl) @ Lmpd (Lsyl (Lsyl anr anr) anl) @ Lsyl fer_lkUse @ Lsyl
							hl @ Lsyl anl @ Lsyl an4l @ Lsyl anl anl)
						(exp @ exp @ exp @ Lmpd
							(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
								(iand (iand anr anllr) (sylc ir_eqtr anlr (Lsyl (Lsyl anllr anl) an3l)))
								(Lsyl (Lsyl anr anr) an3l)) @ Lsyl h (Lsyl anl @ Lsyl an5l an3l))
						(exp @ exp @ exp @ bicomd @ Lsyl fer_stPick @ mpbid
							(Lsyl sem_stCb @ Lsyl (bi1i mSetEq) anlr) anr))
					(Lmpd (Lsyl anr @ Lmpd (Lsyl anr anl) @ Lsyl eal @ Lsyl hv @ Lsyl anl an5l) @ Lmpd
						(Lsyl anl @ Lmpd (Lsyl anr anl) @ Lsyl eal @ Lsyl hv @ Lsyl anl an5l) @ La1i fer_brT))))
		(theorem F fer_wBrF
			((bound t set) (V P I K1 K2 G X class) (H R wff) (w s o set) (hI #"H -> ir_isSet I")
				(hK1 #"H -> ir_isSet K1") (hK2 #"H -> ir_isSet K2") (hX #"H -> ir_isSet X")
				(hl #"H -> sv_lk G I X") (hv #"H -> fer_bf V X")
				(h #"H -> fer_c K2 G w t -> (ir_out V P t o <-> R)"))
			#"H -> fer_c (ir_br I K1 K2) G w s -> (ir_out V P s o <-> R)"
			(fresh
				'(exp @ !! ir_use i (Lsyl hI anl) @ !! ir_use k1 (Lsyl hK1 (Lsyl anl anl)) @ !! ir_use k2
					(Lsyl hK2 (Lsyl anl anll)) @ !! ir_use v (Lsyl hX (Lsyl anl an3l)) @ Lmpd (Lsyl anr an4l)
					@ Lcom12 @ !! eex p @ !! eex b @ !! eex g @ !! eex q @ Lcom12 @ exp @ bitrd
					(Lmpd (Lsyl an3l anr) @ Lmpd
						(sylc den_eqR (Lsyl anlr anr)
							(Lmpd (Lsyl anlr anl) @ Lmpd (Lsyl anllr anl) @ Lsyl den_brEq (Lsyl an3lr anl))) @
						Lmpd (Lsyl anllr anr) @ den_rBr ir_setIsSet ir_setIsSet ir_setIsSet
						(exp @ Lmpd (sylc ir_eqtr anr (Lsyl (Lsyl an3lr anl) anl)) @ Lmpd
							(Lsyl (Lsyl anr anl) anl) @ Lmpd (Lsyl (Lsyl anr anr) anl) @ Lsyl fer_lkUse @ Lsyl
							hl @ Lsyl anl @ Lsyl an4l @ Lsyl anl anl)
						(exp @ exp @ exp @ bicomd @ Lsyl fer_stPick @ mpbid
							(Lsyl sem_stCb @ Lsyl (bi1i mSetEq) anlr) anr)
						(exp @ exp @ exp @ Lmpd
							(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
								(iand (iand anr anllr) (sylc ir_eqtr anlr (Lsyl (Lsyl anlr anl) an3l)))
								(Lsyl (Lsyl anr anr) an3l)) @ Lsyl h (Lsyl anl @ Lsyl an5l an3l)))
					(Lmpd (Lsyl anr @ Lmpd (Lsyl anr anl) @ Lsyl eal @ Lsyl hv @ Lsyl anl an5l) @ Lmpd
						(Lsyl anl @ Lmpd (Lsyl anr anl) @ Lsyl eal @ Lsyl hv @ Lsyl anl an5l) @ La1i fer_brF))))
		# `eff` evaluated: analog of `den_rKop`
		(theorem F fer_det2
			((bound y c d set) (X R wff) (A (wff y c)) (S (wff y c d)) (O (wff d))
				(h #"X /\ A -> S -> (O <-> R)") (hx #"X -> E. y E. c (A /\ E. d S)"))
			#"X -> (E. d (E. y E. c (A /\ S) /\ O) <-> R)"
			'(ibid
				(Lcom12 @ !! eex d @ imp @ !! eex y @ !! eex c @ exp @ exp @ mpbid
					(sylc h (iand anr (Lsyl anl anll)) (Lsyl anr anll)) anlr)
				(exp @ Lsyl (Lsyl den_pull1 (eximi den_pull1)) @ Lmpd (Lsyl hx anl) @ !! eximd y @ !! eximd c
					@ exp @ Lmpd anrr
					(Lsyl
						(!! eximd d @ exp @ iand (iand (Lsyl anr anl) anr)
							(mpbird (sylc h (iand (Lsyl anll anl) (Lsyl anr anl)) anr) (Lsyl anlr anl)))
						(iand anl anrl)))))
		(theorem F fer_kEffEq2 ((f k set) (F K class))
			#"f = F -> k = K -> ir_pair cz (ir_kEff f k) = ir_pair cz (ir_kEff F K)"
			'(exp @ sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq anl anr))))
		(theorem F fer_rKEff
			((bound u z n d f bb set) (V P F K class) (G G0 Gs wff) (Rs R (wff u)) (p b g w q s o set)
				(hF #"ir_isSet F") (hK #"ir_isSet K") (hg #"G -> f = F -> (ir_effG V P f q <-> Gs)")
				(hr #"G -> f = F -> (ir_effR V f q u <-> Rs)") (hG #"G -> G0")
				(hn #"G0 /\ Rs -> zEmpty z -> bb = K -> ir_state z bb g u n d -> (ir_out V P d o <-> R)"))
			#"G -> yT1 p -> b = ir_pair cz (ir_kEff F K) -> ir_state p b g w q s -> (ir_out V P s o <-> yRes o Gs u Rs R)"
			(fresh
				(begin (define XH '(Lsyl anl anl)) (define Xf '(Lsyl anr anl)) (define Xk 'anr)
					(define HG (pth 'anl 'anll XH)) (define Hp (pth 'anr 'anll XH)) (define Hb (pth 'anlr XH))
					(define Hs (pth 'anr XH)) (define bop (list 'sylc 'den_eqR Hb (mp2 'fer_kEffEq2 Xf Xk)))
					(define hgX (list 'sylc 'hg HG Xf)) (define hrX (list 'sylc 'hr HG Xf))
					(define hdet
						(list 'Lmpd (pth Xk 'anll)
							(list 'Lmpd '(Lsyl anl anr)
								(list 'Lsyl 'hn (list 'iand (list 'Lsyl 'hG (pth HG 'anll)) '(Lsyl anr anl))))))
					`(exp
						(exp
							(exp
								(den_use hF (exp (den_use hK (exp (bitrd (La1i ir_outUnfold) (Lsyl (Lcom12 bitr orcomb) (oreqd (bitrd ,(mp3 'ir_termKEff Hs Hp bop) (aneq1d (noteqd (aneqd ,hgX (exeqd ,hrX))))) (bitrd (exeqd (aneq1d ,(mp3 'ir_stepKEff Hs Hp bop))) (bitrd (exeqd (aneq1d (aneqd ,hgX (exeqd (aneq1d ,hrX))))) (bitrd (La1i den_kpull) (aneq2d (rexeqda (fer_det2 ,hdet (mpi emptySet (!! eximd z (exp (mpi emptySet (!! eximd n (exp (iand (iand (Lsyl anr anl) anr) (La1i ir_stateExists)))))))))))))))))))))))))))
		# `set` into a table: `fer_eok` is the precondition (typed index and value, a typed cell at the index)
		(def F fer_eok ((V P E Hh I X class) (w set) (dummy e h i u x set)) wff
			#"E. e E. h E. i E. x (e = E /\ h = Hh /\ i = I /\ x = X /\ wW V c64 i /\ ir_val V P e x /\ E. u (table_cell w h i u /\ ir_val V P e u))")
		(theorem F fer_tuCongW ((s h i x d s2 set))
			#"s =s s2 -> (table_update s h i x d <-> table_update s2 h i x d)"
			(fresh '(exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ aneq1d @ aneq1d @ aneq1d @ aneq1d opCongP)))
		(theorem F fer_gcCongH ((g h f h2 set)) #"h =s h2 -> (graph_cut g h f <-> graph_cut g h2 f)"
			(fresh '(aleqd @ bieq2d @ aneq2d @ noteqd @ exeqd opCongA)))
		(theorem F fer_gpCongH ((g h v d h2 set)) #"h =s h2 -> (graph_put g h v d <-> graph_put g h2 v d)"
			(fresh '(exeqd @ exeqd @ aneq1d @ aneqd fer_gcCongH opCongA)))
		(theorem F fer_gpCongV ((g h v d v2 set)) #"v =s v2 -> (graph_put g h v d <-> graph_put g h v2 d)"
			(fresh '(exeqd @ exeqd @ aneq1d @ aneq2d opCongB)))
		(theorem F fer_tuCongH ((s h i x d h2 set))
			#"h =s h2 -> (table_update s h i x d <-> table_update s h2 i x d)"
			(fresh
				'(exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ aneq1d @ aneqd (aneq1d @ aneq2d state_atCongH)
					fer_gpCongH)))
		(theorem F fer_tuCongI ((s h i x d i2 set))
			#"i =s i2 -> (table_update s h i x d <-> table_update s h i2 x d)"
			(fresh '(exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ aneq1d @ aneq1d @ aneq2d fer_gpCongH)))
		(theorem F fer_tuCongX ((s h i x d x2 set))
			#"x =s x2 -> (table_update s h i x d <-> table_update s h i x2 d)"
			(fresh '(exeqd @ exeqd @ exeqd @ exeqd @ exeqd @ aneq1d @ aneq1d @ aneq2d fer_gpCongV)))
		(theorem F fer_cellExW ((bound u set) (V P class) (w w2 a b e set))
			#"w =s w2 -> (E. u (table_cell w a b u /\ ir_val V P e u) <-> E. u (table_cell w2 a b u /\ ir_val V P e u))"
			'(exeqd @ aneq1d @ Lmpd (La1i eqid) @ Lmpd (La1i eqid) @ Lsyl ir_catCellCong Lid))
		(theorem F fer_effGs ((bound e c b a u set) (V P class) (f q w set))
			#"f = ir_eSet e -> q = ir_pair c (ir_l3 b a w) -> wW V c64 b -> ir_val V P e c -> E. u (table_cell w a b u /\ ir_val V P e u) -> ir_effG V P f q"
			(fresh
				'(exp @ exp @ exp @ exp @ orrd @ Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ put @ exp @ iand
					(iand
						(iand
							(iand (Lsyl an4l anr)
								(sylc ir_eqtr (Lsyl an3lr anr) @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq (La1i mEqId) @ sylc ir_pairEq (Lsyl ir_eqcom @ Lsyl (bi2i mSetEq) anl) (La1i mEqId)))
							(Lsyl anllr anr)) (Lsyl anlr anr)) (mpbird (Lsyl fer_cellExW anl) (Lsyl anr anr)))))
		(theorem F fer_eokSet ((V P E Hh I X class) (w set))
			#"fer_eok V P E Hh I X w -> ir_isSet E /\ ir_isSet Hh /\ ir_isSet I /\ ir_isSet X"
			(fresh
				'(!! eex e @ !! eex h @ !! eex i @ !! eex x @ iand
					(iand (iand (Lsyl iex an6l) (Lsyl iex an5lr)) (Lsyl iex an4lr)) (Lsyl iex an3lr))))
		(theorem F fer_effGSet ((V P E Hh I X class) (f q w set))
			#"fer_eok V P E Hh I X w -> f = ir_eSet E -> q = ir_pair X (ir_l3 I Hh w) -> ir_effG V P f q"
			(fresh
				'(!! eex e @ !! eex h @ !! eex i @ !! eex x @ exp @ exp @ Lmpd (Lsyl anr anll) @ Lmpd
					(Lsyl anlr anll) @ Lmpd (Lsyl anllr anll) @ Lmpd
					(sylc ir_eqtr anr @ sylc ir_pairEq (Lsyl ir_eqcom @ Lsyl an3lr anll) @ sylc ir_pairEq
						(Lsyl ir_eqcom @ Lsyl an4lr anll) @ sylc ir_pairEq (Lsyl ir_eqcom @ Lsyl an5lr anll)
						(La1i mEqId)) @ Lsyl fer_effGs @ sylc ir_eqtr anlr @ sylc ir_pairEq (La1i mEqId)
					(Lsyl ir_eqcom @ Lsyl an6l anll))))
		(theorem F fer_qInj ((c b a w2 set) (X I Hh class) (w set))
			#"ir_isSet X -> ir_isSet I -> ir_isSet Hh -> ir_pair c (ir_l3 b a w2) = ir_pair X (ir_l3 I Hh w) -> c = X /\ b = I /\ a = Hh /\ w2 =s w"
			(fresh
				(begin (define wS '(ir_pairIsSet ir_setIsSet ir_czIsSet))
					(define (l3S x y)
						(list 'sylc 'ir_pairIsSet x (list 'sylc 'ir_pairIsSet y (list 'La1i wS))))
					(define S1
						(list 'Lmpd 'anr
							(list 'Lmpd (l3S 'anllr 'anlr)
								(list 'Lmpd 'an3l (list 'Lmpd (list 'La1i (list 'ir_pairIsSet 'ir_setIsSet (list 'ir_pairIsSet 'ir_setIsSet wS))) '(La1i (ir_pairInjC ir_setIsSet)))))))
					(define S2
						(list 'Lmpd (list 'Lsyl 'anr S1)
							(list 'Lmpd (list 'sylc 'ir_pairIsSet 'anlr (list 'La1i wS))
								(list 'Lmpd 'anllr (list 'Lmpd (list 'La1i (list 'ir_pairIsSet 'ir_setIsSet wS)) '(La1i (ir_pairInjC ir_setIsSet)))))))
					(define S3
						(list 'Lmpd (list 'Lsyl 'anr S2)
							(list 'Lmpd (list 'La1i wS)
								(list 'Lmpd 'anlr (list 'Lmpd (list 'La1i wS) '(La1i (ir_pairInjC ir_setIsSet)))))))
					(define S4
						(list 'Lmpd (list 'Lsyl 'anr S3)
							'(La1i (ir_pairInjC ir_setIsSet ir_czIsSet ir_setIsSet ir_czIsSet))))
					(list 'exp
						(list 'exp
							(list 'exp
								(list 'iand (list 'iand (list 'iand (list 'Lsyl 'anl S1) (list 'Lsyl 'anl S2)) (list 'Lsyl 'anl S3)) (list 'Lsyl '(bi1i mSetEq) (list 'Lsyl 'anl S4)))))))))
		# `k`-fold right projection and the left part below it
		(define (fer-rr k) (if (= k 1) 'anr (list 'Lsyl 'anr (fer-rr (- k 1)))))
		(define (fer-P k) (if (= k 0) 'anl (list 'Lsyl 'anl (fer-rr k))))
		(theorem F fer_effRSet ((V E X I Hh class) (f q w d set))
			#"ir_isSet E -> ir_isSet X -> ir_isSet I -> ir_isSet Hh -> f = ir_eSet E -> q = ir_pair X (ir_l3 I Hh w) -> (ir_effR V f q d <-> fe_up w Hh I X d)"
			(mm1-proof
				(tac-bind
					(tac-bind
						(let ((P fer-P))
							(let ((base (fer-rr 5)))
								(let ((K (list 'Lsyl 'anll base))) (let ((ub (list 'Lsyl 'anlr base))) (let ((e2E (list 'Lsyl 'anr base))) (letrec ((U (lambda (k) (list 'Lsyl k ub)))) (letrec ((back (lambda (pk v) (list 'Lsyl 'ir_eqcom (list 'sylc 'ir_eqtr (list 'Lsyl '(bi2i mSetEq) pk) v))))) (tac-bind (tac-bind (mm1-call P 4) (lambda (%v1) (tac-return (back %v1 e2E)))) (lambda (%u2) (tac-bind (tac-bind (mm1-call P 3) (lambda (%v3) (tac-return (back %v3 (U 'anlr))))) (lambda (%u4) (tac-bind (tac-bind (mm1-call P 2) (lambda (%v5) (tac-return (back %v5 (U 'anllr))))) (lambda (%u6) (tac-bind (tac-bind (mm1-call P 1) (lambda (%v7) (tac-return (back %v7 (U 'an3l))))) (lambda (%u8) (tac-bind (mm1-call P 0) (lambda (%u9) (tac-bind (mm1-call P 1) (lambda (%u10) (tac-bind (mm1-call P 2) (lambda (%u11) (tac-bind (mm1-call P 3) (lambda (%u12) (tac-return `(Lcom12 (!! eex h (!! eex i (!! eex x (Lcom12 (exp (!! ir_use e2 (Lsyl an5l anl) (put (exp (put (exp (put (exp (put (exp (put (exp (iand (iand (sylc ir_eqtr (Lsyl anlr ,K) (sylc ir_pairEq (La1i mEqId) ,%u2)) (sylc ir_eqtr (Lsyl anr ,K) (sylc ir_pairEq ,%u4 (sylc ir_pairEq ,%u6 (sylc ir_pairEq ,%u8 (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl (bi2i mSetEq) anl)) (La1i mEqId))))))) (mpbird (bitrd (Lsyl fer_tuCongW ,%u9) (bitrd (Lsyl fer_tuCongH ,%u10) (bitrd (Lsyl fer_tuCongI ,%u11) (Lsyl fer_tuCongX ,%u12)))) ,(U 'anr))))))))))))))))))))))))))))))))))))))))))))
						(lambda (%u13)
							(tac-return
								`(exp @ exp @ exp @ exp @ exp @ bitrd (sem_orFl @ nexd @ nexd @ nexd @ nexd @ sem_nanl @ sem_nanl @ mtd (Lmpd (La1i ir_sNeCz) @ Lmpd (La1i ir_czIsSet) @ Lmpd (La1i ir_czIsSet) @ Lmpd an5l @ Lmpd (La1i ir_n1IsSet) @ La1i ir_pairNe1) (exp @ sylc ir_eqtr3 (Lsyl anlr anl) anr)) (ibid (Lcom12 @ !! eex e @ !! eex c @ !! eex b @ !! eex a @ !! eex w2 @ Lcom12 @ exp @ Lmpd (Lmpd (sylc ir_eqtr3 (Lsyl anlr anr) (Lsyl anr anl)) @ Lmpd (Lsyl anllr anl) @ Lmpd (Lsyl an3lr anl) @ Lmpd (Lsyl an4lr anl) @ La1i fer_qInj) @ exp @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand (iand (iand (Lsyl anlr anr) (Lsyl anllr anr)) (Lsyl an3l anr)) (mpbid (Lsyl fer_tuCongW (Lsyl anr anr)) (Lsyl anr (Lsyl anr anl)))) ,%u13)))))
					(lambda (%v14) (fresh %v14)))))
		(theorem F fer_eokEx ((bound d set) (V P E Hh I X class) (w set))
			#"fer_eok V P E Hh I X w -> E. d fe_up w Hh I X d"
			(fresh
				'(!! eex e @ !! eex h @ !! eex i @ !! eex x @ Lmpd (iand (iand an5lr an4lr) an3lr) @ Lsyl
					(!! eex u @ exp @ Lmpd anr @ Lsyl
						(!! eex t @ exp @ Lmpd (Lsyl table_updateExists (Lsyl anl anl)) @ eximd @ exp @ Lsyl
							iex @ Lsyl iex @ Lsyl iex @ iand
							(iand (iand (Lsyl anll @ Lsyl anr anl) (Lsyl anlr @ Lsyl anr anl))
								(Lsyl anr @ Lsyl anr anl)) anr) (Lsyl anl anl)) anr)))
		(theorem F fer_resEx ((bound u set) (o set) (Rs R (wff u)))
			#"E. u Rs -> (yRes o T. u Rs R <-> E. u (Rs /\ R))"
			'(bitrd (sem_orF @ sem_nanl @ Lsyl notnot1 @ iand (La1i tru) Lid) (sem_anTl (La1i tru))))
		(theorem F fer_wSet
			((bound u t set) (V P E K G X I Hh class) (H wff) (R (wff u)) (w s o set) (hK #"H -> ir_isSet K")
				(hok #"H -> fer_eok V P E Hh I X w")
				(h #"H /\ fe_up w Hh I X u -> fer_c K G u t -> (ir_out V P t o <-> R)"))
			#"H -> fer_a (ir_pair cz (ir_kEff (ir_eSet E) K)) G (ir_pair X (ir_l3 I Hh w)) w s -> (ir_out V P s o <-> E. u (fe_up w Hh I X u /\ R))"
			(fresh
				'(exp @ !! ir_use f
					(Lsyl (ir_pairIsSet ir_n1IsSet) @ Lsyl an3l @ Lsyl fer_eokSet @ Lsyl hok anl) @ !! ir_use
					k (Lsyl hK (Lsyl anl anl)) @ Lmpd (Lsyl anr anll) @ Lcom12 @ !! eex p @ !! eex b @ !! eex
					g @ !! eex q @ Lcom12 @ exp @ bitrd
					(Lmpd (Lsyl an4l anr) @ Lmpd
						(sylc den_eqR (Lsyl anllr anr)
							(Lmpd (Lsyl anr anl) @ Lsyl fer_kEffEq2 (Lsyl anlr anl))) @ Lmpd (Lsyl an3lr anr)
						@ fer_rKEff ir_setIsSet ir_setIsSet
						(exp @ bithd
							(Lmpd (Lsyl (Lsyl anr anr) anl) @ Lmpd
								(sylc ir_eqtr anr (Lsyl (Lsyl anlr anl) anl)) @ Lsyl fer_effGSet @ Lsyl hok @
								Lsyl anl @ Lsyl an3l anl) (La1i tru))
						(exp @ Lmpd (Lsyl (Lsyl anr anr) anl) @ Lmpd
							(sylc ir_eqtr anr (Lsyl (Lsyl anlr anl) anl)) @ Lmpd
							(Lsyl anllr @ Lsyl fer_eokSet @ Lsyl hok @ Lsyl anl @ Lsyl an3l anl) @ Lmpd
							(Lsyl anlr @ Lsyl fer_eokSet @ Lsyl hok @ Lsyl anl @ Lsyl an3l anl) @ Lmpd
							(Lsyl anr @ Lsyl fer_eokSet @ Lsyl hok @ Lsyl anl @ Lsyl an3l anl) @ Lsyl
							fer_effRSet @ Lsyl an3l @ Lsyl fer_eokSet @ Lsyl hok @ Lsyl anl @ Lsyl an3l anl)
						Lid @ exp @ exp @ exp @ Lmpd
						(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
							(iand (iand anr anllr) (sylc ir_eqtr anlr (Lsyl (Lsyl anr anl) (Lsyl anl an3l))))
							(Lsyl (Lsyl anlr anr) (Lsyl anl an3l))) @ Lsyl h
						(iand (Lsyl anl @ Lsyl an3l @ Lsyl anl an3l) (Lsyl anr an3l)))
					(Lsyl fer_resEx @ Lsyl fer_eokEx @ Lsyl hok @ Lsyl anl @ Lsyl an3l Lid))))
		# `set` preconditions from `fe_full`: a 64-bit cell at a 64-bit index takes a 64-bit value
		(theorem F fer_cellsI ((bound i x set) (V P class) (w h t j set))
			#"A. i (wW V c64 i -> E. x (table_cell w h i x /\ ir_val V P t x)) -> wW V c64 j -> E. x (table_cell w h j x /\ ir_val V P t x)"
			'(get @ bi1d @ imeqd wWCong @ exeqd @ aneq1d @ Lmpd Lid @ Lmpd (La1i eqid) @ Lmpd (La1i eqid) @
				La1i ir_catCellCong))
		(theorem F fer_okW64 ((P Hh I X class) (w set))
			#"fe_cells word_V P Hh (ir_tWord ir_w64) w -> ws_w64 I -> ws_w64 X -> fer_eok word_V P (ir_tWord ir_w64) Hh I X w"
			(fresh
				'(!! eex h @ !! eex t @ exp @ exp @ !! ir_use i2 (Lsyl fer_w64Set anlr) @ !! ir_use x2
					(Lsyl fer_w64Set (Lsyl anr anl)) @ Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
					(iand
						(iand
							(iand (iand (iand (Lsyl anlr @ Lsyl anll anll) (Lsyl anll @ Lsyl anll anll)) anlr)
								anr) (mpbird (Lsyl fer_w64W anlr) (Lsyl anlr anll)))
						(mpbird (Lsyl ir_valW64 @ Lsyl anlr @ Lsyl anll anll)
							(mpbird (Lsyl fer_w64W anr) (Lsyl anr anll))))
					(Lmpd (mpbird (Lsyl fer_w64W anlr) (Lsyl anlr anll)) @ Lsyl fer_cellsI @ Lsyl anr @ Lsyl
						anll anll))))
		(theorem F fer_okOS ((P I X class) (w set))
			#"fe_full word_V P w -> ws_w64 I -> ws_w64 X -> fer_eok word_V P (ir_tWord ir_w64) fe_hOS I X w"
			'(Lsyl fer_okW64 @ Lsyl an6l anll))
		(theorem F fer_okK ((P I X class) (w set))
			#"fe_full word_V P w -> ws_w64 I -> ws_w64 X -> fer_eok word_V P (ir_tWord ir_w64) fe_hK I X w"
			'(Lsyl fer_okW64 @ Lsyl an5lr anll))
		(theorem F fer_okN ((P I X class) (w set))
			#"fe_full word_V P w -> ws_w64 I -> ws_w64 X -> fer_eok word_V P (ir_tWord ir_w64) fe_hN I X w"
			'(Lsyl fer_okW64 @ Lsyl an4lr anll))
		(theorem F fer_okB ((P I X class) (w set))
			#"fe_full word_V P w -> ws_w64 I -> ws_w64 X -> fer_eok word_V P (ir_tWord ir_w64) fe_hB I X w"
			'(Lsyl fer_okW64 @ Lsyl an3lr anll))
		(theorem F fer_okF ((P I X class) (w set))
			#"fe_full word_V P w -> ws_w64 I -> ws_w64 X -> fer_eok word_V P (ir_tWord ir_w64) fe_hF I X w"
			'(Lsyl fer_okW64 @ Lsyl anllr anll))
		(theorem F fer_okU ((P I X class) (w set))
			#"fe_full word_V P w -> ws_w64 I -> ws_w64 X -> fer_eok word_V P (ir_tWord ir_w64) fe_hU I X w"
			'(Lsyl fer_okW64 @ Lsyl anlr anll))
		# Operations of the templates in `word_V`
		(theorem F fer_opId
			((bound f q x set) (V P F Q X class) (G wff)
				(h #"G -> f = F -> q = Q -> ir_opG V f q /\ (ir_opR V f q x /\ ir_gate V P f x <-> x = X)"))
			#"G -> fer_op V P F Q X"
			'(iald @ iald @ exp @ exp @ iand (Lsyl anl (imp (imp h))) (iald @ Lsyl anr (imp (imp h)))))
		(theorem F fer_numW64 ((L class) (x set))
			#"ws_w64 L -> (wNum word_V c64 L x /\ wW word_V c64 x <-> x = L)"
			'(bitrd (aneq1d fer_num64) (Lsyl bian2a @ exp @ mpbird (Lsyl fer_w64W anr) anl)))
		(theorem F fer_opConst64 ((P L class) (w set))
			#"ws_w64 L -> fer_op word_V P (ir_fConst64 L) (ir_l1 w) L"
			(fresh
				'(fer_opId @ exp @ exp @ iand
					(Lsyl anl @ Lmpd anr @ Lmpd anlr @ Lsyl ir_semConst64 @ Lsyl fer_w64Set anll)
					(bitrd
						(aneqd (Lsyl anr @ Lmpd anr @ Lmpd anlr @ Lsyl ir_semConst64 @ Lsyl fer_w64Set anll)
							(Lmpd anlr @ Lsyl ir_gateConst64 @ Lsyl fer_w64Set anll)) (Lsyl fer_numW64 anll)))))
		(theorem F fer_opC1z ((P class) (w set)) #"fer_op word_V P (ir_fConst1 cz) (ir_l1 w) cz"
			(fresh
				'(ax_mp tru @ fer_opId @ exp @ exp @ iand
					(Lsyl anl @ Lmpd anr @ Lmpd anlr @ La1i (ir_semConst1 ir_czIsSet))
					(bitrd
						(aneqd (Lsyl anr @ Lmpd anr @ Lmpd anlr @ La1i (ir_semConst1 ir_czIsSet))
							(Lmpd anlr @ La1i (ir_gateConst1 ir_czIsSet)))
						(La1i @ bitr (aneq1i fer_num1z) (bian2a fer_w1z))))))
		(theorem F fer_opC1u ((P class) (w set)) #"fer_op word_V P (ir_fConst1 c1) (ir_l1 w) c1"
			(fresh
				'(ax_mp tru @ fer_opId @ exp @ exp @ iand
					(Lsyl anl @ Lmpd anr @ Lmpd anlr @ La1i (ir_semConst1 ir_c1IsSet))
					(bitrd
						(aneqd (Lsyl anr @ Lmpd anr @ Lmpd anlr @ La1i (ir_semConst1 ir_c1IsSet))
							(Lmpd anlr @ La1i (ir_gateConst1 ir_c1IsSet)))
						(La1i @ bitr (aneq1i fer_num1u) (bian2a fer_w1u))))))
		# In `fer_opId` contexts with two class arguments made sets `a`, `b`: projections
		(define (fer-g k) (list 'Lsyl k '(Lsyl anll anll)))
		(define fer-feq '(Lsyl anlr anll))
		(define fer-qeq '(Lsyl anr anll))
		(define fer-q2
			(list 'sylc 'ir_eqtr fer-qeq
				'(sylc ir_pairEq (Lsyl ir_eqcom anr) (sylc ir_pairEq (Lsyl ir_eqcom anlr) (La1i mEqId)))))
		(theorem F fer_opAdd ((P A B C class) (w set))
			#"ws_w64 A -> ws_w64 B -> pAdd A B = C -> ws_w64 C -> fer_op word_V P ir_fAdd64 (ir_l3 B A w) C"
			(fresh
				(begin (define sem (list 'Lmpd fer-q2 (list 'Lsyl 'ir_semAdd64 fer-feq)))
					`(exp
						(exp
							(exp
								(fer_opId (exp (exp (!! ir_use a (Lsyl fer_w64Set (Lsyl an3l anll)) (!! ir_use b (Lsyl fer_w64Set (Lsyl anllr (Lsyl anll anl))) (iand (mpbird (Lsyl anl ,sem) (iand (mpbird (Lsyl fer_w64W anlr) ,(fer-g 'an3l)) (mpbird (Lsyl fer_w64W anr) ,(fer-g 'anllr)))) (bitrd (aneqd (Lsyl anr ,sem) (Lsyl ir_gateAdd64 ,fer-feq)) (bitrd (aneq1d (Lmpd ,(fer-g 'anr) (Lmpd ,(fer-g 'anlr) (Lmpd ,(fer-g 'anllr) (Lmpd ,(fer-g 'an3l) (Lmpd anr (Lsyl fer_add64 anlr))))))) (Lsyl bian2a (exp (mpbird (Lsyl fer_w64W anr) (Lsyl ,(fer-g 'anr) anl))))))))))))))))))
		(theorem F fer_opSub ((P A B C class) (w set))
			#"ws_w64 A -> ws_w64 B -> ws_w64 C -> pAdd C B = A -> fer_op word_V P ir_fSub64 (ir_l3 B A w) C"
			(fresh
				(begin (define sem (list 'Lmpd fer-q2 (list 'Lsyl 'ir_semSub64 fer-feq)))
					`(exp
						(exp
							(exp
								(fer_opId (exp (exp (!! ir_use a (Lsyl fer_w64Set (Lsyl an3l anll)) (!! ir_use b (Lsyl fer_w64Set (Lsyl anllr (Lsyl anll anl))) (iand (mpbird (Lsyl anl ,sem) (iand (mpbird (Lsyl fer_w64W anlr) ,(fer-g 'an3l)) (mpbird (Lsyl fer_w64W anr) ,(fer-g 'anllr)))) (bitrd (aneqd (Lsyl anr ,sem) (Lsyl ir_gateSub64 ,fer-feq)) (bitrd (aneq1d (Lmpd ,(fer-g 'anr) (Lmpd ,(fer-g 'anlr) (Lmpd ,(fer-g 'anllr) (Lmpd ,(fer-g 'an3l) (Lmpd anr (Lsyl fer_sub64 anlr))))))) (Lsyl bian2a (exp (mpbird (Lsyl fer_w64W anr) (Lsyl ,(fer-g 'anlr) anl))))))))))))))))))
		(theorem F fer_opEqT ((P A B class) (w set))
			#"ws_w64 A -> ws_w64 B -> A = B -> fer_op word_V P ir_fEq64 (ir_l3 B A w) c1"
			(fresh
				(begin (define sem (list 'Lmpd fer-q2 (list 'Lsyl 'ir_semEq64 fer-feq)))
					(define ab
						(list 'Lsyl '(bi1i mSetEq)
							(list 'sylc 'ir_eqtr 'anlr (list 'sylc 'ir_eqtr (fer-g 'anr) '(Lsyl ir_eqcom anr)))))
					`(exp
						(exp
							(fer_opId
								(exp (exp (!! ir_use a (Lsyl fer_w64Set (Lsyl anll anll)) (!! ir_use b (Lsyl fer_w64Set (Lsyl anlr (Lsyl anll anl))) (iand (mpbird (Lsyl anl ,sem) (iand (mpbird (Lsyl fer_w64W anlr) ,(fer-g 'anll)) (mpbird (Lsyl fer_w64W anr) ,(fer-g 'anlr)))) (bitrd (aneqd (bitrd (Lsyl anr ,sem) (bitrd (sem_orF (sem_nanl (Lsyl notnot1 ,ab))) (sem_anTl ,ab))) (Lsyl ir_gateEq64 ,fer-feq)) (La1i (bitr (aneq1i fer_num1u) (bian2a fer_w1u)))))))))))))))
		(theorem F fer_opEqF ((P A B class) (w set))
			#"ws_w64 A -> ws_w64 B -> ~ A = B -> fer_op word_V P ir_fEq64 (ir_l3 B A w) cz"
			(fresh
				(begin (define sem (list 'Lmpd fer-q2 (list 'Lsyl 'ir_semEq64 fer-feq)))
					(define nab
						(list 'mtd (fer-g 'anr)
							'(exp
								(sylc ir_eqtr3 (Lsyl anlr anl) (sylc ir_eqtr (Lsyl (bi2i mSetEq) anr) (Lsyl anr anl))))))
					`(exp
						(exp
							(fer_opId
								(exp (exp (!! ir_use a (Lsyl fer_w64Set (Lsyl anll anll)) (!! ir_use b (Lsyl fer_w64Set (Lsyl anlr (Lsyl anll anl))) (iand (mpbird (Lsyl anl ,sem) (iand (mpbird (Lsyl fer_w64W anlr) ,(fer-g 'anll)) (mpbird (Lsyl fer_w64W anr) ,(fer-g 'anlr)))) (bitrd (aneqd (bitrd (Lsyl anr ,sem) (bitrd (sem_orFl (sem_nanl ,nab)) (sem_anTl ,nab))) (Lsyl ir_gateEq64 ,fer-feq)) (La1i (bitr (aneq1i fer_num1z) (bian2a fer_w1z)))))))))))))))
		(theorem F fer_gateTable ((V P E class) (f h x set))
			#"ir_isSet E -> f = ir_fTable h E -> ir_gate V P f x"
			(fresh
				'(exp @ iald @ iald @ exp @ Lmpd (Lsyl anr (mpbid (sylc ir_tyTable anll anlr) anr)) @ Lmpd
					anll @ La1i (ir_valTable ir_n2IsSet))))
		(theorem F fer_opTable ((V P H E class) (w set))
			#"ir_isSet H -> ir_isSet E -> fer_op V P (ir_fTable H E) (ir_l1 w) H"
			(fresh
				(begin
					(define f2
						'(sylc ir_eqtr (Lsyl anlr anl)
							(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom anr) (La1i mEqId)))))
					(define sE '(Lsyl anr (Lsyl anll anl)))
					(define sem (list 'Lmpd '(Lsyl anr anl) (list 'Lmpd f2 (list 'Lsyl 'ir_semTable sE))))
					`(exp
						(fer_opId
							(exp
								(exp (!! ir_use hh (Lsyl anl anll) (iand (Lsyl anl ,sem) (bitrd (Lsyl bian2 (Lmpd ,f2 (Lsyl fer_gateTable ,sE))) (bitrd (Lsyl anr ,sem) (bitrd (La1i (bicom mSetEq)) (Lsyl ir_eqeq2 anr)))))))))))))
		(theorem F fer_opAddr ((V P R S class) (w set))
			#"ir_isSet R -> ir_isSet S -> fer_op V P (ir_fAddr R S) (ir_l1 w) R"
			(fresh
				(begin
					(define f2
						'(sylc ir_eqtr (Lsyl anlr anl)
							(sylc ir_pairEq (La1i mEqId) (sylc ir_pairEq (Lsyl ir_eqcom anr) (La1i mEqId)))))
					(define sS '(Lsyl anr (Lsyl anll anl)))
					(define sem (list 'Lmpd '(Lsyl anr anl) (list 'Lmpd f2 (list 'Lsyl 'ir_semAddr sS))))
					`(exp
						(fer_opId
							(exp
								(exp (!! ir_use v (Lsyl anl anll) (iand (Lsyl anl ,sem) (bitrd (aneq1d (Lsyl anr ,sem)) (bitrd (Lsyl bian2a (exp (mpbird (Lsyl (Lmpd ,f2 (Lsyl ir_gateAddr ,sS)) anl) (bi1d (exeqd (Lsyl ir_elCong (sylc ir_pairEq (Lsyl ir_eqcom (Lsyl (bi2i mSetEq) anr)) (La1i mEqId)))))))) (bitrd (La1i (bicom mSetEq)) (Lsyl ir_eqeq2 anr)))))))))))))
		(theorem F fer_gateGet ((V P E class) (f x t set))
			#"ir_isSet E -> f = ir_fGet E -> t = E -> ir_val V P t x -> ir_gate V P f x"
			(fresh
				'(exp @ exp @ exp @ iald @ iald @ exp @ mpbid
					(Lmpd (La1i eqid) @ Lsyl ir_valCong @ Lsyl (bi1i mSetEq) @ sylc ir_eqtr4 anllr
						(Lsyl anr (mpbid (sylc ir_tyGet an4l an3lr) anr))) anlr)))
		(theorem F fer_clCell ((w a b x set) (H I class))
			#"a = H -> b = I -> fe_cl w H I x -> table_cell w a b x"
			(fresh
				'(exp @ Lcom12 @ !! eex h @ !! eex i @ !! eex x2 @ Lcom12 @ exp @ mpbid
					(bitrd
						(Lmpd (Lsyl (bi1i mSetEq) @ sylc ir_eqtr4 (Lsyl anllr anr) (Lsyl anr anl)) @ Lmpd
							(Lsyl (bi1i mSetEq) @ sylc ir_eqtr4 (Lsyl an3l anr) (Lsyl anl anl)) @ Lmpd
							(La1i eqid) @ La1i ir_catCellCong)
						(Lsyl table_cellCongX @ Lsyl (bi1i mSetEq) @ Lsyl anlr anr)) (Lsyl anr anr))))
		(theorem F fer_clMk ((bound a b set) (w x set) (H I class))
			#"a = H -> b = I -> table_cell w a b x -> fe_cl w H I x"
			(fresh
				'(exp @ exp @ Lsyl iex @ Lsyl iex @ put @ exp @ iand
					(iand (iand (Lsyl anll anr) (Lsyl anlr anr)) (Lsyl (bi2i mSetEq) anl))
					(mpbird (Lsyl table_cellCongX anl) (Lsyl anr anr)))))
		(theorem F fer_clConv ((w set) (H I X Y class)) #"fe_cl w H I X -> Y = X -> fe_cl w H I Y"
			(fresh
				'(!! eex h @ !! eex i @ !! eex x @ exp @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand
					(iand (iand (Lsyl an3l anl) (Lsyl anllr anl)) (sylc ir_eqtr4 (Lsyl anlr anl) anr))
					(Lsyl anr anl))))
		(theorem F fer_opGet64 ((P Hh I X class) (w set))
			#"ir_isSet Hh -> ws_w64 I -> ws_w64 X -> fe_cl w Hh I X -> fer_op word_V P (ir_fGet (ir_tWord ir_w64)) (ir_l3 I Hh w) X"
			(fresh
				(begin (define TW '(ir_pairIsSet ir_czIsSet ir_n2IsSet))
					(define (c1p k) (list 'Lsyl k '(Lsyl anl (Lsyl anl anl))))
					(define (g k) (list 'Lsyl k '(Lsyl anll (Lsyl anl (Lsyl anl anl)))))
					(define aeq '(Lsyl anr (Lsyl anl anl))) (define beq '(Lsyl anr anl)) (define teq 'anr)
					(define q2
						(list 'sylc 'ir_eqtr (c1p 'anr)
							(list 'sylc 'ir_pairEq (list 'Lsyl 'ir_eqcom beq)
								(list 'sylc 'ir_pairEq (list 'Lsyl 'ir_eqcom aeq) '(La1i mEqId)))))
					(define sem (list 'Lmpd q2 (list 'Lmpd (c1p 'anlr) (list 'La1i (list 'ir_semGet TW)))))
					(define (L k) (list 'Lsyl k 'anl))
					`(exp
						(exp
							(exp
								(fer_opId (exp (exp (!! ir_use a (Lsyl an3l anll) (!! ir_use b (Lsyl fer_w64Set (Lsyl anllr (Lsyl anll anl))) (!! ir_use t (La1i ,TW) (iand (mpbird (Lsyl anl ,sem) (mpbird (Lsyl fer_w64W ,beq) ,(g 'anllr))) (ibid (exp (Lmpd ,(L (g 'anr)) (Lmpd (Lmpd (mpbid (Lsyl anr ,(L sem)) (Lsyl anl anr)) (Lmpd ,(L beq) (Lsyl fer_clMk ,(L aeq)))) (La1i fe_clFun)))) (exp (iand (mpbird (Lsyl anr ,(L sem)) (Lmpd (sylc fer_clConv ,(L (g 'anr)) anr) (Lmpd ,(L beq) (Lsyl fer_clCell ,(L aeq))))) (Lmpd (mpbird (Lsyl ir_valW64 ,(L teq)) (mpbird (Lsyl fer_w64W anr) ,(L (g 'anlr)))) (Lmpd ,(L teq) (Lmpd ,(L (c1p 'anlr)) (La1i (fer_gateGet ,TW)))))))))))))))))))))
		# Setness and lookups in environment literals, under a context
		(theorem F fer_pairSetd ((G wff) (A B class) (ha #"G -> ir_isSet A") (hb #"G -> ir_isSet B"))
			#"G -> ir_isSet (ir_pair A B)"
			'(sylc ir_pairIsSet ha hb))
		(theorem F fer_lk0d ((G wff) (X H class) (hX #"G -> ir_isSet X") (hH #"G -> ir_isSet H"))
			#"G -> sv_lk (ir_pair X H) cz X"
			(fresh
				'(!! iald lkg @ !! iald lki @ !! iald lkt @ exp @ exp @ Lmpd
					(Lmpd (Lsyl anr anl) @ Lmpd (Lsyl hH (Lsyl anl anl)) @ Lsyl ir_pairOpC
						(Lsyl hX (Lsyl anl anl))) @ Lcom12 @ !! eex x @ !! eex h @ Lcom12 @ exp @ bitrd
					(sylc ir_lookZero (Lsyl (bi2i ir_emptyCz) anlr) anrr)
					(bitr3d (La1i mSetEq) (Lsyl sv_eqR (Lsyl anll anr))))))
		(theorem F fer_lkSd
			((G wff) (X H J T class) (hX #"G -> ir_isSet X") (hH #"G -> ir_isSet H") (hJ #"G -> ir_isSet J")
				(hl #"G -> sv_lk H J T"))
			#"G -> sv_lk (ir_pair X H) (ir_s J) T"
			(fresh
				'(!! iald lkg @ !! iald lki @ !! iald lkt @ exp @ exp @ Lmpd
					(Lmpd (Lsyl anr anl) @ Lmpd (Lsyl hH (Lsyl anl anl)) @ Lsyl ir_pairOpC
						(Lsyl hX (Lsyl anl anl))) @ Lcom12 @ !! eex x @ !! eex h @ Lcom12 @ exp @ Lmpd
					(Lsyl hJ (Lsyl anll anl)) @ Lcom12 @ !! eex j @ Lcom12 @ exp @ bitrd
					(sylc ir_lookSucc
						(sylc ir_eqtr (Lsyl anr anll) (sylc ir_pairEq (La1i mEqId) (Lsyl ir_eqcom anr)))
						(Lsyl anr anlr))
					(Lmpd anr @ Lmpd (Lsyl anr (Lsyl anl anlr)) @ Lsyl eal @ Lsyl eal @ Lsyl eal @ Lsyl hl @
						Lsyl anll anll))))
		# Entry: the typed entry list `E` of signature `S`, ending in the world `w`
		(def F fer_ty ((V P E S class) (dummy e q set)) wff #"A. e A. q (e = E -> q = S -> ir_typed V P e q)")
		(def F fer_val ((V P T X class) (dummy t x set)) wff #"A. t A. x (t = T -> x = X -> ir_val V P t x)")
		(def F fer_last ((E class) (w set) (dummy e u set)) wff
			#"A. e A. u (e = E -> (ir_last e u <-> u =s w))")
		(theorem F fer_tyNil ((V P class) (w set)) #"fer_ty V P (ir_pair w cz) cz"
			(fresh
				'(!! ax_gen e @ !! ax_gen q @ exp @ mpbird (Lsyl ir_typedEnd @ Lsyl (bi2i ir_emptyCz) anr) @
					Lsyl (eximi @ eximi @ iand (Lsyl (bi2i ir_emptyCz) anlr) anr) @ Lsyl
					(ir_pairOpC ir_setIsSet ir_czIsSet) anl)))
		(theorem F fer_tyCons
			((G wff) (V P X L T S class) (hX #"G -> ir_isSet X") (hL #"G -> ir_isSet L")
				(hT #"G -> ir_isSet T") (hS #"G -> ir_isSet S") (hv #"G -> fer_val V P T X")
				(ht #"G -> fer_ty V P L S"))
			#"G -> fer_ty V P (ir_pair X L) (ir_pair T S)"
			(fresh
				'(!! iald e @ !! iald q @ exp @ exp @ Lmpd
					(Lmpd anlr @ Lmpd (Lsyl hL anll) @ Lsyl ir_pairOpC (Lsyl hX anll)) @ Lcom12 @ !! eex x @
					!! eex l @ Lcom12 @ exp @ Lmpd
					(Lmpd (Lsyl anr anl) @ Lmpd (Lsyl hS (Lsyl anll anl)) @ Lsyl ir_pairOpC
						(Lsyl hT (Lsyl anll anl))) @ Lcom12 @ !! eex t @ !! eex m @ Lcom12 @ exp @ mpbird
					(sylc ir_typedCons (Lsyl anr (Lsyl anr anl)) (Lsyl anr anr))
					(iand
						(Lmpd (Lsyl anll (Lsyl anr anl)) @ Lmpd (Lsyl anll anr) @ Lsyl eal @ Lsyl eal @ Lsyl
							hv @ Lsyl anll (Lsyl anl anl))
						(Lmpd (Lsyl anlr anr) @ Lmpd (Lsyl anlr (Lsyl anr anl)) @ Lsyl eal @ Lsyl eal @ Lsyl
							ht @ Lsyl anll (Lsyl anl anl))))))
		(theorem F fer_valW64 ((P X class)) #"ws_w64 X -> fer_val word_V P (ir_tWord ir_w64) X"
			(fresh '(iald @ iald @ exp @ exp @ mpbird (Lsyl ir_valW64 anlr) (mpbird (Lsyl fer_w64W anr) anll))))
		(theorem F fer_lastOne ((w set)) #"fer_last (ir_pair w cz) w"
			(fresh
				'(!! ax_gen e @ !! ax_gen u @ Lsyl
					(!! eex a @ !! eex c @ sylc ir_lastOne (Lsyl (bi2i ir_emptyCz) anlr)
						(mpbid (Lsyl opCongA @ Lsyl (bi1i mSetEq) anll) anr))
					(ir_pairOpC ir_setIsSet ir_czIsSet))))
		(theorem F fer_lastCons
			((G wff) (X Y M class) (w set) (hX #"G -> ir_isSet X") (hY #"G -> ir_isSet Y")
				(hM #"G -> ir_isSet M") (h #"G -> fer_last (ir_pair Y M) w"))
			#"G -> fer_last (ir_pair X (ir_pair Y M)) w"
			(fresh
				'(!! iald e @ !! iald u @ exp @ Lmpd
					(Lmpd anr @ Lmpd (sylc ir_pairIsSet (Lsyl hY anl) (Lsyl hM anl)) @ Lsyl ir_pairOpC
						(Lsyl hX anl)) @ Lcom12 @ !! eex x @ !! eex d @ Lcom12 @ exp @ bitrd
					(sylc ir_lastCons (Lsyl anr anr)
						(mtd (Lsyl ir_pairNeCz (Lsyl hY (Lsyl anl anl)))
							(exp @ sylc ir_eqtr3 (Lsyl anlr (Lsyl anr anl)) (Lsyl (bi1i ir_emptyCz) anr))))
					(Lmpd (Lsyl anlr anr) @ Lsyl eal @ Lsyl eal @ Lsyl h @ Lsyl anl anl))))
		(theorem F fer_startC ((bound b e set) (B E class) (s w set))
			#"b = B -> e = E -> fer_last E w -> ir_start b e s -> fer_c B E w s"
			(fresh
				'(exp @ exp @ Lcom12 @ !! eex z @ !! eex w2 @ !! eex n @ Lcom12 @ exp @ Lsyl iex @ Lsyl iex @
					Lsyl iex @ Lsyl iex @ iand
					(iand
						(iand
							(mpbid
								(Lsyl sem_stCw @ mpbid (Lmpd (Lsyl anlr anl) @ Lsyl eal @ Lsyl eal @ Lsyl anr anl) (Lsyl anlr anr))
								(Lsyl anr anr)) (Lsyl anll (Lsyl anl anr))) (Lsyl anll anl)) (Lsyl anlr anl))))
		# Running a block at `c = <Cv, E>` is running its body from the entry state
		(theorem F fer_den
			((bound s set) (V P Cv S B E class) (H R wff) (c o w set) (hb #"H -> fe_blk P Cv S B")
				(hc #"H -> c = ir_pair Cv E") (hCv #"H -> ir_isSet Cv") (hE #"H -> ir_isSet E")
				(hB #"H -> ir_isSet B") (hS #"H -> ir_isSet S") (ht #"H -> fer_ty V P E S")
				(hl #"H -> fer_last E w") (h #"H -> fer_c B E w s -> (ir_out V P s o <-> R)"))
			#"H -> (yRun (ir_den V P) c o <-> R)"
			(fresh
				'(ibid
					(Lcom12 @ Lsyl
						(!! eex v @ !! eex e @ imp @ Lcom12 @ !! eex q @ !! eex b @ imp @ Lcom12 @ !! eex s @
							exp @ exp @ exp @ mpbid
							(Lmpd
								(Lmpd (Lsyl anl an3l) @ Lmpd (Lsyl hl anr) @ Lmpd (Lsyl anr @ Lmpd (sylc ir_eqtr3 (Lsyl (bi1i ir_pairOp) anlr) (Lsyl hc anr)) @ Lmpd (Lsyl hE anr) @ Lsyl ir_pairInjR (Lsyl hCv anr)) @ Lsyl fer_startC @ Lsyl anr @ mpbid (Lsyl eal @ Lsyl eal @ Lsyl hb anr) @ mpbid (Lsyl ir_elCong @ sylc ir_pairEq (Lsyl anl @ Lmpd (sylc ir_eqtr3 (Lsyl (bi1i ir_pairOp) anlr) (Lsyl hc anr)) @ Lmpd (Lsyl hE anr) @ Lsyl ir_pairInjR (Lsyl hCv anr)) (La1i mEqId)) (Lsyl anl anllr))
								(Lsyl h anr)) (Lsyl anr an3l)) (bi1i ir_denRun))
					(exp @ Lsyl (bi2i ir_denRun) @ Lmpd (Lsyl hCv anl) @ !! eximd cv @ exp @ Lmpd
						(Lsyl hE (Lsyl anl anl)) @ !! eximd e0 @ exp @ iand
						(Lsyl (bi2i ir_pairOp) @ sylc ir_eqtr (Lsyl hc @ Lsyl anl anll)
							(sylc ir_pairEq (Lsyl ir_eqcom anlr) (Lsyl ir_eqcom anr))) @ Lmpd
						(Lsyl hS (Lsyl anl anll)) @ !! eximd s0 @ exp @ Lmpd (Lsyl hB (Lsyl anl an3l)) @ !!
						eximd b0 @ exp @ iand
						(iand
							(mpbird (Lsyl ir_elCong @ sylc ir_pairEq an3lr (La1i mEqId))
								(mpbird (Lsyl eal @ Lsyl eal @ Lsyl hb @ Lsyl anl an4l) (iand anlr anr)))
							(Lmpd anlr @ Lmpd anllr @ Lsyl eal @ Lsyl eal @ Lsyl ht @ Lsyl anl an4l)) @ !!
						ir_use z (La1i emptySet) @ !! ir_use n (La1i emptySet) @ Lmpd (La1i ir_stateExists) @
						eximd @ exp @ iand
						(Lsyl iex @ put @ exp @ Lsyl iex @ iand
							(iand (iand (Lsyl anlr (Lsyl anl anr)) (Lsyl anr (Lsyl anl anr)))
								(mpbird (Lmpd (Lsyl an4lr (Lsyl anl anr)) @ Lsyl eal @ Lsyl eal @ Lsyl hl @ Lsyl anl @ Lsyl an6l @ Lsyl anl anr) anl))
							(mpbird (Lsyl sem_stCw anl) (Lsyl anr anr)))
						(mpbird
							(Lmpd
								(Lsyl iex @ Lsyl iex @ Lsyl iex @ Lsyl iex @ iand (iand (iand anr (Lsyl anlr anl)) (Lsyl anllr anl)) (Lsyl an4lr anl))
								@ Lsyl h @ Lsyl anl @ Lsyl an6l anl) (Lsyl anr @ Lsyl an6l anl))))))
		# Branch bits in `word_V`
		(theorem F fer_bt1 () #"fer_bt word_V c1"
			(fresh
				'(ax_gen @ iand (bi2i fer_num1u)
					(mtd (La1i fer_ne10) (exp @ sylc ir_eqtr3 anl (Lsyl (bi1i fer_num1z) anr))))))
		(theorem F fer_bf0 () #"fer_bf word_V cz"
			(fresh
				'(ax_gen @ iand (bi2i fer_num1z)
					(mtd (La1i fer_ne10) (exp @ sylc ir_eqtr3 (Lsyl (bi1i fer_num1u) anr) anl)))))
		# Code and 1-bit values; `set` and `get` at any value type
		(theorem F fer_s0Set () #"ir_isSet fe_S0"
			(begin (define TW '(ir_pairIsSet ir_czIsSet ir_n2IsSet))
				(list 'ir_pairIsSet TW
					(list 'ir_pairIsSet TW (list 'ir_pairIsSet TW (list 'ir_pairIsSet TW 'ir_czIsSet))))))
		(theorem F fer_valCode ((G wff) (V P S K class) (hS #"G -> ir_isSet S") (h #"G -> fe_has P K S"))
			#"G -> fer_val V P (ir_tCode S) K"
			(fresh
				'(iald @ iald @ exp @ exp @ mpbird (sylc ir_valCode (Lsyl hS anll) anlr)
					(mpbird (exeqd @ Lsyl ir_elCong @ sylc ir_pairEq anr (La1i mEqId)) (Lsyl h anll)))))
		(theorem F fer_valW1u ((P class)) #"fer_val word_V P (ir_tWord ir_w1) c1"
			(fresh '(ax_mp tru @ iald @ iald @ exp @ exp @ mpbird (Lsyl ir_valW1 anlr) (Lsyl fer_w1u anr))))
		(theorem F fer_valW1z ((P class)) #"fer_val word_V P (ir_tWord ir_w1) cz"
			(fresh '(ax_mp tru @ iald @ iald @ exp @ exp @ mpbird (Lsyl ir_valW1 anlr) (Lsyl fer_w1z anr))))
		(theorem F fer_okT ((P Hh T I X class) (w set))
			#"fe_cells word_V P Hh T w -> ws_w64 I -> ir_isSet X -> fer_val word_V P T X -> fer_eok word_V P T Hh I X w"
			(fresh
				(begin (define phi '(Lsyl anll (Lsyl anl anll))) (define fv '(Lsyl anr anll))
					(define wI '(Lsyl anlr (Lsyl anl anll))) (define teq (list 'Lsyl 'anlr phi))
					(define wWi (list 'mpbird '(Lsyl fer_w64W anlr) wI))
					`(!! eex h
						(!! eex t
							(exp
								(exp (exp (!! ir_use i2 (Lsyl fer_w64Set (Lsyl anlr anl)) (!! ir_use x2 (Lsyl anr (Lsyl anl anl)) (Lsyl iex (Lsyl iex (Lsyl iex (Lsyl iex (iand (iand (iand (iand (iand (iand ,teq (Lsyl anll ,phi)) anlr) anr) ,wWi) (Lmpd anr (Lmpd ,teq (Lsyl eal (Lsyl eal ,fv))))) (Lmpd ,wWi (Lsyl fer_cellsI (Lsyl anr ,phi))))))))))))))))))
		(theorem F fer_okC1 ((P I X class) (w set))
			#"fe_full word_V P w -> ws_w64 I -> ws_isSet X -> fe_has P X fe_S0 -> fer_eok word_V P (ir_tCode fe_S0) fe_hC1 I X w"
			(fresh
				'(exp @ exp @ exp @ Lmpd (fer_valCode (La1i fer_s0Set) anr) @ Lmpd (Lsyl anr anl) @ Lmpd
					(Lsyl anlr anl) @ Lsyl fer_okT @ Lsyl anr @ Lsyl anll @ Lsyl anll anl)))
		(theorem F fer_okC2 ((P I X class) (w set))
			#"fe_full word_V P w -> ws_w64 I -> ws_isSet X -> fe_has P X fe_S0 -> fer_eok word_V P (ir_tCode fe_S0) fe_hC2 I X w"
			(fresh
				'(exp @ exp @ exp @ Lmpd (fer_valCode (La1i fer_s0Set) anr) @ Lmpd (Lsyl anr anl) @ Lmpd
					(Lsyl anlr anl) @ Lsyl fer_okT @ Lsyl anlr @ Lsyl anll anl)))
		(theorem F fer_opGetT ((P T Hh I X class) (w set))
			#"ir_isSet T -> ir_isSet Hh -> ws_w64 I -> fer_val word_V P T X -> fe_cl w Hh I X -> fer_op word_V P (ir_fGet T) (ir_l3 I Hh w) X"
			(fresh
				(begin (define (c1p k) (list 'Lsyl k '(Lsyl anl (Lsyl anl anl))))
					(define (g k) (list 'Lsyl k '(Lsyl anll (Lsyl anl (Lsyl anl anl)))))
					(define aeq '(Lsyl anr (Lsyl anl anl))) (define beq '(Lsyl anr anl)) (define teq 'anr)
					(define q2
						(list 'sylc 'ir_eqtr (c1p 'anr)
							(list 'sylc 'ir_pairEq (list 'Lsyl 'ir_eqcom beq)
								(list 'sylc 'ir_pairEq (list 'Lsyl 'ir_eqcom aeq) '(La1i mEqId)))))
					(define sem (list 'Lmpd q2 (list 'Lmpd (c1p 'anlr) (list 'Lsyl 'ir_semGet (g 'an4l)))))
					(define (L k) (list 'Lsyl k 'anl))
					`(exp
						(exp
							(exp
								(exp (fer_opId (exp (exp (!! ir_use a (Lsyl an3lr anll) (!! ir_use b (Lsyl fer_w64Set (Lsyl anllr (Lsyl anll anl))) (!! ir_use t (Lsyl an4l (Lsyl anll (Lsyl anl anl))) (iand (mpbird (Lsyl anl ,sem) (mpbird (Lsyl fer_w64W ,beq) ,(g 'anllr))) (ibid (exp (Lmpd ,(L (g 'anr)) (Lmpd (Lmpd (mpbid (Lsyl anr ,(L sem)) (Lsyl anl anr)) (Lmpd ,(L beq) (Lsyl fer_clMk ,(L aeq)))) (La1i fe_clFun)))) (exp (iand (mpbird (Lsyl anr ,(L sem)) (Lmpd (sylc fer_clConv ,(L (g 'anr)) anr) (Lmpd ,(L beq) (Lsyl fer_clCell ,(L aeq))))) (Lmpd (Lmpd anr (Lmpd ,(L teq) (Lsyl eal (Lsyl eal ,(L (g 'anlr)))))) (Lmpd ,(L teq) (Lmpd ,(L (c1p 'anlr)) (Lsyl fer_gateGet ,(L (g 'an4l)))))))))))))))))))))))
		(theorem F fer_opGetC ((P Hh I X class) (w set))
			#"ir_isSet Hh -> ws_w64 I -> fe_has P X fe_S0 -> fe_cl w Hh I X -> fer_op word_V P (ir_fGet (ir_tCode fe_S0)) (ir_l3 I Hh w) X"
			'(exp @ exp @ Lmpd (fer_valCode (La1i fer_s0Set) anr) @ Lmpd anlr @ Lmpd anll @ La1i
				(fer_opGetT (ir_pairIsSet ir_n1IsSet fer_s0Set))))
		(theorem F fer_opGet1u ((P Hh I class) (w set))
			#"ir_isSet Hh -> ws_w64 I -> fe_cl w Hh I c1 -> fer_op word_V P (ir_fGet (ir_tWord ir_w1)) (ir_l3 I Hh w) c1"
			'(exp @ Lmpd (La1i fer_valW1u) @ Lmpd anr @ Lmpd anl @ La1i
				(fer_opGetT (ir_pairIsSet ir_czIsSet ir_czIsSet))))
		(theorem F fer_opGet1z ((P Hh I class) (w set))
			#"ir_isSet Hh -> ws_w64 I -> fe_cl w Hh I cz -> fer_op word_V P (ir_fGet (ir_tWord ir_w1)) (ir_l3 I Hh w) cz"
			'(exp @ Lmpd (La1i fer_valW1z) @ Lmpd anr @ Lmpd anl @ La1i
				(fer_opGetT (ir_pairIsSet ir_czIsSet ir_czIsSet))))
		# `exit` with the bit 1 or 0: the run ends with exactly that bit
		(theorem F fer_xEx1 ((o r set)) #"r = c1 -> (yExit word_V o r <-> yX o r)"
			'(Lmpd (mtd (La1i fer_ne10) (exp @ sylc ir_eqtr3 anl (Lsyl (bi1i fer_num1z) anr))) @ Lmpd
				(bi2i fer_num1u) @ La1i fer_brT))
		(theorem F fer_xEx0 ((o r set)) #"r = cz -> (yExit word_V o r <-> yX o r)"
			'(Lmpd (mtd (La1i fer_ne10) (exp @ sylc ir_eqtr3 (Lsyl (bi1i fer_num1u) anr) anl)) @ Lmpd
				(bi2i fer_num1z) @ La1i fer_brF))
		(theorem F fer_xCong ((o r v set))
			#"(yExit word_V o r <-> yX o r) -> (yExit word_V o v <-> yX o v) -> r = v -> (yX o r <-> yX o v)"
			'(exp @ exp @ bitr3d anll (bitrd (Lsyl den_exitCong (Lsyl (bi1i mSetEq) anr)) anlr)))
		(define (fer-exitEq ex num st) (define rc (list 'Lsyl (list 'bi1i num) '(Lsyl anl anr)))
			`(bitrd ,ex
				(ibid
					(exp
						(!! ir_use r (La1i ,st)
							(Lsyl iex
								(iand (Lsyl (bi2i ,num) anr) (mpbid (Lmpd (sylc ir_eqtr (Lsyl anl anl) (Lsyl ir_eqcom anr)) (Lmpd (Lsyl ,ex anr) (Lsyl fer_xCong (Lsyl ,ex (Lsyl anl anl))))) (Lsyl anr anl))))))
					(Lcom12
						(!! eex r
							(Lcom12
								(exp (mpbid (Lmpd (sylc ir_eqtr ,rc (Lsyl ir_eqcom anl)) (Lmpd (Lsyl ,ex anl) (Lsyl fer_xCong (Lsyl ,ex ,rc)))) (Lsyl anr anr)))))))))
		(define (fer-wExit eq st)
			`(exp
				(!! ir_use i (Lsyl hI anl)
					(!! ir_use v (La1i ,st)
						(Lmpd (Lsyl anr anll)
							(Lcom12
								(!! eex p (!! eex b (!! eex g (!! eex q (Lcom12 (exp (bitrd (Lmpd (Lsyl an3l anr) (Lmpd (sylc den_eqR (Lsyl anlr anr) (Lsyl den_exitEq (Lsyl anlr anl))) (Lmpd (Lsyl anllr anr) (den_rExit ir_setIsSet (exp (Lmpd (sylc ir_eqtr anr (Lsyl (Lsyl anlr anl) anl)) (Lmpd (Lsyl (Lsyl anr anl) anl) (Lmpd (Lsyl (Lsyl anr anr) anl) (Lsyl fer_lkUse (Lsyl hl (Lsyl anl (Lsyl anll (Lsyl anl anl))))))))))))) (Lsyl ,eq (Lsyl anr anl)))))))))))))))
		(theorem F fer_exitEq1 ((o v set)) #"v = c1 -> (yExit word_V o v <-> fe_exit word_V c1 o)"
			(fresh (fer-exitEq 'fer_xEx1 'fer_num1u 'ir_c1IsSet)))
		(theorem F fer_exitEq0 ((o v set)) #"v = cz -> (yExit word_V o v <-> fe_exit word_V cz o)"
			(fresh (fer-exitEq 'fer_xEx0 'fer_num1z 'ir_czIsSet)))
		(theorem F fer_wExit1
			((P I G class) (H wff) (w s o set) (hI #"H -> ir_isSet I") (hl #"H -> sv_lk G I c1"))
			#"H -> fer_c (ir_exit I) G w s -> (ir_out word_V P s o <-> fe_exit word_V c1 o)"
			(fresh (fer-wExit 'fer_exitEq1 'ir_c1IsSet)))
		(theorem F fer_wExit0
			((P I G class) (H wff) (w s o set) (hI #"H -> ir_isSet I") (hl #"H -> sv_lk G I cz"))
			#"H -> fer_c (ir_exit I) G w s -> (ir_out word_V P s o <-> fe_exit word_V cz o)"
			(fresh (fer-wExit 'fer_exitEq0 'ir_czIsSet)))
		# The walker. `(fer-by n tab ul)` proves a run lemma `A0 -> .. -> A(n-1) -> (yRun (ir_den V P) c o <-> R)` with
		# `A0` the `fe_blk`, `A1` the setness of the code value, `A2` the configuration. `tab` lists `(X 'w pf)` (`pf` proves
		# `ws_w64 X` from the antecedents, `(fer-h k n)` projects `Ak`), `(X 's pf)` (setness) or `(X 'c ps ph)` (a code
		# value: setness and `fe_has P X fe_S0`). `ul` gives, in body order,
		# a `fer_op` proof per `op`, a `fer_eok` proof per `eff` and `('T pf)`/`('F pf)` with `fer_bt`/`fer_bf` per `br`.
		# Proofs refer to the antecedents and are lifted past effects; `('raw pf)` is used as is. Setness, lookups, entry
		# typing and the walk itself are automatic
		(define fer-tab (mm1-static-ref F 'R3.1.1/fe/runKit:fer-tab '()))
		(define fer-ul (mm1-static-ref F 'R3.1.1/fe/runKit:fer-ul '()))
		(define (fer-mem x l) (if (mm1-null? l) #false (if (mm1-equal? (car l) x) #true (fer-mem x (cdr l)))))
		# Unassigned metavariables read back as atoms outside the table (class variables are all in the table)
		(define-values
			(fer-any fer-hasmv fer-h fer-exps fer-lift fer-depth fer-stop fer-isdef fer-whnf fer-find)
			(letrec
				((fer-any
						(lambda (l)
							(mm1-lazy
								(if (mm1-null? l) (tac-return #false) (tac-bind (fer-hasmv (car l)) (lambda (%v16) (if (mm1-truthy %v16) (tac-return #true) (fer-any (cdr l)))))))))
					(fer-hasmv
						(lambda (e)
							(mm1-lazy
								(if (mm1-pair? e) (if (mm1-equal? (car e) 'mvar) (tac-return #true) (if (mm1-equal? (car e) 'cv) (tac-return #false) (fer-any (cdr e)))) (if (mm1-atom? e) (tac-bind (tac-bind (mm1-get! fer-tab) (lambda (%v19) (tac-return (fer-find e %v19)))) (lambda (%v20) (tac-return (mm1-not %v20)))) (tac-return #true))))))
					(fer-h
						(lambda (k n)
							(if (= n 1) 'Lid (if (= k (- n 1)) 'anr (list 'Lsyl (fer-h k (- n 1)) 'anl)))))
					(fer-exps (lambda (n body) (if (<= n 1) body (list 'exp (fer-exps (- n 1) body)))))
					(fer-lift (lambda (p d) (if (= d 0) p (list 'Lsyl (fer-lift p (- d 1)) 'anl))))
					(fer-depth
						(lambda (H)
							(let ((%m20 H))
								(cond ((and (mm1-pair? %m20) (mm1-equal? (car %m20) 'wa) (mm1-pair? (cdr %m20)) (mm1-pair? (cdr (cdr %m20))) (mm1-pair? (car (cdr (cdr %m20)))) (mm1-equal? (car (car (cdr (cdr %m20)))) 'fe_up) (mm1-null? (cdr (cdr (cdr %m20))))) (let* ((A (car (cdr %m20)))) (+ 1 (fer-depth A)))) (#true 0) (else (error "match: no arm matches" %m20))))))
					(fer-stop
						'(ir_pair cz mz c1 c2 cv ms mvar ir_op ir_eff ir_jmp ir_br ir_exit ir_kOp ir_kEff
							ir_kJmp))
					(fer-isdef
						(lambda (f)
							(mm1-lazy
								(tac-bind (mm1-get-decl f) (lambda (%m22) (cond ((and (mm1-pair? %m22) (mm1-equal? (car %m22) 'def)) (tac-return #true)) (#true (tac-return #false)) (else (mm1-error "match: no arm matches" %m22))))))))
					(fer-whnf
						(lambda (e)
							(mm1-lazy
								(if (mm1-pair? e) (if (mm1-truthy (fer-mem (car e) fer-stop)) (tac-return e) (tac-bind (fer-isdef (car e)) (lambda (%v27) (if (mm1-truthy %v27) (tac-bind (sem-unfold (car e) (cdr e)) (lambda (%v26) (fer-whnf %v26))) (tac-return e))))) (tac-return e)))))
					(fer-find
						(lambda (x l)
							(if (mm1-null? l) #false
								(if (mm1-equal? (car (car l)) x) (cdr (car l)) (fer-find x (cdr l)))))))
				(values fer-any fer-hasmv fer-h fer-exps fer-lift fer-depth fer-stop fer-isdef fer-whnf
					fer-find)))
		(define (fer-entry x)
			(mm1-lazy
				(tac-bind (tac-bind (mm1-get! fer-tab) (lambda (%v29) (tac-return (fer-find x %v29))))
					(lambda (r)
						(tac-return
							(if (mm1-truthy r) r
								(error (string-append "fer-walk: no table entry for " (mm1-string x)))))))))
		(define (fer-set e d)
			(mm1-lazy
				(if (mm1-atom? e)
					(tac-bind (fer-entry e)
						(lambda (%m38)
							(cond
								((and (mm1-pair? %m38) (mm1-equal? (car %m38) 'w) (mm1-pair? (cdr %m38)) (mm1-null? (cdr (cdr %m38)))) (let* ((p (car (cdr %m38)))) (tac-return (list 'Lsyl 'fer_w64Set (fer-lift p d)))))
								((and (mm1-pair? %m38) (mm1-equal? (car %m38) 's) (mm1-pair? (cdr %m38)) (mm1-null? (cdr (cdr %m38)))) (let* ((p (car (cdr %m38)))) (tac-return (fer-lift p d))))
								((and (mm1-pair? %m38) (mm1-equal? (car %m38) 'c) (mm1-pair? (cdr %m38)) (mm1-pair? (cdr (cdr %m38))) (mm1-null? (cdr (cdr (cdr %m38))))) (let* ((p (car (cdr %m38)))) (tac-return (fer-lift p d))))
								(else (mm1-error "match: no arm matches" %m38)))))
					(let ((%m39 e))
						(cond
							((and (mm1-pair? %m39) (mm1-equal? (car %m39) 'cv) (mm1-pair? (cdr %m39)) (mm1-null? (cdr (cdr %m39))))
								(tac-return '(La1i ir_setIsSet)))
							((and (mm1-pair? %m39) (mm1-equal? (car %m39) 'cz) (mm1-null? (cdr %m39)))
								(tac-return '(La1i ir_czIsSet)))
							((and (mm1-pair? %m39) (mm1-equal? (car %m39) 'mz) (mm1-null? (cdr %m39)))
								(tac-return '(La1i ir_czIsSet)))
							((and (mm1-pair? %m39) (mm1-equal? (car %m39) 'c1) (mm1-null? (cdr %m39)))
								(tac-return '(La1i ir_c1IsSet)))
							((and (mm1-pair? %m39) (mm1-equal? (car %m39) 'ms) (mm1-pair? (cdr %m39)) (mm1-pair? (car (cdr %m39))) (mm1-equal? (car (car (cdr %m39))) 'mz) (mm1-null? (cdr (car (cdr %m39)))) (mm1-null? (cdr (cdr %m39))))
								(tac-return '(La1i ir_c1IsSet)))
							((and (mm1-pair? %m39) (mm1-equal? (car %m39) 'ms) (mm1-pair? (cdr %m39)) (mm1-pair? (car (cdr %m39))) (mm1-equal? (car (car (cdr %m39))) 'cz) (mm1-null? (cdr (car (cdr %m39)))) (mm1-null? (cdr (cdr %m39))))
								(tac-return '(La1i ir_c1IsSet)))
							((and (mm1-pair? %m39) (mm1-equal? (car %m39) 'c2) (mm1-null? (cdr %m39)))
								(tac-return '(La1i (fer_w64Set fer_w64two))))
							((and (mm1-pair? %m39) (mm1-equal? (car %m39) 'ms) (mm1-pair? (cdr %m39)) (mm1-null? (cdr (cdr %m39))))
								(tac-bind (tac-bind (ws-natp e) (lambda (%v41) (tac-return (list 'ws_natSet %v41)))) (lambda (%v42) (tac-return (list 'La1i %v42)))))
							((and (mm1-pair? %m39) (mm1-equal? (car %m39) 'ws_pr) (mm1-pair? (cdr %m39)) (mm1-pair? (cdr (cdr %m39))) (mm1-null? (cdr (cdr (cdr %m39)))))
								(let* ((a (car (cdr %m39))) (b (car (cdr (cdr %m39))))) (tac-bind (fer-set a d) (lambda (%v43) (tac-bind (fer-set b d) (lambda (%v44) (tac-return (list 'sylc 'ws_prSet %v43 %v44))))))))
							((and (mm1-pair? %m39) (mm1-equal? (car %m39) 'ir_pair) (mm1-pair? (cdr %m39)) (mm1-pair? (cdr (cdr %m39))) (mm1-null? (cdr (cdr (cdr %m39)))))
								(let* ((a (car (cdr %m39))) (b (car (cdr (cdr %m39))))) (tac-bind (fer-set a d) (lambda (%v45) (tac-bind (fer-set b d) (lambda (%v46) (tac-return (list 'fer_pairSetd %v45 %v46))))))))
							((mm1-pair? %m39)
								(let* ((f (car %m39)) (args (cdr %m39))) (tac-bind (sem-unfold f args) (lambda (%v47) (fer-set %v47 d)))))
							(else (mm1-error "match: no arm matches" %m39)))))))
		(define (fer-pop)
			(mm1-lazy
				(tac-bind (mm1-get! fer-ul)
					(lambda (l)
						(if (mm1-null? l) (mm1-error "fer-walk: user list exhausted")
							(tac-bind (mm1-set! fer-ul (cdr l)) (lambda (%_) (tac-return (car l)))))))))
		(define (fer-user d)
			(mm1-lazy
				(tac-bind (fer-pop)
					(lambda (%m48)
						(cond
							((and (mm1-pair? %m48) (mm1-equal? (car %m48) 'raw) (mm1-pair? (cdr %m48)) (mm1-null? (cdr (cdr %m48))))
								(let* ((p (car (cdr %m48)))) (tac-return p)))
							(#true (let* ((p %m48)) (tac-return (fer-lift p d))))
							(else (mm1-error "match: no arm matches" %m48)))))))
		# State binders are named here: `refine` leaves them unassigned and out of `get-mvars`. MMB allows 55 bound
		# variables, so states alternate between 2 names (each step binds only its own state and the previous one) and
		# the dummies of unfolded definitions cycle through a pool of 20; `mm0-c` rechecks the result
		(define fer-sts (mm1-static-ref F 'R3.1.1/fe/runKit:fer-sts '()))
		(define fer-pool (mm1-static-ref F 'R3.1.1/fe/runKit:fer-pool '()))
		(define fer-nst (mm1-static-ref F 'R3.1.1/fe/runKit:fer-nst 0))
		(define (fer-st)
			(mm1-lazy
				(tac-bind
					(tac-bind (tac-bind (mm1-get! fer-nst) (lambda (%v54) (tac-return (- 1 %v54))))
						(lambda (%v55) (mm1-set! fer-nst %v55)))
					(lambda (%_)
						(tac-bind (mm1-get! fer-nst)
							(lambda (%v56)
								(tac-bind (mm1-get! fer-sts) (lambda (%v57) (tac-return (nth %v56 %v57))))))))))
		(define (fer-mkpool k)
			(if (= k 0) '()
				(cons (mm1-dummy (string->symbol (string-append "aux" (mm1-string k))) 'set)
					(fer-mkpool (- k 1)))))
		(define (fer-exv R)
			(let ((%m57 R))
				(cond
					((and (mm1-pair? %m57) (mm1-equal? (car %m57) 'wex) (mm1-pair? (cdr %m57))
							(mm1-pair? (cdr (cdr %m57))) (mm1-null? (cdr (cdr (cdr %m57)))))
						(let* ((u (car (cdr %m57)))) u)) (else (error "match: no arm matches" %m57)))))
		(define (fer-step ty)
			(mm1-lazy
				(let ((%m95 ty))
					(cond
						((and (mm1-pair? %m95) (mm1-equal? (car %m95) 'wi) (mm1-pair? (cdr %m95))
								(mm1-pair? (cdr (cdr %m95))) (mm1-pair? (car (cdr (cdr %m95))))
								(mm1-equal? (car (car (cdr (cdr %m95)))) 'ir_isSet)
								(mm1-pair? (cdr (car (cdr (cdr %m95)))))
								(mm1-null? (cdr (cdr (car (cdr (cdr %m95))))))
								(mm1-null? (cdr (cdr (cdr %m95)))))
							(let* ((H (car (cdr %m95))) (X (car (cdr (car (cdr (cdr %m95)))))))
								(tac-bind (fer-hasmv X) (lambda (%v98) (if (mm1-truthy %v98) (tac-return 'later) (tac-bind (fer-set X (fer-depth H)) (lambda (%v97) (mm1-refine %v97))))))))
						((and (mm1-pair? %m95) (mm1-equal? (car %m95) 'wi) (mm1-pair? (cdr %m95))
								(mm1-pair? (cdr (cdr %m95))) (mm1-pair? (car (cdr (cdr %m95))))
								(mm1-equal? (car (car (cdr (cdr %m95)))) 'sv_lk)
								(mm1-pair? (cdr (car (cdr (cdr %m95)))))
								(mm1-pair? (cdr (cdr (car (cdr (cdr %m95))))))
								(mm1-pair? (cdr (cdr (cdr (car (cdr (cdr %m95)))))))
								(mm1-null? (cdr (cdr (cdr (cdr (car (cdr (cdr %m95))))))))
								(mm1-null? (cdr (cdr (cdr %m95)))))
							(let*
								((H (car (cdr %m95))) (G (car (cdr (car (cdr (cdr %m95)))))) (I (car (cdr (cdr (car (cdr (cdr %m95))))))) (X (car (cdr (cdr (cdr (car (cdr (cdr %m95)))))))))
								(tac-bind (fer-hasmv G) (lambda (%v100) (if (mm1-truthy %v100) (tac-return 'later) (tac-bind (fer-whnf I) (lambda (%m98) (cond ((and (mm1-pair? %m98) (mm1-equal? (car %m98) 'cz) (mm1-null? (cdr %m98))) (mm1-refine '(fer_lk0d _ _))) (#true (mm1-refine '(fer_lkSd _ _ _ _))) (else (mm1-error "match: no arm matches" %m98))))))))))
						((and (mm1-pair? %m95) (mm1-equal? (car %m95) 'wi) (mm1-pair? (cdr %m95))
								(mm1-pair? (cdr (cdr %m95))) (mm1-pair? (car (cdr (cdr %m95))))
								(mm1-equal? (car (car (cdr (cdr %m95)))) 'fer_ty)
								(mm1-pair? (cdr (car (cdr (cdr %m95)))))
								(mm1-pair? (cdr (cdr (car (cdr (cdr %m95))))))
								(mm1-pair? (cdr (cdr (cdr (car (cdr (cdr %m95)))))))
								(mm1-pair? (cdr (cdr (cdr (cdr (car (cdr (cdr %m95))))))))
								(mm1-null? (cdr (cdr (cdr (cdr (cdr (car (cdr (cdr %m95)))))))))
								(mm1-null? (cdr (cdr (cdr %m95)))))
							(let*
								((H (car (cdr %m95))) (V (car (cdr (car (cdr (cdr %m95)))))) (P (car (cdr (cdr (car (cdr (cdr %m95))))))) (E (car (cdr (cdr (cdr (car (cdr (cdr %m95)))))))) (S (car (cdr (cdr (cdr (cdr (car (cdr (cdr %m95))))))))))
								(tac-bind (fer-whnf S) (lambda (%m100) (cond ((and (mm1-pair? %m100) (mm1-equal? (car %m100) 'cz) (mm1-null? (cdr %m100))) (mm1-refine '(La1i fer_tyNil))) (#true (mm1-refine '(fer_tyCons _ _ _ _ _ _))) (else (mm1-error "match: no arm matches" %m100)))))))
						((and (mm1-pair? %m95) (mm1-equal? (car %m95) 'wi) (mm1-pair? (cdr %m95))
								(mm1-pair? (cdr (cdr %m95))) (mm1-pair? (car (cdr (cdr %m95))))
								(mm1-equal? (car (car (cdr (cdr %m95)))) 'fer_val)
								(mm1-pair? (cdr (car (cdr (cdr %m95)))))
								(mm1-pair? (cdr (cdr (car (cdr (cdr %m95))))))
								(mm1-pair? (cdr (cdr (cdr (car (cdr (cdr %m95)))))))
								(mm1-pair? (cdr (cdr (cdr (cdr (car (cdr (cdr %m95))))))))
								(mm1-null? (cdr (cdr (cdr (cdr (cdr (car (cdr (cdr %m95)))))))))
								(mm1-null? (cdr (cdr (cdr %m95)))))
							(let*
								((H (car (cdr %m95))) (V (car (cdr (car (cdr (cdr %m95)))))) (P (car (cdr (cdr (car (cdr (cdr %m95))))))) (T (car (cdr (cdr (cdr (car (cdr (cdr %m95)))))))) (X (car (cdr (cdr (cdr (cdr (car (cdr (cdr %m95))))))))))
								(if (mm1-atom? X) (tac-bind (fer-entry X) (lambda (%m101) (cond ((and (mm1-pair? %m101) (mm1-equal? (car %m101) 'w) (mm1-pair? (cdr %m101)) (mm1-null? (cdr (cdr %m101)))) (let* ((p (car (cdr %m101)))) (mm1-refine (list 'Lsyl 'fer_valW64 (fer-lift p (fer-depth H)))))) ((and (mm1-pair? %m101) (mm1-equal? (car %m101) 'c) (mm1-pair? (cdr %m101)) (mm1-pair? (cdr (cdr %m101))) (mm1-null? (cdr (cdr (cdr %m101))))) (let* ((q (car (cdr (cdr %m101))))) (mm1-refine (list 'fer_valCode '_ (fer-lift q (fer-depth H)))))) (else (mm1-error "match: no arm matches" %m101))))) (let ((%m102 X)) (cond ((and (mm1-pair? %m102) (or (and (mm1-equal? (car %m102) 'mz)) (and (mm1-equal? (car %m102) 'cz))) (mm1-null? (cdr %m102))) (mm1-refine '(La1i (fer_valW64 fer_w64z)))) (else (mm1-error "match: no arm matches" %m102)))))))
						((and (mm1-pair? %m95) (mm1-equal? (car %m95) 'wi) (mm1-pair? (cdr %m95))
								(mm1-pair? (cdr (cdr %m95))) (mm1-pair? (car (cdr (cdr %m95))))
								(mm1-equal? (car (car (cdr (cdr %m95)))) 'fer_last)
								(mm1-pair? (cdr (car (cdr (cdr %m95)))))
								(mm1-pair? (cdr (cdr (car (cdr (cdr %m95))))))
								(mm1-null? (cdr (cdr (cdr (car (cdr (cdr %m95)))))))
								(mm1-null? (cdr (cdr (cdr %m95)))))
							(let*
								((H (car (cdr %m95))) (E (car (cdr (car (cdr (cdr %m95)))))) (w (car (cdr (cdr (car (cdr (cdr %m95))))))))
								(tac-bind (fer-whnf E) (lambda (%m103) (cond ((and (mm1-pair? %m103) (mm1-equal? (car %m103) 'ir_pair) (mm1-pair? (cdr %m103)) (mm1-pair? (cdr (cdr %m103))) (mm1-null? (cdr (cdr (cdr %m103))))) (let* ((a (car (cdr %m103))) (b (car (cdr (cdr %m103))))) (tac-bind (fer-whnf b) (lambda (%m104) (cond ((and (mm1-pair? %m104) (mm1-equal? (car %m104) 'cz) (mm1-null? (cdr %m104))) (mm1-refine '(La1i fer_lastOne))) (#true (mm1-refine '(fer_lastCons _ _ _ _))) (else (mm1-error "match: no arm matches" %m104))))))) (else (mm1-error "match: no arm matches" %m103)))))))
						((and (mm1-pair? %m95) (mm1-equal? (car %m95) 'wi) (mm1-pair? (cdr %m95))
								(mm1-pair? (cdr (cdr %m95))) (mm1-pair? (car (cdr (cdr %m95))))
								(mm1-equal? (car (car (cdr (cdr %m95)))) 'wi)
								(mm1-pair? (cdr (car (cdr (cdr %m95)))))
								(mm1-pair? (car (cdr (car (cdr (cdr %m95))))))
								(mm1-equal? (car (car (cdr (car (cdr (cdr %m95)))))) 'fer_c)
								(mm1-pair? (cdr (car (cdr (car (cdr (cdr %m95)))))))
								(mm1-pair? (cdr (cdr (car (cdr (car (cdr (cdr %m95))))))))
								(mm1-pair? (cdr (cdr (cdr (car (cdr (car (cdr (cdr %m95)))))))))
								(mm1-pair? (cdr (cdr (cdr (cdr (car (cdr (car (cdr (cdr %m95))))))))))
								(mm1-null? (cdr (cdr (cdr (cdr (cdr (car (cdr (car (cdr (cdr %m95)))))))))))
								(mm1-pair? (cdr (cdr (car (cdr (cdr %m95))))))
								(mm1-pair? (car (cdr (cdr (car (cdr (cdr %m95)))))))
								(mm1-equal? (car (car (cdr (cdr (car (cdr (cdr %m95))))))) 'wb)
								(mm1-pair? (cdr (car (cdr (cdr (car (cdr (cdr %m95))))))))
								(mm1-pair? (cdr (cdr (car (cdr (cdr (car (cdr (cdr %m95)))))))))
								(mm1-null? (cdr (cdr (cdr (car (cdr (cdr (car (cdr (cdr %m95))))))))))
								(mm1-null? (cdr (cdr (cdr (car (cdr (cdr %m95)))))))
								(mm1-null? (cdr (cdr (cdr %m95)))))
							(let*
								((H (car (cdr %m95))) (B (car (cdr (car (cdr (car (cdr (cdr %m95)))))))) (G (car (cdr (cdr (car (cdr (car (cdr (cdr %m95))))))))) (w (car (cdr (cdr (cdr (car (cdr (car (cdr (cdr %m95)))))))))) (s (car (cdr (cdr (cdr (cdr (car (cdr (car (cdr (cdr %m95))))))))))) (R (car (cdr (cdr (car (cdr (cdr (car (cdr (cdr %m95)))))))))))
								(let ((d (fer-depth H))) (tac-bind (fer-whnf B) (lambda (%m105) (cond ((and (mm1-pair? %m105) (mm1-equal? (car %m105) 'ir_exit)) (let ((%m106 R)) (cond ((and (mm1-pair? %m106) (mm1-equal? (car %m106) 'fe_exit) (mm1-pair? (cdr %m106)) (mm1-pair? (cdr (cdr %m106))) (mm1-pair? (cdr (cdr (cdr %m106)))) (mm1-null? (cdr (cdr (cdr (cdr %m106)))))) (let* ((X (car (cdr (cdr %m106))))) (tac-bind (fer-whnf X) (lambda (%m107) (cond ((and (mm1-pair? %m107) (mm1-equal? (car %m107) 'c1) (mm1-null? (cdr %m107))) (mm1-refine '(fer_wExit1 _ _))) ((and (mm1-pair? %m107) (mm1-equal? (car %m107) 'cz) (mm1-null? (cdr %m107))) (mm1-refine '(fer_wExit0 _ _))) (else (mm1-error "match: no arm matches" %m107))))))) (else (mm1-error "match: no arm matches" %m106))))) ((and (mm1-pair? %m105) (mm1-equal? (car %m105) 'ir_op)) (tac-bind (tac-bind (fer-st) (lambda (%v109) (tac-return (list '!! 'fer_wOp %v109 '_ '_ '_ '_)))) (lambda (%v110) (mm1-refine %v110)))) ((and (mm1-pair? %m105) (mm1-equal? (car %m105) 'ir_eff)) (tac-bind (tac-bind (fer-st) (lambda (%v111) (tac-return (list '!! 'fer_wEff %v111 '_ '_ '_ '_)))) (lambda (%v112) (mm1-refine %v112)))) ((and (mm1-pair? %m105) (mm1-equal? (car %m105) 'ir_jmp)) (tac-bind (tac-bind (fer-st) (lambda (%v113) (tac-return (list '!! 'fer_wJmp %v113 '_ '_ '_)))) (lambda (%v114) (mm1-refine %v114)))) ((and (mm1-pair? %m105) (mm1-equal? (car %m105) 'ir_br)) (tac-bind (fer-pop) (lambda (%m114) (cond ((and (mm1-pair? %m114) (mm1-equal? (car %m114) 'T) (mm1-pair? (cdr %m114)) (mm1-null? (cdr (cdr %m114)))) (let* ((p (car (cdr %m114)))) (tac-bind (tac-bind (fer-st) (lambda (%v116) (tac-return (list '!! 'fer_wBrT %v116 '_ '_ '_ '_ '_ (fer-lift p d) '_)))) (lambda (%v117) (mm1-refine %v117))))) ((and (mm1-pair? %m114) (mm1-equal? (car %m114) 'F) (mm1-pair? (cdr %m114)) (mm1-null? (cdr (cdr %m114)))) (let* ((p (car (cdr %m114)))) (tac-bind (tac-bind (fer-st) (lambda (%v118) (tac-return (list '!! 'fer_wBrF %v118 '_ '_ '_ '_ '_ (fer-lift p d) '_)))) (lambda (%v119) (mm1-refine %v119))))) (else (mm1-error "match: no arm matches" %m114)))))) (else (mm1-error "match: no arm matches" %m105))))))))
						((and (mm1-pair? %m95) (mm1-equal? (car %m95) 'wi) (mm1-pair? (cdr %m95))
								(mm1-pair? (cdr (cdr %m95))) (mm1-pair? (car (cdr (cdr %m95))))
								(mm1-equal? (car (car (cdr (cdr %m95)))) 'wi)
								(mm1-pair? (cdr (car (cdr (cdr %m95)))))
								(mm1-pair? (car (cdr (car (cdr (cdr %m95))))))
								(mm1-equal? (car (car (cdr (car (cdr (cdr %m95)))))) 'fer_a)
								(mm1-pair? (cdr (car (cdr (car (cdr (cdr %m95)))))))
								(mm1-pair? (cdr (cdr (car (cdr (car (cdr (cdr %m95))))))))
								(mm1-pair? (cdr (cdr (cdr (car (cdr (car (cdr (cdr %m95)))))))))
								(mm1-pair? (cdr (cdr (cdr (cdr (car (cdr (car (cdr (cdr %m95))))))))))
								(mm1-pair? (cdr (cdr (cdr (cdr (cdr (car (cdr (car (cdr (cdr %m95)))))))))))
								(mm1-null? (cdr (cdr (cdr (cdr (cdr (cdr (car (cdr (car (cdr (cdr %m95))))))))))))
								(mm1-pair? (cdr (cdr (car (cdr (cdr %m95))))))
								(mm1-pair? (car (cdr (cdr (car (cdr (cdr %m95)))))))
								(mm1-equal? (car (car (cdr (cdr (car (cdr (cdr %m95))))))) 'wb)
								(mm1-pair? (cdr (car (cdr (cdr (car (cdr (cdr %m95))))))))
								(mm1-pair? (cdr (cdr (car (cdr (cdr (car (cdr (cdr %m95)))))))))
								(mm1-null? (cdr (cdr (cdr (car (cdr (cdr (car (cdr (cdr %m95))))))))))
								(mm1-null? (cdr (cdr (cdr (car (cdr (cdr %m95)))))))
								(mm1-null? (cdr (cdr (cdr %m95)))))
							(let*
								((H (car (cdr %m95))) (B (car (cdr (car (cdr (car (cdr (cdr %m95)))))))) (G (car (cdr (cdr (car (cdr (car (cdr (cdr %m95))))))))) (Q (car (cdr (cdr (cdr (car (cdr (car (cdr (cdr %m95)))))))))) (w (car (cdr (cdr (cdr (cdr (car (cdr (car (cdr (cdr %m95))))))))))) (s (car (cdr (cdr (cdr (cdr (cdr (car (cdr (car (cdr (cdr %m95)))))))))))) (R (car (cdr (cdr (car (cdr (cdr (car (cdr (cdr %m95)))))))))))
								(let ((d (fer-depth H))) (tac-bind (fer-whnf B) (lambda (%m119) (cond ((and (mm1-pair? %m119) (mm1-equal? (car %m119) 'ir_pair) (mm1-pair? (cdr %m119)) (mm1-pair? (cdr (cdr %m119))) (mm1-null? (cdr (cdr (cdr %m119))))) (let* ((X (car (cdr %m119))) (K (car (cdr (cdr %m119))))) (tac-bind (fer-whnf X) (lambda (%m120) (cond ((and (mm1-pair? %m120) (mm1-equal? (car %m120) 'cz) (mm1-null? (cdr %m120))) (tac-bind (fer-whnf K) (lambda (%m121) (cond ((and (mm1-pair? %m121) (mm1-equal? (car %m121) 'ir_kOp)) (tac-bind (tac-bind (fer-st) (lambda (%v123) (tac-bind (fer-user d) (lambda (%v124) (tac-return (list '!! 'fer_wKOp %v123 '_ '_ '_ %v124 '_)))))) (lambda (%v125) (mm1-refine %v125)))) ((and (mm1-pair? %m121) (mm1-equal? (car %m121) 'ir_kEff)) (tac-bind (tac-bind (fer-st) (lambda (%v126) (tac-bind (fer-user d) (lambda (%v127) (tac-return (list '!! 'fer_wSet (fer-exv R) %v126 '_ %v127 '_)))))) (lambda (%v128) (mm1-refine %v128)))) ((and (mm1-pair? %m121) (mm1-equal? (car %m121) 'ir_kJmp)) (mm1-refine '(fer_wKJmp _ _ _))) (else (mm1-error "match: no arm matches" %m121)))))) (#true (tac-bind (tac-bind (fer-st) (lambda (%v129) (tac-return (list '!! 'fer_wArg %v129 '_ '_ '_ '_ '_ '_)))) (lambda (%v130) (mm1-refine %v130)))) (else (mm1-error "match: no arm matches" %m120))))))) (else (mm1-error "match: no arm matches" %m119))))))))
						(#true
							(tac-bind
								(tac-bind (mm1-pp ty) (lambda (%v131) (tac-return (string-append "fer-walk: unexpected goal " %v131))))
								(lambda (%v132) (mm1-error %v132))))
						(else (mm1-error "match: no arm matches" %m95))))))
		(define fer-cnt (mm1-static-ref F 'R3.1.1/fe/runKit:fer-cnt 0))
		(define fer-max (mm1-static-ref F 'R3.1.1/fe/runKit:fer-max 100000))
		(define (fer-loop n)
			(mm1-lazy
				(tac-bind (mm1-get-goals)
					(lambda (%m144)
						(cond ((mm1-null? %m144) (tac-return mm1-undef))
							((mm1-pair? %m144)
								(let* ((g (car %m144)) (gs (cdr %m144))) (tac-bind (tac-bind (mm1-get! fer-cnt) (lambda (%v146) (tac-bind (mm1-get! fer-max) (lambda (%v147) (tac-return (> %v146 %v147)))))) (lambda (%v156) (if (mm1-truthy %v156) (tac-return mm1-undef) (tac-bind (tac-bind (mm1-get! g) (lambda (%v148) (tac-return (mm1-goal? %v148)))) (lambda (%v155) (if (mm1-truthy %v155) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-goal-type g) (lambda (%v149) (sv-deref %v149))) (lambda (%v150) (fer-step %v150))) (lambda (%v151) (tac-return (mm1-equal? %v151 'later)))) (lambda (%v154) (if (mm1-truthy %v154) (if (> n 100) (mm1-error "fer-walk: stuck") (tac-bind (mm1-apply-variadic%m (mm1-efn mm1-set-goals) (sem-app gs (list g))) (lambda (%_) (fer-loop (+ n 1))))) (tac-bind (tac-bind (tac-bind (mm1-get! fer-cnt) (lambda (%v152) (tac-return (+ %v152 1)))) (lambda (%v153) (mm1-set! fer-cnt %v153))) (lambda (%_) (fer-loop 0)))))) (tac-bind (mm1-apply-variadic%m (mm1-efn mm1-set-goals) gs) (lambda (%_) (fer-loop n)))))))))))
							(else (mm1-error "match: no arm matches" %m144)))))))
		(define (fer-by n tab ul)
			(mm1-lazy
				(tac-bind (mm1-set! fer-tab tab)
					(lambda (%_)
						(tac-bind (mm1-set! fer-ul ul)
							(lambda (%_)
								(tac-bind (mm1-set! fer-cnt 0) (lambda (%_) (tac-bind (mm1-set! fer-sts (list (mm1-dummy 'stA 'set) (mm1-dummy 'stB 'set))) (lambda (%_) (tac-bind (mm1-set! fer-pool (fer-mkpool 20)) (lambda (%_) (tac-bind (tac-bind (tac-bind (tac-bind (fer-st) (lambda (%v172) (tac-return (list '!! 'fer_den %v172 (fer-h 0 n) (fer-h 2 n) (fer-h 1 n) '_ '_ '_ '_ '_ '_)))) (lambda (%v173) (tac-return (fer-exps n %v173)))) (lambda (%v174) (mm1-refine %v174))) (lambda (%_) (tac-bind (fer-loop 0) (lambda (%_) (tac-bind (mm1-ref! 0) (lambda (k) (tac-bind (tac-bind (mm1-get-mvars) (lambda (%v186) (mm1-map (mm1-efn (lambda (v) (mm1-lazy (tac-bind (tac-bind (tac-bind (mm1-get! k) (lambda (%v175) (tac-return (+ %v175 1)))) (lambda (%v176) (mm1-set! k %v176))) (lambda (%_) (tac-bind (let ((%m176 v)) (cond ((mm1-mvar? %m176) (let* ((s (mm1-mvar-sort %m176))) (if (mm1-equal? s 'set) (tac-bind (tac-bind (mm1-get! k) (lambda (%v178) (tac-return (modulo %v178 20)))) (lambda (%v179) (tac-bind (mm1-get! fer-pool) (lambda (%v180) (tac-return (nth %v179 %v180)))))) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-get! k) (lambda (%v181) (tac-return (mm1-string %v181)))) (lambda (%v182) (tac-return (string-append "auy" %v182)))) (lambda (%v183) (tac-return (string->symbol %v183)))) (lambda (%v184) (tac-return (mm1-dummy %v184 s))))))) (else (mm1-error "match: no arm matches" %m176)))) (lambda (%v185) (mm1-set! v %v185)))))))) %v186))) (lambda (%_) (tac-return mm1-undef)))))))))))))))))))))))
