# A group of lambdas: the frame, then a closure for each lambda, which points to the frame and is written into its slot
(define-library (frontend lisp lower proof group)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY set-of-types)
		(only (frontend sx text terms) eqs)
		(only (frontend sx source match) ind-by)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp lower proof within) step-of)
		(only (frontend lisp lower proof cells) set-code-set set-slot-set name-it-set)
		(only (frontend lisp lower proof aside) set-in-set)
		(prefix (only (frontend lisp lower proof closure) F) frontend/lisp/lower/proof/closure:)
		(prefix (only (frontend lisp lower proof aside) F) frontend/lisp/lower/proof/aside:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/group"))
		(import-unit F frontend/lisp/lower/proof/closure:F)
		(import-unit F frontend/lisp/lower/proof/aside:F)
		(define V 'xSetS)
		(define object (pS (num 1) V))
		(define sig-set (set-of-types (list ANY ANY ANY)))

		# -- The environment of a group
		(theorem F lzGroupRowI ((C H I T class) (bound x g z a n r j b set))
			(flat #"E. x (T = lz_mEnv x lm_nil \/ E. g E. z (
				(lz_slot H x mz z /\ lz_mEnv z g e. I) /\ (
					E. a E. n ((T = lz_mEnv x (lm_pair (ll_args a) g) /\ lz_word H x (lz_isArgs n)) /\ (ll_drop a n lm_nil /\ lz_mList x u1 a e. I)) \/
					E. r ((T = lz_mEnv x (lm_pair (ll_group r) g) /\ lz_word H x lz_isGroup) /\
						A. j A. n A. b (pr j (pr n b) e. r -> lz_member C H x j n b))))) -> lz_envRow C H I T") 'Lid)
		(def F local lzGroupHas ((C H X R class) (dummy j n b set)) wff #"A. j A. n A. b (pr j (pr n b) e. R -> lz_member C H X j n b)")
		(theorem F lzGroupHasE ((C H X R class) (bound j n b set)) #"lzGroupHas C H X R -> A. j A. n A. b (pr j (pr n b) e. R -> lz_member C H X j n b)" 'Lid)
		(theorem F lzGroupHasI ((C H X R class) (bound j n b set)) #"A. j A. n A. b (pr j (pr n b) e. R -> lz_member C H X j n b) -> lzGroupHas C H X R" 'Lid)
		(define (group-text x g z r)
			(str "(lz_word H " x #" lz_isGroup /\ (lz_slot H " x " mz " z #" /\ lz_env Y C H " z " " g ")) /\\ lzGroupHas C H " x " " r " -> lz_env Y C H " x " (lm_pair (ll_group " r ") " g ")"))
		(theorem F lzGroupEnv ((Y C H class) (bound x g z a n r j b i x1 y set)) (group-text "x" "g" "z" "r")
			(let ((g (λ path (apply pth (cons (up 3) path)))))
				`(Lmpd (La1i ,(pS (num 1) V (num 2) (pS (num 1) V) V)) (Lmpd ,(pth 'anl 'anr 'anr) (!! sx_indI1c x1 y (exp (exp (!! iald i (exp
					(Lsyl (bi2i lzRowAt) (orld (orrd (Lsyl (!! lzGroupRowI x g z a n r j b) ,(ex '(x) `(orrd ,(ex '(g z)
						`(iand (iand ,(g 'anl 'anr 'anl) (Lsyl sktMem (iand ,(at 3 1) ,(at 3 3))))
							(orrd ,(ex '(r) `(iand (iand ,(at 3 2) ,(g 'anl 'anl)) (Lsyl (!! lzGroupHasE j n b) ,(g 'anr))))))))))))))))))))))
		(theorem F lzGroupEnvC ((Y C H X G Z R class) (x g z r set))
			(str #"(x = X /\ g = G) /\ (z = Z /\ r = R) -> ((" (group-text "x" "g" "z" "r") ") <-> (" (group-text "X" "G" "Z" "R") "))") (proof (by congr)))
		(theorem F pub lz_groupIs ((Y C H X G Z R class) (bound j n b set) (hX #"xSet X") (hG #"xSet G") (hZ #"xSet Z") (hR #"xSet R"))
			(flat #"(lz_word H X lz_isGroup /\ (lz_slot H X mz Z /\ lz_env Y C H Z G)) /\ A. j A. n A. b (pr j (pr n b) e. R -> lz_member C H X j n b) ->
				lz_env Y C H X (lm_pair (ll_group R) G)")
			(wits '((x hX) (g hG) (z hZ) (r hR))
				`(Lmpd (Lsyl (anim2 (!! lzGroupHasI j n b)) ,(up 4))
					(mpbid (Lsyl lzGroupEnvC (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4)))) (La1i (!! lzGroupEnv x g z a1 n1 r j1 b1 i x1 y))))))

		# -- The lambdas
		(def F lz_lams ((R L class) (dummy j v w set)) wff
			(flat #"(pNat L /\ paLT (ms L) word_mod64) /\ (A. j A. v (pr j v e. R -> pNat j /\ paLT j L) /\
				A. j A. v A. w (pr j v e. R /\ pr j w e. R -> v = w))"))
		(theorem F lzGroupLength ((R L class)) #"lz_lams R L -> pNat L /\ paLT (ms L) word_mod64" (named 'anl))
		(theorem F lzGroupIn1 ((R L class) (bound j v set)) #"lz_lams R L -> pr j v e. R -> pNat j /\ paLT j L" (named (all-of '(j v) (pth 'anr 'anl))))
		(theorem F lzGroupOne1 ((R L class) (bound j v w set)) #"lz_lams R L -> pr j v e. R /\ pr j w e. R -> v = w" (named (all-of '(j v w) (pth 'anr 'anr))))
		(theorem F lzGroupPlaceC ((R V W class) (j i set)) #"i = j /\ V = W -> (pr i V e. R <-> pr j W e. R)" (proof (by congr)))
		(define (placed d i p) `(mpbird (Lsyl lzGroupPlaceC (iand ,(at d 1) ,(at d i))) ,p))
		(theorem F lzGroupIn ((R L class) (j n b set) (bound j1 v set)) #"lz_lams R L /\ pr j (pr n b) e. R -> pNat j /\ paLT j L"
			(wits `((j1 ,V) (v ,(pS V V)))
				`(mpbid (aneqd (Lsyl bNatCong ,(at 2 1)) (Lsyl lzLessLeft ,(at 2 1)))
					(Lmpd ,(placed 2 2 (snd (up 2))) (Lsyl (!! lzGroupIn1 j1 v) ,(fst (up 2)))))))
		(theorem F lzGroupOne ((R L class) (j n b q c set) (bound j1 v w set))
			#"lz_lams R L /\ (pr j (pr n b) e. R /\ pr j (pr q c) e. R) -> n = q /\ b = c"
			(wits `((j1 ,V) (v ,(pS V V)) (w ,(pS V V)))
				`(xInjD ,V ,V ,V ,V (mEqTrd (opsSym ,(at 3 2)) (mEqTrd
					(Lmpd (iand ,(placed 3 2 (fst (snd (up 3)))) ,(placed 3 3 (snd (snd (up 3))))) (Lsyl (!! lzGroupOne1 j1 v w) ,(fst (up 3))))
					,(at 3 3))))))
		(theorem F lzGroupSuc ((N class)) #"pNat N -> pNat (ms N)" (proof (by lia)))
		(theorem F lzGroupUnder ((N class)) #"pNat N -> paLT N (ms N)" (proof (by lia)))
		(theorem F lzGroupZero ((N class)) #"pNat N -> paLT mz (ms N)" (proof (by lia)))
		(theorem F lzGroupNoZero ((N class)) #"pNat N -> ~ mz = ms N" (proof (by lia :cert (lt ()))))
		(theorem F lzGroupApart ((N class)) #"pNat N -> ~ lz_free N = lz_free (ms N)" (proof (by lia :cert (lt ()))))
		(theorem F lzGroupOneNot ((N class)) #"pNat N -> ~ u1 = lz_free N" (proof (by lia :cert (lt ()))))
		(theorem F lzGroupSame ((i j set)) #"(pNat i /\ pNat j) /\ ms i = ms j -> i = j" (proof (by lia :cert ((0 1)))))
		(theorem F lzGroupOther ((i j set)) #"(pNat i /\ pNat j) /\ ~ i = j -> ~ ms i = ms j"
			`(Lsyl inot (exp (sylc absurd ,(snd 'anl) (Lsyl lzGroupSame (iand ,(fst 'anl) anr))))))
		(theorem F lzGroupSlot ((V class) (j set)) #"(pNat j /\ pNat V) /\ paLT j V -> paLT (ms j) (ms V)" (proof (by lia :cert ((0 1)))))
		(theorem F lzGroupBits ((V class) (j set)) #"((pNat j /\ pNat V) /\ paLT j V) /\ paLT (ms V) word_mod64 -> pNat (ms j) /\ paLT (ms j) word_mod64"
			(proof (by lia :cert (#false ((0 1) (1 1))))))
		(theorem F lzGroupWord () #"pNat lz_isGroup /\ paLT lz_isGroup word_mod64" (proof (by lia)))
		(theorem F lzGroupTrans ((H G I class)) #"lz_grows H G /\ lz_grows G I -> lz_grows H I"
			'(Lsyl (!! lzGrowsI a v) (!! iald a (!! iald v (syld (Lsyl (!! lzGrowsAt a v) anl) (Lsyl (!! lzGrowsAt a v) anr))))))

		# -- A closure in its slot. `H` is the store without the frame, `S` are the slots of the frame, `X`
		(define wrote-text #"((skv_is S (ms J) z /\ lz_takes H z N) /\ ((lz_slot H z mz c /\ lz_code C (lz_ofBody B) c) /\ lz_slot H z u1 X))")
		(def F local lzGroupWrote ((C H S X J N B class) (dummy z c set)) wff (str "E. z E. c " wrote-text))
		(theorem F lzGroupWroteE ((C H S X J N B class) (bound z c set)) (str "lzGroupWrote C H S X J N B -> E. z E. c " wrote-text) 'Lid)
		(theorem F lzGroupWroteI ((C H S X J N B class) (bound z c set)) (str "E. z E. c " wrote-text " -> lzGroupWrote C H S X J N B") 'Lid)
		(theorem F lzGroupWroteC ((C H S X J N B K M D class)) #"J = K /\ (N = M /\ B = D) -> (lzGroupWrote C H S X J N B <-> lzGroupWrote C H S X K M D)" (proof (by congr)))
		(theorem F lzGroupWroteKeep ((C H I S X J N B class)) #"lz_grows H I -> lzGroupWrote C H S X J N B -> lzGroupWrote C I S X J N B"
			(named '(!! eximd z (!! eximd c (animd (animd (La1i Lid) lzTakesKeep) (animd (animd lzSlotKeep (La1i Lid)) lzSlotKeep))))))
		(theorem F lzGroupWroteSet ((C H S X J N B V W class)) #"~ ms J = V -> lzGroupWrote C H S X J N B -> lzGroupWrote C H (yb_set S V W) X J N B"
			(named '(!! eximd z (!! eximd c (anim1d (anim1d (exp skv_there)))))))
		(theorem F lzGroupMemberI ((C H X J N B class) (bound z c set))
			(flat #"E. z E. c ((lz_slot H X (ms J) z /\ lz_takes H z N) /\ ((lz_slot H z mz c /\ lz_code C (lz_ofBody B) c) /\ lz_slot H z u1 X)) ->
				lz_member C H X J N B") 'Lid)
		(theorem F lzGroupMember ((C H G R B1 S D J N B class) (o set))
			#"((skv_obj G o R B1 S D /\ paLT (ms J) R) /\ lz_grows H G) /\ lzGroupWrote C H S (yo_ofObj o) J N B -> lz_member C G (yo_ofObj o) J N B"
			(let ((keep (λ (lemma p) `(Lmpd ,p (Lsyl ,lemma ,(snd (fst (up 1))))))))
				(uses '(z c) '(Lsyl (!! lzGroupWroteE z c) anr)
					`(Lsyl (!! lzGroupMemberI z c) ,(ex '(z c)
						`(iand
							(iand (Lsyl lz_objectSlot (iand ,(pth (up 1) 'anl 'anl 'anl) (iand ,(pth (up 1) 'anl 'anl 'anr) ,(pth 'anr 'anl 'anl)))) ,(keep 'lzTakesKeep (pth 'anr 'anl 'anr)))
							(iand (iand ,(keep 'lzSlotKeep (pth 'anr 'anr 'anl 'anl)) ,(pth 'anr 'anr 'anl 'anr)) ,(keep 'lzSlotKeep (pth 'anr 'anr 'anr)))))))))
		(theorem F lzGroupMatrixC ((C H S X J N B Z A class) (z c set))
			(str "z = Z /\\ c = A -> (" wrote-text #" <-> ((skv_is S (ms J) Z /\ lz_takes H Z N) /\ ((lz_slot H Z mz A /\ lz_code C (lz_ofBody B) A) /\ lz_slot H Z u1 X)))")
			(proof (by congr)))
		(define slots "(yb_set (yb_set (lz_empty u2) mz (yo_ofCode lz_sig L)) u1 X)")
		(theorem F lzGroupNew ((C H S X J Q B L W D class) (p set) (hL #"xSet L") (hX #"xSet X") (hW #"xSet W"))
			(str "(skv_obj H p u2 u8 " slots #" D /\ mem_raw_loadRel D mz u8 W) /\ ((lz_ofCount Q W /\ pr (lz_ofBody B) L e. C) /\ skv_is S (ms J) (yo_ofObj p)) -> lzGroupWrote C H S X J Q B")
			(let ((slot (λ (n under p) `(Lsyl lz_objectSlot (iand ,(fst 'anl) (La1i (iani ,under ,p)))))) (code (pS (num 0) sig-set 'hL)))
				(note
					`(iand
						(iand ,(snd 'anr) (Lsyl (!! lzTakesI w hW) (iand (Lsyl lz_objectWord anl) ,(pth 'anr 'anl 'anl))))
						(iand
							(iand ,(slot 0 (bkM-lt 0 2) `(ax_mp (iani ,(ne 0 1) (ax_mp (iani ,(num 0) ,code) skv_here)) skv_there))
								(Lsyl (!! lzCodeI q hL) (iand ,(pth 'anr 'anl 'anr) (La1i mEqId))))
							,(slot 1 (bkM-lt 1 2) `(ax_mp (iani ,(num 1) hX) skv_here))))
					(wits `((z ,object) (c ,code))
						`(Lsyl (!! lzGroupWroteI z c) ,(ex '(z c) `(mpbird (Lsyl lzGroupMatrixC (iand ,(at 2 1) ,(at 2 2))) ,(at 3 1))))))))

		# -- The closures below the number `J`
		(def F local lzGroupWritten ((C H S X R J class) (dummy i n b set)) wff #"A. i A. n A. b (pr i (pr n b) e. R /\ paLT i J -> lzGroupWrote C H S X i n b)")
		(theorem F lzGroupWrittenE ((C H S X R J class) (bound i n b set)) #"lzGroupWritten C H S X R J -> pr i (pr n b) e. R /\ paLT i J -> lzGroupWrote C H S X i n b"
			(all-of '(i n b) 'Lid))
		(theorem F lzGroupWrittenI ((C H S X R J class) (bound i n b set)) #"A. i A. n A. b (pr i (pr n b) e. R /\ paLT i J -> lzGroupWrote C H S X i n b) -> lzGroupWritten C H S X R J"
			'Lid)
		(define (each body) `(Lsyl (!! lzGroupWrittenI i n c) (!! iald i (!! iald n (!! iald c (exp ,body))))))
		(theorem F lzGroupWrittenNone ((C H S X R class) (Q wff)) #"Q -> lzGroupWritten C H S X R mz" (each `(Lsyl lzNoLess ,(snd 'anr))))
		(theorem F lzGroupWrittenMore ((C H I S X R L W class) (j q b set))
			(flat #"((lz_lams R L /\ pr j (pr q b) e. R) /\ (lz_grows H I /\ lzGroupWritten C H S X R j)) /\ lzGroupWrote C I (yb_set S (ms j) W) X j q b ->
				lzGroupWritten C I (yb_set S (ms j) W) X R (ms j)")
			(let* ((in (λ (d) `(Lsyl (!! lzGroupIn j1 v1) (iand ,(pth (up d) 'anl 'anl 'anl) ,(fst (at d 1))))))
					(nat-i (fst (in 2))) (nat-j `(Lsyl anl (Lsyl (!! lzGroupIn j1 v1) ,(pth (up 2) 'anl 'anl)))))
				(each `(casesd
					(exp (mpbird
						(Lsyl lzGroupWroteC (iand anr (Lsyl (!! lzGroupOne j1 v1 w1) (iand ,(pth (up 2) 'anl 'anl 'anl)
							(iand (mpbid (Lsyl lzGroupPlaceC (iand anr (La1i mEqId))) ,(fst (at 2 1))) ,(pth (up 2) 'anl 'anl 'anr))))))
						,(snd (up 2))))
					(exp (Lmpd
						(Lmpd
							(Lmpd (iand ,(fst (at 2 1)) (Lsyl lzLastOr (iand (iand ,nat-j ,nat-i) (iand ,(snd (at 2 1)) anr))))
								(Lsyl (!! lzGroupWrittenE i n c) ,(pth (up 2) 'anl 'anr 'anr)))
							(Lsyl lzGroupWroteKeep ,(pth (up 2) 'anl 'anr 'anl)))
						(Lsyl lzGroupWroteSet (Lsyl lzGroupOther (iand (iand ,nat-i ,nat-j) anr)))))))))

		# -- The store: `K` is the one before the frame `o`, with `U` in slot 0 and the octets `D`
		(def F local lzGroupStored ((K V U D H S class) (o set)) wff
			(flat #"((lz_storeOnce H /\ lz_storeOk H) /\ (lz_grows K (lz_aside H o) /\ pNat o)) /\
				((skv_obj H o (ms V) u8 S D /\ lz_whole (ms V) u8 S D) /\ skv_is S mz U)"))
		(define after "yb_set G o (yo_object yo_refKind (ms V) u8 (yb_set S (ms j) (yo_ofObj p)) D)")
		(define later "yb_set S (ms j) (yo_ofObj p)")
		(theorem F lzGroupMoreStore ((C K V U D H S G R A class) (o p j q b r v set))
			(str #"((lzGroupStored K V U D H S o /\ lzGroupWritten C (lz_aside H o) S (yo_ofObj o) R j) /\ ((lz_lams R V /\ pr j (pr q b) e. R) /\ (lz_making H G u2 "
				"(yb_set (yb_set (lz_empty u2) mz (yo_ofCode lz_sig r)) u1 (yo_ofObj o))"
				#" A p /\ (mem_raw_loadRel A mz u8 v /\ bytes_seq A u8)))) /\ (lz_ofCount q v /\ pr (lz_ofBody b) r e. C) -> "
				"lzGroupStored K V U D (" after ") (" later ") o /\\ lzGroupWritten C (lz_aside (" after ") o) (" later ") (yo_ofObj o) R (ms j)")
			(let* ((stored (λ (d . path) (apply pth `(,(up d) anl anl anl ,@path)))) (made (λ (d . path) (apply pth `(,(up d) anl anr anr anl ,@path))))
					(lams (λ (d) (pth (up d) 'anl 'anr 'anl))) (bytes (λ (d) (pth (up d) 'anl 'anr 'anr 'anr)))
					(suc-set `(ax_mp ,V skvSucSet)) (code-set (pS (num 0) sig-set V)))
				(note `(Lsyl lz_objStays (iand ,(made 0 'anl 'anl) ,(stored 0 'anr 'anl 'anl)))
					(note
						`(Lsyl lz_newStore (iand (iand ,(stored 1 'anl 'anl) ,(made 1 'anl)) (iand ,(made 1 'anr)
							(Lsyl (lz_wholeSet ,(num 1) ,object) (Lsyl (lz_wholeSet ,(num 0) ,code-set) (Lsyl lz_wholeNew (iand (La1i ,(bkM-nat 2)) ,(snd (bytes 1)))))))))
						(note `(Lsyl (lz_wholeSet ,suc-set ,object) ,(stored 2 'anr 'anl 'anr))
							(note
								`(Lsyl lz_asideSet (iand (iand ,(at 3 2) ,(stored 3 'anl 'anr 'anr))
									(iand ,(snd (at 3 1)) (iand (Lsyl skvSetSet (iand ,(stored 3 'anr 'anl 'anl 'anl 'anr 'anr 'anl) (La1i (iani ,suc-set ,object)))) anr))))
								(note `(Lsyl lz_asideKeep (Lsyl lzGrowsNew ,(made 4 'anl 'anl)))
									(note `(Lsyl lzGroupTrans (iand ,(at 5 5) ,(snd (fst (at 5 4)))))
										`(iand
											(iand
												(iand ,(fst (fst (at 6 4))) (iand (Lsyl lzGroupTrans (iand ,(stored 6 'anl 'anr 'anl) anr)) ,(stored 6 'anl 'anr 'anr)))
												(iand (iand ,(snd (at 6 4)) ,(at 6 3))
													(Lsyl skv_there (iand (Lsyl lzGroupNoZero (Lsyl anl (Lsyl (!! lzGroupIn j1 v1) ,(lams 6)))) ,(stored 6 'anr 'anr)))))
											(Lsyl lzGroupWrittenMore
												(iand (iand ,(lams 6) (iand anr ,(pth (up 6) 'anl 'anl 'anr)))
													(Lmpd
														(Lsyl (lzGroupNew ,V ,object ,V)
															(iand (iand (Lsyl lz_asideObj (iand ,(fst (at 6 1)) ,(made 6 'anr))) ,(fst (bytes 6)))
																(iand ,(snd (up 6)) (La1i (ax_mp (iani ,suc-set ,object) skv_here)))))
														(Lsyl lzGroupWroteKeep ,(snd (fst (at 6 4))))))))))))))))

		# -- The state behind `J` closures: the names of `G` below `N`, `rt`, `Z`, and the frame as the name `N`
		(def F local lzGroupNames ((G N Z F class) (o set)) wff #"(lz_keeps G F N /\ skv_is F u2 (pr yo_any Z)) /\ skv_is F (lz_free N) (pr yo_any (yo_ofObj o))")
		(def F local lzGroupState ((C R K V U D G N Z H F S J class) (o set)) wff
			#"(lzGroupStored K V U D H S o /\ lzGroupWritten C (lz_aside H o) S (yo_ofObj o) R J) /\ lzGroupNames G N Z F o")
		(theorem F lzGroupStateC ((C R K V U D G N Z H F S J H2 F2 S2 J2 class) (o set))
			(flat #"(H = H2 /\ F = F2) /\ (S = S2 /\ J = J2) -> (lzGroupState C R K V U D G N Z H F S J o <-> lzGroupState C R K V U D G N Z H2 F2 S2 J2 o)")
			(proof (by congr)))
		(def F local lzGroupStops ((I T P X M B class) (dummy h set)) wff #"A. h skr_run I T P X h M (sxd_from1 mz) lzb_1 B")
		(theorem F lzGroupStopsE ((I T P X M B class) (bound h set)) #"lzGroupStops I T P X M B -> skr_run I T P X h M (sxd_from1 mz) lzb_1 B" (all-of '(h) 'Lid))
		(theorem F lzGroupStopsI ((I T P X M B class) (bound h set)) #"A. h skr_run I T P X h M (sxd_from1 mz) lzb_1 B -> lzGroupStops I T P X M B" 'Lid)
		(define ends-text #"(lzGroupState C R K V U D G N Z h f s V o -> skr_run I T P X h M f E B)")
		(def F local lzGroupEnds ((I T P X M B C K R V U D G N Z E class) (o set) (dummy h f s set)) wff (str "A. h A. f A. s " ends-text))
		(theorem F lzGroupEndsE ((I T P X M B C K R V U D G N Z E class) (o set) (bound h f s set)) (str "lzGroupEnds I T P X M B C K R V U D G N Z E o -> " ends-text)
			(all-of '(h f s) 'Lid))
		(theorem F lzGroupEndsI ((I T P X M B C K R V U D G N Z E class) (o set) (bound h f s set))
			(str "A. h A. f A. s " ends-text " -> lzGroupEnds I T P X M B C K R V U D G N Z E o") 'Lid)
		(def F local lzGroupBase ((I T P X M B C W K R V U D G N S Z E class) (o set)) wff
			(flat #"((pNat N /\ lz_lams R V) /\ (skv_is P u1 (pr (sxd_from1 mz) lzb_1) /\ lz_hasBodies W R)) /\
				((lz_typed S G N /\ lzGroupStops I T P X M B) /\ lzGroupEnds I T P X M B C K R V U D G N Z E o)"))
		(define goes-text
			(str #"(Y = pr j k /\ (lzGroupBase I T P X M B C W K R V U D G N S Z E o /\ lzGroupState C R K V U D G N Z h f s j o) -> skr_run I T P X h M f k B)"))
		(define with-all "I T P X M B C W K R V U D G N S Z E ")
		(def F local lzGroupGoes ((I T P X M B C W K R V U D G N S Z E Y class) (o set) (dummy j k h f s set)) wff (str "A. j A. k A. h A. f A. s " goes-text))
		(theorem F lzGroupGoesE ((I T P X M B C W K R V U D G N S Z E Y class) (o set) (bound j k h f s set)) (str "lzGroupGoes " with-all "Y o -> " goes-text)
			(all-of '(j k h f s) 'Lid))
		(theorem F lzGroupGoesI ((I T P X M B C W K R V U D G N S Z E Y class) (o set) (bound j k h f s set))
			(str "A. j A. k A. h A. f A. s " goes-text " -> lzGroupGoes " with-all "Y o") 'Lid)
		(theorem F lzGroupGoesC ((I T P X M B C W K R V U D G N S Z E Y Y2 class) (o set)) (str "Y = Y2 -> (lzGroupGoes " with-all "Y o <-> lzGroupGoes " with-all "Y2 o)") (proof (by congr)))
		(theorem F lzGroupRunC ((I T P X M B H F L H2 F2 L2 class)) #"(H = H2 /\ F = F2) /\ L = L2 -> (skr_run I T P X H M F L B <-> skr_run I T P X H2 M F2 L2 B)" (proof (by congr)))
		(theorem F lzGroupGoesAt ((I T P X M B C W K R V U D G N S Z E H F S2 J L class) (o set) (bound j k h f s set) (hH #"xSet H") (hF #"xSet F") (hJ #"xSet J") (hL #"xSet L"))
			(str "lzGroupGoes " with-all "(pr J L) o /\\ (lzGroupBase " with-all #"o /\ lzGroupState C R K V U D G N Z H F S2 J o) -> skr_run I T P X H M F L B")
			`(!! opsUse s ,(pth 'anr 'anr 'anl 'anl 'anr 'anl 'anl 'anl 'anr 'anr 'anl)
				,(wits '((j hJ) (k hL) (h hH) (f hF))
					`(mpbid (Lsyl lzGroupRunC (iand (iand ,(at 5 4) ,(at 5 5)) ,(at 5 3)))
						(Lmpd
							(iand (sylc xPairEq (opsSym ,(at 5 2)) (opsSym ,(at 5 3)))
								(iand ,(pth (up 5) 'anr 'anl)
									(mpbird (Lsyl lzGroupStateC (iand (iand ,(at 5 4) ,(at 5 5)) (iand ,(at 5 1) ,(at 5 2)))) ,(pth (up 5) 'anr 'anr))))
							(Lsyl (!! lzGroupGoesE j k h f s) ,(fst (up 5))))))))

		# -- The bodies that write the closures
		(def F lz_member1 ((N V R I J class)) class
			(flat #"lz_tag (ms N) V (lz_setCode (ms N) R (lz_setSlot (lz_free (ms N)) u1 (lz_free N) (lz_setIn (lz_free N) (lz_free (ms N)) I u1 J)))"))
		(define cut-text
			(flat #"((pr (ms j) k e. i /\ pr j (pr q b) e. R) /\ (lz_cloWord q v /\ lz_cloCode P C W b r e)) /\
				(lz_cutAt P (ms N) (yb_set S N yo_any) m z (lz_member1 N v r (ms j) k) /\ y = pr j (lz_new (ms N) u2 m z))"))
		(define row-text (str "y = pr L K \\/ E. j E. q E. b E. v E. r E. e E. m E. z E. k (" cut-text ")"))
		(def F local lzGroupWrites ((P C W N S R L K class) (i y set) (dummy j q b v r e m z k set)) wff row-text)
		(theorem F lzGroupWritesE ((P C W N S R L K class) (i y set) (bound j q b v r e m z k set)) (str "lzGroupWrites P C W N S R L K i y -> " row-text) 'Lid)
		(theorem F lzGroupWritesC ((P C W N S R L K class) (i y i2 y2 set)) #"i = i2 /\ y = y2 -> (lzGroupWrites P C W N S R L K i y <-> lzGroupWrites P C W N S R L K i2 y2)"
			(proof (by congr)))
		(def F lz_groupRule ((P C W N S R L K class) (dummy i y j q b v r e m z k set)) class (str "relationClass i y (" row-text ")"))
		(theorem F lzGroupRuleAt ((P C W N S R L K class) (i y set)) #"iterEdge i y (lz_groupRule P C W N S R L K) <-> lzGroupWrites P C W N S R L K i y"
			(named `(!! relationAt i1 y1 (exp (Lsyl lzGroupWritesC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(define goes (λ (y) (str "lzGroupGoes " with-all y " o")))
		(define rule "(lz_groupRule P C W N S R V E)")

		# behind the last closure
		(theorem F lzGroupStop ((I T P X M B C W K R V U D G N S Z E class) (o y set) (hV #"xSet V") (hE #"xSet E"))
			(str "y = pr V E -> " (goes "y"))
			`(Lsyl (!! lzGroupGoesI j k h f s) (!! iald j (!! iald k (!! iald h (!! iald f (!! iald s (exp
				,(note `(xInjD ,V ,V hV hE (mEqTrd (opsSym ,(fst 'anr)) anl))
					`(mpbird (Lsyl lzGroupRunC (iand (La1i (iani mEqId mEqId)) ,(snd 'anr)))
						(Lmpd
							(mpbid (Lsyl lzGroupStateC (iand (La1i (iani mEqId mEqId)) (iand ,refl ,(fst 'anr)))) ,(snd (snd (at 2 1))))
							(Lsyl (!! lzGroupEndsE h f s) ,(pth (at 2 1) 'anr 'anl 'anr 'anr)))))))))))))

		# 1 closure
		(theorem F lzGroupKeepsLess ((G E N class)) #"lz_keeps G E (ms N) -> lz_keeps G E N"
			'(!! iald x (!! iald v (exp (Lmpd (iand (Lsyl lzUnderNext (Lsyl anl anr)) (Lsyl anr anr)) (Lsyl (!! lzKeepsOf x v) anl))))))
		(theorem F lzGroupBodyC ((W R class) (i n b j q c set)) #"i = j /\ (n = q /\ b = c) -> ((pr i (pr n b) e. R -> lz_hasBody W b) <-> (pr j (pr q c) e. R -> lz_hasBody W c))"
			(proof (by congr)))
		(theorem F lzGroupBody ((W R class) (j q c set)) #"lz_hasBodies W R -> pr j (pr q c) e. R -> lz_hasBody W c"
			(wits `((i ,V) (n ,V) (b ,V)) `(mpbid (Lsyl lzGroupBodyC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) ,(all-of '(i n b) (up 3)))))
		(define (number n) (pS (num 0) (num 0) (num 64) n))
		(define (bits n) `(ax_mp (iani ,(bkM-nat n) ,(bkM-lt n (expt 2 64))) skxBits))
		(define next-free '(ax_mp ldrAddSet skvSucSet))
		(define new-set
			(pS (num 5) 'ldrAddSet (number (num 2)) (pS (num 5) next-free (number (num 8))
				(pS (num 12) 'ldrAddSet next-free (pS V `(skxFromSet (skxFromSet (skxConsSet ,(num 2) ,V)))) (num 1) `(skxFromSet ,(num 0))))))
		(define (then p q) `(Lsyl lz_carriesTrans (iand ,p ,q)))
		(theorem F lzGroupStep ((I T P X M B C W K R V U D G N S Z E class) (o i y j q b v r e m z k set)
				(hN #"xSet N") (hS #"xSet S") (hZ #"xSet Z"))
			(str (goes "(pr (ms j) k)") " /\\ (" cut-text ") -> " (goes "y"))
			(let* ((suc-set `(ax_mp ,V skvSucSet)) (frame (pS ANY object)) (code-set (pS (num 0) sig-set V))
					# the row, the premises of the relation and its state, with D facts behind them
					(row (λ (d . path) (apply pth `(,(up d) anl anr ,@path)))) (base (λ (d . path) (apply pth `(,(up d) anr anr anl ,@path))))
					(state (λ (d . path) (apply pth `(,(at d 2) ,@path)))) (new (λ (d . path) (apply pth `(,(at d 3) ,@path))))
					(nat (λ (d) (base d 'anl 'anl 'anl))) (lams (λ (d) (base d 'anl 'anl 'anr))) (nat-next (λ (d) `(Lsyl lzGroupSuc ,(nat d))))
					(ok (λ (d) `(iand ,(nat-next d) (Lsyl lzFreeOk ,(nat-next d)))))
					(in-r (λ (d) (row d 'anl 'anl 'anr))) (in (λ (d) `(Lsyl (!! lzGroupIn j1 v1) (iand ,(lams d) ,(in-r d)))))
					(j-v (λ (d) `(iand (iand ,(fst (in d)) (Lsyl anl (Lsyl lzGroupLength ,(lams d)))) ,(snd (in d)))))
					# the steps, each 1 fact: 3 the cut, 4 the code, 5 the slot, 6 the slot of the frame
					(done (λ (d i) (fst (at d i)))) (keep (λ (d i) (snd (at d i)))) (kept (λ (d) (then (keep d 4) (keep d 5))))
					(keeps (λ (d carries) `(Lsyl lzKeepsTrans (iand ,(new d 'anr 'anr) (Lsyl lzCarriesKeeps ,carries)))))
					(is-frame (λ (d carries) `(Lsyl (lzKeepsAt hN ,frame) (iand (iand ,(keeps d carries) (Lsyl lzGroupUnder ,(nat d))) ,(state d 'anr 'anr)))))
					(is-new (λ (d carries) `(Lsyl (lzCarriesOne ,frame) (iand ,carries ,(new d 'anr 'anl 'anl)))))
					(tail (set-in-set 'ldrAddSet 'ldrAddSet suc-set (num 1) V)) (slot (set-slot-set 'ldrAddSet (num 1) 'ldrAddSet tail)))
				`(Lsyl (!! lzGroupGoesI j2 k2 h f s) (!! iald j2 (!! iald k2 (!! iald h (!! iald f (!! iald s (exp
					,(note `(xInjD ,V ,V ,V ,new-set (mEqTrd (opsSym ,(fst 'anr)) ,(pth 'anl 'anr 'anr 'anr)))
						(note `(mpbid (Lsyl lzGroupStateC (iand (La1i (iani mEqId mEqId)) (iand ,refl ,(fst 'anr)))) ,(pth (up 1) 'anr 'anr 'anr))
							`(mpbird (Lsyl lzGroupRunC (iand (La1i (iani mEqId mEqId)) ,(snd (at 2 1))))
								(!! lz_newRun o1 i1 d1 f1 ,V ,'(ax_mp hN skvSucSet) ,(num 2) ,V ,V (ax_mp (iani hS (iani hN ,ANY)) skvSetSet) ,(set-code-set V slot) ,V hZ
									(iand
										(iand
											(Lsyl (lz_typedMore ,ANY ,object) (iand (iand ,(nat 2) ,(state 2 'anr 'anl 'anl)) (iand ,(base 2 'anr 'anl 'anl) ,(state 2 'anr 'anr))))
											,(state 2 'anr 'anl 'anr))
										(iand (iand ,(nat-next 2) (La1i (iani ,(bkM-nat 2) ,(bits 2)))) ,(row 2 'anl 'anr 'anl 'anr)))
									,(row 2 'anr 'anl 'anl)
									(iand ,(row 2 'anr 'anl 'anr) ,(base 2 'anl 'anr 'anl))
									(!! lz_codeRun h2 f2 ,V (ax_mp hN skvSucSet) ,V ,sig-set ,V ,slot
										(iand (iand ,(new 3 'anr 'anl 'anl) ,(new 3 'anl 'anl)) (iand ,(nat-next 3) (iand ,(row 3 'anl 'anr 'anr 'anr) (La1i ,(bkM-lt 0 2)))))
										(!! lz_slotRun h3 f3 ,V ldrAddSet ,(num 1) ldrAddSet ,object ,tail
											(iand (iand ,(is-new 4 (keep 4 4)) ,(done 4 4))
												(iand ,(ok 4) (iand (La1i (iani ,(bits 1) ,(bkM-lt 1 2)))
													(iand ,(is-frame 4 (keep 4 4)) (Lsyl lzGroupApart ,(nat 4))))))
											(!! lz_setInRun h4 f4 ,V ldrAddSet ldrAddSet ,suc-set ,(num 1) ,object ,V
												(iand
													(iand (iand ,(is-frame 5 (kept 5)) (Lsyl lzGroupApart ,(nat 5)))
														(Lsyl anr (Lsyl lz_objStays (iand ,(pth (done 5 5) 'anl 'anl) ,(state 5 'anl 'anl 'anr 'anl 'anl)))))
													(iand ,(ok 5)
														(iand
															(iand (Lsyl skxBits (Lsyl lzGroupBits (iand ,(j-v 5) (Lsyl anr (Lsyl lzGroupLength ,(lams 5)))))) (Lsyl lzGroupSlot ,(j-v 5)))
															(iand ,(is-new 5 (kept 5)) (Lsyl lzGroupOneNot ,(nat-next 5))))))
												,(note
													`(Lsyl lzGroupMoreStore
														(iand
															(iand ,(state 6 'anl) (iand (iand ,(lams 6) ,(in-r 6)) (iand ,(done 6 5) ,(new 6 'anl 'anr))))
															(iand ,(row 6 'anl 'anr 'anl 'anl) (Lmpd (Lmpd ,(in-r 6) (Lsyl lzGroupBody ,(base 6 'anl 'anr 'anr))) ,(row 6 'anl 'anr 'anr 'anl)))))
													(let ((carries (then (kept 7) (keep 7 6))))
														`(Lsyl (!! lzGroupGoesAt j3 k3 h5 f5 s5 ,V ,V ,suc-set ,V)
															(iand ,(pth (up 7) 'anl 'anl) (iand ,(base 7)
																(mpbird (Lsyl lzGroupStateC (iand (iand ,(done 7 6) ,refl) (La1i (iani mEqId mEqId))))
																	(iand ,(at 7 7)
																		(iand
																			(iand
																				(Lsyl lzKeepsTrans (iand ,(state 7 'anr 'anl 'anl) (Lsyl lzGroupKeepsLess ,(keeps 7 carries))))
																				(Lsyl (lzCarriesTwo ,(pS ANY 'hZ)) (iand ,carries ,(new 7 'anr 'anl 'anr))))
																			,(is-frame 7 carries))))))))))))
									(Lsyl (!! lzGroupStopsE h) ,(base 2 'anr 'anl 'anr)))))))))))))))

		(theorem F lzGroupHyp ((bound z set) (P T class) (i set)) #"A. z (z es. i -> z ec. P) /\ T e. i -> T e. P"
			(uses '(u) '(Lsyl (bi1i (!! df_clel u)) anr)
				`(sylc xElL ,(fst 'anr) (Lsyl sx_elOf (sylc (!! sx_hypAt z) ,(fst (up 1)) (Lsyl (bi1i mMember) ,(snd 'anr)))))))
		(theorem F lzGroupGoesAll ((I T P X M B C W K R V U D G N S Z E J class) (p set)
				(hN #"xSet N") (hS #"xSet S") (hZ #"xSet Z") (hV #"xSet V") (hE #"xSet E"))
			(str "sx_ind " rule " J -> lzGroupGoes " with-all "J p")
			(ind-by 'lzGroupGoesC
				(split-ex '(Lsyl (!! lzGroupWritesE j q b v r e m z2 k) (Lsyl (bi1i lzGroupRuleAt) anr))
					'(Lsyl (lzGroupStop hV hE) anr)
					'(j q b v r e m z2 k)
					`(Lsyl (lzGroupStep hN hS hZ)
						(iand (Lsyl (!! sx_abE x o lzGroupGoesC) (Lsyl (!! lzGroupHyp z) (iand ,(pth (up 1) 'anl) ,(pth 'anr 'anl 'anl 'anl)))) anr)))))

		# -- Behind the last closure the frame is the environment of the group
		(define body "(pr (ll_run (yb_set Q N (pr ll_env (lm_pair (ll_group R) a))) L) (pr g g))")
		(define group (pS (num 2) (pS (num 1) 'hR) V))
		(define ENV (pS (num 4) (num 0)))
		(theorem F lzGroupEnd ((U I T P X Y C J K M Z Q S G N R V D L E class) (o u a g set)
				(hN #"xSet N") (hR #"xSet R") (hQ #"xSet Q") (hM #"xSet M") (hZ #"xSet Z"))
			(str #"((lz_world U Y C J K M Z /\ (lz_named Y C K Q N G /\ lz_typed S G N)) /\ ((pNat N /\ lz_lams R V) /\ (mem_raw_loadRel D mz u8 lz_isGroup /\ "
				#"lz_env Y C K u a))) /\ lz_runs U I T P X Y C J (ms N) (yb_set S N yo_any) L E -> lzGroupEnds I T P X M " body " C K R V u D G N Z E o")
			(let* ((given (λ (d . path) (apply pth `(,(up d) anl ,@path)))) (state (λ (d . path) (apply pth `(,(at d 1) ,@path))))
					(obj (λ (d) (state d 'anl 'anl 'anr 'anl 'anl))) (lams (λ (d) (given d 'anr 'anl 'anr))) (nat-v (λ (d) (fst `(Lsyl lzGroupLength ,(lams d)))))
					(in `(Lsyl (!! lzGroupIn j1 v1) (iand ,(lams 3) anr))))
				`(Lsyl (!! lzGroupEndsI h f s) (!! iald h (!! iald f (!! iald s (exp
					,(note `(Lsyl lzGroupTrans (iand ,(pth 'anr 'anl 'anl 'anl 'anr 'anl) (La1i lz_asideGrows)))
						(note
							`(Lsyl (!! lz_groupIs j n b ,object ,V ,V hR)
								(iand
									(iand (Lsyl lz_objectWord (iand ,(obj 2) ,(given 2 'anr 'anr 'anl)))
										(iand (Lsyl lz_objectSlot (iand ,(obj 2) (iand (Lsyl lzGroupZero ,(nat-v 2)) ,(state 2 'anl 'anl 'anr 'anr))))
											(Lmpd ,(given 2 'anr 'anr 'anr) (Lsyl lz_envKeep anr))))
									(!! iald j (!! iald n (!! iald b (exp
										(Lsyl lzGroupMember (iand
											(iand (iand ,(obj 3) (Lsyl lzGroupSlot (iand (iand ,(fst in) ,(nat-v 3)) ,(snd in)))) (La1i lz_asideGrows))
											(Lmpd (iand anr ,(snd in)) (Lsyl (!! lzGroupWrittenE j n b) ,(state 3 'anl 'anr)))))))))))
							`(Lmpd
								(iand (Lsyl lz_worldKeep (iand (iand ,(given 3 'anl 'anl) ,(at 3 2)) ,(state 3 'anl 'anl 'anl 'anl)))
									(Lsyl (lz_madeName ,ENV ,group ,object)
										(iand
											(iand (iand ,(given 3 'anl 'anr) (iand ,(given 3 'anr 'anl 'anl) ,(at 3 2)))
												(iand ,(state 3 'anr 'anl 'anl) (iand ,(state 3 'anr 'anl 'anr) ,(state 3 'anr 'anr))))
											(orrd (orld (iand ,refl anr))))))
								(Lsyl (lzRunsAt ,V hM hZ ,V (ax_mp (iani hQ (iani hN ,(pS ENV group))) skvSetSet) ,V) ,(snd (up 3)))))))))))))

		# -- The group
		(define F (fold (over-classes '(A O W)) F
			(list (list 'lz_recStep '(s e t d x r g j) (step-of "yb_let x (ll_rec r g) j" "lz_recTo W t d x r g j")))))
		(theorem F lzGroupToE ((W T D N R G K class) (bound v set))
			#"lz_recTo W T D N R G K -> E. v ((yb_at D G ll_env v /\ lz_hasBodies W R) /\ T = ll_run (yb_set D N (pr ll_env (lm_pair (ll_group R) v))) K)" 'Lid)
		(theorem F pub lz_recRuns ((U I T A O W P Y C L N S M Z R G V K E J class)
				(hN #"xSet N") (hS #"xSet S") (hM #"xSet M") (hZ #"xSet Z") (hR #"xSet R") (hG #"xSet G") (hV #"xSet V") (hK #"xSet K")
				(hE #"xSet E") (hJ #"xSet J"))
			(flat #"((lz_inBody U I T A O W P Y C L N /\ lz_cutAt P N S M Z (lz_tag N lz_isGroup (lz_setSlot (lz_free N) mz (lz_free G) (lz_nameIt N J)))) /\
					(lz_lams R V /\ sx_ind (lz_groupRule P C W N S R V E) (pr mz J))) /\
					lz_runs U I T P (lz_sim U P Y C L) Y C L (ms N) (yb_set S N yo_any) K E ->
				lz_runs U I T P (lz_sim U P Y C L) Y C L N S (yb_let N (ll_rec R G) K) (lz_new N (ms V) M Z)")
			(let*
				# the premises and the state of the relation, with D facts behind them
				((of (λ (d . path) (apply pth (cons (up d) path)))) (given (λ (d . path) (apply of `(,d anl anl ,@path))))
					(body (λ (d . path) (apply given `(,d anl anl ,@path)))) (cut (λ (d . path) (apply given `(,d anl anr ,@path))))
					(nat (λ (d) (body d 'anr 'anl))) (lams (λ (d) (given d 'anr 'anl))) (nat-v (λ (d) (fst `(Lsyl lzGroupLength ,(lams d)))))
					(world (λ (d) (of d 'anr 'anl))) (names (λ (d) (of d 'anr 'anr 'anl))) (rt (λ (d) (of d 'anr 'anr 'anr 'anl))) (typed (λ (d) (of d 'anr 'anr 'anr 'anr)))
					# the steps, each 1 fact: 6 the cut, 7 the slot, 8 the name
					(new (λ (d . path) (apply pth (cons (at d 6) path)))) (made (λ (d) (fst (at d 7)))) (kept (λ (d) (then (snd (at d 7)) (fst (at d 8)))))
					(at-g (λ (d) (fst (fst (at d 4))))) (env (λ (d) (at d 5))) (suc-v '(ax_mp hV skvSucSet))
					(under (λ (d) `(Lsyl anl (Lsyl (lz_namedAtAt hG ,ENV ,V) (iand ,(names d) ,(at-g d))))))
					(nat-more (λ (d) `(Lsyl lzGroupSuc ,(nat-v d))))
					(whole (λ (d) `(Lsyl (lz_wholeSet ,(num 0) ,V) (Lsyl lz_wholeNew (iand ,(nat-more d) ,(new d 'anl 'anr 'anr))))))
					(stored
						`(iand
							(iand
								(Lsyl lz_newStore (iand (iand (Lsyl anl (Lsyl lzWorldE ,(world 8))) ,(fst (made 8))) (iand ,(snd (made 8)) ,(whole 8))))
								(iand (Lsyl lz_asideNew ,(pth (made 8) 'anl 'anl)) ,(pth (made 8) 'anl 'anr)))
							(iand (iand ,(snd (made 8)) ,(whole 8)) (La1i (ax_mp (iani ,(num 0) ,V) skv_here)))))
					(stops (λ (d) `(Lsyl (!! lzStopsHere s e1 t1 g) (iand ,(body d 'anl 'anr) ,(at d 2)))))
					# the dialect takes its step behind the last closure, as the program may give up before
					(ends
						`(Lsyl (!! lzGroupEndsI h6 f6 s6) (!! iald h6 (!! iald f6 (!! iald s6 (exp
							(Lsyl (!! lzTakes s e1 t1 g) (iand (iand ,(body 9 'anl 'anl) ,(at 9 2)) (iand ,(fst (at 9 3))
								(mpbird (Lsyl lzRunFrom ,(snd (at 9 4)))
									(Lmpd anr (Lsyl (!! lzGroupEndsE h6 f6 s6) (Lsyl (lzGroupEnd hN hR ,V ,V ,V)
										(iand
											(iand (iand ,(world 9) (iand ,(names 9) ,(typed 9)))
												(iand (iand ,(nat 9) ,(lams 9)) (iand ,(new 9 'anl 'anr 'anl) ,(snd (env 9)))))
											,(of 9 'anl 'anr)))))))))))))))
					(set-name (name-it-set 'hJ)))
				`(!! iald h (!! iald m (!! iald z (!! iald e (!! iald d (!! iald g (exp
					(!! lzBySeen d g s e1 t1 h1 y ,(pS (num 5) 'hN (pS (num 15) (num 3) 'hR 'hG) 'hK) ,(body 0 'anl 'anl)
						,(note `(Lsyl (lz_recStepAt ,V ,V ,V ,V hN hR hG hK) (iand ,(snd 'anl) anr))
							(uses '(v1) `(Lsyl (!! lzGroupToE v1) ,(snd 'anr))
								(uses '(z1) `(Lsyl (!! lz_envAt z1 hG ,V) (iand ,(names 4) ,(fst (fst 'anr))))
									`(!! lz_newRun o1 i1 d1 f1 ,V hN ,suc-v hM hZ hS ,(set-slot-set 'ldrAddSet (num 0) 'ldrAddSet set-name) (xSetN (ax_mp lzGroupWord anl)) ,V
										(iand (iand ,(typed 5) ,(rt 5))
											(iand (iand ,(nat 5) (iand ,(nat-more 5) (Lsyl skxBits (iand ,(nat-more 5) (Lsyl anr (Lsyl lzGroupLength ,(lams 5))))))) (La1i lzGroupWord)))
										,(cut 5 'anl)
										(iand ,(cut 5 'anr) ,(body 5 'anr 'anr))
										(!! lz_slotRun h2 f2 ,V ldrAddSet ,(num 0) ldrAddSet ,V ,set-name
											(iand (iand ,(new 6 'anr 'anl 'anl) ,(new 6 'anl 'anl))
												(iand (iand ,(nat 6) (Lsyl lzFreeOk ,(nat 6)))
													(iand (iand (La1i ,(bits 0)) (Lsyl lzGroupZero ,(nat-v 6)))
														(iand
															(Lsyl (lz_keptAt hG ,ENV ,V ,(pS ANY V)) (iand (iand ,(names 6) ,(new 6 'anr 'anr)) (iand ,(at-g 6) ,(fst (env 6)))))
															(Lsyl (lzFreeNotAt hG) (iand (iand ,(nat 6) (Lsyl lzFreeOk ,(nat 6))) ,(under 6)))))))
											(!! lz_nameRun f3 ,V hN ,object hJ
												(iand (Lsyl (lzCarriesOne ,(pS ANY object)) (iand ,(snd (at 7 7)) ,(new 7 'anr 'anl 'anl))) ,(nat 7))
												(Lsyl (!! lzGroupGoesAt j3 k3 h5 f5 s5 ,V ,V ,(num 0) hJ)
													(iand (Lsyl (lzGroupGoesAll hN hS ,V hV hE) ,(given 8 'anr 'anr))
														(iand
															(iand
																(iand (iand ,(nat 8) ,(lams 8)) (iand ,(body 8 'anr 'anr) ,(snd (fst (at 8 4)))))
																(iand (iand ,(typed 8) (Lsyl (!! lzGroupStopsI h3) (!! iald h3 ,(stops 8)))) ,ends))
															(iand
																(iand ,stored lzGroupWrittenNone)
																(iand
																	(iand (Lsyl lzKeepsTrans (iand ,(new 8 'anr 'anr) (Lsyl lzCarriesKeeps ,(kept 8))))
																		(Lsyl (lzCarriesTwo ,(pS ANY V)) (iand ,(kept 8) ,(new 8 'anr 'anl 'anr))))
																	,(snd (at 8 8)))))))))
										,(stops 5)))))))))))))))
	))
