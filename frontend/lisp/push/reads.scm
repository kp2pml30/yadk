# What the reader of the pushing takes is what the grammar of the text gives
(define-library (frontend lisp push reads)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp push ops) use-all)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (frontend lisp push letters) mp* head-ne list-ind is-nat value)
		(only (frontend lisp push gives) datum-set nil-set turn-set give-set)
		(only (frontend lisp push tokens) code)
		(prefix (only (frontend lisp push nexts) F) frontend/lisp/push/nexts:)
		(prefix (only (frontend lisp push octets) F) frontend/lisp/push/octets:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/reads"))
		(import-unit F frontend/lisp/push/nexts:F)
		(import-unit F frontend/lisp/push/octets:F)
		(define nat-set 'sxd_natvSet)
		(define is-set '(La1i ws_setSet))

		# -- A run over the octets of the text T, whose reader goes from the state S to Z in the pushing. O is where the grammar's one ends
		(def F local lhrRun ((L T M K class) (o set)) wff #"lhoIs L (sxd_bytes T) /\ sm_ends lr_step (lr_at3 L M K) o")
		(def F local lhrRuns ((T M K class) (o set) (dummy l set)) wff #"E. l lhrRun l T M K o")
		(def F local lhrOver ((T M K N J class) (o set)) wff #"sm_ends lr_step (lr_at3 (lp_c sxt_lf lm_nil) N J) o -> lhrRuns T M K o")
		(def F local lhrEndOf ((Z T M K N J class) (o set)) wff #"lhkRel Z N J o /\ lhrOver T M K N J o")
		(def F local lhrEnd ((Z T M K class) (o set) (dummy n j set)) wff #"Z = sx_lrBad \/ E. n E. j lhrEndOf Z T M K n j o")
		(def F local lhrOne ((T S M K class) (o set)) wff #"lhkRel S M K o -> lhrEnd (lps_all T S) T M K o")
		(def F local lhrAll ((T class) (o set) (dummy s m k set)) wff #"A. s A. m A. k lhrOne T s m k o")
		(theorem F lhrRunC ((L H T M K class) (o set)) #"L = H -> (lhrRun L T M K o <-> lhrRun H T M K o)" (proof (by congr)))
		(theorem F lhrEndC ((Z Y T M K class) (o set)) #"Z = Y -> (lhrEnd Z T M K o <-> lhrEnd Y T M K o)" (proof (by congr)))
		(theorem F lhrOneC ((T S M K R N J class) (o set)) #"S = R /\ (M = N /\ K = J) -> (lhrOne T S M K o <-> lhrOne T R N J o)" (proof (by congr)))
		(theorem F lhrAllC ((T U class) (o set)) #"T = U -> (lhrAll T o <-> lhrAll U o)" (proof (by congr)))
		(theorem F lhrRunMake ((L T M K class) (o set) (hl #"xSet L")) #"lhrRun L T M K o -> lhrRuns T M K o" '(!! xPut l1 hl (mpbird (Lsyl lhrRunC anr) anl)))
		(theorem F lhrEndBad ((Z T M K class) (o set)) #"Z = sx_lrBad -> lhrEnd Z T M K o" (with-dummies (d1 d2) '(orld Lid)))
		(theorem F lhrEndOfC ((Z T M K N J O I class) (o set)) #"N = O /\ J = I -> (lhrEndOf Z T M K N J o <-> lhrEndOf Z T M K O I o)" (proof (by congr)))
		(theorem F lhrEndMake ((Z T M K class) (n j o set)) #"lhrEndOf Z T M K n j o -> lhrEnd Z T M K o"
			`(orrd (!! xPut n1 xSetS (!! xPut j1 xSetS (mpbird (Lsyl lhrEndOfC (iand ,(at 2 1) ,(at 2 2))) ,(up 2))))))
		(theorem F lhrAllAt ((T S M K class) (o set) (hs #"xSet S") (hm #"xSet M") (hk #"xSet K")) #"lhrAll T o -> lhrOne T S M K o"
			(use-all '(s1 m1 k1) (list (the 'S 'hs) (the 'M 'hm) (the 'K 'hk)) 'lhrOneC))

		(define sized-list '(ax_mp sxt_NatSized sx_isListSized))
		(generate F (λ (env mutation)
			(map (λ (r) (equation env r))
				'((lhrNilE (S) ((ws_isSet S) (sx_sized (sx_Nil))) (lps_all (sx_Nil) S))
					(lhrBadE (C R) ((ws_isSet C) (ws_isSet R) (sx_sized (sx_Cons C R))) (lps_all (sx_Cons C R) (sx_lrBad)))
					(lhrConsE (C R T D K Q S)
						((ws_isSet C) (ws_isSet R) (ws_isSet T) (ws_isSet D) (ws_isSet K) (ws_isSet S) (sx_sized (sx_Cons C R)) (wceq (lps_class C) Q) (wceq (lps_step C Q T D K) S))
						(lps_all (sx_Cons C R) (sx_lrAt T D K)))))))
		(define nil-sized `(La1i (ax_mp sx_isList_Nil ,sized-list)))
		(theorem F lhrBad ((T class)) #"sx_isList sxt_Nat T -> lps_all T sx_lrBad = sx_lrBad"
			(let ((set (λ (p) `(Lsyl sx_indSet ,p))))
				(cases* 'lwiListCases
					(tr (mp* 'lps_allEq 'anr refl) (mp* 'lhrNilE '(La1i sx_lrBad_set) nil-sized))
					(let ((elem (fst (snd 'anr))) (rest (snd (snd 'anr))))
						(tr (mp* 'lps_allEq (fst 'anr) refl)
							(mp* 'lhrBadE `(Lsyl lwiElSet ,elem) (set rest) `(Lsyl ,sized-list ,(mp* 'sx_isList_Cons elem rest))))))))

		# -- The induction over the text
		(define (each p) `(!! iald s (!! iald m (!! iald k (exp ,p)))))
		(theorem F lhrNil ((o set) (bound s m k set)) #"lhrAll sx_Nil o"
			`(ax_mp tru ,(each `(mpbird (Lsyl lhrEndC (La1i (ax_mp (ax_mp sx_isList_Nil ,sized-list) (ax_mp ws_setSet lhrNilE))))
				(Lsyl lhrEndMake (iand anr (exp (Lsyl (lhrRunMake ,(code (num-set 10) nil-set)) (iand (La1i lhoNil) anr)))))))))
		(theorem F lhrOverMore ((c t m k n j p q o set))
			#"(c e. abs_byte /\ sx_isList abs_byte t) /\ (lhtPath (natv c) m k n j o /\ lhrOver t n j p q o) -> lhrOver (sx_Cons c t) m k p q o"
			`(exp ,(open `(Lmpd anr ,(snd (snd 'anl)))
				(list '(l1)
					`(Lsyl (lhrRunMake ,(code nat-set 'xSetS)) (iand
						(Lsyl lhoCons (iand ,(fst (up 2)) ,(fst 'anr)))
						(Lmpd ,(snd 'anr) (Lsyl lhtPathAt ,(fst (snd (up 2)))))))))))
		(define step-set '(ax_mp ws_setSet (ax_mp ws_setSet (ax_mp ws_setSet (ax_mp (ax_mp ws_setSet lps_classSet) (ax_mp ws_setSet lps_stepSet))))))
		(theorem F lhrCons ((o c t set) (bound s m k set)) #"(c e. abs_byte /\ sx_isList abs_byte t) /\ lhrAll t o -> lhrAll (sx_Cons c t) o"
			(let*
				((typed '(Lsyl anl anl)) (tc `(Lsyl anl (Lsyl abs_byteE ,(fst typed)))) (tt `(Lsyl anl (Lsyl abs_octSeq ,(snd typed)))))
				(each
					(open 'anr
						(list '(t1 d1 r1)
							`(mpbird (Lsyl lhrEndC ,(tr (mp* 'lps_allEq refl (fst 'anr))
									(mp* 'lhrConsE is-set is-set is-set is-set is-set `(La1i ,step-set) `(Lsyl ,sized-list ,(mp* 'sx_isList_Cons `(Lsyl sx_isNat_el ,(down tc)) (down tt))) refl refl)))
								,(let ((tc (down tc)) (tt (down tt)))
									(open `(Lsyl lhnStep (iand ,tc ,(snd 'anr)))
										(list '() `(Lsyl lhrEndBad ,(tr (mp* 'lps_allEq refl 'anr) `(Lsyl lhrBad ,(down tt)))))
										(list '(n1 j1)
											(open `(Lmpd ,(fst 'anr) (Lsyl (lhrAllAt ,step-set xSetS xSetS),(snd (up 3))))
												(list '() '(Lsyl lhrEndBad anr))
												(list '(n2 j2)
													`(Lsyl lhrEndMake (iand ,(fst 'anr) (Lsyl lhrOverMore (iand ,(fst (up 4)) (iand ,(snd (down 'anr)) ,(snd 'anr)))))))))))))))))
		(theorem F lhrAny ((o set) (T class)) #"sx_isList abs_byte T -> lhrAll T o" (list-ind 'lhrAllC '(!! lhrNil s m k) '(!! lhrCons s m k)))

		# -- The end of the text
		(theorem F lhrHere ((S R class) (y set) (hs #"xSet S")) #"S = y -> sm_ends R S y"
			`(!! xPut s1 hs (iand anr (!! opsUse e1 (La1i emptySet) (Lsyl (!! iex e1) (mpbird (Lsyl foldR (Lsyl (bi1i mSetEq) ,(sym (tr (down 'anr) (up 2)))))(Lsyl foldZero anr)))))))
		(theorem F lhrRunOneC ((M K N J class) (o set)) #"K = J -> (lhtRunOne M K N K lm_nil o <-> lhtRunOne M J N J lm_nil o)" (proof (by congr)))
		(theorem F lhrRunSetC ((M K N J R S class) (o set)) #"R = S -> (lhtRunOne M K N J R o <-> lhtRunOne M K N J S o)" (proof (by congr)))
		(theorem F lhrRunNil ((M K N J class) (o set)) #"lhtRun M K N J o -> lhtRunOne M K N J lm_nil o"
			`(!! opsUse r1 (La1i ,nil-set) (mpbid (Lsyl lhrRunSetC anr) (Lsyl lhtRunAt anl))))
		(theorem F lhrTurned ((d o set)) #"sx_isLDatum d /\ lhgTurns d o -> lhtRunOne (lr_turn (lpd_datum d) lm_nil mz) mz (lr_give (lpd_datum (lps_turn d sx_ldNil))) mz lm_nil o"
			`(!! opsUse k1 (La1i ,(num-set 0)) (mpbid (Lsyl lhrRunOneC anr) (Lsyl lhrRunNil (Lsyl lhgList anl)))))
		(define (at3-set l m k) `(xSetP ,l (xSetP ,m ,k)))
		(theorem F lhrAt3C ((L M K J class) (o set)) #"K = J -> (sm_ends lr_step (lr_at3 L M K) o <-> sm_ends lr_step (lr_at3 L M J) o)" (proof (by congr)))
		(theorem F lhrGivesC ((D E class)) #"D = E -> lr_at3 lm_nil (lr_give (lpd_datum D)) mz = lr_at3 lm_nil (lr_give (lpd_datum E)) mz" (proof (by congr)))
		# nothing is open but the text
		(theorem F lhrClosed ((d r j o set)) #"(lhgAt d r j o /\ r = sx_lnTop) /\ lr_at3 lm_nil (lr_give (lpd_datum (lps_turn d sx_ldNil))) mz = o -> sm_ends lr_step (lr_at3 lm_nil lr_none j) o"
			(let
				((top (λ (k) `(mpbird (Lsyl lhrAt3C ,k)
						(Lsyl (lhtBack ,(at3-set nil-set (num-set 0) `(xSetP (xSetP ,(num-set 0) (xSetP ,(num-set 1) ,datum-set)) ,(num-set 0))) ,(at3-set nil-set (turn-set datum-set nil-set (num-set 0)) (num-set 0)))
							(iand (La1i (ax_mp (lhtEndStep ,datum-set) (lhtEdge ,(at3-set nil-set (num-set 0) `(xSetP (xSetP ,(num-set 0) (xSetP ,(num-set 1) ,datum-set)) ,(num-set 0))) ,(at3-set nil-set (turn-set datum-set nil-set (num-set 0)) (num-set 0)))))
								(Lmpd (Lsyl (lhrHere ,(at3-set nil-set (give-set datum-set) (num-set 0))) (Lsyl anr anl)) (Lsyl lhrTurned ,(fst (fst (fst 'anl))))))))))
					# BEFORE is the way back to what was open
					(not-top (λ (kind before p) `(sylc absurd (La1i ,(head-ne 'lnTop kind)) ,(tr (sym (list 'Lsyl (snd (fst 'anl)) before)) p)))))
				(open `(Lsyl (lhgInv xSetS ,datum-set xSetS) ,(snd (snd (fst (fst 'Lid)))))
					(list '() (top (snd 'anr)))
					(list '(d1 k1 f1 j1)
						(open (fst (fst 'anr))
							(list '() (not-top 'lnList 'anl (fst 'anr))) (list '() (not-top 'lnOctets 'anl (fst 'anr))) (list '() (not-top 'lnTail 'anl (fst 'anr)))
							(list '(e1) (not-top 'lnShut 'anl (fst (fst 'anr))))))
					(list '(k1 j1) (not-top 'lnMark 'Lid (fst (fst 'anr)))))))

		(define (head x kind) `(wceq (sx_head ,x) (,kind)))
		(define all-at '(wceq (lps_read__1 I) (sx_lrAt T D K)))
		(define last-at '(wceq (lps_read__2 I) (sx_lrAt U E R)))
		(generate F (λ (env mutation)
			(map (λ (r) (equation env (append r '((lps_read I)))))
				`((lhrReadBad (I X Y) ((wceq (lps_read__1 I) X) (wceq (lps_read__2 I) Y) (wn ,(head 'X 'sym_lrAt))))
					(lhrReadLast (I T D K Y) (,all-at (wceq (lps_read__2 I) Y) (wn ,(head 'Y 'sym_lrAt))))
					(lhrReadToken (I T D K U E R) (,all-at ,last-at (wn ,(head 'U 'sym_lkNone))))
					(lhrReadOpen (I T D K U E R) (,all-at ,last-at ,(head 'U 'sym_lkNone) (wn ,(head 'R 'sym_lnTop))))
					(lhrReadOk (I T D K U E R) (,all-at ,last-at ,(head 'U 'sym_lkNone) ,(head 'R 'sym_lnTop)))))))
		(theorem F lhrBadHead () #"~ sx_head sx_lrBad = sym_lrAt" `(ax_mp ,(sx-sym-ne 'lrBad 'lrAt) (ax_mp ,(tr (sym '(La1i sx_headNode)) 'Lid) con3)))
		(theorem F lhrFirstC ((X Y class)) #"X = Y -> sx_arg1 X = sx_arg1 Y" (proof (by congr)))
		(theorem F lhrSecondC ((X Y class)) #"X = Y -> sx_arg2 X = sx_arg2 Y" (proof (by congr)))
		(theorem F lhrThirdC ((X Y class)) #"X = Y -> sx_arg3 X = sx_arg3 Y" (proof (by congr)))
		(theorem F lhrLastAt ((I T D K Y class))
			#"lps_read__1 I = sx_lrAt T D K /\ lps_step (sx_B0 (sx_B1 (sx_B0 (sx_B1 sx_Z)))) sx_lhLine T D K = Y -> lps_read__2 I = Y"
			(let ((arg (λ (cong node) (tr `(Lsyl ,cong anl) (list 'La1i node)))))
				(tr (mp* 'lps_stepEq refl refl (arg 'lhrFirstC 'sx_arg1Node) (arg 'lhrSecondC 'sx_arg2Node) (arg 'lhrThirdC 'sx_arg3Node)) 'anr)))
		(theorem F lhrLastC ((C D S T M K class) (o set)) #"C = D /\ S = T -> (lhkGo C S M K o <-> lhkGo D T M K o)" (proof (by congr)))
		(theorem F lhrLast ((t d r n j o set)) #"lhkTok t n /\ lhgAt d r j o -> lhkGo sxt_lf (lps_step (sx_B0 (sx_B1 (sx_B0 (sx_B1 sx_Z)))) sx_lhLine t d r) n j o"
			(let ((ten (is-nat 10)))
				`(!! opsUse c1 (La1i (ax_mp ,ten sx_indSet))
					(mpbid (Lsyl lhrLastC (iand ,(tr '(Lsyl natvEq anr) `(La1i ,(value 10)))
							,(mp* 'lps_stepEq 'anr (tr '(Lsyl lps_classEq anr) `(La1i (ax_mp (iani ,ten ,(value 10)) lhcOnly10))) refl refl refl)))
						(Lsyl lhnStep (iand (mpbird (Lsyl sx_indCong anr) (La1i ,ten)) anl))))))
		# what has the head of KIND, and by P that of another one
		(define (no-head kind other p) `(sylc absurd (La1i ,(sx-sym-ne other kind)) ,p))
		(theorem F lhrNone ((T M class)) #"lhkTok T M /\ sx_head T = sym_lkNone -> M = lr_none"
			(let*
				((not (λ (other is) (no-head 'lkNone other (tr (sym (tr `(Lsyl sx_headEq ,is) '(La1i sx_headNode))) (snd 'anl)))))
					(one (λ (other) (list '() (not other (fst 'anr))))) (more (λ (names other) (list names (not other (fst (fst 'anr)))))))
				(open (fst 'Lid) (list '() (snd 'anr)) (one 'lkNote) (one 'lkHash) (one 'lkDot)
					(more '(a1) 'lkConst) (more '(a1) 'lkSign) (more '(a1 b1 l1) 'lkNumber) (more '(a1) 'lkWord) (more '(a1) 'lkText))))
		(theorem F lhrTop ((R class)) #"sx_isLOpen R /\ sx_head R = sym_lnTop -> R = sx_lnTop"
			(let ((not (λ (other) (list '() (no-head 'lnTop other (tr (sym (fst 'anr)) (snd 'anl)))))))
				(open '(Lsyl sx_isLOpenInv anl) (list '() 'anr) (not 'lnList) (not 'lnOctets) (not 'lnTail) (not 'lnShut) (not 'lnMark))))
		(theorem F lhrPathSetC ((C M K N J R S class) (o set)) #"R = S -> (lhtPathOne C M K N J R o <-> lhtPathOne C M K N J S o)" (proof (by congr)))
		(theorem F lhrPathNil ((C M K N J class) (o set)) #"lhtPath C M K N J o -> lhtPathOne C M K N J lm_nil o"
			`(!! opsUse r1 (La1i ,nil-set) (mpbid (Lsyl lhrPathSetC anr) (Lsyl lhtPathAt anl))))
		(theorem F lhrAtNoneC ((M K class) (o set)) #"M = lr_none -> (sm_ends lr_step (lr_at3 lm_nil M K) o <-> sm_ends lr_step (lr_at3 lm_nil lr_none K) o)" (proof (by congr)))

		(theorem F lhrInit ((o set)) #"lhkRel (sx_lrAt sx_lkNone sx_ldNil sx_lnTop) lr_none (pr (lr_open u1 lm_nil) mz) o"
			`(ax_mp tru (Lsyl (lhkRelMake sx_lkNone_set sx_ldNil_set sx_lnTop_set) (iand ,refl (La1i (iani lhkTokNone lhgOpenTop))))))
		(theorem F lhrReads ((T D class) (bound o set)) #"lhrRuns T lr_none (pr (lr_open u1 lm_nil) mz) o /\ o = lr_at3 lm_nil (lr_give D) mz -> lr_reads (sxd_bytes T) D"
			(open 'anl (list '(l1)
				(open (snd 'anr) (list '(s1)
					(open (snd 'anr) (list '(n1)
						`(iand ,(fst (fst (downs 2 'anr)))
							,(ex '(l1) `(iand ,(snd (fst (downs 2 'anr))) ,(ex '(s1 o n1) `(iand (iand ,(fst (down 'anr)) ,(snd (up 3))) anr))))))))))))
		(define init-set '(ax_mp sx_lnTop_set (ax_mp sx_ldNil_set (ax_mp sx_lkNone_set sx_lrAt_set))))
		(theorem F pub lph_read ((I D class))
			#"sx_isList abs_byte I -> lps_read I = sx_Some D -> sx_isLDatum D /\ lr_reads (sxd_bytes I) (lpd_datum D)"
			(let*
				((none (λ (d lemma . facts) `(sylc absurd (La1i lwiNoSome) ,(tr (sym (apply mp* (cons lemma facts))) (downs d '(Lsyl anr anl))))))
					(end `(Lmpd (La1i lhrInit) (Lsyl (lhrAllAt ,init-set ,(num-set 0) ,(tset '((0 1 . (0 . 0)) . 0))) (Lsyl lhrAny (Lsyl anl anl))))))
				`(exp (!! opsUse o1 (La1i ,(at3-set nil-set (give-set datum-set) (num-set 0)))
					,(open end
						(list '() (none 1 'lhrReadBad 'anr refl '(La1i lhrBadHead)))
						(list '(n1 j1) (open (fst 'anr) (list '(t1 d1 r1)
							(open `(Lsyl lhrLast ,(snd 'anr))
								(list '() (let ((all (fst (down 'anr)))) (none 3 'lhrReadLast all `(Lsyl lhrLastAt (iand ,all anr)) '(La1i lhrBadHead))))
								(list '(n2 j2) (open (fst 'anr) (list '(t2 d2 r2)
									(let* ((all (fst (downs 2 'anr))) (last `(Lsyl lhrLastAt (iand ,all ,(fst 'anr)))))
										(cases* '(La1i em)
											(cases* '(La1i em)
												(let*
													((all (downs 2 all)) (last (downs 2 last)) (at (snd (snd (downs 2 'anr))))
														(turned `(Lsyl sx_Some_inj1 ,(tr (sym (mp* 'lhrReadOk all last (down 'anr) 'anr)) (downs 6 '(Lsyl anr anl))))))
													`(iand
														(mpbid (Lsyl sx_indCong ,turned) ,(mp* 'lps_turnTy (fst (fst at)) '(La1i sx_isLDatum_ldNil)))
														(Lsyl (!! lhrReads o1) (iand
															(Lmpd
																(Lmpd
																	(mpbird (Lsyl lhrAtNoneC (Lsyl lhrNone (iand ,(fst (snd (downs 2 'anr))) ,(down 'anr))))
																		(Lsyl lhrClosed (iand (iand ,at (Lsyl lhrTop (iand ,(fst (snd at)) anr))) ,(tr `(Lsyl lhrGivesC ,turned) (sym (downs 6 'anr))))))
																	(Lsyl lhrPathNil ,(snd (downs 3 'anr))))
																,(snd (downs 5 'anr)))
															,(downs 6 'anr)))))
												(none 6 'lhrReadOpen (down (down all)) (down (down last)) (down 'anr) 'anr))
											(none 5 'lhrReadToken (down all) (down last) 'anr)))))))))))))))))

