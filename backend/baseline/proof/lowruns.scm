# 1 item of rank 0 more in front of what the induction has: from its row, with what `next` and `enter` do behind it
(define-library (backend baseline proof lowruns)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend lisp push over) over-classes)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof relate) core-of writes)
		(backend baseline proof regions)
		(only (backend baseline proof branches) at-terms)
		(except (backend baseline proof bodyruns) F)
		(prefix (only (backend baseline proof usual) F) backend/baseline/proof/usual:)
		(prefix (only (backend baseline proof loopshapes) F) backend/baseline/proof/loopshapes:))
	(export F S g from run state all1 nat-n nat-w nat-a sum-is nat-all nat-own count left rooms body ready low-item first-off run-set kept-low)
	(begin
		(define F (unit "backend/baseline/proof/lowruns"))
		(import-unit F backend/baseline/proof/usual:F)
		(import-unit F backend/baseline/proof/loopshapes:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (all-in names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define b-set '((b set)))

		# --The words of the statements
		(define (row-text m v k g h w z f q r n)
			(sp "blr_row J" v "Vf" m "A B C O S" g "I (pAdd Oc" (str q ")") h "Sr D" w z f "(pAdd Jc" (str r ")") "Ls Ad Nb" k "Kw Fi E X Sn Dn In" q r "Pc Jc bln_go P L R" n "b"))
		(define row-vars '(m v k g h w z f q r n))
		(define row-args '(J Vf A B C O S Ls Ad Nb Kw P L R Sr D I Fi E X Sn Dn In Oc Jc Pc))
		(def F bli_anyrow ((J Vf A B C O S Ls Ad Nb Kw P L R Sr D I Fi E X Sn Dn In Oc Jc Pc class) (b set) (dummy m v k g h w z f q r n set)) wff
			(str (foldr (λ (v p) (str "A. " (symbol->string v) " " p)) "" row-vars) (row-text "m" "v" "k" "g" "h" "w" "z" "f" "q" "r" "n")))
		(define F (at-terms F "bli_anyrowAt" row-args b-set "bli_anyrow J Vf A B C O S Ls Ad Nb Kw P L R Sr D I Fi E X Sn Dn In Oc Jc Pc b" row-vars '() row-text))
		(define item "(blt_with Fi E X)")
		(define rows-is "bli_rows J Vf A B C O S Ls Ad Nb Kw Ku Kp Co Cc P L R Sr D I Fi E X Sn Dn In Tc b")
		(define rows-has
			(str "E. o E. j E. p ((((pNat o /\\ pAdd I o = In) /\\ bli_most Co " item #" o) /\ ((pNat j /\ bli_most Cc " item #" j) /\ (pNat p /\ ~ paLT Tc (pAdd (pAdd Kp p) (pMul Ku j))))) /\ "
				"(blr_rowed J A L -> bli_anyrow J Vf A B C O S Ls Ad Nb Kw P L R Sr D I Fi E X Sn Dn In o j p b))"))
		(def F bli_rows ((J Vf A B C O S Ls Ad Nb Kw Ku Kp Co Cc P L R Sr D I Fi E X Sn Dn In Tc class) (b set) (dummy o j p set)) wff rows-has)
		(theorem F bli_rowsOut ((J Vf A B C O S Ls Ad Nb Kw Ku Kp Co Cc P L R Sr D I Fi E X Sn Dn In Tc class) (b set) (bound o j p set)) (str rows-is " -> " rows-has) 'Lid)

		# --Nothing waits before such an item, so the state is the one that is said
		(theorem F bli_noneWaits ((H Fi class) (bound x f set)) #"blr_entered H Fi /\ bli_usual Fi -> H = mz"
			(named `(Lmpd anl (eord (exp anr) (eord (exp (sylc absurd anr (Lsyl bli_usualLow ,(on 'anl 'anr))))
				(!! opsElim x (!! opsElim f (exp (sylc absurd (Lsyl bli_usualRuns ,(on 'anl 'anr)) ,(on 'anr 'anr))))))))))
		(theorem F bli_dueIs ((V Ls Kw Hw Sr D I Q Rg N Sn Dn In Qn Rn Nn class) (bound x f r set))
			#"Hw = mz /\ blr_due V Ls Kw Hw Sr D I Q Rg N Sn Dn In Qn Rn Nn -> ((Sn = Sr /\ Dn = D) /\ (In = I /\ Qn = Q)) /\ (Rn = Rg /\ Nn = N)"
			(named `(Lmpd anr (eord (exp ,(on 'anr 'anr)) (!! opsElim x (!! opsElim f (!! opsElim r (exp (sylc absurd (La1i (xPairNe xSetS)) (mEqTrd (opsSym ,(on 'anr 'anl 'anl 'anl 'anl)) ,(on 'anl 'anl)))))))))))
		(define (all-text hw s d i q r) (sp "blr_all J V Vf M A B C O S G" i q "H" s d "W Z F" r hw "Ls Ad Nb K"))
		(theorem F bli_allC ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Sn Dn In Qn Rn Hn class))
			(str #"((Sn = Sr /\ Dn = D) /\ (In = I /\ Qn = Q)) /\ (Rn = Rg /\ Hn = Hw) -> (" (all-text "Hn" "Sn" "Dn" "In" "Qn" "Rn") " <-> " (all-text "Hw" "Sr" "D" "I" "Q" "Rg") ")") (proof (by congr)))
		(theorem F bli_allRoom ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K class)) (str (all-text "Hw" "Sr" "D" "I" "Q" "Rg") " -> pNat Q") (named (fst (core-of (on 'anl 'anl 'anl) 'room))))
		(theorem F bli_allNatI ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K class)) (str (all-text "Hw" "Sr" "D" "I" "Q" "Rg") " -> pNat I") (named (core-of (on 'anl 'anl 'anl) 'nat-i)))
		(theorem F bli_lowItem((M A S Fi E X class)) #"blr_work M A S Fi E X /\ blt_isLow Fi -> blr_item M A S Fi E X"
			(named `(Lmpd anl (eord (exp ,(on 'anr 'anr)) (exp (sylc absurd ,(on 'anr 'anl) anlr))))))

		# --How the row goes on
		(define kept-low #"(blm_same (blt_writes A B C S) M m /\ blr_blocks M m A Nb)")
		(theorem F bli_thenSet ((J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sn Dn In Qn Rn Bl P L R N class) (b set) (bound m v k h s d i q g n set))
			(str "A. m A. v A. k A. h A. s A. d A. i A. q A. g A. n (((" (all-of "v" "m" "G" "H" "W" "Z" "F" "h" "k" "s" "d" "i" "q" "g") #" /\ (h = mz /\ " (sp "blr_due Vf Ls Kw h s d i q g n Sn Dn In Qn Rn N")
				#")) /\ " kept-low ") -> " (goal-at "Bl" "m" "n") ") -> blr_then J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sn Dn In Qn Rn Bl P L R N b") (named 'Lid))
		(define F (add-theorem F 'bli_thenBy `((Gi wff) (J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sn Dn In Qn Rn Bl P L R N class) (b set) (bound m v k h s d i q g n x1 f1 r1 set)
				(hGo ,(str #"Gi /\ (" (all-of "v" "m" "G" "H" "W" "Z" "F" "mz" "k" "Sn" "Dn" "In" "Qn" "Rn") #" /\ " kept-low ") -> " (goal-at "Bl" "m" "N"))))
			"Gi -> blr_then J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sn Dn In Qn Rn Bl P L R N b"
			(let ((is `(Lsyl (!! bli_dueIs x1 f1 r1) ,(on 'anr 'anl 'anr))))
				(named `(Lsyl (!! bli_thenSet m v k h s d i q g n) ,(all-in '(m v k h s d i q g n) `(exp
					(mpbid ,(congr 'congr_blp_ok same same same same same same same (snd (snd is)))
						(Lsyl hGo (iand anl (iand (mpbird (Lsyl bli_allC (iand ,(fst is) (iand ,(fst (snd is)) (opsSym ,(on 'anr 'anl 'anr 'anl))))) ,(on 'anr 'anl 'anl)) ,(on 'anr 'anr))))))))))))

		# --Inside a body behind the row
		(define F (fold (over-classes inside-args) F (list (list 'bli_insideSet inside-parts (str inside-has " -> " inside-is)))))
		(define lows-text (λ (m u f e x r) (sp "(pr" m "(pr" u (str "(pr (blt_with " f) e (str x ")") (str r #")) e. Lo /\ (blt_isLow ") f #"/\ ~ E. l blt_starts" f "l)) -> pr" m "(pr" u (str r ") e. Lo"))))
		(define F (at-terms F "blr_lowsGoAt" '(Lo) '() "blr_lowsGo Lo" '(m u f e x r) '(l) lows-text))
		(define F (at-terms F "blr_saysAt" '(A Nb Lo) '() "blr_says A Nb Lo" '(m u f e x r) '()
			(λ (m u f e x r) (sp "pr" m "(pr" u (str "(pr (blt_with " f) e (str x ")") (str r ")) e. Lo -> blr_labelled") m "A Nb" f))))
		(theorem F bli_writesSelf ((A B C O S class)) "bls_order A B C O S -> blm_less (blt_writes A B C S) (blt_writes A B C S)"
			`(Lsyl blm_lessAnd (iand (Lsyl blm_lessLeft ,(region-less 'Lid writes writes)) (Lsyl blm_lessRight ,(region-less 'Lid '(("arena" B)) '(("arena" B)))))))
		(theorem F bli_writesWalks ((A B C O S class)) "bls_order A B C O S -> blm_less (blt_writes A B C S) (blr_walks A B C S)" '(Lsyl blm_lessLeft bli_writesSelf))
		(theorem F bli_noStarts ((F class) (bound l set)) "A. l ~ blt_starts F l -> ~ E. l blt_starts F l" '(inotda (sylc absurd (Lsyl (bi1i (!! df_ex l)) anr) anl)))
		(theorem F bli_usualNone ((F class) (bound l set)) "bli_usual F -> ~ E. l blt_starts F l" '(Lsyl (!! bli_noStarts l) (!! iald l (bli_usualIn xSetS))))
		(define before (str "(bls_order A B C O S /\\ blr_between B C Z) /\\ ((blr_quiet A B C S Nb Ev Eh Lo /\\ (blr_lowsGo Lo /\\ bli_usual Fi)) /\\ (blm_same (blt_writes A B C S) M N /\\ blr_blocks M N A Nb))"))
		(theorem F bli_bodyLow ((M N A B C O S Z Nb Zs Dp Ev Eh Lo Co Cc Cb Fi E X Is Y Un Q Rg Qn Rn class) (bound x y l m1 n1 y1 set)
				(sM "xSet M") (sN "xSet N") (sFi "xSet Fi") (sE "xSet E") (sX "xSet X") (sIs "xSet Is") (sY "xSet Y") (sU "xSet Un"))
			(str "(" before #") /\ (" (body-of "M" "Z" "Is" (str "(pr " item " Is)") "Y" "Un" "Q" "Rg") #" /\ blr_rooms C Z Co Cc Cb Is Qn Rn) -> (" (body-of "N" "Z" "Is" "Is" "Y" "Un" "Qn" "Rn") #" /\ blr_kept A B S Z Eh Y M N)")
			(let* ((g (λ steps (apply on (cons 'anl steps)))) (order (g 'anl 'anl)) (same-low (g 'anr 'anr 'anl)) (usual (g 'anr 'anl 'anr 'anr)) (known (on 'anr 'anl 'anl))
					(moved (λ (less) `(Lsyl blm_sameLess (iand ,less ,same-low))))
					(quiet (λ (set) `(Lmpd (iand ,(moved `(Lsyl bli_writesWalks ,order)) ,(g 'anr 'anr 'anr)) (Lsyl (!! blr_quietAt m1 n1 y1 sM sN ,set) ,(g 'anr 'anl 'anl)))))
					(names `(Lmpd ,(pth known 'anr 'anr 'anl) ,(fst (quiet 'sY)))))
				(named `(iand (iand
						(iand (Lmpd ,(fst known) (Lsyl blr_comingKeep (iand ,order ,(moved `(Lsyl blr_writesBehind ,order)))))
							(iand (Lsyl (!! blr_openingBody x y) (iand (iand ,(g 'anl) ,(moved `(Lsyl blm_lessLeft (Lsyl bli_writesSelf ,order)))) ,(pth known 'anr 'anl)))
								(iand ,(fst names) (Lmpd
									(Lmpd (iand ,(pth known 'anr 'anr 'anr) (iand (Lsyl bli_usualLow ,usual) (Lsyl (!! bli_usualNone l) ,usual)))
										(Lsyl (blr_lowsGoAt sM sU sFi sE sX sIs) ,(g 'anr 'anl 'anr 'anl)))
									,(snd (quiet '(xSetP sU sIs)))))))
						,(on 'anr 'anr))
					(iand ,(moved `(Lsyl blr_innerWrites ,(g 'anl))) ,(snd names))))))

		# --Numbers
		(theorem F bli_stepsFit ((P W J N Kp A Na M class))
			#"((((pNat P /\ pNat Kp) /\ (pNat J /\ pNat W)) /\ (pNat N /\ pNat A)) /\ pNat Na) /\ ((M = pAdd Na N /\ pAdd Na Kp = pAdd A W) /\ ~ paLT A (pAdd (pAdd Kp P) J)) -> ~ paLT M (pAdd P (pAdd W (pAdd J N)))"
			(proof (by lia :cert ((2 1) (1 -1) (0 -1)))))
		(theorem F bli_octetsFit ((I O Q In class)) #"((pNat I /\ pNat O) /\ pNat Q) /\ pAdd I O = In -> pAdd I (pAdd O Q) = pAdd In Q" (proof (by lia :cert ((0 1)))))
		(theorem F bli_sumNat ((C R N class) (bound f r v w y i z set) (hR "xSet R") (hN "xSet N")) "blt_sum C R N -> pNat N"
			(let* ((back `(opsSym ,(on 'anl 'anl 'anr))) (is (λ (p) `(mpbird (Lsyl obl_natC ,(snd p))))))
				(named `(Lmpd (Lsyl (ax_mp bli_sumMono (!! sx_indInv y i z)) Lid) (!! opsElim y (impd (exp (!! opsElim i (exp (Lmpd (Lsyl (bi1i blt_sumAt) ,(on 'anr 'anr)) (eord
					(exp (,@(is `(xInjD hR hN ,(num 0) ,(num 0) (mEqTrd ,back anr))) (La1i ,(bkM-nat 0))))
					,(elim '(f r v w) `(exp (,@(is `(xInjD hR hN (xSetP xSetS xSetS) blm_addSet (mEqTrd ,back ,(on 'anr 'anr)))) (sylc pAddNat ,(on 'anr 'anl 'anr 'anl) ,(on 'anr 'anl 'anr 'anr))))))))))))))))
		(theorem F bli_natSum ((A B N class)) #"(pNat A /\ pNat B) /\ N = pAdd A B -> pNat N" '(mpbird (Lsyl obl_natC anr) (sylc pAddNat (Lsyl anl anl) (Lsyl anr anl))))
		(define (cut p body) `(Lmpd ,p (exp ,body)))
		(define run-set `(ax_mp (ax_mp ,(num 0) (ax_mp (xSetP (xSetP ,(num 0) ,(num 64)) sA) sxd_consSet)) sxd_from1Set))

		# --The item, its row, and `next` behind it
		(define F (add-theorem F 'bli_runsSet `((J Vf A B C O S G H W Z F Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw Sr D Y T Fi E X Is I Xb Js Ij Na Nc P L R N class) (b set) (bound ,@runs-vars set))
			(str (foldr (λ (v p) (str "A. " (symbol->string v) " " p)) "(" runs-vars) (apply runs-text (map symbol->string runs-vars))
				") -> blr_runs J Vf A B C O S G H W Z F Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw Sr D Y T Fi E X Is I Xb Js Ij Na Nc P L R N b") (named 'Lid)))
		(theorem F bli_rowOut ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Kw Fi E X Sn Dn In Qn Rn Kt Kc Bl P L R N class) (b set))
			(str "blr_row J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Kw Fi E X Sn Dn In Qn Rn Kt Kc Bl P L R N b -> (((((blm_ready P L M A N /\\ (blr_item M A S Fi E X /\\ blr_labelled M A Nb Fi)) /\\ "
				(all-text "mz" "Sr" "D" "I" "Q" "Rg") #") /\ ((pAdd I Q = pAdd In Qn /\ (pNat Qn /\ ~ paLT Qn blc_most_octets)) /\ (Rg = pAdd Kc Rn /\ pNat Rn))) /\ "
				"blr_then J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sn Dn In Qn Rn bln_next P L R N b) -> " (goal-at "Bl" "M" "(pAdd Kt N)") ")") (named 'Lid))
		# In context D, a hypothesis `Gi -> ..` and what `blr_runs` says of the run: level 1. 2: the state as it is said; 3: numbers; 4: the sum of the steps;
		# 5: the row's costs; 6: what is left of the rooms
		(define S 'xSetS)
		(define (g d h) `(Lsyl ,h ,(up d)))
		(define (from d i . way) (apply pth (cons (at d i) way)))
		(define run-ways '((ready anl anl anl anl anl anl) (rowed anl anl anl anl anl anr) (says anl anl anl anl anr) (work anl anl anl anr anl) (allowed anl anl anl anr anr)
			(entered anl anl anr anl anl anl) (between anl anl anr anl anr anl) (le anl anl anr anl anr anr anl) (most anl anl anr anl anr anr anr) (sum anl anl anr anr anl) (sum-after anl anl anr anr anr)
			(all anl anr anl anl) (due anl anr anl anr) (body anl anr anr) (ends anr)))
		(define (run d key) (apply from (append (list d 1) (cdr (assq key run-ways)))))
		(define waits `(Lsyl (!! bli_noneWaits x2 f2) (iand ,(run 1 'entered) ,(g 1 'hF))))
		(define due-is `(Lsyl (!! bli_dueIs x2 f2 r2) (iand ,waits ,(run 1 'due))))
		(define state `(iand (mpbird (Lsyl bli_allC (iand ,(fst due-is) (iand ,(fst (snd due-is)) (opsSym ,waits)))) ,(run 1 'all)) ,(snd (snd due-is))))
		(define (all1 d) (from d 2 'anl))
		(define numbers `(iand (iand (Lsyl blr_allOrder ,(all1 2)) (Lsyl bli_allNatI ,(all1 2))) (iand (Lsyl bli_allRoom ,(all1 2)) (Lsyl blr_allNat ,(all1 2)))))
		(define (nat-n d) (pth (run d 'ready) 'anl 'anr))
		(define (nat-w d) (from d 4 'anl 'anr 'anr))
		(define (nat-a d) (from d 4 'anl 'anr 'anl))
		(define (sum-is d) (from d 4 'anr))
		(define (nat-all d) (fst (run d 'sum)))
		(define (nat-own d) (fst `(Lmpd ,(from d 4 'anl 'anl 'anr) (Lsyl (blt_paysEnterAt sFi sE sX ,S) ,(fst (g d 'hKp))))))
		(define (count d) `(opsSym ,(from d 2 'anr)))
		(define (left d) (from d 6 'anl))
		(define (rooms d) (from d 6 'anr))
		(define (body d) (run d 'body))
		(define (ready d nat all) `(Lsyl blr_allReady (iand (iand ,(run d 'ready) ,nat) ,all)))
		(define low-item `(Lsyl bli_lowItem (iand ,(run 6 'work) (Lsyl bli_usualLow ,(g 6 'hF)))))
		# From a proof MIDDLE for the first item with its costs `a`, in the context of the levels 1 to 4
		(define (first-off middle)
			`(Lsyl (!! bli_runsSet ,@runs-vars) ,(all-in runs-vars `(exp ,(cut state (cut numbers
				`(Lmpd (Lsyl (!! bli_costsOff a w1 (xSetP sFi (xSetP sE sX)) sIs) ,(snd (run 3 'sum))) ,(elim '(a w1) `(exp ,middle)))))))))
		(define next-args '(J Vf A B C O S G H W Z F Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw Sr D Y T Fi E X Is I Tn Xb Js Ij Sn Dn In Na Nc P L R N))
		(define rows-at (str "bli_rows J Vf A B C O S Ls Ad Nb Kw Ku (blt_entering Kp Kq Fi E) Co Cc P L R Sr D I Fi E X Sn Dn In a b"))
		(define plain-hyps
			`((sA "xSet A") (sG "xSet G") (sH "xSet H") (sW "xSet W") (sZ "xSet Z") (sF "xSet F") (sFi "xSet Fi") (sE "xSet E") (sX "xSet X") (sIs "xSet Is") (sSn "xSet Sn") (sDn "xSet Dn") (sIn "xSet In")
				(sY "xSet Y") (sTn "xSet Tn") (sXb "xSet Xb") (sJs "xSet Js") (sNa "xSet Na") (sNc "xSet Nc") (sN "xSet N") (hKu "Gi -> pNat Ku") (hKp #"Gi -> blt_paysEnter Ct Kp Kq /\ pNat Kw") (hF "Gi -> bli_usual Fi")
				(hT "Gi -> bli_turns J Vf A B C O S Ls Ad Nb Kw Kp Kq Zs Dp Ev Eh Lo Co Cc Cb P L R b") (hLink "Gi -> blr_links Eh") (hQuiet "Gi -> blr_quiet A B C S Nb Ev Eh Lo") (hLows "Gi -> blr_lowsGo Lo")
				(hRow ,(str "Gi -> A. a (pr " item " a e. Ct -> " rows-at ")"))
				(hB "Gi -> bli_goes J Vf A B C O S Z Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Sn Dn Y Is In (pr Tn Xb) Js Ij b")))
		(define F (add-closed F 'bli_plainRuns `((Gi wff) (,@next-args class) (b set) (bound a set) (dummies ,@runs-vars h9 s9 d9 i9 q9 g9 n9 x9 f9 r9 w1 o1 j1 p1 q1 r1 m1 v2 k1 x2 f2 r2 v4 x5 y5 l5 m5 n5 y6 j3 set) ,@plain-hyps)
			"Gi -> blr_runs J Vf A B C O S G H W Z F Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw Sr D Y T Fi E X Is I Xb Js Ij Na Nc P L R N b"
			(let* ((nat-kj (λ (d) `(sylc pMulNat ,(g d 'hKu) ,(from d 5 'anl 'anr 'anl 'anl)))) (paid (λ (d) (from d 5 'anl 'anr 'anr)))
					(nat-later (λ (d) `(sylc pAddNat ,(nat-kj d) ,(nat-n d)))) (nat-rest (λ (d) `(sylc pAddNat ,(nat-w d) ,(nat-later d))))
					# behind the row: 7 is the state there, 8 the body
					(after `(Lsyl (!! bli_bodyLow x5 y5 l5 m5 n5 y6 ,S ,S sFi sE sX sIs sY ,S)
						(iand (iand (iand ,(from 7 3 'anl 'anl) ,(run 7 'between)) (iand (iand ,(g 7 'hQuiet) (iand ,(g 7 'hLows) ,(g 7 'hF))) ,(from 7 7 'anr))) (iand ,(body 7) ,(rooms 7)))))
					(ends `(Lsyl bli_endsLess (iand (iand (iand (iand ,(g 8 'hKu) ,(from 8 5 'anl 'anr 'anl 'anl)) (iand (Lsyl bli_costsNat ,(run 8 'sum-after)) ,(nat-n 8))) ,(pth (left 8) 'anr 'anr))
						(Lsyl (bli_endsMove ,S ,S sY sY) (iand (iand ,(from 8 8 'anr) ,(g 8 'hLink)) ,(run 8 'ends))))))
					(next `(bli_next ,S sG sH sW sZ sF ,(num 0) sSn sDn sY sIn sTn sXb ,S ,S ,S ,S sNc blm_addSet blm_addSet ,(g 8 'hKp) ,(g 8 'hT) ,(g 8 'hLink) ,(g 8 'hB)
						(iand ,(ready 8 (nat-rest 8) (from 8 7 'anl)) ,(nat-later 8)) (iand ,(run 8 'rowed) ,(run 8 'says)) ,(run 8 'between) ,(run 8 'most)
						(iand ,(from 8 4 'anl 'anl 'anl) ,(run 8 'sum-after)) (La1i (ax_mp tru (!! bli_unfusedNone x2 f2)))
						(Lsyl (bli_insideSetAt ,S ,S sSn sDn sIn ,S ,S) (iand (iand ,(from 8 7 'anl) (La1i (ax_mp (ax_mp tru blr_dueNone) anr))) ,(from 8 8 'anl))) ,ends))
					(then `(Lsyl (!! bli_thenBy m1 v2 k1 h9 s9 d9 i9 q9 g9 n9 x9 f9 r9 ,(cut after next)) Lid))
					(states `(mpbird (Lsyl bli_allC (iand (iand (iand ,same ,same) (iand ,same ,(pth (left 6) 'anl 'anr))) (iand ,(pth (left 6) 'anr 'anr) ,same))) ,(all1 6)))
					(row `(Lmpd (iand (iand
								(iand (iand ,(ready 6 (nat-rest 6) (all1 6)) (iand ,low-item
(Lmpd ,(pth (body 6) 'anl 'anr 'anr 'anr) (Lsyl (blr_saysAt ,S ,S sFi sE sX sIs) ,(run 6 'says))))) ,states)
								(iand (iand (Lsyl bli_octetsFit (iand (iand (iand ,(from 6 3 'anl 'anr) ,(from 6 5 'anl 'anl 'anl 'anl)) ,(pth (left 6) 'anl 'anl)) ,(from 6 5 'anl 'anl 'anl 'anr)))
										(iand ,(pth (left 6) 'anl 'anl) (Lsyl (!! blr_payRoom v4) (iand ,(pth (left 6) 'anl 'anl) ,(rooms 6)))))
									(iand ,same ,(pth (left 6) 'anr 'anl))))
							,then)
						(Lsyl bli_rowOut (Lsyl (bli_anyrowAt ,S ,S ,S sG sH sW sZ sF ,S ,S blm_addSet) (Lmpd ,(run 6 'rowed) ,(from 6 5 'anr)))))))
				(first-off
						`(Lmpd (Lsyl (!! bli_rowsOut o1 j1 p1) (Lmpd ,(from 4 4 'anl 'anl 'anr) (Lsyl (!! eal a) ,(g 4 'hRow)))) ,(elim '(o1 j1 p1) `(exp
							(Lmpd (Lsyl (!! bli_roomsOff q1 r1 (xSetP sFi (xSetP sE sX)) sIs) (iand (iand ,(snd (body 5)) (iand ,(from 5 3 'anr 'anl) ,(from 5 3 'anr 'anr)))
									(iand (iand ,(from 5 5 'anl 'anl 'anl 'anl) ,(from 5 5 'anl 'anl 'anr)),(from 5 5 'anl 'anr 'anl))))
								,(elim '(q1 r1) `(exp (Lmpd ,row (Lsyl (!! blp_lessOk j3 ,S ,run-set) (iand (Lsyl bli_natSum (iand (iand ,(nat-all 6) ,(nat-n 6)) ,(count 6)))
									(Lsyl bli_stepsFit (iand (iand (iand (iand (iand ,(fst (paid 6)) ,(nat-own 6)) (iand ,(nat-kj 6) ,(nat-w 6))) (iand ,(nat-n 6) ,(nat-a 6))) ,(nat-all 6))
										(iand (iand ,(count 6) ,(sum-is 6)) ,(snd (paid 6))))))))))))))))))
))
