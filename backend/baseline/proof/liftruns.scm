# 1 item of a higher rank in front: its row writes no code, but makes other items of it
(define-library (backend baseline proof liftruns)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof follows) add-def)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof branches) at-terms)
		(except (backend baseline proof bodyruns) F)
		(only (backend baseline proof lowruns) S g from run run-set)
		(prefix (only (backend baseline proof goesruns) F) backend/baseline/proof/goesruns:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/liftruns"))
		(import-unit F backend/baseline/proof/goesruns:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (all-in names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (cut p body) `(Lmpd ,p (exp ,body)))
		(define b-set '((b set)))
		(define (n k) `(La1i ,(bkM-nat k)))

		# --The words of the statements
		(define (spends-text n) (str "blt_sum C F " n #" -> E. t (blt_sum C T t /\ ~ paLT " n " (pAdd t K))"))
		(def F bli_spends ((C F T K class) (dummy n t set)) wff (str "A. n (" (spends-text "n") ")"))
		(define F (at-terms F "bli_spendsAt" '(C F T K) '() "bli_spends C F T K" '(n) '(t) spends-text))
		(define (lift-text m v k g h w z f p s d i q r u n)
			(str "(blr_between B C " z " -> " (sp "blr_lift J" v "Vf" m "A B C O S" g i q h s d w z f (str "(pAdd Kc " r ")") p "Ls Ad Nb" k "Zs Dp Ev Eh Lo Fi E X Is Y" u "Ts Yn" r "Pc Kc bln_go P L R" n "b") ")"))
		(define lift-vars '(m v k g h w z f p s d i q r u n))
		(define lift-args '(J Vf A B C O S Ls Ad Nb Zs Dp Ev Eh Lo Fi E X Is Y Ts Yn Kc Pc P L R))
		(define lift-is "bli_anylift J Vf A B C O S Ls Ad Nb Zs Dp Ev Eh Lo Fi E X Is Y Ts Yn Kc Pc P L R b")
		(def F bli_anylift ((J Vf A B C O S Ls Ad Nb Zs Dp Ev Eh Lo Fi E X Is Y Ts Yn Kc Pc P L R class) (b set) (dummy m v k g h w z f p s d i q r u n set)) wff
			(str (foldr (λ (v p) (str "A. " (symbol->string v) " " p)) "" lift-vars) (apply lift-text (map symbol->string lift-vars))))
		(define F (at-terms F "bli_anyliftAt" lift-args b-set lift-is lift-vars '() lift-text))
		(define whole "(pr (blt_with Fi E X) Is)")
		(define lifts-is "bli_lifts J Vf A B C O S Ls Ad Nb Ku Kp Zs Dp Ev Eh Lo Co Cc Cb Ct Fi E X Is Y Ts Yn Kc Pc P L R b")
		(define lifts-has
			(str #"((pNat Kc /\ pNat Pc) /\ (((bli_spends Co " whole #" Ts mz /\ bli_spends Cc " whole #" Ts Kc) /\ bli_spends Cb " whole #" Ts mz) /\ bli_spends Ct " whole #" Ts (pAdd (pAdd Pc Kp) (pMul Ku Kc)))) /\ (blr_rowed J A L -> " lift-is ")"))
		(def F bli_lifts ((J Vf A B C O S Ls Ad Nb Ku Kp Zs Dp Ev Eh Lo Co Cc Cb Ct Fi E X Is Y Ts Yn Kc Pc P L R class) (b set)) wff lifts-has)
		(theorem F bli_liftsOut ((J Vf A B C O S Ls Ad Nb Ku Kp Zs Dp Ev Eh Lo Co Cc Cb Ct Fi E X Is Y Ts Yn Kc Pc P L R class) (b set)) (str lifts-is " -> " lifts-has) 'Lid)

		# --What the row leaves of the room
		(define spent-nats #"(((pNat N /\ pNat T) /\ (pNat H /\ pNat K)) /\ pNat Q)")
		(define spent #"(~ paLT Q (pAdd N K) /\ ~ paLT N (pAdd T H))")
		(theorem F bli_spendLe ((N T H K Q class)) (str spent-nats #" /\ " spent " -> paLT H (ms Q)") (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F bli_spendRest ((N T H K Q X class)) (str "(" spent-nats #" /\ " spent #") /\ (pNat X /\ pAdd H X = Q) -> ~ paLT X (pAdd T K)") (proof (by lia :cert ((2 1) (1 1) (0 -1)))))
		(theorem F bli_spendsOff ((C F T Q K H class) (bound x j n t f r v w y i z set) (hT "xSet T"))
			#"(blr_pays C K F Q /\ (pNat K /\ pNat Q)) /\ (pNat H /\ bli_spends C F T H) -> E. x ((pNat x /\ pAdd H x = Q) /\ blr_pays C K T x)"
			# 1 is the sum of the items, 2 that of the others, 3 all numbers
			(let ((spent (λ (d) `(iand ,(from d 1 'anr) ,(from d 2 'anr)))))
				(named `(Lmpd ,(on 'anl 'anl) (!! opsElim n (exp (Lmpd (Lmpd ,(on 'anr 'anl 'anr) (Lsyl (!! bli_spendsAt t xSetS) ,(on 'anl 'anr 'anr))) (!! opsElim t (exp
					,(cut `(iand (iand (iand ,(from 2 1 'anl 'anl) (Lsyl (!! bli_sumNat f r v w y i z hT xSetS) ,(from 2 2 'anl))) (iand ,(pth (up 2) 'anr 'anl) ,(pth (up 2) 'anl 'anr 'anl))) ,(pth (up 2) 'anl 'anr 'anr))
						`(Lmpd (Lsyl (!! bli_left x j) (iand (Lsyl bli_spendLe (iand anr ,(spent 3))) (iand ,(on 'anr 'anl 'anr 'anl) ,(on 'anr 'anr))))
							(!! eximd x (exp (iand anr ,(ex '(t) `(iand (iand ,(from 4 3 'anl 'anl 'anr) ,(from 4 2 'anl)) (Lsyl bli_spendRest (iand (iand ,(from 4 3) ,(spent 4)) anr))))))))))))))))))
		(theorem F bli_noneIs ((K Q class)) #"pNat K /\ pAdd mz K = Q -> K = Q" (proof (by lia :cert ((0 1)))))
		(theorem F bli_paysC ((C K F Q R class)) "Q = R -> (blr_pays C K F Q <-> blr_pays C K F R)" (proof (by congr)))
		(theorem F bli_spendsNone ((C F T Q K class) (bound x j n t f r v w y i z set) (hT "xSet T")) #"(blr_pays C K F Q /\ (pNat K /\ pNat Q)) /\ bli_spends C F T mz -> blr_pays C K T Q"
			`(Lmpd (Lsyl (!! bli_spendsOff x j n t f r v w y i z hT) (iand anl (iand ,(n 0) anr))) (!! opsElim x (exp (mpbid (Lsyl bli_paysC (Lsyl bli_noneIs ,(on 'anr 'anl))) ,(on 'anr 'anr))))))
		(define off-names '(j n t f r v w y i z))
		(define F (add-theorem F 'bli_roomsSpend `((C Z Co Cc Cb F T Q Rg H class) (bound c x q ,@off-names set) (hT "xSet T"))
			(str #"(blr_rooms C Z Co Cc Cb F Q Rg /\ (pNat Q /\ pNat Rg)) /\ (pNat H /\ ((bli_spends Co F T mz /\ bli_spends Cc F T H) /\ bli_spends Cb F T mz)) -> "
				#"E. c ((pNat c /\ pAdd H c = Rg) /\ blr_rooms C Z Co Cc Cb T Q c)")
			(named `(Lmpd (Lsyl (!! bli_spendsOff c ,@off-names hT) (iand (iand ,(on 'anl 'anl 'anl 'anr) (iand ,(n (offset "blc_most-changes")) ,(on 'anl 'anr 'anr))) (iand ,(on 'anr 'anl) ,(on 'anr 'anr 'anl 'anr))))
				(!! eximd c (exp (iand ,(on 'anr 'anl) (iand
					(iand (Lsyl (!! bli_spendsNone x ,@off-names hT) (iand (iand ,(on 'anl 'anl 'anl 'anl 'anl) (iand ,(n (offset "blc_most-octets")) ,(on 'anl 'anl 'anr 'anl))) ,(on 'anl 'anr 'anr 'anl 'anl))) ,(on 'anr 'anr))
					(Lmpd ,(on 'anl 'anl 'anl 'anr) (!! eximd q (exp (iand ,(on 'anr 'anl)
						(Lsyl (!! bli_spendsNone x ,@off-names hT) (iand (iand ,(on 'anr 'anr) (iand ,(n (offset "blc_branch-slack")) ,(on 'anr 'anl 'anl))) ,(on 'anl 'anl 'anr 'anr 'anr)))))))))))))))

		# --The steps, where the blocks that haven't started cost the same behind the row
		(theorem F bli_spendFit ((N S F T X K class)) #"(((pNat S /\ pNat F) /\ (pNat X /\ pNat K)) /\ (N = pAdd S F /\ T = pAdd X F)) /\ ~ paLT S (pAdd X K) -> ~ paLT N (pAdd T K)" (proof (by lia :cert ((1 1) (2 1) (0 -1)))))
		(theorem F bli_spendCosts ((C W U F T K N class) (bound t s g x s1 f1 f r v w y i z set) (hT "xSet T"))
			#"blt_costs C W U F N /\ (bli_spends C F T K /\ pNat K) -> E. t (blt_costs C W U T t /\ ~ paLT N (pAdd t K))"
			# 1 is what the items cost, 2 the sum of the others, 3 the new cost
			(let ((nat-g (from 3 1 'anr 'anl 'anr)) (nat-x `(Lsyl (!! bli_sumNat f r v w y i z hT xSetS) ,(from 3 2 'anl))))
				(named `(Lmpd (Lsyl (!! bli_costsOut s g) anl) ,(elim '(s g) `(exp
					(Lmpd (Lmpd ,(from 1 1 'anl 'anl) (Lsyl (!! bli_spendsAt x xSetS) ,(pth (up 1) 'anr 'anl))) (!! opsElim x (exp
						(Lmpd (La1i blm_addSet) (!! eximd t (exp (iand
							(Lsyl (!! bli_costsPut s1 f1 xSetS xSetS) (iand (iand ,(from 3 2 'anl) ,(from 3 1 'anl 'anr)) (iand (iand ,nat-x ,nat-g) ,(at 3 3))))
							(Lsyl bli_spendFit (iand (iand (iand (iand ,(from 3 1 'anr 'anl 'anl) ,nat-g) (iand ,nat-x ,(pth (up 3) 'anr 'anr))) (iand ,(from 3 1 'anr 'anr) ,(at 3 3))) ,(from 3 2 'anr))))))))))))))))

		(define (number-text a) (str "pr Fo " a " e. C -> pNat K"))
		(define all-numbers (str "A. a (" (number-text "a") ")"))
		(define F (add-def F 'bli_numbers '((C Fo K class) (dummy a set)) all-numbers))
		(theorem F bli_numbersSet ((C Fo K class) (bound a set)) (str all-numbers " -> bli_numbers C Fo K") (named 'Lid))
		(define F (at-terms F "bli_numbersAt" '(C Fo K) '() "bli_numbers C Fo K" '(a) '() number-text))
		(theorem F bli_numbersNat ((C W U Fo L N K class) (bound a c set) (hFo "xSet Fo") (hL "xSet L")) #"bli_numbers C Fo K /\ blt_costs C W U (pr Fo L) N -> pNat K"
			`(Lmpd (Lsyl (!! bli_costsOff a c hFo hL) anr) ,(elim '(a c) `(exp (Lmpd ,(on 'anr 'anl 'anl 'anr) (Lsyl (bli_numbersAt xSetS) ,(on 'anl 'anl)))))))
		(define F (add-theorem F 'bli_sumsSpend `((C W Fo L T R K class) (bound a c u v n m t s g x s1 f1 f r v1 w y i z set) (hFo "xSet Fo") (hL "xSet L") (hT "xSet T"))
			#"(bli_spends C (pr Fo L) T K /\ A. a (pr Fo a e. C -> pNat K)) /\ bli_sums C W T R -> bli_sums C W (pr Fo L) R"
			(let ((nat-k `(Lsyl (!! bli_numbersNat a c hFo hL) (iand (Lsyl (!! bli_numbersSet a) ,(on 'anl 'anl 'anr)) anr))))
				`(Lsyl (!! bli_sumsSet u v n m) ,(all-in '(u v n) `(exp (Lmpd (Lsyl (!! bli_spendCosts t s g x s1 f1 f r v1 w y i z hT) (iand anr (iand ,(on 'anl 'anl 'anl) ,nat-k)))
					(!! opsElim t (exp (Lmpd ,(on 'anr 'anl) (Lsyl (!! bli_sumsAt m xSetS xSetS xSetS) ,(on 'anl 'anl 'anr))))))))))))

		# --What waits, when the row has taken K changes and T steps
		(define (due hw q rg steps qn rn nn) (sp "blr_due V Ls Kw" hw "Sr D I" q rg steps "Sn Dn In" qn rn nn))
		(theorem F bli_dueNats ((V Ls Kw Hw Sr D I Q Rg N Sn Dn In Qn Rn Nn class) (bound x f r set)) (str (due "Hw" "Q" "Rg" "N" "Qn" "Rn" "Nn") #" /\ ((pNat Q /\ pNat Rg) /\ (pNat Kw /\ pNat Nn)) -> (pNat Qn /\ pNat Rn) /\ pNat N")
			(named `(Lmpd anl (eord (exp (iand (iand (mpbird (Lsyl obl_natC ,(on 'anr 'anr 'anl 'anr 'anr)) ,(on 'anl 'anr 'anl 'anl)) (mpbird (Lsyl obl_natC ,(on 'anr 'anr 'anr 'anl)) ,(on 'anl 'anr 'anl 'anr)))
					(mpbid (Lsyl obl_natC ,(on 'anr 'anr 'anr 'anr)) ,(on 'anl 'anr 'anr 'anr))))
				,(elim '(x f r) `(exp (iand ,(on 'anr 'anr 'anr 'anl)
					(mpbird (Lsyl obl_natC ,(on 'anr 'anr 'anl 'anr 'anr)) (sylc pAddNat ,(on 'anl 'anr 'anr 'anl) ,(on 'anl 'anr 'anr 'anr))))))))))
		(define given (str "((" (due "Hw" "Q" "Rg" "N" "Qn" "Rn" "Nn") #" /\ ((pNat K /\ pNat Y) /\ pAdd K Y = Rn)) /\ (((pNat Kw /\ pNat Nn) /\ (pNat T /\ pNat Nx)) /\ ~ paLT Nn (pAdd T Nx)))"))
		(define (left x m) (str "((pNat " x #" /\ pAdd K " x #" = Rg) /\ (" (due "Hw" "Q" x m "Qn" "Y" "Nx") #" /\ (pNat " m #" /\ ~ paLT N (pAdd T " m "))))"))
		(theorem F bli_leftC ((V Ls Kw Hw Sr D I Q Rg N Sn Dn In Qn Y Nx K T X M class) (x m set)) (str #"x = X /\ m = M -> (" (left "x" "m") " <-> " (left "X" "M") ")") (proof (by congr)))
		(define leaves-args '(V Ls Kw Hw Sr D I Q Rg N Sn Dn In Qn Y Nx K T))
		(define leaves (sp "bli_leaves V Ls Kw Hw Sr D I Q Rg N Sn Dn In Qn Y Nx K T"))
		(define leaves-some (str "E. x E. m " (left "x" "m")))
		(define F (add-def F 'bli_leaves `((,@leaves-args class) (dummy x m set)) leaves-some))
		(define F (add-theorem F 'bli_leavesSet `((,@leaves-args class) (bound x m set)) (str (left "x" "m") " -> " leaves) (named (ex '(x m) 'Lid))))
		(define F (add-theorem F 'bli_leavesOut `((,@leaves-args class) (bound x m set)) (str leaves " -> " leaves-some) (named 'Lid)))
		(theorem F bli_leftSome ((V Ls Kw Hw Sr D I Q Rg N Sn Dn In Qn Y Nx K T X M class) (bound x m set) (hX "xSet X") (hM "xSet M")) (str (left "X" "M") " -> " leaves)
			(wits '((x hX) (m hM)) `(Lsyl (!! bli_leavesSet x m) (mpbird (Lsyl bli_leftC (iand ,(at 2 1) ,(at 2 2))) ,(up 2)))))
		(theorem F bli_waitSum ((K Y Rn Rg class)) #"(pNat K /\ pNat Y) /\ (pAdd K Y = Rn /\ Rg = pAdd u2 Rn) -> pAdd K (pAdd u2 Y) = Rg" (proof (by lia :cert ((1 -1) (0 1)))))
		(theorem F bli_waitFit ((Kw T Nx N Nn class)) #"((pNat Kw /\ pNat Nn) /\ (pNat T /\ pNat Nx)) /\ (N = pAdd Kw Nn /\ ~ paLT Nn (pAdd T Nx)) -> ~ paLT N (pAdd T (pAdd Kw Nx))"
			(proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F bli_dueLift ((V Ls Kw Hw Sr D I Q Rg N Sn Dn In Qn Rn Nn K Y T Nx class) (bound x m p f r set) (hY "xSet Y") (hNx "xSet Nx")) (str given " -> " leaves)
			(let ((nats (on 'anl 'anl 'anr 'anl)) (sum (on 'anl 'anl 'anr 'anr)) (steps (on 'anl 'anr 'anl)) (fit (on 'anl 'anr 'anr)) (is (λ steps (apply on (cons 'anr steps)))))
				(named `(Lmpd ,(on 'anl 'anl) (eord
					(exp (Lsyl (!! bli_leftSome x m hY hNx) (iand (iand ,(snd nats) (mEqTrd ,sum ,(is 'anr 'anr 'anl)))
						(iand (orld (iand ,(is 'anl) (iand ,(is 'anr 'anl) (iand ,same ,same)))) (iand ,(pth steps 'anr 'anr) (mpbid (noteqd ,(congr 'congr_paLT (is 'anr 'anr 'anr) same)) ,fit))))))
					,(elim '(p f r) `(exp (Lsyl (!! bli_leftSome x m blm_addSet blm_addSet) (iand (iand (sylc pAddNat ,(n 2) ,(snd nats)) (Lsyl bli_waitSum (iand ,nats (iand ,sum ,(is 'anr 'anl 'anr 'anl)))))
						(iand (orrd ,(ex '(p f r) `(iand ,(is 'anl) (iand (iand ,(is 'anr 'anl 'anl) (iand ,same ,same)) (iand (iand ,(is 'anr 'anr 'anl 'anl) ,(snd nats)) ,(pth steps 'anr 'anr))))))
							(iand (sylc pAddNat ,(pth steps 'anl 'anl) ,(pth steps 'anr 'anr)) (Lsyl bli_waitFit (iand ,steps (iand ,(is 'anr 'anl 'anr 'anr) ,fit))))))))))))))

		# --The item and its row
		(theorem F bli_highItem ((M A S Fi E X class)) #"blr_work M A S Fi E X /\ ~ blt_isLow Fi -> blr_high M A S Fi E X"
			(named `(Lmpd anl (eord (exp (sylc absurd anlr ,(on 'anr 'anl))) (exp ,(on 'anr 'anr))))))
		(define F (at-terms F "bli_staysAt" '(M N A) '() "blr_bodyStays M N A" '(x) '() (λ (x) (str "mem_raw_loadRel M (pAdd A blf_body) u8 " x " -> mem_raw_loadRel N (pAdd A blf_body) u8 " x))))
		(define behind-row (str "((" (all-of "V" "m" "G" "H" "W" "Z" "F" "Hw" "K" "Sr" "D" "I" "Q" "Rn") #" /\ blr_remains A B S Z Eh Y M m) /\ (blr_coming m A S Zs Dp Ts /\ (pr m Yn e. Ev /\ pr m (pr Un Ts) e. Lo)))"))
		(theorem F bli_liftOut ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo Fi E X Is Y Un Ts Yn Rn Kt Kc Bl P L R N class) (b set) (bound m set))
			(str "blr_lift J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo Fi E X Is Y Un Ts Yn Rn Kt Kc Bl P L R N b -> "
				#"((((blm_ready P L M A N /\ ((blr_high M A S Fi E X /\ blr_allowed M A S Dp Fi E X) /\ blr_roomy M A)) /\ " (all-of "V" "M" "G" "H" "W" "Z" "F" "Hw" "K" "Sr" "D" "I" "Q" "Rg") #") /\ "
				#"((blr_coming M A S Zs Dp Is /\ (pr M Y e. Ev /\ pr M (pr Un " whole #") e. Lo)) /\ (Rg = pAdd Kc Rn /\ pNat Rn))) /\ "
				"A. m (" behind-row " -> " (goal-at "bln_next" "m" "N") ") -> " (goal-at "Bl" "M" "(pAdd Kt N)") ")")
			(named 'Lid))
		(theorem F bli_sumsFit ((Na T Pc Kp X N class)) #"((pNat Na /\ pNat T) /\ ((pNat Pc /\ pNat Kp) /\ (pNat X /\ pNat N))) /\ ~ paLT (pAdd Na Kp) (pAdd T (pAdd (pAdd Pc Kp) X)) -> ~ paLT (pAdd Na N) (pAdd Pc (pAdd T (pAdd X N)))"
			(proof (by lia :cert ((0 1)))))

		(define (sets names) (map (λ (v) (list (string->symbol (str "s" (symbol->string v))) (str "xSet " (symbol->string v)))) names))
		(define runs-args '(J Vf A B C O S G H W Z F Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw Sr D Y T Fi E X Is I Xb Js Ij Ts Yn Kc Pc Na Nc P L R N))
		(define later-names '(j3 n3 t3 f3 r3 v3 w3 y3 i3 z3))
		(define sum-names '(f3 r3 v3 w3 y3 i3 z3))
		(define F (add-closed F 'bli_liftRuns
			`((Gi wff) (,@runs-args class) (b set) (bound m set) (dummies v k h s d i q g n o r u c1 t1 x1 m1 m2 x2 q2 p4 f4 r4 x4 j4 ,@later-names s5 g5 x5 s6 f6 a7 w7 set) ,@(sets '(A G H W Z F Fi E X Is Sr D I Y Yn T Xb Js Ts Na Nc N))
				(hKu "Gi -> pNat Ku") (hKp #"Gi -> blt_paysEnter Ct Kp Kq /\ pNat Kw") (hHigh "Gi -> ~ blt_isLow Fi") (hDeep "Gi -> A. m (blr_allowed m A S Dp Fi E X -> blr_roomy m A)")
				(hT "Gi -> bli_turns J Vf A B C O S Ls Ad Nb Kw Kp Kq Zs Dp Ev Eh Lo Co Cc Cb P L R b") (hLink "Gi -> blr_links Eh")
				(hRow "Gi -> bli_lifts J Vf A B C O S Ls Ad Nb Ku (blt_entering Kp Kq Fi E) Zs Dp Ev Eh Lo Co Cc Cb Ct Fi E X Is Y Ts Yn Kc Pc P L R b")
				(hB "Gi -> bli_goes J Vf A B C O S Z Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Sr D Yn Ts I (pr T Xb) Js Ij b"))
			"Gi -> blr_runs J Vf A B C O S G H W Z F Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw Sr D Y T Fi E X Is I Xb Js Ij Na Nc P L R N b"
			# 1 is the run, 2 has numbers, 3 the room, 4 the steps for the items made, 5 the state without what the row takes, 6 the state behind the row
			(let* ((ledger (λ (d . way) (apply pth (cons `(Lsyl bli_liftsOut ,(g d 'hRow)) way)))) (nat-kc (λ (d) (ledger d 'anl 'anl 'anl))) (nat-pc (λ (d) (ledger d 'anl 'anl 'anr)))
					(ku (λ (d) (g d 'hKu))) (own (λ (d) (from d 2 'anr 'anr))) (kw (λ (d) (snd (g d 'hKp)))) (nat-n (λ (d) (pth (run d 'ready) 'anl 'anr)))
					(all (λ (d) (run d 'all))) (body (λ (d) (run d 'body))) (nat-kk (λ (d) `(sylc pMulNat ,(ku d) ,(nat-kc d)))) (nat-more (λ (d) `(sylc pAddNat ,(nat-kk d) ,(nat-n d))))
					(nat-t (λ (d) `(Lsyl bli_costsNat ,(from d 4 'anl)))) (nat-next (λ (d) `(sylc pAddNat ,(nat-t d) ,(nat-more d)))) (nat-m (λ (d) (from d 5 'anr 'anr 'anl)))
					(nat-na (fst (run 1 'sum)))
					(nat-own `(Lmpd (Lsyl (!! bli_costsOff a7 w7 (xSetP sFi (xSetP sE sX)) sIs) ,(snd (run 1 'sum))) ,(elim '(a7 w7) `(exp
						,(fst `(Lmpd ,(from 2 2 'anl 'anl 'anr) (Lsyl (blt_paysEnterAt sFi sE sX ,S) ,(fst (g 2 'hKp)))))))))
					(numbers `(iand (Lsyl (!! bli_dueNats p4 f4 r4) (iand ,(run 1 'due) (iand (iand (Lsyl bli_allRoom ,(all 1)) (Lsyl blr_allNat ,(all 1))) (iand ,(kw 1) (sylc pAddNat ,nat-na ,(nat-n 1)))))) (iand ,nat-na ,nat-own)))
					(left `(Lsyl (!! bli_dueLift x1 m1 p4 f4 r4 ,S blm_addSet) (iand (iand ,(run 4 'due) (iand (iand ,(nat-kc 4) ,(from 4 3 'anl 'anl)) ,(from 4 3 'anl 'anr)))
						(iand (iand (iand ,(kw 4) (sylc pAddNat ,(from 4 2 'anr 'anl) ,(nat-n 4))) (iand ,(nat-pc 4) ,(nat-next 4)))
							(Lsyl bli_sumsFit (iand (iand (iand ,(from 4 2 'anr 'anl) ,(nat-t 4)) (iand (iand ,(nat-pc 4) ,(own 4)) (iand ,(nat-kk 4) ,(nat-n 4)))) ,(from 4 4 'anr)))))))
					(state `(mpbird (Lsyl bli_allC (iand (iand (iand ,same ,same) (iand ,same ,same)) (iand ,(from 5 5 'anl 'anr) ,same))) ,(all 5)))
					(remains (from 6 6 'anl 'anr)) (things (λ way (apply from (append '(6 6 anr) way))))
					(ends `(Lsyl bli_endsLess (iand (iand (iand (iand ,(ku 6) ,(nat-kc 6)) (iand (Lsyl bli_costsNat ,(run 6 'sum-after)) ,(nat-n 6))) ,(from 6 3 'anl 'anr))
						(Lsyl (bli_endsMove ,S ,S sY sYn) (iand (iand (Lsyl anl ,remains) ,(g 6 'hLink)) ,(run 6 'ends))))))
					(next `(bli_next ,S sG sH sW sZ sF ,S sSr sD sYn sI sT sXb ,S ,S ,S ,S sNc ,S blm_addSet ,(g 6 'hKp) ,(g 6 'hT) ,(g 6 'hLink) ,(g 6 'hB)
						(iand (Lsyl blr_allReady (iand (iand ,(run 6 'ready) ,(nat-m 6)) ,(from 6 6 'anl 'anl))) ,(nat-more 6)) (iand ,(run 6 'rowed) ,(run 6 'says)) ,(run 6 'between) ,(run 6 'most)
						(iand ,(from 6 4 'anl) ,(run 6 'sum-after)) ,(from 6 1 'anl 'anl 'anr 'anl 'anl 'anr)
						(Lsyl (bli_insideSetAt ,S ,S ,S ,S ,S ,S ,S) (iand (iand ,(from 6 6 'anl 'anl) ,(from 6 5 'anr 'anl))
							(iand (iand ,(things 'anl) (iand (Lmpd ,(pth (body 6) 'anl 'anr 'anl) (Lsyl (bli_staysAt ,(num 1)) (Lsyl anr ,remains))) ,(things 'anr))) ,(from 6 3 'anr))))
						,ends))
					(row `(Lmpd (iand (iand
								(iand (iand (Lsyl blr_allReady (iand (iand ,(run 5 'ready) ,(nat-m 5)) ,(all 5)))
									(iand (iand (Lsyl bli_highItem (iand ,(run 5 'work) ,(g 5 'hHigh))) ,(run 5 'allowed)) (Lmpd ,(run 5 'allowed) (Lsyl (!! eal m) ,(g 5 'hDeep))))) ,state)
								(iand (iand ,(pth (body 5) 'anl 'anl) ,(pth (body 5) 'anl 'anr 'anr)) (iand ,same ,(from 5 5 'anl 'anl))))
							(!! iald m2 (exp ,next)))
						(Lsyl (!! bli_liftOut m2) (Lmpd ,(run 5 'between) (Lsyl (bli_anyliftAt ,S ,S ,S sG sH sW sZ sF ,S ,S ,S ,S ,S ,S ,S ,S) (Lmpd ,(run 5 'rowed) ,(ledger 5 'anr))))))))
				`(Lsyl (!! bli_runsSet ,@runs-vars) ,(all-in runs-vars `(exp ,(cut numbers
					`(Lmpd (Lsyl (!! bli_roomsSpend c1 x2 q2 ,@later-names sTs) (iand (iand ,(snd (body 2)) ,(from 2 2 'anl 'anl)) (iand ,(nat-kc 2) ,(ledger 2 'anl 'anr 'anl)))) (!! opsElim c1 (exp
						(Lmpd (Lsyl (!! bli_spendCosts t1 s5 g5 x5 s6 f6 ,@sum-names sTs) (iand ,(snd (run 3 'sum)) (iand ,(ledger 3 'anl 'anr 'anr) (sylc pAddNat (sylc pAddNat ,(nat-pc 3) ,(own 3)) ,(nat-kk 3))))) (!! opsElim t1 (exp
							(Lmpd (Lsyl (!! bli_leavesOut x1 m1) ,left) ,(elim '(x1 m1) `(exp
								(Lmpd ,row (Lsyl (!! blp_lessOk x4 ,S ,run-set) (iand ,(from 5 2 'anl 'anr) ,(from 5 5 'anr 'anr 'anr))))))))))))))))))))
))
