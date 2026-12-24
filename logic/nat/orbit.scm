(define-library (logic nat orbit)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf context)
		(prefix (only (logic nat function) F) logic/nat/function:)
		(prefix (only (logic nat infinity identify) F) logic/nat/infinity/identify:)
		(prefix (only (logic zf levels) F) logic/zf/levels:))
	(export F)
	(begin
		(define F (unit "logic/nat/orbit"))
		(import-unit F logic/nat/function:F)
		(import-unit F logic/nat/infinity/identify:F)
		(import-unit F logic/zf/levels:F)
		(def F orbClosed ((Z set) (R class) (dummy v w set)) wff #"A. v A. w (v es. Z -> iterEdge v w R -> w es. Z)")

		# The values of the recursion at the numbers
		(def F local orbVal ((z set) (R class) (n v set)) wff #"finiteNat n /\ foldVal z R n v")
		(def F local orbIn ((z set) (R class) (O v set) (dummy n set)) wff #"E. n (n es. O /\ orbVal z R n v)")
		(def F local orbSet ((z set) (R class) (Z set) (dummy v O set)) wff #"E. O (zOmega O /\ A. v (v es. Z <-> orbIn z R O v))")
		(theorem F orbValR ((z a b n set) (R class)) #"a =s b -> (orbVal z R n a <-> orbVal z R n b)" '(aneq2d foldR))
		(theorem F orbAt ((z Z v set) (R class) (bound n O x set)) #"orbSet z R Z -> (v es. Z <-> E. n orbVal z R n v)"
			(named `(!! eex O (bitrd (Lsyl (!! get x (bi1d (bieqd elemEq (!! exeqd n (aneq2d orbValR))))) anr)
				(!! exeqd n (ibid (La1i anr) (exp (iand (mpbird (Lsyl (!! omegaFinite n) ,(fst 'anl)) ,(fst 'anr)) anr))))))))
		(def F local orbHas ((z set) (R class) (n set) (dummy v set)) wff #"E. v orbVal z R n v")
		(def F local orbMost ((z set) (R class) (n set) (dummy x v set)) wff #"E. x A. v (orbVal z R n v -> v =s x)")
		(theorem F orbMostSome ((z set) (R class) (bound n set)) #"rightUnique R /\ orbHas z R n -> orbMost z R n"
			(named (uses '(w) 'anr `(Lsyl (!! iex w) (!! iald v (exp ,(by (by (by `(Lsyl foldFunction ,(fst (up 2))) (fst 'anr)) (snd 'anr)) (snd (at 2 1)))))))))
		(theorem F orbMostNone ((z set) (R class) (n set)) #"~ orbHas z R n -> orbMost z R n"
			(named '(Lsyl (!! iex x) (!! iald v (exp (sylc absurd anl (Lsyl (!! iex v) anr)))))))
		(theorem F orbMostOf ((z set) (R class) (bound n set)) #"rightUnique R -> orbMost z R n" '(casesd (exp orbMostSome) (La1i orbMostNone)))
		(theorem F orbFrom ((z set) (R class) (bound Z O n v set)) #"rightUnique R -> E. Z orbSet z R Z"
			(named (uses '(O) '(La1i (!! omegaExists O))
				`(Lmpd (Lsyl (!! ax_rep Z n v) (!! iald n (Lsyl orbMostOf anl))) (!! eximd Z (exp (Lsyl (!! iex O) (iand ,(snd 'anl) anr))))))))
		(theorem F orbStart ((z Z set) (R class)) #"orbSet z R Z -> z es. Z"
			(named (uses '(n) '(La1i (!! emptySet n))
				`(mpbird (Lsyl (!! orbAt n O x) anl) (Lsyl (!! iex n) (iand (Lsyl finiteZero anr) (Lsyl foldZero anr)))))))
		(theorem F orbStep ((z Z set) (R class)) #"orbSet z R Z -> orbClosed Z R"
			(named `(!! iald v (!! iald w (exp (exp
				,(uses '(n) `(mpbid (Lsyl (!! orbAt n O x) ,(up 2)) ,(at 2 1))
					(uses '(m) '(La1i (!! successorExists m))
						`(mpbird (Lsyl (!! orbAt m O x) ,(up 4)) (Lsyl (!! iex m) (iand ,(by `(Lsyl finiteStep ,(fst (at 4 3))) 'anr)
							,(by (by `(Lsyl foldSucc ,(snd (at 4 3))) 'anr) (at 4 2)))))))))))))
		(def F local orbHave ((z set) (R class) (dummy Z set)) wff #"E. Z (z es. Z /\ orbClosed Z R)")
		(theorem F orbitOf ((z set) (R class)) #"rightUnique R -> orbHave z R"
			(named (uses '(Z) '(!! orbFrom Z O n v) `(Lsyl (!! iex Z) (iand (Lsyl orbStart anr) (Lsyl orbStep anr))))))
		(theorem F pub orbit ((z set) (R class) (bound Z set)) #"rightUnique R -> E. Z (z es. Z /\ orbClosed Z R)" 'orbitOf)
		(theorem F orbGo ((Z set) (R class) (bound v w set)) #"orbClosed Z R -> v es. Z -> iterEdge v w R -> w es. Z" '(Lsyl (!! eal w) (!! eal v)))

		# The orbit of the union
		(def F orbTrans ((T set) (dummy y u set)) wff #"A. y A. u (y es. T -> u es. y -> u es. T)")
		(def F local orbUn ((a b set) (dummy y set)) wff #"A. y (y es. b <-> lvInU y a)")
		(def F local orbUnC ((dummy a b set)) class #"relationClass a b (orbUn a b)")
		(theorem F orbUnMem ((a b y set) (bound x z set)) #"orbUn a b -> (y es. b <-> lvInU y a)" '(!! get x (bi1d (bieqd elemEq (!! lvInUC z)))))
		(theorem F orbInUR ((a b y set) (bound z set)) #"a =s b -> (lvInU y a <-> lvInU y b)" '(!! exeqd z (aneq2d lvMemR)))
		(theorem F orbUnL ((a b c set) (bound y z set)) #"a =s b -> (orbUn a c <-> orbUn b c)" '(!! aleqd y (bieq2d (!! orbInUR z))))
		(theorem F orbUnR ((a b c set) (bound y set)) #"a =s b -> (orbUn c a <-> orbUn c b)" '(!! aleqd y (bieq1d lvMemR)))
		(theorem F orbUnEdge ((n v set) (bound a b y z set)) #"iterEdge n v orbUnC <-> orbUn n v"
			'(!! relationAt a b (exp (bitrd (Lsyl (!! orbUnL y z) anl) (Lsyl (!! orbUnR y) anr)))))
		(theorem F orbUnOne () #"rightUnique orbUnC"
			(named (let ((un (λ (p) `(Lsyl (!! orbUnMem x1 z) (Lsyl (bi1i (!! orbUnEdge a b y z)) ,p)))))
				`(!! ax_gen x (!! ax_gen u (!! ax_gen v (exp (Lsyl (!! ax_ext i) (!! iald i (bitr4d ,(un 'anl) ,(un 'anr)))))))))))
		(theorem F orbUnE ((m h y set) (bound x z set)) #"lvUn m h -> lvInU y h -> y es. m" '(!! get x (bi1d (imeqd (!! lvInUC z) elemEq))))
		(theorem F orbAbove ((a set) (bound m set)) #"E. m lvUn m a" (named '(!! ax_un m y z)))
		(theorem F orbUnSome ((a set) (bound b set)) #"E. b orbUn a b"
			(named `(ax_mp tru ,(uses '(m) '(La1i (!! orbAbove m))
				`(Lmpd (La1i (! separate m b y (lvInU y a)))
					(!! eximd b (!! alimd y (exp (bitrd anr (ibid (La1i anr) (exp (iand ,(by `(Lsyl (!! orbUnE x z) ,(snd (up 2))) 'anr) anr))))))))))))
		(def F local orbTS ((z set) (dummy T set)) wff #"E. T (z es. T /\ orbTrans T)")
		(theorem F orbTransOf ((z set)) #"T. -> orbTS z"
			(named (let ((mem (λ (d i) `(Lsyl (!! orbUnMem x1 z1) ,(at d i)))))
				(uses '(a) '(La1i (!! pairExists a))
					(uses '(Z) '(La1i (ax_mp orbUnOne (!! orbit Z)))
						(uses '(T) '(La1i (!! orbUnSome T))
							`(Lsyl (!! iex T) (iand
								(mpbird ,(mem 3 3) (Lsyl (!! lvInUI z1) (iand (Lsyl (!! lvPairL z1) ,(at 3 1)) ,(fst (at 3 2)))))
								(!! iald y (!! iald u (exp (exp ,(uses '(b) `(mpbid ,(mem 5 3) ,(at 5 4))
									(uses '(c) '(La1i (!! orbUnSome c))
										`(mpbird ,(mem 7 3) (Lsyl (!! lvInUI z1) (iand
											(mpbird ,(mem 7 7) (Lsyl (!! lvInUI z1) (iand ,(at 7 5) ,(fst (at 7 6)))))
											,(by (by `(Lsyl (!! orbGo b c) ,(snd (at 7 2))) (snd (at 7 6))) `(Lsyl (bi2i (!! orbUnEdge a1 b1 y1 z1)) ,(at 7 7))))))))))))))))))))
		(theorem F pub transitiveSet ((z set) (bound T set)) #"E. T (z es. T /\ orbTrans T)" '(ax_mp tru orbTransOf))

		# What has all its members in levels is in one
		(def F local orbLv ((v set) (dummy s set)) wff #"E. s (lvLevel s /\ v es. s)")
		(def F local orbLvs ((y set) (dummy u set)) wff #"A. u (u es. y -> orbLv u)")
		(def F local orbHigh ((dummy v set)) class #"{v | orbLv v}")
		(theorem F orbHighAt ((v set) (bound x y s set)) #"v ec. orbHigh <-> orbLv v" '(!! lvBeta x y (!! exeqd s (aneq2d elemEq))))
		(def F local orbOver ((u set) (dummy t set)) class #"{t | u es. t}")
		(theorem F orbOverAt ((u t set) (bound x y set)) #"t ec. orbOver u <-> u es. t" '(!! lvBeta x y lvMemR))
		(theorem F orbChosen ((u s set) (bound t set)) #"lvLevel s -> E. t (t es. s /\ lvMin (orbOver u) t) -> u es. s"
			(named `(Lcom12 (!! eex t (Lcom12 (exp ,(by (by '(Lsyl levelTrans anl) (fst 'anr)) `(Lsyl (bi1i (!! orbOverAt x y)) ,(snd (fst (snd 'anr)))))))))))
		(def F local orbCap ((y set) (dummy s set)) wff #"E. s (lvLevel s /\ lvSub y s)")
		(theorem F orbCapOf ((y set) (bound u t s set)) #"orbLvs y -> orbCap y"
			(named `(Lsyl (!! eximi s (iand anl (Lsyl Lid (imp (!! alimd u (exp (exp (Lmpd (Lmpd anr anlr) (Lsyl (!! orbChosen t) anll)))))))))
				(Lsyl (!! levelChoose u t s) (!! alimi u (imim2i (!! eximi t (iand anl (Lsyl (bi2i (!! orbOverAt x1 y1)) anr)))))))))
		(theorem F orbLvUp ((y set)) #"orbLvs y -> orbLv y"
			(named (uses '(s) '(!! orbCapOf u t s)
				(uses '(p) '(La1i (!! pairExists p))
					(uses '(q) '(La1i (!! levelAbove q s))
						`(Lsyl (!! iex q) (iand ,(fst 'anr) ,(by (by `(Lsyl levelSub ,(fst 'anr)) (snd (at 3 1)))
							(by (all 's (snd 'anr)) `(iand (Lsyl (!! lvPairL z1) ,(at 3 2)) ,(fst (at 3 1))))))))))))
		(theorem F orbDown ((T set)) #"orbTrans T -> lvInd T orbHigh"
			(named `(!! iald y (exp (Lsyl (bi2i (!! orbHighAt x1 y1 s1)) (Lsyl orbLvUp (!! iald u (exp (Lsyl (bi1i (!! orbHighAt x1 y1 s1))
				,(by (all 'u (snd (at 2 1))) `(iand ,(by (by (all 'u (all 'y (up 2))) (fst (at 2 1))) 'anr) anr)))))))))))
		(theorem F orbAll ((T z set) (bound y u set)) #"lvInd T orbHigh -> z es. T -> z ec. orbHigh"
			'(Lsyl (!! get y (bi1d (imeqd elemEq lvMemC))) (!! lvIndAll y u)))
		(theorem F orbEvery ((z set)) #"T. -> orbLv z"
			(named (uses '(T) '(La1i (!! transitiveSet T))
				`(Lsyl (bi1i (!! orbHighAt x1 y1 s1)) ,(by `(Lsyl (!! orbAll y u) (Lsyl orbDown ,(snd 'anr))) (fst 'anr))))))
		(theorem F pub levelEvery ((z set) (bound s set)) #"E. s (lvLevel s /\ z es. s)" '(ax_mp tru orbEvery))
))
