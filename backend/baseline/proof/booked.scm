# The entries of the blocks grow with the numbers: each number gets its entry once, and all that were there stay
(define-library (backend baseline proof booked)
	(import (owl toplevel)
		(core file)
		(only (frontend lisp source machine) flat)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(prefix (only (backend baseline proof told) F) backend/baseline/proof/told:)
		(prefix (only (backend baseline proof numbering) F) backend/baseline/proof/numbering:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/booked"))
		(import-unit F backend/baseline/proof/told:F)
		(import-unit F backend/baseline/proof/numbering:F)
		(define (str . parts) (flat (apply string-append parts)))
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (from d . steps) (apply pth (cons (up d) steps)))
		(define same '(La1i mEqId))
		(define V 'xSetS)
		(define (eals xs p) (foldr (λ (x p) `(Lsyl (!! eal ,x) ,p)) p (reverse xs)))
		(define (ialds xs p) (foldr (λ (x p) `(!! iald ,x ,p)) p xs))

		# --An item splits 1 number of blocks off
		(define splits #"(blp_splits i \/ i = blc_op_program)")
		(define (says i y) (str "((blp_splits " i #" \/ " i #" = blc_op_program) /\ " y #" = u1 \/ ~ (blp_splits " i #" \/ " i #" = blc_op_program) /\ " y " = mz)"))
		(theorem F blp_saysC ((i j y set)) (str "i = j -> (" (says "i" "y") " <-> " (says "j" "y") ")") (proof (by congr)))
		(theorem F blp_saysOne ((P wff) (y z set)) #"(P /\ y = u1 \/ ~ P /\ y = mz) /\ (P /\ z = u1 \/ ~ P /\ z = mz) -> y = z"
			`(Lmpd anl (eord
				(exp (Lmpd ,(from 1 'anr) (eord (exp (mEqTrd ,(from 1 'anr 'anr) (opsSym ,(from 0 'anr 'anr)))) (exp (sylc absurd ,(from 0 'anr 'anl) ,(from 1 'anr 'anl))))))
				(exp (Lmpd ,(from 1 'anr) (eord (exp (sylc absurd ,(from 1 'anr 'anl) ,(from 0 'anr 'anl))) (exp (mEqTrd ,(from 1 'anr 'anr) (opsSym ,(from 0 'anr 'anr))))))))))
		(theorem F blp_splitsOne ((f y z set) (bound i n x j m w set)) #"blp_splitsAt f y /\ blp_splitsAt f z -> y = z"
			(let ((opens (λ (i n x p body) `(Lmpd ,p (!! opsElim ,i (!! opsElim ,n (!! opsElim ,x (exp ,body))))))))
				(named (opens 'i 'n 'x 'anl (opens 'j 'm 'w (from 1 'anr)
					`(Lsyl blp_saysOne (iand ,(from 1 'anr 'anr)
						(mpbird (Lsyl blp_saysC (Lsyl anl (xInjD ,V ,V ,V ,V (Lsyl anl (xInjD (xSetP ,V ,V) ,V (xSetP ,V ,V) ,V (mEqTrd (opsSym ,(from 1 'anr 'anl)) ,(from 0 'anr 'anl))))))) ,(from 0 'anr 'anr)))))))))
		(theorem F pub blp_splitsSingle () "blr_single blp_splitsOff"
			(named `(ax_mp tru ,(ialds '(f y z) '(La1i (Lsyl (!! blp_splitsOne i n x j m w) (iand (Lsyl (bi1i blp_splitsIs) anl) (Lsyl (bi1i blp_splitsIs) anr))))))))

		# --What an entry may say, and what stays
		(define last-names "(Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))")
		(define (known n x) (str "((pNat " n #" /\ paLT " n " " last-names #") /\ (pr mz blc_any_type e. " x #" /\ pr u1 blc_any_type e. " x "))"))
		(define (entry b s n x e) (str "pr " b " (pr " s " (pr " n " " x ")) e. " e))
		(define (each text) (str "A. b A. s A. n A. x (" text ")"))
		(define stays (str (entry "b" "s" "n" "x" "E") " -> " (entry "b" "s" "n" "x" "F")))
		(define holds (str (entry "b" "s" "n" "x" "E") #" -> (pNat b /\ paLT b K) /\ blp_mayKnow n x"))
		(def F pub blp_mayKnow ((N X class)) wff (known "N" "X"))
		(def F pub blp_keeps ((E F class) (dummy b s n x set)) wff (each stays))
		(theorem F blp_mayKnowC ((N M X Y class)) #"N = M /\ X = Y -> (blp_mayKnow N X <-> blp_mayKnow M Y)" (proof (by congr)))
		(theorem F blp_entriesAll ((E K class) (bound b s n x set)) (str "blp_entries E K -> " (each holds)) 'anr)
		(theorem F blp_entryOf ((E K class) (bound b s n x set)) (str #"blp_entries E K /\ " (entry "b" "s" "n" "x" "E") #" -> (pNat b /\ paLT b K) /\ blp_mayKnow n x")
			`(Lmpd anr ,(eals '(b s n x) '(Lsyl (!! blp_entriesAll b s n x) anl))))
		(theorem F blp_entriesMade ((E K class) (bound b s n x set)) (str #"blr_single E /\ " (each holds) " -> blp_entries E K") 'Lid)
		(theorem F blp_keepsAll ((E F class) (bound b s n x set)) (str "blp_keeps E F -> " stays) (eals '(b s n x) 'Lid))
		(theorem F blp_keepsMade ((E F class) (bound b s n x set)) (str (each stays) " -> blp_keeps E F") 'Lid)
		(theorem F blp_keepsSame ((E class) (bound b s n x set)) "blp_keeps E E"
			(named `(ax_mp tru (Lsyl (!! blp_keepsMade b s n x) ,(ialds '(b s n x) '(La1i Lid))))))
		(theorem F pub blp_keepsSelf ((E class)) "blp_keeps E E" (named 'blp_keepsSame))
		(theorem F blp_keepsOver ((E F G class) (bound b s n x set)) #"blp_keeps E F /\ blp_keeps F G -> blp_keeps E G"
			(named `(Lsyl (!! blp_keepsMade b s n x) ,(ialds '(b s n x) '(syld (Lsyl (!! blp_keepsAll b s n x) anl) (Lsyl (!! blp_keepsAll b s n x) anr))))))
		(theorem F pub blp_keepsTwo ((E F G class)) #"blp_keeps E F /\ blp_keeps F G -> blp_keeps E G" (named 'blp_keepsOver))
		(theorem F blp_keepsC ((E F B M N G X Y class) (s set)) (str #"B = M /\ (N = X /\ G = Y) -> ((" (entry "B" "s" "N" "G" "E") " -> " (entry "B" "s" "N" "G" "F") ") <-> (" (entry "M" "s" "X" "Y" "E") " -> " (entry "M" "s" "X" "Y" "F") "))")
			(proof (by congr)))
		(theorem F blp_keepsAt ((E F B N X class) (bound b s n x set)) (str #"blp_keeps E F /\ (xSet B /\ (xSet N /\ xSet X)) -> " (entry "B" "s" "N" "X" "E") " -> " (entry "B" "s" "N" "X" "F"))
			(named `(!! opsUse b ,(on 'anr 'anl) (!! opsUse n ,(from 1 'anr 'anr 'anl) (!! opsUse x ,(from 2 'anr 'anr 'anr)
				(mpbid (Lsyl blp_keepsC (iand ,(from 2 'anr) (iand ,(from 1 'anr) anr))) (Lsyl (!! blp_keepsAll b s n x) ,(from 3 'anl))))))))
		(theorem F blp_keepsEach ((E F B N X class) (bound b s n x set)) #"(blp_keeps E F /\ (xSet B /\ (xSet N /\ xSet X))) /\ blp_entry E B N X -> blp_entry F B N X"
			(named `(Lmpd anr (Lsyl (!! eximd s (!! blp_keepsAt b s n x)) anl))))
		(theorem F pub blp_keepsEntry ((E F B N X class)) #"(blp_keeps E F /\ (xSet B /\ (xSet N /\ xSet X))) /\ blp_entry E B N X -> blp_entry F B N X" (named 'blp_keepsEach))

		# --1 more
		(theorem F blp_nextAbove ((A B class)) #"(pNat A /\ pNat B) /\ paLT B A -> paLT B (ms A)" (proof (by lia :cert ((0 1)))))
		(theorem F blp_nextIs ((A class)) "pNat A -> paLT A (ms A)" (proof (by lia)))
		(theorem F blp_notNext ((A B class)) #"(pNat A /\ pNat B) /\ paLT B A -> ~ B = A" (proof (by lia :cert (lt ((0 1))))))
		(theorem F blp_putOutC ((G A V M N class) (i set)) #"M = N -> ((pr i M e. yb_set G A V -> i = A /\ M = V \/ ~ i = A /\ pr i M e. G) <-> (pr i N e. yb_set G A V -> i = A /\ N = V \/ ~ i = A /\ pr i N e. G))" (proof (by congr)))
		(theorem F blp_putOut ((G A V M class) (i set) (bound m set) (hM "xSet M")) #"pr i M e. yb_set G A V -> i = A /\ M = V \/ ~ i = A /\ pr i M e. G"
			`(ax_mp tru (!! opsUse m (La1i hM) (mpbid (Lsyl blp_putOutC anr) (La1i blr_putOut)))))
		(theorem F blp_oneMore ((E class) (a s n x set) (bound b t k y m set))
			#"(pNat a /\ blp_entries E a) /\ blp_mayKnow n x -> blp_entries (yb_set E a (pr s (pr n x))) (ms a)"
			(let* ((was `(Lsyl (!! blp_entryOf b t k y) (iand ,(from 2 'anl 'anr) ,(from 0 'anr 'anr)))) (names `(Lsyl anr (xInjD ,V (xSetP ,V ,V) ,V (xSetP ,V ,V) ,(from 0 'anr 'anr)))))
				(named `(Lsyl (!! blp_entriesMade b t k y) (iand (Lsyl blr_putSingle ,(on 'anl 'anr 'anl)) ,(ialds '(b t k y)
					`(exp (Lmpd (Lsyl (!! blp_putOut m (xSetP ,V (xSetP ,V ,V))) anr) (eord
						(exp (iand
							(iand (mpbird (Lsyl bNatCong ,(from 0 'anr 'anl)) ,(from 2 'anl 'anl)) (mpbird ,(congr 'congr_paLT (from 0 'anr 'anl) same) (Lsyl blp_nextIs ,(from 2 'anl 'anl))))
							(mpbird (Lsyl blp_mayKnowC (xInjD ,V ,V ,V ,V ,names)) ,(from 2 'anr))))
						(exp (iand (iand ,(fst (fst was)) (Lsyl blp_nextAbove (iand (iand ,(from 2 'anl 'anl) ,(fst (fst was))) ,(snd (fst was))))) ,(snd was))))))))))))
		(theorem F blp_oneKeeps ((E V class) (a set) (bound b s n x i m set)) #"pNat a /\ blp_entries E a -> blp_keeps E (yb_set E a V)"
			(let ((was `(Lsyl (!! blp_entryOf b s n x) (iand (Lsyl anr anl) anr))))
				(named `(Lsyl (!! blp_keepsMade b s n x) ,(ialds '(b s n x)
					`(exp (Lsyl (!! blr_putIn i m ,V (xSetP ,V (xSetP ,V ,V))) (orrd (iand (Lsyl blp_notNext (iand (iand ,(on 'anl 'anl) ,(fst (fst was))) ,(snd (fst was)))) anr)))))))))
		(theorem F blp_thereC ((E A X class) (t s set)) "t = s -> (pr A (pr t X) e. E <-> pr A (pr s X) e. E)" (proof (by congr)))
		(theorem F blp_oneThere((E class) (a s n x set) (bound t i m set)) "blp_entry (yb_set E a (pr s (pr n x))) a n x"
			(named `(ax_mp tru (!! xPut t ,V (mpbird (Lsyl blp_thereC anr) (La1i (ax_mp (orl (iani mEqId mEqId)) (!! blr_putIn i m ,V (xSetP ,V (xSetP ,V ,V))))))))))

		# --1 for each number below T, as R wants them, from A on
		(define (wants k) (str "E. n E. x (pr " k #" (pr n x) e. R /\ blp_mayKnow n x)"))
		(define (has f k) (str "E. n E. x (pr " k #" (pr n x) e. R /\ blp_entry " f " (pAdd A " k ") n x)"))
		(define (all-of k m text) (str "A. " k " (paLT " k " " m " -> " text ")"))
		(define (grown f m) (str "((blp_entries " f " (pAdd A " m #") /\ blp_keeps E " f #") /\ blp_hasAll A R " f " " m ")"))
		(theorem F blp_wantedC ((T R class) (k m set) (bound n x set)) (str "k = m -> ((paLT k T -> " (wants "k") ") <-> (paLT m T -> " (wants "m") "))") (proof (by congr)))
		(def F local blp_wanted ((T R class) (dummy k n x set)) wff (all-of "k" "T" (wants "k")))
		(theorem F blp_wantedAll ((T R class) (bound k n x set)) (str "blp_wanted T R -> " (all-of "k" "T" (wants "k"))) 'Lid)
		(theorem F blp_wantedMade ((T R class) (bound k n x set)) (str (all-of "k" "T" (wants "k")) " -> blp_wanted T R") 'Lid)
		(theorem F blp_wantedAt ((T R class) (m set) (bound k n x set)) (str "blp_wanted T R -> paLT m T -> " (wants "m"))
			(named `(Lsyl (!! get k (bi1d (Lsyl (!! blp_wantedC n x) (bi2i mSetEq)))) (!! blp_wantedAll k n x))))
		(def F local blp_hasAll ((A R F M class) (dummy k n x set)) wff (all-of "k" "M" (has "F" "k")))
		(theorem F blp_hasAllOf ((A R F M class) (bound k n x set)) (str "blp_hasAll A R F M -> " (all-of "k" "M" (has "F" "k"))) 'Lid)
		(theorem F blp_hasAllMade ((A R F M class) (bound k n x set)) (str (all-of "k" "M" (has "F" "k")) " -> blp_hasAll A R F M") 'Lid)
		(theorem F blp_hasC ((A R F M class) (k m set) (bound n x set)) (str "k = m -> ((paLT k M -> " (has "F" "k") ") <-> (paLT m M -> " (has "F" "m") "))") (proof (by congr)))
		(theorem F blp_hasAt ((A R F M class) (m set) (bound k n x set)) (str "blp_hasAll A R F M -> paLT m M -> " (has "F" "m"))
			(named `(Lsyl (!! get k (bi1d (Lsyl (!! blp_hasC n x) (bi2i mSetEq)))) (!! blp_hasAllOf k n x))))
		(theorem F blp_entriesC ((A B E G class)) #"E = G /\ A = B -> (blp_entries E A <-> blp_entries G B)" (proof (by congr)))
		(theorem F blp_keepsToC ((E G H class)) "G = H -> (blp_keeps E G <-> blp_keeps E H)" (proof (by congr)))
		(theorem F blp_entryInC ((E G B N X class)) "E = G -> (blp_entry E B N X <-> blp_entry G B N X)" (proof (by congr)))
		(theorem F blp_addNext ((A B class)) #"pNat A /\ pNat B -> pAdd A (ms B) = ms (pAdd A B)" (proof (by lia)))
		(theorem F blp_addNone ((A class)) "pNat A -> pAdd A mz = A" (proof (by lia)))
		(theorem F blp_roomNext ((T Y class)) #"(pNat T /\ pNat Y) /\ ~ paLT T (ms Y) -> ~ paLT T Y /\ paLT Y T" (proof (by lia :cert (((0 1)) ((0 1))))))
		(theorem F blp_lastSame ((J K class)) #"(pNat J /\ pNat K) /\ ms J = ms K -> J = K" (proof (by lia :cert ((0 1)))))
		(theorem F blp_lastBelow ((J K class)) #"(pNat J /\ pNat K) /\ paLT (ms J) (ms K) -> paLT J K" (proof (by lia :cert ((0 1)))))
		(theorem F blp_isLast ((J K class)) #"(pNat J /\ pNat K) /\ paLT J (ms K) -> paLT J K \/ J = K"
			'(Lmpd (sylc ordSuccBound anll anr) (eord (exp (orrd (Lsyl blp_lastSame (iand anll anr)))) (exp (orld (Lsyl blp_lastBelow (iand anll anr)))))))
		(theorem F blp_bothC ((R G B C class) (k y n m x w set)) #"(C = B /\ k = y) /\ (n = m /\ x = w) -> ((pr k (pr n x) e. R /\ blp_entry G C n x) <-> (pr y (pr m w) e. R /\ blp_entry G B m w))" (proof (by congr)))
		(theorem F blp_stepThere ((A R G B class) (y k m w set) (bound n x set)) (str #"(pAdd A k = B /\ k = y) /\ (pr y (pr m w) e. R /\ blp_entry G B m w) -> " (has "G" "k"))
			(named `(!! xPut n ,V (!! xPut x ,V (mpbird (Lsyl blp_bothC (iand ,(from 2 'anl) (iand anlr anr))) ,(from 2 'anr))))))
		(theorem F blp_growStep ((A E R class) (y f m w set) (bound b s g k n x i j set))
			(str #"((pNat A /\ pNat y) /\ " (grown "f" "y") #") /\ (pr y (pr m w) e. R /\ blp_mayKnow m w) -> E. g " (grown "g" "(ms y)"))
			(let* ((nats (λ (d) (from d 'anl 'anl))) (sum (λ (d) `(sylc pAddNat ,(fst (nats d)) ,(snd (nats d))))) (b-is (λ (d) (from d 'anr))) (nat-b (λ (d) `(mpbird (Lsyl bNatCong ,(b-is d)) ,(sum (+ d 1)))))
					(up-b (λ (d) `(mpbird (Lsyl blp_entriesC (iand ,same ,(b-is d))) ,(from (+ d 1) 'anl 'anr 'anl 'anl)))) (g-is (λ (d) (from d 'anr)))
					(stays (λ (d) `(mpbird (Lsyl blp_keepsToC ,(g-is d)) (Lsyl (!! blp_oneKeeps b1 s1 n1 x1 i j) (iand ,(nat-b (+ d 2)) ,(up-b (+ d 2))))))))
				(named `(!! opsUse b (Lsyl abl_natSet ,(sum 0)) (!! opsUse s (La1i ,V) (!! xPut g (yl_setSet ,V (xSetP ,V (xSetP ,V (xSetP ,V ,V)))) (iand
					(iand
						(mpbird (Lsyl blp_entriesC (iand anr (mEqTrd (Lsyl blp_addNext ,(nats 3)) (opsSym ,(congr 'congr_ms (b-is 2)))))) (Lsyl (!! blp_oneMore b1 t1 k1 y1 m1) (iand (iand ,(nat-b 2) ,(up-b 2)) ,(from 3 'anr 'anr))))
						(Lsyl blp_keepsTwo (iand ,(from 3 'anl 'anr 'anl 'anr) ,(stays 0))))
					(Lsyl (!! blp_hasAllMade k n x) (!! iald k (exp (Lmpd (Lsyl blp_isLast (iand (iand (Lsyl ble_underNat (iand (Lsyl pSuccNat ,(snd (nats 4))) anr)) ,(snd (nats 4))) anr)) (eord
						(exp (Lmpd (Lmpd anr (Lsyl (!! blp_hasAt k2 n x) ,(from 5 'anl 'anr 'anr))) (!! eximd n (!! eximd x (anim2d (exp (Lsyl blp_keepsEntry (iand (iand
							(Lsyl ,(stays 0) ,(up 3)) (iand (Lsyl abl_natSet (sylc pAddNat ,(fst (nats 6)) (Lsyl ble_underNat (iand ,(snd (nats 6)) ,(from 1 'anr))))) (La1i (iani ,V ,V)))) anr))))))))
						(exp (Lsyl (!! blp_stepThere n x) (iand
							(iand (mEqTrd ,(congr 'congr_pAdd same 'anr) (opsSym ,(b-is 4))) anr)
							(iand ,(from 5 'anr 'anl) (mpbird (Lsyl blp_entryInC ,(g-is 2)) (La1i (!! blp_oneThere t1 i j)))))))))))))))))))
		(def F local blp_grownAt ((A E T R M class) (dummy f set)) wff (str "~ paLT T M -> E. f " (grown "f" "M")))
		(theorem F blp_grownC ((A E T R M N class)) "M = N -> (blp_grownAt A E T R M <-> blp_grownAt A E T R N)" (proof (by congr)))
		(theorem F blp_grownNone ((A E T R class) (bound f k n x set) (hE "xSet E")) #"pNat A /\ blp_entries E A -> blp_grownAt A E T R mz"
			(named `(exp (Lsyl (!! xPut f hE (iand
				(iand (mpbird (Lsyl blp_entriesC (iand anr (Lsyl blp_addNone ,(from 1 'anl)))) ,(from 1 'anr)) (mpbird (Lsyl blp_keepsToC anr) (La1i blp_keepsSelf)))
				(Lsyl (!! blp_hasAllMade k n x) (!! iald k (exp (sylc absurd (Lsyl blr_notBelow (Lsyl ble_underNat (iand (La1i pZeroNat) anr))) anr)))))) anl))))
		(theorem F blp_grownMore ((A E T R class) (y set) (bound f k n x set)) (str #"((pNat A /\ pNat T) /\ blp_wanted T R) /\ pNat y -> blp_grownAt A E T R y -> blp_grownAt A E T R (ms y)")
			(let ((room (λ (d) `(Lsyl blp_roomNext (iand (iand ,(from (+ d 2) 'anl 'anl 'anr) ,(from (+ d 2) 'anr)) ,(from d 'anr))))))
				(named `(exp (exp (Lmpd (Lmpd ,(fst (room 0)) ,(from 1 'anr)) (!! opsElim f (exp
					(Lmpd (Lmpd ,(snd (room 1)) (Lsyl (!! blp_wantedAt k n x) ,(from 3 'anl 'anr))) (!! opsElim n (!! opsElim x (exp
						(Lsyl (!! blp_growStep b1 s1 g1 k1 n1 x1 i1 j1) (iand (iand (iand ,(from 4 'anl 'anl 'anl) ,(from 4 'anr)) ,(from 1 'anr)) anr))))))))))))))
		(theorem F blp_growAll ((A E T R class) (bound f k n x y z set) (hE "xSet E"))
			(str #"(pNat A /\ blp_entries E A) /\ (pNat T /\ blp_wanted T R) -> E. f " (grown "f" "T"))
			(named `(Lmpd (Lsyl ordIrrefl ,(on 'anr 'anl)) (Lmpd ,(on 'anr 'anl) (!! interpIndD y z blp_grownC blp_grownC blp_grownC blp_grownC
				(Lsyl (!! blp_grownNone f k n x hE) anl)
				(Lsyl (!! blp_grownMore f k n x) (iand (iand (iand ,(from 1 'anl 'anl) ,(from 1 'anr 'anl)) ,(from 1 'anr 'anr)) anr)))))))

		# --All alike: 1 entry, or T of them
		(theorem F blp_growOne ((E class) (a m w set) (bound g s b1 s1 n1 x1 i j set) (hE "xSet E"))
			#"(pNat a /\ blp_entries E a) /\ blp_mayKnow m w -> E. g ((blp_entries g (ms a) /\ blp_keeps E g) /\ blp_entry g a m w)"
			(named `(!! opsUse s (La1i ,V) (!! xPut g (yl_setSet hE (xSetP ,V (xSetP ,V (xSetP ,V ,V)))) (iand
				(iand (mpbird (Lsyl blp_entriesC (iand anr ,same)) (Lsyl (!! blp_oneMore b1 s1 n1 x1 i) ,(up 2))) (mpbird (Lsyl blp_keepsToC anr) (Lsyl (!! blp_oneKeeps b1 s1 n1 x1 i j) ,(from 2 'anl))))
				(mpbird (Lsyl blp_entryInC anr) (La1i (!! blp_oneThere n1 i j))))))))
		(def F local blp_only ((m w set) (dummy j y set)) class "relationClass j y (y = pr m w)")
		(theorem F blp_onlyC ((m w y z set)) "y = z -> (y = pr m w <-> z = pr m w)" (proof (by congr)))
		(theorem F blp_onlyIs ((m w j y set)) "pr j y e. blp_only m w <-> y = pr m w"
			(named `(bitr3 xEdge (!! relationAt j1 y1 (exp (Lsyl blp_onlyC (Lsyl (bi2i mSetEq) anr)))))))
		(theorem F blp_memberC ((R J Y Z class)) "Y = Z -> (pr J Y e. R <-> pr J Z e. R)" (proof (by congr)))
		(theorem F blp_onlyIn ((m w j set) (bound y set)) "pr j (pr m w) e. blp_only m w"
			(named `(ax_mp tru (!! opsUse y (La1i (xSetP ,V ,V)) (mpbid (Lsyl blp_memberC anr) (Lsyl (bi2i blp_onlyIs) anr))))))
		(theorem F blp_onlyOut ((m w j n x set) (bound y set)) #"pr j (pr n x) e. blp_only m w -> n = m /\ x = w"
			(named `(!! opsUse y (La1i (xSetP ,V ,V)) (xInjD ,V ,V ,V ,V (mEqTrd (opsSym anr) (Lsyl (bi1i blp_onlyIs) (mpbird (Lsyl blp_memberC anr) anl)))))))
		(theorem F blp_onlyWantedC ((R class) (k n x m w set)) #"n = m /\ x = w -> ((pr k (pr n x) e. R /\ blp_mayKnow n x) <-> (pr k (pr m w) e. R /\ blp_mayKnow m w))" (proof (by congr)))
		(theorem F blp_onlyWanted ((m w set) (T class) (bound k n x set)) "blp_mayKnow m w -> blp_wanted T (blp_only m w)"
			(named `(Lsyl (!! blp_wantedMade k n x) (!! iald k (exp (Lsyl (!! xPut n ,V (!! xPut x ,V (mpbird (Lsyl blp_onlyWantedC (iand anlr anr)) (iand (La1i blp_onlyIn) ,(up 2))))) anl))))))
		(theorem F blp_entryOnlyC ((E B class) (n x m w set)) #"n = m /\ x = w -> (blp_entry E B n x <-> blp_entry E B m w)" (proof (by congr)))
		(theorem F blp_onlyEntry ((G B class) (m w j set) (bound n x set)) #"E. n E. x (pr j (pr n x) e. blp_only m w /\ blp_entry G B n x) -> blp_entry G B m w"
			(named '(!! eex n (!! eex x (mpbid (Lsyl blp_entryOnlyC (Lsyl blp_onlyOut anl)) anr)))))
		(theorem F blp_growMany ((A E T class) (m w set) (bound g k n x y z set) (hE "xSet E"))
			#"(pNat A /\ blp_entries E A) /\ (pNat T /\ blp_mayKnow m w) -> E. g ((blp_entries g (pAdd A T) /\ blp_keeps E g) /\ A. k (paLT k T -> blp_entry g (pAdd A k) m w))"
			(named `(Lmpd (Lsyl (!! blp_growAll g k n x y z hE) (iand anl (iand ,(on 'anr 'anl) (Lsyl blp_onlyWanted ,(on 'anr 'anr)))))
				(!! eximd g (anim2d (exp (Lsyl (ax_mp tru (!! alimd k (imim2d (La1i (!! blp_onlyEntry n x))))) (Lsyl (!! blp_hasAllOf k n x) anr))))))))
	))
