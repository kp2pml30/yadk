# A count grows with its bound, and 2 parts of a class together have no more than all of it
(define-library (backend baseline proof placeparts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof items) wits)
		(prefix (only (backend baseline proof placecount) F) backend/baseline/proof/placecount:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/placeparts"))
		(import-unit F backend/baseline/proof/placecount:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define S 'xSetS)
		(define (all-in names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (at-all names p) (fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) p names))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		# the steps to a proof K contexts ago
		(define (from k . steps) (apply pth (cons (up k) steps)))

		(define (few a b c) (str "(((pNat " a #" /\ pNat " b #") /\ pNat " c #") /\ ~ paLT " c " (pAdd " a " " b "))"))
		(theorem F bcn_fewC ((A B C I J K class)) (str #"(A = I /\ B = J) /\ C = K -> (" (few "A" "B" "C") " <-> " (few "I" "J" "K") ")") (proof (by congr)))
		(theorem F bcn_fewNone () (few "mz" "mz" "mz") (proof (by lia)))
		(theorem F bcn_fewLeft ((A B C class)) (str (few "A" "B" "C") " -> " (few "(ms A)" "B" "(ms C)")) (proof (by lia :cert (#false ((0 1))))))
		(theorem F bcn_fewRight ((A B C class)) (str (few "A" "B" "C") " -> " (few "A" "(ms B)" "(ms C)")) (proof (by lia :cert (#false ((0 1))))))
		(theorem F bcn_fewOther ((A B C class)) (str (few "A" "B" "C") " -> " (few "A" "B" "(ms C)")) (proof (by lia :cert (#false ((0 1))))))

		# --2 parts
		(define part-of #"((i e. D -> i e. H /\ ~ i e. E) /\ (i e. E -> i e. H))")
		(def F bcn_parts ((D E H class) (dummy i set)) wff (str "A. i " part-of))
		(theorem F bcn_partsAt ((D E H class) (bound i set)) (str "bcn_parts D E H -> " part-of) (named '(!! eal i)))
		(define (counts j) (str "(bcn_count D " j #" a /\ (bcn_count E " j #" b /\ bcn_count H " j " c))"))
		(define (sums j) (str "A. a A. b A. c (" (counts j) " -> " (few "a" "b" "c") ")"))
		(def F local bcn_sums ((D E H J class) (dummy a b c set)) wff (sums "J"))
		(theorem F bcn_sumsC ((D E H J K class)) "J = K -> (bcn_sums D E H J <-> bcn_sums D E H K)" (proof (by congr)))
		(theorem F bcn_sumsAll ((D E H J class) (bound a b c set)) (str "bcn_sums D E H J -> " (sums "J")) (named 'Lid))
		(theorem F bcn_sumsIs ((D E H J class) (bound a b c set)) (str (sums "J") " -> bcn_sums D E H J") (named 'Lid))
		(theorem F bcn_sumsNone ((D E H class) (bound a b c set)) "bcn_parts D E H -> bcn_sums D E H mz"
			(let ((zero (λ steps `(Lsyl bcn_zero (iand ,(apply on (cons 'anr steps)) (La1i tru))))))
				(named `(Lsyl (!! bcn_sumsIs a b c) ,(all-in '(a b c) `(exp (mpbird (Lsyl bcn_fewC (iand (iand ,(zero 'anl) ,(zero 'anr 'anl)) ,(zero 'anr 'anr))) (La1i bcn_fewNone))))))))
		(theorem F bcn_sumsMore ((D E H class) (bound j a b c k l m set)) #"bcn_parts D E H /\ pNat j -> bcn_sums D E H j -> bcn_sums D E H (ms j)"
			# in ((GIVEN /\ the sums at j) /\ the 3 counts) /\ the 3 last steps /\ on which side j is, for each
			(let* ((off (λ (x d . steps) `(Lsyl (!! bcn_off ,x) (iand ,(apply from (cons d (cons 'anr steps))) ,(from (+ d 2) 'anr)))))
					(last (λ (d . steps) (apply from (cons d (cons 'anr steps)))))
					(old `(Lmpd (iand ,(last 5 'anl 'anl) (iand ,(last 4 'anl 'anl) ,(last 3 'anl 'anl))) ,(at-all '(k l m) `(Lsyl (!! bcn_sumsAll k l m) ,(from 7 'anr)))))
					(parts `(Lsyl (!! bcn_partsAt j) ,(from 8 'anl)))
					(is `(Lsyl bcn_fewC (iand (iand ,(from 2 'anr 'anr) ,(from 1 'anr 'anr)) ,(from 0 'anr 'anr))))
					(so (λ (lemma) `(mpbird ,is ,(if lemma `(Lsyl ,lemma ,old) old))))
					(split (λ (d yes no) `(Lmpd ,(last d 'anr) (eord (exp ,yes) (exp ,no)))))
					# j is in D or in E but not in H, or in both
					(in-left `(Lmpd ,(from 2 'anr 'anl) ,(fst parts))) (in-right `(Lmpd ,(from 1 'anr 'anl) ,(snd parts))) (not-all (from 0 'anr 'anl)))
				(named `(exp (Lsyl (!! bcn_sumsIs a b c) ,(all-in '(a b c) `(exp
					(Lmpd ,(off 'k 0 'anl) ,(elim '(k) `(exp
						(Lmpd ,(off 'l 1 'anr 'anl) ,(elim '(l) `(exp
							(Lmpd ,(off 'm 2 'anr 'anr) ,(elim '(m) `(exp
								,(split 2
									(split 2
										(split 2 `(sylc absurd ,(snd in-left) ,(from 1 'anr 'anl)) `(sylc absurd ,(snd in-left) ,(from 1 'anr 'anl)))
										(split 2 (so 'bcn_fewLeft) `(sylc absurd ,not-all ,(fst in-left))))
									(split 2
										(split 2 (so 'bcn_fewRight) `(sylc absurd ,not-all ,in-right))
										(split 2 (so 'bcn_fewOther) (so #false))))))))))))))))))))
		(theorem F bcn_sumsAt ((D E H J class)) "bcn_parts D E H -> pNat J -> bcn_sums D E H J"
			(named '(!! interpIndD x1 y1 bcn_sumsC bcn_sumsC bcn_sumsC bcn_sumsC (!! bcn_sumsNone a1 b1 c1) (!! bcn_sumsMore y1 a1 b1 c1 k1 l1 m1))))
		(theorem F pub bcn_two ((D E H J class) (a b c set)) (str #"(bcn_parts D E H /\ pNat J) /\ " (counts "J") " -> " (few "a" "b" "c"))
			(named (let ((count (λ (i . steps) `(mpbird (Lsyl bcn_countNC ,(at 3 i)) ,(apply from (cons 3 (cons 'anr steps)))))))
				(wits `((a1 ,S) (b1 ,S) (c1 ,S)) `(mpbid (Lsyl bcn_fewC (iand (iand ,(at 3 1) ,(at 3 2)) ,(at 3 3)))
					(Lmpd (iand ,(count 1 'anl) (iand ,(count 2 'anr 'anl) ,(count 3 'anr 'anr)))
						,(at-all '(a1 b1 c1) `(Lsyl (!! bcn_sumsAll a1 b1 c1) (Lsyl (imp bcn_sumsAt) ,(from 3 'anl))))))))))

		# --A larger bound
		(define (grown a c) (str "((pNat " a #" /\ pNat " c #") /\ ~ paLT " c " " a ")"))
		(define (grows i) (str #"A. a A. c ((bcn_count D J a /\ bcn_count D (pAdd J " i ") c) -> " (grown "a" "c") ")"))
		(def F local bcn_grows ((D J I class) (dummy a c set)) wff (grows "I"))
		(theorem F bcn_growsC ((D J I K class)) "I = K -> (bcn_grows D J I <-> bcn_grows D J K)" (proof (by congr)))
		(theorem F bcn_growsAll ((D J I class) (bound a c set)) (str "bcn_grows D J I -> " (grows "I")) (named 'Lid))
		(theorem F bcn_growsIs ((D J I class) (bound a c set)) (str (grows "I") " -> bcn_grows D J I") (named 'Lid))
		(theorem F bcn_grownC ((A C K class)) (str "C = K -> (" (grown "A" "C") " <-> " (grown "A" "K") ")") (proof (by congr)))
		(theorem F bcn_grownBoth ((A B C K class)) (str #"A = B /\ C = K -> (" (grown "A" "C") " <-> " (grown "B" "K") ")") (proof (by congr)))
		(theorem F bcn_grownSame((A class)) (str "pNat A -> " (grown "A" "A")) '(iand (iand Lid Lid) ordIrrefl))
		(theorem F bcn_grownMore ((A C class)) (str (grown "A" "C") " -> " (grown "A" "(ms C)")) (proof (by lia :cert (#false ((0 1))))))
		(theorem F bcn_growsNone ((D J class) (bound a c set)) "pNat J -> bcn_grows D J mz"
			(let ((is `(Lsyl (bcn_once xSetS xSetS) (iand anl (iand anrl (mpbid (Lsyl bcn_countC (Lsyl pAdd0 anl)) anrr))))))
				(named `(Lsyl (!! bcn_growsIs a c) ,(all-in '(a c) `(exp (mpbid (Lsyl bcn_grownC ,(snd is)) (Lsyl bcn_grownSame ,(fst is)))))))))
		(theorem F bcn_growsMore ((D J class) (i set) (bound a c k l set)) #"pNat J /\ pNat i -> bcn_grows D J i -> bcn_grows D J (ms i)"
			# in (((GIVEN /\ what holds for i) /\ the counts) /\ k = J + i) /\ the last step
			(let ((before `(Lmpd (iand ,(from 2 'anr 'anl) (mpbid (Lsyl bcn_countC ,(from 1 'anr)) ,(on 'anr 'anl 'anl))) ,(at-all '(a l) `(Lsyl (!! bcn_growsAll a l) ,(from 3 'anr))))))
				(named `(exp (Lsyl (!! bcn_growsIs a c) ,(all-in '(a c) `(exp (!! opsUse k (La1i blm_addSet)
					(Lmpd (Lsyl (!! bcn_off l) (iand (mpbid (Lsyl bcn_countC (mEqTrd ,(from 3 '(imp pAddS)) (Lsyl Tsuceq (opsSym anr)))) ,(from 1 'anr 'anr))
							(mpbird (Lsyl bNatCong anr) ,(from 3 '(imp pAddNat)))))
						,(elim '(l) `(exp (Lmpd ,(on 'anr 'anr) (eord
							(exp (mpbird (Lsyl bcn_grownC anrr) (Lsyl bcn_grownMore (Lsyl ,before anl))))
							(exp (mpbird (Lsyl bcn_grownC anrr) (Lsyl ,before anl))))))))))))))))
		(theorem F bcn_growsAt ((D J I class)) "pNat J -> pNat I -> bcn_grows D J I"
			(named '(!! interpIndD x1 y1 bcn_growsC bcn_growsC bcn_growsC bcn_growsC (!! bcn_growsNone a1 c1) (!! bcn_growsMore a1 c1 k1 l1))))
		(theorem F bcn_under ((J K class)) #"(pNat J /\ pNat K) /\ ~ paLT K J -> paLT J (ms K)" (proof (by lia :cert ((0 1)))))
		(theorem F bcn_overIs ((J I K class)) #"((pNat J /\ pNat K) /\ pNat I) /\ pAdd (ms J) I = ms K -> pAdd J I = K" (proof (by lia :cert ((0 1)))))
		(define order #"((pNat J /\ pNat K) /\ ~ paLT K J)")
		(theorem F pub bcn_mono ((D J K class) (a c set) (bound i set)) (str order #" /\ (bcn_count D J a /\ bcn_count D K c) -> " (grown "a" "c"))
			(let ((nat-i '(Lsyl indNatCv anrl)))
				(named (wits `((a1 ,S) (c1 ,S)) `(mpbid (Lsyl bcn_grownBoth (iand ,(at 2 1) ,(at 2 2))) (Lmpd (Lsyl bcn_under ,(from 2 'anl)) (!! opsElim i (exp
					(Lmpd (iand (mpbird (Lsyl bcn_countNC (Lsyl ,(at 2 1) anl)) ,(from 3 'anr 'anl))
							(mpbird (Lsyl bcn_countBoth (iand (Lsyl bcn_overIs (iand (iand ,(from 3 'anl 'anl) ,nat-i) anrr)) (Lsyl ,(at 2 2) anl))) ,(from 3 'anr 'anr)))
						,(at-all '(a1 c1) `(Lsyl (!! bcn_growsAll a1 c1) (sylc bcn_growsAt ,(from 3 'anl 'anl 'anl) ,nat-i))))))))))))
		# a number of the class between the 2 bounds counts, too
		(theorem F bcn_notPast ((J K class)) #"(pNat J /\ pNat K) /\ paLT J K -> ~ paLT K (ms J)" (proof (by lia :cert ((0 1)))))
		(theorem F pub bcn_passed ((D K class) (bound j a set) (c set)) #"((pNat j /\ pNat K) /\ paLT j K) /\ (j e. D /\ (bcn_count D j a /\ bcn_count D K c)) -> ~ paLT c (ms a)"
			(let ((nat-j (on 'anl 'anl 'anl)) (count (on 'anr 'anr 'anl)))
				(named `(!! opsUse m1 (La1i obl_msSet) (mpbid (noteqd ,(congr 'congr_paLT same 'anr)) (Lsyl anr (Lsyl (!! bcn_mono i1) (iand
					(iand (iand (Lsyl bcn_sucNat ,(from 1 'anl 'anl 'anl)) ,(from 1 'anl 'anl 'anr)) (Lsyl bcn_notPast ,(from 1 'anl)))
					(iand (mpbird (Lsyl bcn_countNC anr) (Lsyl (!! bcn_moreIn j a) (iand (iand (Lsyl ,count anl) (iand (Lsyl ,nat-j anl)
							(Lsyl anl (Lsyl bcn_only (iand (Lsyl ,nat-j anl) (iand (Lsyl ,count anl) (Lsyl ,count anl))))))) ,(from 1 'anr 'anl)))) ,(from 1 'anr 'anr 'anr))))))))))

		# --A count is no more than its bound
		(define (low j) (str "A. c (bcn_count D " j " c -> ~ paLT " j " c)"))
		(def F local bcn_low ((D J class) (dummy c set)) wff (low "J"))
		(theorem F bcn_lowC ((D J K class)) "J = K -> (bcn_low D J <-> bcn_low D K)" (proof (by congr)))
		(theorem F bcn_lowAt ((D J class) (bound c set)) (str "bcn_low D J -> bcn_count D J c -> ~ paLT J c") (named '(!! eal c)))
		(theorem F bcn_lowIs ((D J class) (bound c set)) (str (low "J") " -> bcn_low D J") (named 'Lid))
		(theorem F bcn_notOver ((A B class)) "A = B -> (~ paLT mz A <-> ~ paLT mz B)" (proof (by congr)))
		(theorem F bcn_lowNone ((D class)) "bcn_low D mz"
			(named `(ax_mp (!! ax_gen c1 (mpbird (Lsyl bcn_notOver (Lsyl bcn_zero (iand Lid (La1i tru)))) (La1i (ax_mp pZeroNat ordIrrefl)))) (!! bcn_lowIs c1))))
		(theorem F bcn_lowBoth ((J N class)) #"(pNat J /\ pNat N) /\ ~ paLT J N -> ~ paLT (ms J) (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F bcn_lowOne ((J N class)) #"(pNat J /\ pNat N) /\ ~ paLT J N -> ~ paLT (ms J) N" (proof (by lia :cert ((0 1)))))
		(theorem F bcn_lowMore ((D class) (bound j c n set)) "pNat j -> bcn_low D j -> bcn_low D (ms j)"
			(let* ((was `(iand (iand ,(from 2 'anl) ,(on 'anr 'anl 'anr)) (Lmpd ,(on 'anr 'anl 'anl) (Lsyl (!! bcn_lowAt n) ,(from 2 'anr)))))
					(so (λ (lemma) `(mpbird (noteqd ,(congr 'congr_paLT same 'anrr)) (Lsyl ,lemma (Lsyl ,was anl))))))
				(named `(exp (Lsyl (!! bcn_lowIs c) (!! iald c (exp (Lmpd (Lsyl (!! bcn_off n) (iand anr ,(on 'anl 'anl))) (!! opsElim n (exp
					(Lmpd anrr (eord (exp ,(so 'bcn_lowBoth)) (exp ,(so 'bcn_lowOne))))))))))))))
		(theorem F bcn_lowEach ((D J class)) "pNat J -> bcn_low D J" (named '(!! interpInd x1 y1 bcn_lowC bcn_lowC bcn_lowC bcn_lowC bcn_lowNone (!! bcn_lowMore y1 c1 n1))))
		(theorem F bcn_most ((D J class) (bound c set)) #"pNat J /\ bcn_count D J c -> ~ paLT J c" (named '(imp (Lsyl (!! bcn_lowAt c) bcn_lowEach))))
))
