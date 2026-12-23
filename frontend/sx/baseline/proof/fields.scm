# The last values of the stack as the fields of a new object
(define-library (frontend sx baseline proof fields)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx source tac) the inst all*)
		(only (frontend sx source match) ind-by hyp-in)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof list) MZ)
		(only (frontend sx baseline proof slots) get step ih names-by push-inv val-set)
		(prefix (only (frontend sx baseline proof number) F) frontend/sx/baseline/proof/number:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/fields"))
		(import-unit F frontend/sx/baseline/proof/number:F)
		(define V 'xSetS)

		# Each slot in use has something
		(def F local skd_some ((S P class) (dummy x set)) wff #"E. x skv_is S P x")
		(def F local skd_full ((S W class) (dummy p set)) wff #"A. p (pNat p /\ paLT p W -> skd_some S p)")
		(theorem F skdFullIs ((S W class) (bound p set)) #"skd_full S W <-> A. p (pNat p /\ paLT p W -> skd_some S p)" (named '(ibii Lid Lid)))
		(define F (congr-lemmas F '((skd_full 2 #t) (skd_some 2 #t))))
		(theorem F skdFullE ((S W class) (p set) (bound a set)) #"skd_full S W /\ (pNat p /\ paLT p W) -> skd_some S p"
			(inst '(a) '(p) '(Lsyl (bi1i (!! skdFullIs a)) anl) (λ (h) (renamed '((a . anr)) (λ (lf rl eq)
				(lf '(skd_some S a) `(Lmpd ,(rl '(and (pNat a) (paLT a W)) (snd (up 1))) ,h)))))))
		(theorem F skdSomeIs ((S P class) (bound x set)) #"skd_some S P <-> E. x skv_is S P x" (named '(ibii Lid Lid)))
		(theorem F skdNotOver ((P W class)) #"(pNat P /\ pNat W) /\ paLT P (ms W) -> ~ paLT W P" (proof (by lia :cert ((0 1)))))
		(theorem F skdLastOr ((P W class)) #"(pNat P /\ pNat W) /\ (paLT P (ms W) /\ ~ paLT P W) -> P = W"
			`(Lsyl sklTri (iand anl (iand (Lsyl skdNotOver (iand anl ,(fst 'anr))) ,(snd 'anr)))))
		(theorem F skdFullNext ((S class) (w u set) (bound p x set)) #"(skd_full S w /\ pNat w) /\ skv_is S w u -> skd_full S (ms w)"
			`(Lsyl (bi2i (!! skdFullIs p)) (!! iald p (exp (casesd
				(exp (Lsyl (!! skdFullE q1) (iand ,(pth (up 2) 'anl 'anl) (iand ,(fst (at 2 1)) anr))))
				(exp (Lsyl (bi2i (!! skdSomeIs x)) (!! xPut x (! xSetS u) (mpbird (Lsyl sklPosC (Lsyl skdLastOr (iand (iand ,(fst (at 3 1)) ,(pth (up 3) 'anl 'anr)) (iand ,(snd (at 3 1)) ,(at 3 2)))))
					,(renamed '((x . anr)) (λ (lf rl eq) (rl '(skv_is S w x) (snd (up 3))))))))))))))
		(theorem F skd_fullNext ((S class) (w u set)) #"(skd_full S w /\ pNat w) /\ skv_is S w u -> skd_full S (ms w)" (named 'skdFullNext))
		(theorem F skdFull01 ((S class) (bound p set)) #"skd_full S mz" `(ax_mp (!! ax_gen p (sylc absurd (Lsyl ordZeroLeast anl) anr)) (bi2i (!! skdFullIs p))))
		(theorem F skdFull0 ((S class)) #"skd_full S mz" (named 'skdFull01))
		(def F local skdFullOk ((S Y class) (dummy w r set)) wff #"A. w A. r (Y = pr w r -> pNat w /\ skd_full S w)")
		(theorem F skdFullOkC ((S X Y class)) #"X = Y -> (skdFullOk S X <-> skdFullOk S Y)" (all* '(w r) '(imeq1d Teqeq1)))
		(theorem F skdFullGet ((S class) (w r set)) #"skdFullOk S (pr w r) -> pNat w /\ skd_full S w" (get '(w r) '(pr q1 q2) '(and (pNat q1) (skd_full S q1))))
		(theorem F skdFullStep ((H S class) (bound x z p1 x1 e1 z1 set) (i y set))
			#"A. z (z es. i -> z ec. {x | skdFullOk S x}) /\ iterEdge i y (skd_slotsRule H S) -> skdFullOk S y"
			(let ((goal '(and (pNat w) (skd_full S w))) (cases `((() #false (0 . 0)) ((p1 x1 e1 z1) ((0 . 0) . m) (,(the 'mp 'smMsSet) e1 . z1)))))
				(step '(w r) '(!! skdSlotsAt p1 x1 e1 z1)
					(list '() (renamed (names-by (at 2 1) '(w . r) (lref cases 0) '(w)) (λ (lf rl eq) (rl goal '(La1i (iani pZeroNat (! skdFull0 S)))))))
					(list '(p1 x1 e1 z1) (renamed (names-by (at 2 1) '(w . r) (lref cases 1) '(w)) (λ (lf rl eq)
						(rl goal (note (ih 'skdFullOkC 'skdFullGet (snd (fst 'anr)))
							`(iand (Lsyl pSuccNat ,(fst 'anr)) (Lsyl skd_fullNext (iand (iand ,(snd 'anr) ,(fst 'anr)) ,(pth (at 2 1) 'anl 'anl 'anl))))))))))))
		(theorem F skdSlotSome1 ((H S class) (w r p set) (bound a x z p1 x1 e1 z1 set)) #"sx_ind (skd_slotsRule H S) (pr w r) /\ (pNat p /\ paLT p w) -> E. x skv_is S p x"
			`(Lsyl (bi1i (!! skdSomeIs x)) (Lsyl (!! skdFullE a) (iand ,(snd `(Lsyl skdFullGet (Lsyl ,(ind-by 'skdFullOkC '(!! skdFullStep x z p1 x1 e1 z1)) anl))) anr))))
		(theorem F skd_slotSome ((H S class) (w r p set) (bound x set)) #"sx_ind (skd_slotsRule H S) (pr w r) /\ (pNat p /\ paLT p w) -> E. x skv_is S p x"
			(named '(!! skdSlotSome1 q1 x q2 q3 q4 q5 q6)))

		# T has at the positions from J to K what S has U higher
		(def F local skd_taken ((S T U J K class) (dummy p x set)) wff #"A. p A. x ((pNat p /\ (~ paLT p J /\ paLT p K)) /\ skv_is S (pAdd U p) x -> skv_is T p x)")
		(define F (congr-lemmas F '((skd_taken 5 #t))))
		(theorem F skdTakenIs ((S T U J K class) (bound p x set))
			#"skd_taken S T U J K <-> A. p A. x ((pNat p /\ (~ paLT p J /\ paLT p K)) /\ skv_is S (pAdd U p) x -> skv_is T p x)" (named '(ibii Lid Lid)))
		(theorem F skdTakenE1 ((S T U J K X class) (p set) (bound a b set)) #"skd_taken S T U J K /\ ((pNat p /\ (~ paLT p J /\ paLT p K)) /\ skv_is S (pAdd U p) X) -> skv_is T p X"
			(with-sets `((a (La1i ,V)) (b (Lsyl skv_set ,(snd 'anr)))) (λ (d lf rl eq)
				(lf '(skv_is T a b) `(Lmpd ,(rl '(and (and (pNat a) (and (not (paLT a J)) (paLT a K))) (skv_is S (pAdd U a) b)) (snd (up 2)))
					,(all-of '(a b) `(Lsyl (bi1i (!! skdTakenIs a b)) ,(fst (up 2)))))))))
		(theorem F skd_takenE ((S T U J K X class) (p set)) #"skd_taken S T U J K /\ ((pNat p /\ (~ paLT p J /\ paLT p K)) /\ skv_is S (pAdd U p) X) -> skv_is T p X" (named 'skdTakenE1))
		(theorem F skdTaken01 ((S T U K class) (bound p x set)) #"skd_taken S T U K K"
			`(ax_mp (!! ax_gen p (!! ax_gen x (sylc absurd ,(pth 'anl 'anr 'anl) ,(pth 'anl 'anr 'anr)))) (bi2i (!! skdTakenIs p x))))
		(theorem F skd_taken0 ((S T U K class)) #"skd_taken S T U K K" (named 'skdTaken01))
		(theorem F skdNextUp ((P J class)) #"((pNat P /\ pNat J) /\ ~ paLT P J) /\ ~ P = J -> ~ paLT P (ms J)"
			`(mtd anr (exp (Lsyl skdLastOr (iand ,(pth 'anl 'anl 'anl) (iand anr ,(pth 'anl 'anl 'anr)))))))
		(theorem F skdPlusC ((U P J class)) #"P = J -> pAdd U P = pAdd U J" (proof (by congr)))
		(theorem F skdTakenSet1 ((S T U K X class) (j set) (bound p x set)) #"(skd_taken S T U (ms j) K /\ pNat j) /\ skv_is S (pAdd U j) X -> skd_taken S (yb_set T j X) U j K"
			(let ((nums (fst 'anr)))
				`(Lsyl (bi2i (!! skdTakenIs p x)) (!! iald p (!! iald x (exp (casesd
					(exp (mpbird (Lsyl sklPosC anr) (mpbird (Lsyl skdIsC (Lsyl skv_only (iand ,(snd (up 2)) (mpbid (Lsyl skrElL (Lsyl xEq1 (Lsyl skdPlusC anr))) (Lsyl skv_val ,(snd (at 2 1)))))))
						(Lsyl skv_here (iand (La1i ,V) (Lsyl skv_set ,(snd (up 2))))))))
					(exp (Lsyl skv_there (iand anr (Lsyl skd_takenE (iand ,(pth (up 2) 'anl 'anl) (iand (iand ,(pth (at 2 1) 'anl 'anl)
						(iand (Lsyl skdNextUp (iand (iand (iand ,(pth (at 2 1) 'anl 'anl) ,(pth (up 2) 'anl 'anr)) ,(pth (at 2 1) 'anl 'anr 'anl)) anr)) ,(pth (at 2 1) 'anl 'anr 'anr))) ,(snd (at 2 1)))))))))))))))
		(theorem F skd_takenSet ((S T U K X class) (j set)) #"(skd_taken S T U (ms j) K /\ pNat j) /\ skv_is S (pAdd U j) X -> skd_taken S (yb_set T j X) U j K" (named 'skdTakenSet1))

		# All of them are the fields
		(theorem F skd_pushNone ((l q r set)) #"skd_push mz l q r -> l = mz"
			(named (push-inv `(,(the 'n (num 0)) l q . r) (λ (f) (f 'l)) (λ (f) `(sylc absurd (La1i smMsNe) ,(f 'n))))))
		(define rest-given "(skd_taken s c u mz k /\\ skt_keeps H G) /\\ (sx_ind (skd_slotsRule H s) (pr w z) /\\ (pNat u /\\ pAdd u k = w))")
		(define rest-body "(pNat p /\\ pAdd p N = k) /\\ skd_push N l q z -> skt_rest G c p k l")
		(def F local skd_restOk ((G N class) (c k z set) (dummy p l q set)) wff (str "A. p A. l A. q (" rest-body ")"))
		(theorem F skdRestIs ((G N class) (c k z set) (bound p l q set)) (str "skd_restOk G N c k z <-> A. p A. l A. q (" rest-body ")") (named '(ibii Lid Lid)))
		(theorem F skdRestOkC ((G N M class) (c k z set)) #"N = M -> (skd_restOk G N c k z <-> skd_restOk G M c k z)" (proof (by congr)))
		(theorem F skdRestLast ((G class) (c k z p l q set)) #"(pNat p /\ pAdd p mz = k) /\ skd_push mz l q z -> skt_rest G c p k l"
			(renamed `((l . (Lsyl skd_pushNone anr)) (p . (mEqTrd (opsSym (Dadd02 ,(fst 'anl))) ,(snd 'anl)))) (λ (lf rl eq)
				(rl '(skt_rest G c p k l) `(La1i (ax_mp (iani ,V ,V) skt_restNilC))))))
		(theorem F skdRestValC ((G S P K L M class)) #"L = M -> (skt_rest G S P K L <-> skt_rest G S P K M)" (proof (by congr)))
		(theorem F skdRestNums((U P N K W class)) #"((pNat U /\ pNat P) /\ pNat N) /\ (pAdd P (ms N) = K /\ pAdd U K = W) -> (pNat (pAdd U P) /\ pAdd (pAdd U P) (ms N) = W) /\ ((pNat (ms P) /\ pAdd (ms P) N = K) /\ paLT P K)" (proof (by lia :cert ((#false ((1 1) (0 1))) ((#false ((0 1))) ((0 1)))))))
		(theorem F skdRestStep1 ((H G class) (s c u k w z n p l q set) (bound b v d x o a1 a2 a3 set))
			(str "((" rest-given ") /\\ pNat n) /\\ (skd_restOk G n c k z /\\ ((pNat p /\\ pAdd p (ms n) = k) /\\ skd_push (ms n) l q z)) -> skt_rest G c p k l")
			(let* ((g (λ (n . path) (apply pth (append (list (up n) 'anl 'anl) path)))) (here (λ (n . path) (apply pth (append (list (up n) 'anr 'anr) path)))) (nn (λ (n) (pth (up n) 'anl 'anr)))
						(nums (λ (n) `(Lsyl skdRestNums (iand (iand (iand ,(g n 'anr 'anr 'anl) ,(here n 'anl 'anl)) ,(nn n)) (iand ,(here n 'anl 'anr) ,(g n 'anr 'anr 'anr)))))))
				`(!! opsUse b (Lsyl abpD_natSet ,(pth (nums 0) 'anl 'anl)) ,(renamed '((b . anr)) (λ (lf rl eq)
					(uses '(v d x) `(Lsyl (!! skd_first v d x) (iand (iand ,(here 1 'anr) ,(g 1 'anr 'anl)) (iand (iand ,(rl '(pNat b) (pth (nums 1) 'anl 'anl)) ,(nn 1)) ,(rl '(= (pAdd b (ms n)) w) (pth (nums 1) 'anl 'anr)))))
						(uses '(o) `(Lsyl (!! skd_slotVal o) ,(snd (snd 'anr)))
							`(mpbird (Lsyl skdRestValC ,(pth (at 2 1) 'anl 'anl)) (Lsyl skt_restCons (iand
								(iand ,(pth (nums 3) 'anr 'anr) (mpbid (Lsyl skdIsC ,(fst 'anr)) (Lsyl skd_takenE (iand ,(g 3 'anl 'anl)
									(iand (iand ,(here 3 'anl 'anl) (iand (Lsyl ordZeroLeast ,(here 3 'anl 'anl)) ,(pth (nums 3) 'anr 'anr)))
										(mpbid (Lsyl sklPosC ,(at 3 1)) ,(pth (at 2 1) 'anr 'anl)))))))
								(iand (Lsyl skt_isKeep (iand ,(g 3 'anl 'anr) ,(snd 'anr)))
									,(with-sets `((a1 (La1i smMsSet)) (a2 (La1i ,V)) (a3 (La1i (xSetP ,val-set ,V)))) (λ (e lf rl eq)
										(lf '(skt_rest G c a1 k a2) `(Lmpd ,(rl '(and (and (pNat a1) (= (pAdd a1 n) k)) (skd_push n a2 a3 z)) `(iand ,(pth (nums 6) 'anr 'anl) ,(pth (at 5 1) 'anl 'anr)))
											,(all-of '(a1 a2 a3) `(Lsyl (bi1i (!! skdRestIs a1 a2 a3)) ,(pth (up 6) 'anr 'anl))))))))))))))))))
		(theorem F skdRestStep ((H G class) (s c u k w z n p l q set))
			(str "((" rest-given ") /\\ pNat n) /\\ (skd_restOk G n c k z /\\ ((pNat p /\\ pAdd p (ms n) = k) /\\ skd_push (ms n) l q z)) -> skt_rest G c p k l") (named 'skdRestStep1))
		(define rest-names '(p l q))
		(define (all-rest p) `(Lsyl (bi2i (!! skdRestIs ,@rest-names)) ,(foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,p) rest-names)))
		(theorem F skdRestAll1 ((H G class) (s c u k w z n set) (bound a b p l q set)) (str rest-given " -> pNat n -> skd_restOk G n c k z")
			`(!! interpIndD a b skdRestOkC skdRestOkC skdRestOkC skdRestOkC ,(all-rest '(Lsyl skdRestLast anr))
				(exp ,(all-rest `(Lsyl skdRestStep (iand ,(fst 'anl) (iand ,(snd 'anl) anr)))))))
		(theorem F skdRestAll ((H G class) (s c u k w z n set)) (str rest-given " -> pNat n -> skd_restOk G n c k z") (named 'skdRestAll1))
		(theorem F skdPlus0 ((K class)) #"pNat K -> pAdd mz K = K" (proof (by lia)))
		(theorem F skdFields1 ((H G class) (s c u k w z l q set) (bound p a b set))
			(str "(" rest-given ") /\\ (pNat k /\\ skd_push k l q z) -> skt_rest G c mz k l")
			(with-sets `((p (La1i ,(num 0))) (a (La1i ,V)) (b (La1i ,V))) (λ (d lf rl eq)
				(let ((nk (fst (snd (up 3)))))
					(lf '(skt_rest G c p k a) `(Lmpd ,(rl '(and (and (pNat p) (= (pAdd p k) k)) (skd_push k a b z)) `(iand (iand (La1i pZeroNat) (Lsyl skdPlus0 ,nk)) ,(snd (snd (up 3)))))
						,(all-of '(p a b) `(Lsyl (bi1i (!! skdRestIs p a b)) (Lmpd ,nk (Lsyl skdRestAll ,(fst (up 3))))))))))))
		(theorem F skd_fields ((H G class) (s c u k w z l q set))
			(str "(" rest-given ") /\\ (pNat k /\\ skd_push k l q z) -> skt_rest G c mz k l") (named 'skdFields1))

		# The object with the word of the constructor T
		(theorem F skdObjSet ((H O R N S D class)) #"skv_obj H O R N S D -> xSet D" (pth 'anl 'anr 'anr 'anr))
		(theorem F skdNodeOf1((H O T R S D class) (bound d set))
			#"(skv_obj H O R u8 S D /\ mem_raw_loadRel D mz u8 (pAdd (pMul u100 T) R)) /\ (pNat T /\ (pNat R /\ paLT R u100)) -> skt_node H O T R S"
			(named `(!! opsUse q1 (Lsyl skdObjSet ,(fst 'anl)) (Lsyl (bi2i (!! sktNodeAt d)) (iand (Lsyl anr anl) (!! xPut d (! xSetS q1)
				,(renamed `((d . (mEqTrd anr ,(at 2 1)))) (λ (lf rl eq) (rl '(and (skv_obj H O R (u8) S d) (mem_raw_loadRel d (mz) (u8) (pAdd (pMul (u100) T) R))) (fst (up 2)))))))))))
		(theorem F skd_slotAt ((H S P class) (w r set) (bound x set)) #"sx_ind (skd_slotsRule H S) (pr w r) /\ (pNat P /\ paLT P w) -> E. x skv_is S P x"
			(named (with-sets '((q1 (Lsyl abpD_natSet (Lsyl anl anr)))) (λ (d lf rl eq)
				(map-ex '(x) `(Lsyl (!! skd_slotSome x) (iand (Lsyl anl ,(up d)) ,(rl '(and (pNat q1) (paLT q1 w)) `(Lsyl anr ,(up d))))) `(mpbid (Lsyl sklPosC ,(at 2 1)) anr))))))
		(theorem F skd_slotIC ((H V class) (o set)) #"skt_is H o V /\ xSet V -> skd_slot H (yo_ofObj o) (skd_val V)"
			(named (with-sets '((q1 anr)) (λ (d lf rl eq) (lf '(skd_slot H (yo_ofObj o) (skd_val q1)) `(Lsyl skd_slotI ,(rl '(skt_is H o q1) `(Lsyl anl ,(up d)))))))))
		(theorem F skd_nodeOf ((H O T R S D class))
			#"(skv_obj H O R u8 S D /\ mem_raw_loadRel D mz u8 (pAdd (pMul u100 T) R)) /\ (pNat T /\ (pNat R /\ paLT R u100)) -> skt_node H O T R S" (named 'skdNodeOf1))
))
