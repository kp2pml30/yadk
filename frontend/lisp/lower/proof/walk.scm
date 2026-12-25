# A variable: the frames around it, 1 after the other, then its slot
(define-library (frontend lisp lower proof walk)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx source tac) tset)
		(only (frontend sx text terms) ex)
		(only (frontend sx baseline proof exec) BV64 ANY const-op)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(only (frontend lisp lower proof ops) at-all)
		(only (frontend lisp lower proof within) by-form step-of)
		(prefix (only (frontend lisp lower proof within) F) frontend/lisp/lower/proof/within:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/walk"))
		(import-unit F frontend/lisp/lower/proof/within:F)
		(define V 'xSetS)
		(define anyV (pS ANY V))

		# -- The variable in the environment of a program
		(define in-args #"E. a E. u (ll_drop G I (lm_pair (ll_args a) T) /\ ll_drop a J (lm_pair V u))")
		(define in-group #"E. r E. n E. b (ll_drop G I (lm_pair (ll_group r) T) /\ (pr J (pr n b) e. r /\ V = lm_clo n b r T))")
		(def F local lzInArgs ((G I J V T class) (dummy a u set)) wff in-args)
		(def F local lzInGroup ((G I J V T class) (dummy r n b set)) wff in-group)
		(theorem F lzInArgsE ((G I J V T class) (bound a u set)) (str "lzInArgs G I J V T -> " in-args) 'Lid)
		(theorem F lzInArgsI ((G I J V T class) (bound a u set)) (str in-args " -> lzInArgs G I J V T") 'Lid)
		(theorem F lzInGroupE ((G I J V T class) (bound r n b set)) (str "lzInGroup G I J V T -> " in-group) 'Lid)
		(theorem F lzInGroupI ((G I J V T class) (bound r n b set)) (str in-group " -> lzInGroup G I J V T") 'Lid)
		(theorem F lzLookE ((G I J V class) (bound t set)) #"ll_look G I J V -> E. t (lzInArgs G I J V t \/ lzInGroup G I J V t)" 'Lid)
		(theorem F lzLookI ((G I J V class) (bound t set)) #"E. t (lzInArgs G I J V t \/ lzInGroup G I J V t) -> ll_look G I J V" 'Lid)
		(theorem F lzEnvSame ((Y C H X A B class)) #"A = B -> (lz_env Y C H X A <-> lz_env Y C H X B)" (proof (by congr)))
		(theorem F lzRepInValue ((Y C H X P A B class)) #"A = B -> (lz_repIn Y C H X P A <-> lz_repIn Y C H X P B)" (proof (by congr)))
		(define args (tset '(2 (0 . a) . t)))
		(define group (tset '(2 (1 . r) . t)))
		(theorem F lzLookNow ((Y C H class) (x y j v set)) #"lz_env Y C H x y /\ ll_look y mz j v -> lz_repIn Y C H x (ms j) v"
			(let ((env (λ (set) `(mpbird (Lsyl lzEnvSame (Lsyl (ll_dropZeroAt ,V ,set) ,(fst 'anr))) ,(fst (up 3))))))
				(uses '(t1) '(Lsyl (!! lzLookE t1) anr)
					(split 'anr
						(uses '(a1 u1) '(Lsyl (!! lzInArgsE a1 u1) anr) `(Lsyl lz_argAt (iand ,(env args) ,(snd 'anr))))
						(uses '(r1 n1 b1) '(Lsyl (!! lzInGroupE r1 n1 b1) anr)
							`(mpbird (Lsyl lzRepInValue ,(snd (snd 'anr))) (Lsyl lz_memberAt (iand ,(env group) ,(fst (snd 'anr))))))))))
		(def F local lzOuter ((G I J V class) (dummy f g set)) wff #"E. f E. g (G = lm_pair f g /\ ll_look g I J V)")
		(theorem F lzOuterE ((G I J V class) (bound f g set)) #"lzOuter G I J V -> E. f E. g (G = lm_pair f g /\ ll_look g I J V)" 'Lid)
		(theorem F lzOuterI ((G I J V class) (bound f g set)) #"E. f E. g (G = lm_pair f g /\ ll_look g I J V) -> lzOuter G I J V" 'Lid)
		(theorem F lzLookOut ((y i j v set)) #"pNat i /\ ll_look y (ms i) j v -> lzOuter y i j v"
			(let ((rest (λ (set) `(Lsyl (!! ldrRestE f1 g1) (Lsyl (ldrRestOfAt ,V ,V ,set) (iand ,(fst (up 3)) ,(fst 'anr))))))
					(out (λ (case) `(Lsyl (!! lzOuterI f1 g1) ,(ex '(f1 g1) `(iand ,(fst 'anr) (Lsyl (!! lzLookI t1) ,(ex '(t1) case))))))))
				(uses '(t1) '(Lsyl (!! lzLookE t1) anr)
					(split 'anr
						(uses '(a1 u1) '(Lsyl (!! lzInArgsE a1 u1) anr)
							(uses '(f1 g1) (rest args) (out `(orld (Lsyl (!! lzInArgsI a1 u1) ,(ex '(a1 u1) `(iand ,(snd 'anr) ,(snd (at 2 1)))))))))
						(uses '(r1 n1 b1) '(Lsyl (!! lzInGroupE r1 n1 b1) anr)
							(uses '(f1 g1) (rest group) (out `(orrd (Lsyl (!! lzInGroupI r1 n1 b1) ,(ex '(r1 n1 b1) `(iand ,(snd 'anr) ,(snd (at 2 1)))))))))))))
		(define F (fold (over-classes '(Y C H)) F
			(list (list 'lzLookNow '(x y j v) "lz_env Y C H x y /\\ ll_look y mz j v -> lz_repIn Y C H x (ms j) v"))))
		(define F (fold (over-classes '()) F
			(list (list 'lzLookOut '(y i j v) "pNat i /\\ ll_look y (ms i) j v -> lzOuter y i j v"))))

		# -- The names
		(theorem F lzNamedKept ((Y C H D N G E class) (bound x t v set)) #"lz_named Y C H D N G /\ lz_keeps G E N -> lz_named Y C H D N E"
			`(Lsyl lzNamedI (iand (Lsyl lzNamedOnce anl) (iand ,(fst '(Lsyl lzNamedE anl))
				(!! iald x (!! iald t (!! iald v (exp ,(note `(Lsyl lz_namedAt (iand ,(fst (up 1)) anr))
					`(Lsyl (!! lzNameKept z) (iand (iand ,(snd (up 2)) ,(fst 'anr)) ,(snd 'anr))))))))))))
		(theorem F lzUnderNot ((N class) (x set)) #"pNat N /\ paLT x N -> ~ lz_free x = ms (lz_free N)"
			'(Lsyl lzFreeNot (iand (iand anl (Lsyl lzNextOk anl)) anr)))
		(define F (fold (over-classes '(N)) F (list (list 'lzUnderNot '(x) "pNat N /\\ paLT x N -> ~ lz_free x = ms (lz_free N)"))))

		(theorem F lzNextNot ((N class)) #"pNat N -> ~ lz_free N = ms (lz_free N)" (proof (by lia :cert (lt ()))))

		# -- The frames
		(define (finds-at h m z e d g o f v)
			(str "(lz_world U Y C L " h " " m " " z " /\\ (lz_named Y C " h " " d " N " e " /\\ (skv_is " e " u2 (pr yo_any " z ") /\\ lz_typed S " e " N))) /\\ "
				"((skv_is " e " O (pr yo_any " o ") /\\ ~ O = ms (lz_free N)) /\\ (lz_env Y C " h " " o " " f " /\\ ll_look " f " X W " v ")) -> "
				"skr_run I T P R " h " " m " " e " J (pr (ll_run (yb_set " d " N (pr ll_value " v ")) K) (pr " g " " g "))"))
		(define vars '(h m z e d g o f v))
		(def F lz_finds ((U I T P R Y C L N S O X W K J class) (dummy h m z e d g o f v set)) wff
			(str "A. h A. m A. z A. e A. d A. g A. o A. f A. v (" (finds-at "h" "m" "z" "e" "d" "g" "o" "f" "v") ")"))
		(theorem F lzFindsOf ((U I T P R Y C L N S O X W K J class) (bound h m z e d g o f v set))
			(str "lz_finds U I T P R Y C L N S O X W K J -> (" (finds-at "h" "m" "z" "e" "d" "g" "o" "f" "v") ")") (all-of vars 'Lid))
		(theorem F lzFindsC ((U I T P R Y C L N S O X W K J H M Z E D G A F Q class) (h m z e d g o f v set))
			(str "h = H /\\ (m = M /\\ (z = Z /\\ (e = E /\\ (d = D /\\ (g = G /\\ (o = A /\\ (f = F /\\ v = Q))))))) -> (("
				(finds-at "h" "m" "z" "e" "d" "g" "o" "f" "v") ") <-> (" (finds-at "H" "M" "Z" "E" "D" "G" "A" "F" "Q") "))") (proof (by congr)))
		(theorem F lzFindsAt ((U I T P R Y C L N S O X W K J H M Z E D G A F Q class) (hH #"xSet H") (hM #"xSet M") (hZ #"xSet Z") (hE #"xSet E")
				(hD #"xSet D") (hG #"xSet G") (hA #"xSet A") (hF #"xSet F") (hQ #"xSet Q"))
			(str "lz_finds U I T P R Y C L N S O X W K J -> (" (finds-at "H" "M" "Z" "E" "D" "G" "A" "F" "Q") ")")
			(wits '((h hH) (m hM) (z hZ) (e hE) (d hD) (g hG) (o hA) (f hF) (v hQ))
				`(mpbid ,(at-all 9 'lzFindsC 1 2 3 4 5 6 7 8 9) (Lsyl (!! lzFindsOf h m z e d g o f v) ,(up 9)))))

		(define next '(ax_mp ldrAddSet skvSucSet))
		(define VALUE (pS (num 3) (num 0)))
		(define (set-of env n v) `(ax_mp (iani ,env (iani ,n ,v)) skvSetSet))
		# PART D P is P of the base with D facts behind it
		(define (part d p) `(Lsyl ,p ,(up d)))
		(define world (pth 'anr 'anl 'anl))
		(define (is-new d) (part d (pth 'anr 'anr 'anl 'anr)))
		(define (kept d nat) (let ((nat (part d nat)))
			`(Lsyl lz_keepsSet (iand (iand ,nat (Lsyl lzFreeOk ,nat)) (Lsyl lz_keepsSet (iand (iand ,nat (Lsyl lzNextOk ,nat)) (La1i lz_keepsAll)))))))
		(define (rt d nat) (let ((nat (part d nat)))
			`(Lsyl skv_there (iand (Lsyl lzNotFree ,nat) (Lsyl skv_there (iand (Lsyl lzNotNext ,nat) ,(part d (pth 'anr 'anl 'anr 'anr 'anl))))))))
		(define (typed d) (part d (pth 'anr 'anl 'anr 'anr 'anr)))
		(define (env2 n) (set-of (set-of V next (pS BV64 n)) 'ldrAddSet anyV))
		(define here `(La1i (ax_mp (iani ldrAddSet ,anyV) skv_here)))
		# the slot at the number N of the name O, a set by hO, goes to the name after those of the dialect, with K facts behind the base.
		# NUMBER is the op that makes N, IN says that the slot has `a`, both 1 fact later; REST goes on 2 facts later
		(define (read-slot k n number in rest)
			(let ((read (pS (num 10) (num 6) 'hO next)))
				`(skr_sets
					(skr_let ,next ,(pS (num 0) (num 0) (num 64) n) ,(pS (num 5) 'ldrAddSet read 'hJ)
						(iand ,number (La1i (xPairNe ,BV64)))
						,(uses '(a) in
							`(skr_let ldrAddSet ,read hJ
								(iand
									(Lsyl (lz_opSlot hO ,next ,n)
										(iand (iand ,(at 2 1) (Lsyl ,(pth 'anl) (Lsyl lzWorldE ,(part (+ k 2) world))))
											(iand (iand (Lsyl skv_there (iand ,(is-new (+ k 2)) ,(part (+ k 2) (pth 'anr 'anr 'anl 'anl)))) (La1i (ax_mp (iani ,next ,(pS BV64 n)) skv_here)))
												,(fst 'anr))))
									(La1i (xPairNe ,ANY)))
								,rest))))))
		(define (all-in body) (foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,body) vars))

		(theorem F pub lz_findsHere ((U I T P R Y C L N S O W K J class) (hN #"xSet N") (hO #"xSet O") (hW #"xSet W") (hK #"xSet K") (hJ #"xSet J"))
			(flat #"(pNat N /\ yb_bits u40 (ms W)) /\ lz_runs U I T P R Y C L (ms N) (yb_set S N yo_any) K J ->
				lz_finds U I T P R Y C L N S O mz W K (yb_let (ms (lz_free N)) (yb_const u40 (ms W)) (yb_let (lz_free N) (yo_readSlot O (ms (lz_free N))) J))")
			(let ((nat (pth 'anl 'anl 'anl)) (slot '(ax_mp hW skvSucSet)))
				(all-in
					(read-slot 0 slot `(Lsyl (skv_opConst ,(num 64)) (iand anr ,(part 1 (pth 'anl 'anl 'anr)))) `(Lsyl (lzLookNowAt ,V ,V hW ,V) ,(part 1 (pth 'anr 'anr 'anr)))
						`(Lmpd
							(iand ,(part 2 world)
								(iand
									(Lsyl (lz_namedMore ,VALUE ,V)
										(iand (iand (iand ,(part 2 (pth 'anr 'anl 'anr 'anl)) ,(part 2 nat)) ,(kept 2 nat))
											(Lsyl lz_nameAny (iand ,here (orld (iand ,refl ,(snd 'anr)))))))
									(iand ,(rt 2 nat) (Lsyl (lz_typedMore ,ANY ,V) (iand (iand ,(part 2 nat) ,(kept 2 nat)) (iand ,(typed 2) ,here))))))
							(Lsyl (lzRunsAt ,V ,V ,V ,(env2 slot) ,(set-of V 'hN (pS VALUE V)) ,V) ,(part 2 (pth 'anl 'anr))))))))
		(theorem F pub lz_findsAround ((U I T P R Y C L N S O X W K J class)
				(hN #"xSet N") (hO #"xSet O") (hX #"xSet X") (hW #"xSet W") (hK #"xSet K") (hJ #"xSet J"))
			(flat #"(pNat N /\ pNat X) /\ lz_finds U I T P R Y C L N S (lz_free N) X W K J ->
				lz_finds U I T P R Y C L N S O (ms X) W K (yb_let (ms (lz_free N)) (yb_const u40 mz) (yb_let (lz_free N) (yo_readSlot O (ms (lz_free N))) J))")
			(let ((nat (pth 'anl 'anl 'anl)))
				(all-in
					(uses '(f1 g1) `(Lsyl (!! lzOuterE f1 g1) (Lsyl (lzLookOutAt ,V hX hW ,V) (iand ,(pth 'anl 'anl 'anr) ,(pth 'anr 'anr 'anr 'anr))))
						(read-slot 1 (num 0) (const-op 'anr 0)
							`(Lsyl lz_aroundAt (mpbid (Lsyl lzEnvSame ,(fst (at 2 1))) ,(part 2 (pth 'anr 'anr 'anr 'anl))))
							`(Lmpd
								(iand
									(iand ,(part 3 world)
										(iand (Lsyl (!! lzNamedKept x t v1) (iand ,(part 3 (pth 'anr 'anl 'anr 'anl)) ,(kept 3 nat))) (iand ,(rt 3 nat) (Lsyl lz_typedKeep (iand ,(kept 3 nat) ,(typed 3))))))
									(iand (iand ,here (Lsyl lzNextNot ,(part 3 nat))) (iand ,(snd 'anr) ,(snd (at 3 1)))))
								(Lsyl (lzFindsAt ,V ,V ,V ,(env2 (num 0)) ,V ,V ,V ,V ,V) ,(part 3 (pth 'anl 'anr)))))))))

		# -- The op
		(define F (fold (over-classes '(A O W)) F
			(list (list 'lz_varStep '(s e t d x g i k j) (step-of "yb_let x (ll_var g i k) j" "lz_varTo t d x g i k j")))))
		(theorem F lzVarToE ((T D N G I J K class) (bound y v set))
			#"lz_varTo T D N G I J K -> E. y E. v ((yb_at D G ll_env y /\ ll_look y I J v) /\ T = ll_run (yb_set D N (pr ll_value v)) K)" 'Lid)
		(theorem F pub lz_varRuns ((U I T A O W P R Y C L N S G X V K J class)
				(hN #"xSet N") (hG #"xSet G") (hX #"xSet X") (hV #"xSet V") (hK #"xSet K") (hJ #"xSet J"))
			(flat #"(lz_follows I T (ll_step A O W) /\ pNat N) /\ lz_finds U I T P R Y C L N S (lz_free G) X V K J ->
				lz_runs U I T P R Y C L N S (yb_let N (ll_var G X V) K) J")
			(let ((named (λ (d) (part d (pth 'anr 'anr 'anl)))) (nat (pth 'anl 'anl 'anr)))
				(by-form (pS (num 5) 'hN (pS (num 15) (num 1) 'hG 'hX 'hV) 'hK) (pth 'anl 'anl) `(lz_varStepAt ,V ,V ,V ,V hN hG hX hV hK)
					(uses '(y1 v1) `(Lsyl (!! lzVarToE y1 v1) ,(snd 'anr))
						(uses '(z1) `(Lsyl (!! lz_envAt z1 hG ,V) (iand ,(named 4) ,(fst (fst 'anr))))
							`(mpbird (Lsyl lzRunC (Lsyl lzMidC ,(snd (at 2 1))))
								(Lmpd
									(iand
										(iand ,(part 5 (pth 'anr 'anl)) (iand ,(named 5) ,(part 5 (pth 'anr 'anr 'anr))))
										(iand
											(iand ,(fst 'anr)
												(Lsyl (lzUnderNotAt hG) (iand ,(part 5 nat)
													(Lsyl anl (Lsyl (lz_namedAtAt hG ,(pS (num 4) (num 0)) ,V) (iand ,(named 5) ,(fst (fst (at 2 1)))))))))
											(iand ,(snd 'anr) ,(snd (fst (at 2 1))))))
									(Lsyl (lzFindsAt ,V ,V ,V ,V ,V ,V ,V ,V ,V) ,(part 5 (pth 'anl 'anr))))))))))
		))
