# New objects as the pass writes them, and what their values are
(define-library (frontend lisp lower proof cells)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) BV64 ANY)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(prefix (only (frontend lisp lower proof fills) F) frontend/lisp/lower/proof/fills:)
		(prefix (only (frontend lisp lower proof makes) F) frontend/lisp/lower/proof/makes:))
	(export F next tag-set set-code-set set-slot-set name-it-set)
	(begin
		(define F (unit "frontend/lisp/lower/proof/cells"))
		(import-unit F frontend/lisp/lower/proof/fills:F)
		(import-unit F frontend/lisp/lower/proof/makes:F)
		(define V 'xSetS)

		# -- The parts of a body, and that each is a set
		(def F lz_new ((N R L A class)) class
			(flat #"yb_let (lz_free N) (yb_const u40 R) (yb_let (ms (lz_free N)) (yb_const u40 u8)
				(yo_new (lz_free N) (ms (lz_free N)) L (lz_cutArgs A) u1 (sxd_from1 mz)))"))
		(def F lz_tag ((N W J class)) class
			(flat #"yb_let (lz_free N) (yb_const u40 mz) (yb_let (ms (lz_free N)) (yb_const u40 W)
				(yb_do (yo_writeOctets u8 u1 (lz_free N) (ms (lz_free N))) J))"))
		(def F lz_setCode ((N L J class)) class
			(flat #"yb_let (lz_free N) (yb_addr L) (yb_let (ms (lz_free N)) (yo_toAny (lz_free N))
				(yb_let (ms (ms (lz_free N))) (yb_const u40 mz) (yb_do (yo_writeSlot u1 (ms (ms (lz_free N))) (ms (lz_free N))) J)))"))
		(def F lz_setSlot ((F V Y J class)) class #"yb_let F (yb_const u40 V) (yb_do (yo_writeSlot u1 F Y) J)")
		(def F lz_nameIt ((N J class)) class #"yb_let (lz_free N) (yo_toAny u1) J")
		(define next '(ax_mp ldrAddSet skvSucSet))
		(define (number n) (pS (num 0) (num 0) (num 64) n))
		(define (write f y) (pS (num 10) (num 7) (num 1) f y))
		(define (tag-set w j)
			(pS (num 5) 'ldrAddSet (number (num 0)) (pS (num 5) next (number w) (pS (num 6) (pS (num 10) (num 9) (num 8) (num 1) 'ldrAddSet next) j))))
		(define (set-code-set l j)
			(let ((after `(ax_mp ,next skvSucSet)))
				(pS (num 5) 'ldrAddSet (pS (num 0) (num 1) l) (pS (num 5) next (pS (num 10) (num 0) 'ldrAddSet)
					(pS (num 5) after (number (num 0)) (pS (num 6) (write after next) j))))))
		(define (set-slot-set f v y j) (pS (num 5) f (number v) (pS (num 6) (write f y) j)))
		(define (name-it-set j) (pS (num 5) 'ldrAddSet (pS (num 10) (num 0) (num 1)) j))
		(def F lz_empty ((R class)) class #"seq_rep (yo_ofObj mz) R")

		# -- The cut and the word
		(define not-empty `(La1i (mt anr ,(ne 8 0))))
		(theorem F lzMakingNew ((H R G class) (o set)) #"yo_makes H R u8 o G /\ pNat R -> lz_making H G R (lz_empty R) (seq_rep mz u8) o"
			`(iand (Lsyl lz_newMade (iand anl ,not-empty)) (Lsyl skv_made (iand anl (iand ,not-empty (iand anr (La1i ,(bkM-nat 8))))))))
		(define object (pS ANY (pS (num 1) V)))
		(theorem F pub lz_newRun ((Q wff) (I T P X H M G N R L A S J V Z B class) (bound o i d f set) (hG #"xSet G") (hN #"xSet N") (hR #"xSet R")
				(hL #"xSet L") (hA #"xSet A") (hS #"xSet S") (hJ #"xSet J") (hV #"xSet V") (hZ #"xSet Z")
				(is #"Q -> (lz_typed S G N /\ skv_is G u2 (pr yo_any Z)) /\ ((pNat N /\ (pNat R /\ yb_bits u40 R)) /\ (pNat V /\ paLT V word_mod64))")
				(hand #"Q -> lz_handed A N /\ lz_pairs S")
				(at #"Q -> skv_is P L (pr (lz_cutTypes S) (lz_tag N V J)) /\ skv_is P u1 (pr (sxd_from1 mz) lzb_1)")
				(go #"Q /\ ((lz_making H i R (lz_empty R) d o /\ (mem_raw_loadRel d mz u8 V /\ bytes_seq d u8)) /\ ((skv_is f u1 (pr yo_any (yo_ofObj o)) /\ skv_is f u2 (pr yo_any Z)) /\ lz_keeps G f N)) -> skr_run I T P X i M f J B")
				(no #"Q -> skr_run I T P X H M (sxd_from1 mz) lzb_1 B"))
			#"Q -> skr_run I T P X H M G (lz_new N R L A) B"
			(let* ((nat-n (pth 'is 'anr 'anl 'anl)) (nat-r (pth 'is 'anr 'anl 'anr 'anl)) (new (λ path (apply pth (cons 'anr path))))
					(old (λ path (apply pth (append '(anl anr) path)))) (more (λ path (apply pth (cons 'anr path)))) (carries (more 'anr 'anr)))
				`(!! lz_cutRun o i1 e1 hG hR hL hA hS ,(tag-set 'hV 'hJ) hZ
					(iand ,(fst 'is) (iand ,nat-n ,(pth 'is 'anr 'anl 'anr 'anr))) hand at
					(!! lz_tagRun i d f ,V hN hV hJ
						(iand
							(iand ,(new 'anr 'anl 'anl) (Lsyl lzMakingNew (iand ,(new 'anl) (Lsyl ,nat-r anl))))
							(iand (Lsyl ,nat-n anl) (Lsyl ,(snd (snd 'is)) anl)))
						(Lsyl go (iand (Lsyl anl anl) (iand
							(iand ,(more 'anl 'anl) (iand ,(more 'anl 'anr) ,(more 'anr 'anl)))
							(iand
								(iand (Lsyl (lzCarriesOne ,object) (iand ,carries ,(old 'anr 'anl 'anl))) (Lsyl (lzCarriesTwo ,(pS ANY 'hZ)) (iand ,carries ,(old 'anr 'anl 'anr))))
								(Lsyl lzKeepsTrans (iand ,(old 'anr 'anr) (Lsyl lzCarriesKeeps ,carries))))))))
					no)))

		# -- The finished object
		(theorem F pub lz_wholeNew ((R D class)) #"pNat R /\ bytes_seq D u8 -> lz_whole R u8 (lz_empty R) D"
			(named `(Lsyl (!! lzWholeI p x) (iand
				(!! iald p (exp ,(put-as 'x (pS (num 1) (num 0)) `(mpbird (Lsyl lzIsW anr)
					(Lsyl skv_repSlot (iand (iand (Lsyl lzUnderNat (iand ,(fst (up 2)) (Lsyl lzUnderNext ,(at 2 1)))) ,(at 2 1)) (La1i ,(pS (num 1) (num 0)))))))))
				anr))))
		(theorem F lzWholeE ((R B S D class) (bound p x set)) #"lz_whole R B S D -> A. p (paLT p R -> E. x skv_is S p x) /\ bytes_seq D B" 'Lid)
		(theorem F lzIsBoth ((E K W class) (k w set)) #"k = K /\ w = W -> (skv_is E k w <-> skv_is E K W)" (proof (by congr)))
		(theorem F lzMoreSlots ((S V Z class) (p set) (bound x set)) #"~ p = V -> E. x skv_is S p x -> E. x skv_is (yb_set S V Z) p x" '(!! eximd x (exp skv_there)))
		(theorem F pub lz_wholeSet ((R B S D V Z class) (hV #"xSet V") (hZ #"xSet Z")) #"lz_whole R B S D -> lz_whole R B (yb_set S V Z) D"
			(named `(Lsyl (!! lzWholeI p x) (iand
				(!! iald p (exp (casesd
					(exp ,(put-as 'x 'hZ `(mpbird (Lsyl lzIsBoth (iand ,(at 2 1) anr)) (La1i (ax_mp (iani hV hZ) skv_here)))))
					(exp (Lmpd (Lmpd ,(at 2 1) (Lsyl (!! eal p) ,(fst `(Lsyl (!! lzWholeE p x) ,(up 2))))) (Lsyl (!! lzMoreSlots x) anr))))))
				,(snd '(!! lzWholeE p x))))))
		(theorem F pub lz_madeWorld ((U Y C L K H M Z R S D class) (o set))
			#"(lz_world U Y C L K M Z /\ lz_making K H R S D o) /\ lz_whole R u8 S D -> lz_world U Y C L H M Z /\ lz_grows K H"
			(note `(Lsyl lzGrowsNew ,(pth 'anl 'anr 'anl 'anl))
				`(iand
					(Lsyl lz_worldKeep (iand (iand ,(pth 'anl 'anl 'anl) anr) (Lsyl lz_newStore (iand
						(iand (Lsyl anl (Lsyl lzWorldE ,(pth 'anl 'anl 'anl))) ,(pth 'anl 'anl 'anr 'anl))
						(iand ,(pth 'anl 'anl 'anr 'anr) ,(pth 'anl 'anr))))))
					anr)))

		(theorem F lzNameGrows ((Y C H I G X T V class)) #"lz_grows H I -> lz_nameIs Y C H G X T V -> lz_nameIs Y C I G X T V"
			(named '(orim2d (!! eximd z (anim2d (orimd (anim2d lz_repKeep) (orimd (anim2d lz_envKeep) (anim2d lz_contKeep))))))))
		(theorem F lzEachGrows ((Y C H I D G class) (bound x t v set)) #"lz_grows H I /\ lzEach Y C H D G -> lzEach Y C I D G"
			'(!! iald x (!! iald t (!! iald v (syld (Lsyl (!! lzEachOf x t v) anr) (Lsyl lzNameGrows anl))))))
		(theorem F lzNamedGrows ((Y C H I D N G class)) #"lz_grows H I /\ lz_named Y C H D N G -> lz_named Y C I D N G"
			(named `(Lsyl lzNamedI (iand (Lsyl lzNamedOnce anr) (iand ,(fst '(Lsyl lzNamedE anr)) (Lsyl (!! lzEachGrows x t v) (iand anl ,(snd '(Lsyl lzNamedE anr)))))))))
		(define (is-any x) (str "(T = ll_value /\\ lz_rep Y C H " x " V \\/ (T = ll_env /\\ lz_env Y C H " x " V \\/ T = ll_cont /\\ lz_cont Y C H " x " V))"))
		(define (named-any x) (str "(skv_is G (lz_free N) (pr yo_any " x ") /\\ " (is-any x) ")"))
		(theorem F lzAnyClassC ((Y C H G N T V X class) (w set)) (str "w = X -> (" (named-any "w") " <-> " (named-any "X") ")") (proof (by congr)))
		(theorem F lzNameAnyIs ((Y C H G N T V X class) (hX #"xSet X")) (str (named-any "X") " -> lz_nameIs Y C H G N T V")
			`(orrd ,(put-as 'w 'hX '(mpbird (Lsyl lzAnyClassC anr) anl))))
		(theorem F pub lz_madeName ((Y C K H D N G E S T V Z X class) (hT #"xSet T") (hV #"xSet V") (hX #"xSet X"))
			(str "(((lz_named Y C K D N G /\\ lz_typed S G N) /\\ (pNat N /\\ lz_grows K H)) /\\ (lz_keeps G E N /\\ (skv_is E u2 (pr yo_any Z) /\\ skv_is E (lz_free N) (pr yo_any X)))) /\\ "
				(is-any "X") " -> lz_named Y C H (yb_set D N (pr T V)) (ms N) E /\\ (skv_is E u2 (pr yo_any Z) /\\ lz_typed (yb_set S N yo_any) E (ms N))")
			(let* ((g (λ path (apply pth (cons 'anl path)))) (nat (g 'anl 'anr 'anl)) (keeps (g 'anr 'anl)) (here (g 'anr 'anr 'anr)))
				`(iand
					(Lsyl (lz_namedMore hT hV) (iand (iand (iand (Lsyl lzNamedGrows (iand ,(g 'anl 'anr 'anr) ,(g 'anl 'anl 'anl))) ,nat) ,keeps)
						(Lsyl (lzNameAnyIs hX) (iand ,here anr))))
					(iand ,(g 'anr 'anr 'anl) (Lsyl (lz_typedMore ,ANY hX) (iand (iand ,nat ,keeps) (iand ,(g 'anl 'anl 'anr) ,here)))))))

		# -- The rows of the relation
		(define clo-text (flat #"(lz_takes H x n /\ (lz_slot H x mz c /\ lz_code C (lz_ofBody b) c)) /\ (ll_within r g h /\ (lz_slot H x u1 z /\ lz_env Y C H z h)) ->
			lz_rep Y C H x (lm_clo n b r g)"))
		(theorem F lzMadeRow ((Y C H class) (bound x v w z a c n b r g h i x1 y set)) clo-text
			(let ((g (λ path (apply pth (cons (up 3) path)))))
				`(Lmpd (La1i ,(pS (num 0) V (num 3) (pS V V) V V)) (Lmpd ,(pth 'anr 'anr 'anr) (!! sx_indI1c x1 y (exp (exp (!! iald i (exp
					(Lsyl (bi2i lzRowAt) (orld (orld (Lsyl (!! lzValueRow x v w z a c n b r g h) ,(ex '(x) (dis 4 5 (ex '(n b r g h z c)
						`(iand (iand ,(at 3 2) ,(g 'anl 'anl)) (iand ,(g 'anl 'anr) (iand ,(g 'anr 'anl)
							(iand ,(g 'anr 'anr 'anl) (Lsyl sktMem (iand ,(at 3 1) ,(at 3 3)))))))))))))))))))))))
		(theorem F lzMadeRowC ((Y C H X Q B R G E Z A class) (x n b r g h z c set))
			(str "x = X /\\ (n = Q /\\ (b = B /\\ (r = R /\\ (g = G /\\ (h = E /\\ (z = Z /\\ c = A)))))) -> ((" clo-text ") <-> ("
				(flat #"(lz_takes H X Q /\ (lz_slot H X mz A /\ lz_code C (lz_ofBody B) A)) /\ (ll_within R G E /\ (lz_slot H X u1 Z /\ lz_env Y C H Z E)) ->
					lz_rep Y C H X (lm_clo Q B R G)") "))")
			(proof (by congr)))
		(theorem F pub lz_closureIs ((Y C H X Q B R G E Z A class) (hX #"xSet X") (hQ #"xSet Q") (hB #"xSet B") (hR #"xSet R") (hG #"xSet G")
				(hE #"xSet E") (hZ #"xSet Z") (hA #"xSet A"))
			(flat #"(lz_takes H X Q /\ (lz_slot H X mz A /\ lz_code C (lz_ofBody B) A)) /\ (ll_within R G E /\ (lz_slot H X u1 Z /\ lz_env Y C H Z E)) ->
				lz_rep Y C H X (lm_clo Q B R G)")
			`(ax_mp tru
				,(wits '((x hX) (n hQ) (b hB) (r hR) (g hG) (h hE) (z hZ) (c hA))
					`(mpbid (Lsyl lzMadeRowC ,(foldr (λ (i p) (if p `(iand ,(at 8 i) ,p) (at 8 i))) #false (iota 1 1 9)))
						(La1i (!! lzMadeRow x v w z a c n b r g h i x1 y))))))

		# -- Without memory
		(def F lz_stopsAll ((U I T P Y C L M class) (dummy s set)) wff #"A. s (lz_mayStop M s -> lz_stops U I T P Y C L s)")
		))
