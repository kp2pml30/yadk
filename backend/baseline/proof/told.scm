# What `known!` makes of a state: `assign` for a name of a higher rank costs 1 change, and all else that is known stays
(define-library (backend baseline proof told)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof relate) core-of)
		(backend baseline proof regions)
		(prefix (only (backend baseline proof known) F) backend/baseline/proof/known:))
	(export F wide stays before-the-branches)
	(begin
		(define F (unit "backend/baseline/proof/told"))
		(import-unit F backend/baseline/proof/known:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (n k) `(La1i ,(bkM-nat k)))
		(define places (number-text (field "places")))
		(define names (number-text (offset "blc_names")))

		# --Where `assign` may write
		(define wide '(("head-frame" "assign-frame") ("change" "changes-end") ("places" "arena") (C O)))
		(define tables '(("stop" "next") ("rank" "lowest") ("final" "top") ("blocks" "block-count") ("shift" "stage") ("bias" "held") ("order" "head") ("rows" "head-frame") ("numbers" "types")))
		(define idle '(("held" "order") ("head" "spare")))
		(define order "bls_order A B C O S")
		(define step "blm_same (bll_wide A C O) M N")
		(define core "bls_core J V M A B C O S G I Q H U D E X Ls T")
		(define (word-at name) (let ((c (field name))) (list (list c (+ c 8)))))
		# the word NAME of the struct stays: P is the order, STEP the change, IS the word before, which has the set SET
		(define (stays p step name set is)
			`(Lmpd ,is (Lsyl (blm_sameLoad blm_addSet ,set) (iand ,step (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA ,p) ,(n (field name)))) ,(region-far-word p name (region-far p wide (word-at name)) (word-at name)))))))

		(theorem F blr_marksUpTo ((A B C O S U T class)) (str "(" order #" /\ (pNat U /\ (~ paLT U C /\ ~ paLT O U))) /\ blk_isName T -> blm_less (bll_marks A C U T) (bll_marks A C O T)")
			(let ((from '(Lsyl bls_natC anll)) (named-in '(iand anll anr)) (log '("change" "changes-end")))
				`(Lsyl blm_lessAnd (iand (Lsyl bll_framesMarks ,named-in) (Lsyl blm_lessAnd (iand (Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underLeft ,(region-under 'anll log (list log)))))
					(Lsyl blm_lessAnd (iand (Lsyl bll_placeMarks ,named-in) (Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underRight (Lsyl blm_underEnds
						(iand (iand (iand ,from ,(on 'anl 'anr 'anl)) (iand ,from (Lsyl bls_natO anll))) (iand (Lsyl ordIrrefl ,from) ,(on 'anl 'anr 'anr 'anr))))))))))))))))
		(define arena-end (number-text (at-end "arena")))
		(theorem F blr_upB ((A B C O S K class))
			(str #"(((pNat A /\ pNat B) /\ (pNat C /\ (pNat O /\ pNat S))) /\ ((~ paLT B (pAdd A " arena-end #") /\ ~ paLT C B) /\ (~ paLT O C /\ (~ paLT (pAdd A S) O /\ ~ paLT u800000000000 (pAdd A S))))) /\ "
				#"(pNat K /\ ~ paLT " arena-end " K) -> ~ paLT B (pAdd A K)")
			(proof (by lia :cert ((5 1) (0 1)))))
		# a span of the arena is in `blr_inner`, from the order P
		(define (before-the-branches p s)
			(let ((stop (field "stop")) (all (offset "blc_size_arena")) (at-a (λ (k) `(Lsyl blr_fieldNat (iand (Lsyl bls_natA ,p) ,(n k))))) (a (at-end (car s))) (e (at-end (cadr s))))
				`(Lsyl blm_lessSpan (Lsyl blm_underLeft (Lsyl blm_underEnds (iand (iand (iand ,(at-a a) ,(at-a e)) (iand ,(at-a stop) (Lsyl bls_natB ,p)))
					(iand (Lsyl blm_addLe (iand (iand (iand (Lsyl bls_natA ,p) ,(n stop)) ,(n a)) (La1i ,(le stop a)))) (Lsyl blr_upB (iand ,p (La1i (iani ,(bkM-nat e) ,(le e all))))))))))))
		(theorem F blr_wideInner ((A B C O S Z class)) (str order #" /\ blr_between B C Z -> blm_less (bll_wide A C O) (blr_inner A B S Z)")
			(let ((span (λ (s) (before-the-branches 'anl s))))
				`(Lsyl blm_lessAnd (iand ,(span (car wide)) (Lsyl blm_lessAnd (iand ,(span (cadr wide)) (Lsyl blm_lessAnd (iand ,(span (caddr wide))
					(Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underEnds
						(iand (iand (iand (Lsyl bls_natC anl) (Lsyl bls_natO anl)) (iand anrl (Lsyl bls_natEnd anl))) (iand (Lsyl anr anrr) (Lsyl bls_upOut anl))))))))))))))
		(theorem F blr_wideBehind ((A B C O S class)) (str order " -> blm_less (bll_wide A C O) (blr_behind A S)") (region-less 'Lid wide '(("blocks" "args") ("places" End))))

		# --`assign` for the name T, whatever the end of the log is
		(define run "(sxd_from1 (cgr_w A mz))")
		(define told-in (str #"((blm_same (bll_marks A C O T) M m /\ (bla_words m (blk_name A T) Kx Vx /\ bll_others M m A T)) /\ bll_within Wo m A B C O Zo Fo Rl) -> blp_leads P L R W m " run " b N"))
		(define tells "blr_tells P L R W M A B C O T Kx Vx Wo Zo Fo Rl N b")
		(def F local blr_tells ((P L R W M A B C O T Kx Vx Wo Zo Fo Rl N class) (b set) (dummy m set)) wff (str "A. m (" told-in ")"))
		(theorem F blr_tellsAll ((P L R W M A B C O T Kx Vx Wo Zo Fo Rl N class) (b set) (bound m set)) (str tells " -> A. m (" told-in ")") 'Lid)
		(theorem F blr_tell ((P L R W M A B C O S T Kx Vx Xo Yo Wo Zo Fo Rl N class) (b set) (bound m m2 k i g j f t set)
				(hM "xSet M") (hA "xSet A") (hB "xSet B") (hT "xSet T") (hK "xSet Kx") (hV "xSet Vx") (hU "xSet Xo") (hY "xSet Yo") (hZ "xSet Zo") (hW "xSet W"))
			(str #"((blm_ready P L M A N /\ " tells #") /\ (((" order #" /\ (blm_area M A S /\ mem_raw_loadRel M (pAdd A blf_opens) u8 B)) /\ mem_raw_loadRel M (pAdd A blf_assign_frame) u8 W) /\ "
				#"(bll_within Wo M A B C O Zo Fo (ms Rl) /\ pNat Rl))) /\ ((blk_isName T /\ (yb_bits u40 Kx /\ yb_bits u40 Vx)) /\ bla_words M (blk_name A T) Xo Yo) -> "
				"blp_ok P L R bln_assign M (sxd_from1 (cgr_w A (cgr_w (blk_name A T) (cgr_w Kx (cgr_w Vx mz))))) b (pAdd (Tb1 (Tb1 u8)) N)")
			(let* ((up1 (λ (p) `(Lsyl ,p anl))) (state (on 'anl 'anl 'anr 'anl)) (full (pth state 'anl 'anl)) (upto `(iand ,full ,(on 'anr 'anl 'anr))) (order `(Lsyl bll_orderTo ,upto)) (name (on 'anl 'anr 'anl))
					(same-new `(Lsyl blm_sameLess (iand (Lsyl blr_marksUpTo (iand ,(up1 upto) ,(up1 (fst name)))) ,(on 'anr 'anl 'anl)))))
				`(Lmpd (Lsyl (!! bll_withinIs f t) ,(on 'anl 'anr 'anr 'anl)) (!! opsElim f (!! opsElim t (exp (Lsyl (!! bll_assign m m2 k i g j hM hA hB hT hK hV hU hY hZ hW)
					(iand (iand ,(on 'anl 'anl 'anl 'anl) (!! iald m (exp (Lmpd
							(iand (iand ,same-new ,(on 'anr 'anl 'anr)) (Lsyl (!! bll_withinSet f t) (iand ,(up1 (on 'anr 'anl)) ,(on 'anr 'anr))))
							(Lsyl (!! eal m) (Lsyl (!! blr_tellsAll m) ,(on 'anl 'anl 'anl 'anl 'anr)))))))
						(iand (iand (iand ,order ,(up1 (pth (on 'anl 'anr 'anl) 'anl 'anr))) ,name) (iand (iand ,(on 'anr 'anr) (iand ,(on 'anl 'anr 'anr) ,(on 'anl 'anl 'anr 'anr 'anr))) ,(pth state 'anr)))))))))))

		# --What the sink holds stays, but for the names
		(theorem F blr_toldSet ((J M N A B C O S class)) (str "(" order #" /\ " step #") /\ bls_set J M A -> bls_set J N A")
			(named `(!! iald b (!! iald x (exp (syld (Lmpd anr (Lsyl (!! eal x) (Lsyl (!! eal b) anlr)))
				(Lsyl (blm_sameLoad xSetS xSetS) (iand ,(on 'anl 'anl 'anr) (iand anrl (Lsyl blm_farClear (iand ,(region-far (on 'anl 'anl 'anl) wide tables) anr)))))))))))
		(theorem F blr_notUnderO ((O J class)) "pNat O /\\ pNat J -> ~ paLT (pAdd O J) O" (proof (by lia)))
		(theorem F blr_toldAfter ((A B C O S I Q class)) (str order #" /\ (pNat I /\ bls_room A O S I Q) -> blo_after O I (bll_wide A C O)")
			(let* ((order (on 'anl 'anl)) (o `(Lsyl bls_natO ,order)) (oj `(sylc pAddNat ,o anrl)) (room (on 'anl 'anr 'anr)))
				(named `(!! iald j (exp (Lsyl blr_farFree (iand ,(region-far order wide '((O End))) (iand ,oj (Lsyl blm_underEnds (iand
					(iand (iand ,oj (sylc pAddNat ,oj ,(n 1))) (iand ,o (Lsyl bls_natEnd ,order)))
					(iand (Lsyl blr_notUnderO (iand ,o anrl))
						(Lsyl blr_octetTo (iand (iand (iand (Lsyl bls_natA ,order) (Lsyl bls_natS ,order)) (iand ,o ,(on 'anl 'anr 'anl))) (iand (iand ,(fst room) anrl) (iand ,(snd room) anrr)))))))))))))))
		(theorem F blr_toldCore ((J V M N A B C O S G I Q H U D E X Ls T class) (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G"))
			(str core #" /\ (" step #" /\ bls_places N A G U D) -> bls_core J V N A B C O S G I Q H U D E X Ls T")
			(let* ((c (λ (k) (core-of 'anl k))) (p (c 'order)) (kept (λ (name set k) (stays p 'anrl name set (c k)))))
				`(iand
					(iand (iand ,p (iand (Lsyl (blk_sameArea hA) (iand anrl ,(c 'area))) (Lsyl blr_toldSet (iand (iand ,p anrl) ,(c 'set)))))
						(iand ,(c 'gen-below) (iand (iand ,(kept "gen" 'hG 'gen) (iand ,(kept "opens" 'hB 'opens) ,(kept "opens-end" 'hC 'opens-end)))
							(iand ,(kept "changes-end" 'hO 'changes-end) (iand ,(kept "out" 'hO 'out) ,(kept "out-end" 'blm_addSet 'out-end))))))
					(iand (iand (iand (iand (Lsyl blo_keep (iand (iand ,(pth (c 'to) 'anl 'anl) anrl) (iand ,(c 'nat-o) (Lsyl blr_toldAfter (iand ,p (iand ,(c 'nat-i) ,(c 'room)))))))
								,(pth (c 'to) 'anl 'anr)) ,(pth (c 'to) 'anr)) ,(kept "pos" 'blm_addSet 'pos))
						(iand ,(c 'room) (iand ,(c 'places-type) anrr))))))
		(theorem F blr_toldMore ((A B C O S W M N Z F Rg R Qu Hw class))
			(str "((" order #" /\ " step #") /\ bls_more W M A B C O Z F R Qu Hw) /\ bll_within W N A B C O Z F Rg -> bls_more W N A B C O Z F Rg Qu Hw")
			(let ((far `(iand ,(on 'anl 'anl 'anl) (iand ,(region-far (on 'anl 'anl 'anl) wide idle) ,(on 'anl 'anl 'anr)))))
				`(iand (iand (Lsyl bls_queueKeep (iand ,far ,(on 'anl 'anr 'anl 'anl))) (Lsyl bls_waitsKeep (iand ,far ,(on 'anl 'anr 'anl 'anr)))) anr)))

		# --The other names: those of the sink, and those of the higher ranks
		(define T "(pAdd blc_names X)")
		(theorem F blr_sinkOther ((X K class)) (str "pNat X /\\ (pNat K /\\ paLT K " names ") -> ~ pAdd " names " X = K") (proof (by lia :cert (gt ((0 1))))))
		(theorem F blr_isTable ((X class)) (str "pNat X /\\ paLT X " names " -> pNat (pAdd " names " X) /\\ paLT (pAdd " names " X) " (number-text (* 2 (offset "blc_names")))) (proof (by lia :cert (#false ((0 1))))))
		(theorem F blr_sameLater ((X K class)) (str "(pNat X /\\ pNat K) /\\ pAdd " names " X = pAdd " names " K -> X = K") (proof (by lia :cert ((0 1)))))
		(define others (str "((pNat A /\\ blr_isKnown X) /\\ bll_others M N A " T ")"))
		(theorem F blr_toldPlaces ((M N A X G U D class)) (str others #" /\ bls_places M A G U D -> bls_places N A G U D")
			(let ((x (on 'anl 'anl 'anl 'anr 'anl)) (own (on 'anr 'anr)))
				(named `(!! iald n (exp (Lmpd (Lmpd anr (Lsyl (!! eal n) anlr)) (!! eximd x (!! eximd v (!! eximd w (anim1d (Lsyl (bll_othersAt sxd_natvSet xSetS xSetS) (iand ,(on 'anl 'anl 'anr)
					(iand (Lsyl bls_isOwn ,own) (Lsyl bls_nameNe (iand (iand ,(on 'anl 'anl 'anl 'anl) (iand (sylc pAddNat ,(n (offset "blc_names")) ,x) ,(fst own))) (Lsyl blr_sinkOther (iand ,x ,own)))))))))))))))))
		(theorem F blr_toldKnown ((M N A X S L class) (x z set)) (str others #" /\ (blr_isKnown x /\ ~ x = X) -> blr_knownAt M A S L x z -> blr_knownAt N A S L x z")
			(let ((x1 (on 'anl 'anl 'anr 'anl)) (x2 (on 'anr 'anl 'anl)) (c (n (offset "blc_names"))))
				(named `(!! eximd r (!! eximd g (!! eximd v (anim1d (anim1d (Lsyl (bll_othersAt blm_addSet blm_addSet xSetS) (iand anlr
					(iand (Lsyl blr_isTable anrl) (Lsyl bls_nameNe (iand (iand ,(on 'anl 'anl 'anl) (iand (sylc pAddNat ,c ,x1) (sylc pAddNat ,c ,x2)))
						(mtd (Lsyl anr anr) (exp (opsSym (Lsyl blr_sameLater (iand (Lsyl (iand ,x1 ,x2) anl) anr))))))))))))))))))

		# --The state
		(define (all m r) (str "blr_all J V Vf " m " A B C O S G I Q H Sr D W Z F " r " Hw Ls Ad Nb K"))
		(theorem F blr_toldAll ((J V Vf M N A B C O S G I Q H Sr D W Z F Rg Rn Hw Ls Ad Nb K X class) (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G"))
			(str "(" (all "M" "Rg") #" /\ (" step #" /\ (blr_isKnown X /\ bll_others M N A " T #"))) /\ bll_within W N A B C O Z F Rn -> " (all "N" "Rn"))
			(let* ((state (on 'anl 'anl 'anl)) (rest (on 'anl 'anl 'anr)) (core (pth state 'anl 'anl)) (order (core-of core 'order)) (same-in (on 'anl 'anr 'anl)) (blocks (pth rest 'anr 'anl)))
				`(iand
					(iand (iand
							(Lsyl (blr_toldCore hA hB hC hO hG) (iand ,core (iand ,same-in (Lsyl blr_toldPlaces (iand (iand (iand (Lsyl bls_natA ,order) ,(on 'anl 'anr 'anr 'anl)) ,(on 'anl 'anr 'anr 'anr)) ,(core-of core 'places))))))
							(Lsyl blr_toldMore (iand (iand (iand ,order ,same-in) ,(pth state 'anl 'anr)) anr)))
						,(pth state 'anr))
					(iand ,(fst rest) (iand ,blocks
						(Lmpd ,(pth rest 'anr 'anr) (Lsyl blt_tableStays (iand (iand ,order (iand ,(region-far order wide '(("arena" B))) ,same-in)) ,blocks))))))))

		# --What is known, with `V` for the name X
		(theorem F blr_edge ((a b set) (R class)) "iterEdge a b R <-> pr a b e. R" '(!! exeqi p @ aneq1i xOp))
		(theorem F blr_putInC ((G A V I X class) (i x set)) #"i = I /\ x = X -> ((i = A /\ x = V \/ ~ i = A /\ pr i x e. G -> pr i x e. yb_set G A V) <-> (I = A /\ X = V \/ ~ I = A /\ pr I X e. G -> pr I X e. yb_set G A V))" (proof (by congr)))
		(theorem F blr_putIn ((G A V I X class) (bound i x set) (hi "xSet I") (hx "xSet X")) #"I = A /\ X = V \/ ~ I = A /\ pr I X e. G -> pr I X e. yb_set G A V"
			`(ax_mp tru (!! opsUse i (La1i hi) (!! opsUse x (La1i hx) (mpbid (Lsyl blr_putInC (iand ,(at 2 1) ,(at 2 2))) (La1i (Lsyl (bi1i blr_edge) (Lsyl (bi2i abp_updAt)
				(Lmpd Lid (orimd (exp anr) (exp (iand (Lsyl anl anr) (Lsyl (bi2i blr_edge) (Lsyl anr anr))))))))))))))
		(theorem F blr_putOut ((G A V class) (i x set)) #"pr i x e. yb_set G A V -> i = A /\ x = V \/ ~ i = A /\ pr i x e. G"
			`(Lmpd (Lsyl (bi1i abp_updAt) (bi2i blr_edge)) (orimd (exp anr) (exp (iand (Lsyl anl anr) (Lsyl (bi1i blr_edge) (Lsyl anr anr)))))))
		(define (put-out i) (str "pr " i " x e. yb_set G A V -> " i #" = A /\ x = V \/ ~ " i #" = A /\ pr " i " x e. G"))
		(theorem F blr_putOutC ((G A V I class) (i x set)) (str "i = I -> ((" (put-out "i") ") <-> (" (put-out "I") "))") (proof (by congr)))
		(theorem F blr_putOutOf ((G A V I class) (x set) (bound i set) (hI "xSet I")) (put-out "I")
			`(ax_mp tru (!! opsUse i (La1i hI) (mpbid (Lsyl blr_putOutC anr) (La1i blr_putOut)))))
		(theorem F blr_putSingle ((Y X V class)) "blr_single Y -> blr_single (yb_set Y X V)"
			(let* ((is-new (on 'anl 'anr)) (absurd-of (λ (no yes) `(exp (sylc absurd ,no ,yes)))))
				(named `(!! iald x (!! iald z (!! iald w (exp (Lmpd (Lsyl blr_putOut anrl) (eord
					(exp (Lmpd (Lsyl blr_putOut ,(on 'anl 'anr 'anr)) (eord (exp (mEqTrd ,(on 'anl 'anr 'anr) (opsSym (Lsyl anr anr)))) (exp (sylc absurd (Lsyl anl anr) ,(on 'anl 'anr 'anl))))))
					(exp (Lmpd (Lsyl blr_putOut ,(on 'anl 'anr 'anr)) (eord (exp (sylc absurd ,(on 'anl 'anr 'anl) (Lsyl anl anr)))
						(exp (Lmpd (iand ,(on 'anl 'anr 'anr) (Lsyl anr anr)) (Lsyl (!! eal w) (Lsyl (!! eal z) (Lsyl (!! eal x) (Lsyl (!! blr_singleAll x z w) ,(on 'anl 'anl 'anl)))))))))))))))))))
		(def F local blr_knows1 ((M A S L Y class) (x set) (dummy z set)) wff #"E. z (blr_knownAt M A S L x z /\ pr x z e. Y)")
		(theorem F blr_knows1Of ((M A S L Y class) (x set) (bound z set)) #"E. z (blr_knownAt M A S L x z /\ pr x z e. Y) -> blr_knows1 M A S L Y x" 'Lid)
		(theorem F blr_knows1In ((M A S L Y class) (x set) (bound z set)) #"blr_knownAt M A S L x z /\ pr x z e. Y -> blr_knows1 M A S L Y x" (named (ex '(z) 'Lid)))
		(define knowing (str "(" others #" /\ blr_knownAt N A S L X V)"))
		(theorem F blr_knowsPut1 ((M N A S L X V Y class) (bound x set) (hV "xSet V")) (str "(" knowing #" /\ blr_knows M A S L Y) /\ blr_isKnown x -> blr_knows1 N A S L (yb_set Y X V) x")
			(named `(Lmpd (La1i em) (eord
				(exp (!! opsUse z (La1i hV) (Lsyl (!! blr_knows1In z) (iand (mpbird ,(congr 'congr_blr_knownAt same same same same 'anlr 'anr) ,(on 'anl 'anl 'anl 'anl 'anr))
					(Lsyl (!! blr_putIn i j xSetS xSetS) (orld (iand anlr anr)))))))
				(exp (Lsyl (!! blr_knows1Of z) (Lmpd (Lmpd anlr (Lsyl (!! eal x) (Lsyl (!! blr_knowsAll x z) ,(on 'anl 'anl 'anr)))) (!! eximd z (animd
					(Lsyl blr_toldKnown (iand ,(on 'anl 'anl 'anl 'anl) (iand anlr anr)))
					(exp (Lsyl (!! blr_putIn i j xSetS xSetS) (orrd (iand anlr anr)))))))))))))
		(theorem F blr_knowsPut ((M N A S L X V Y class) (hV "xSet V")) (str knowing #" /\ blr_knows M A S L Y -> blr_knows N A S L (yb_set Y X V)")
			(named '(!! iald x (exp (blr_knowsPut1 hV)))))
		(theorem F blr_notNames ((X class)) "blr_isKnown X -> ~ blc_names = X" `(mtd (Lsyl ordIrrefl anl) (exp (mpbird ,(congr 'congr_paLT same '(opsSym anr)) (Lsyl anr anl)))))
		(theorem F blr_countNatPut ((Y X V class)) #"blr_isKnown X /\ blr_countNat Y -> blr_countNat (yb_set Y X V)"
			(named `(!! iald c (exp (Lmpd (Lsyl (blr_putOutOf ,(num (offset "blc_names"))) anr) (eord
				(exp (sylc absurd (Lsyl blr_notNames ,(on 'anl 'anl 'anl)) (Lsyl anl anr)))
				(exp (Lmpd (Lsyl anr anr) (Lsyl (!! eal c) (Lsyl (!! blr_countNatAll c) ,(on 'anl 'anl 'anr)))))))))))
		(theorem F blr_roomPut ((M A Y X V class)) #"blr_isKnown X /\ blr_room M A Y -> blr_room M A (yb_set Y X V)"
			(named `(Lmpd (Lsyl (!! blr_roomOut t) anr) (!! opsElim t (exp (Lsyl (!! blr_roomOf t) (iand anrl (Lsyl blr_countNatPut (iand anll anrr)))))))))
	))
