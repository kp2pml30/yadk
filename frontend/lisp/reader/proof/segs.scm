# The nodes of a list that is not complete, and how the rest of the list completes it
(define-library (frontend lisp reader proof segs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp source once) grows)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push intro) close-0 close-1)
		(prefix (only (frontend lisp reader proof stays) F) frontend/lisp/reader/proof/stays:)
		(prefix (only (frontend lisp reader proof classes) F) frontend/lisp/reader/proof/classes:)
		(prefix (only (frontend lisp reader proof onto) F) frontend/lisp/reader/proof/onto:)
		(prefix (only (frontend lisp push args) F) frontend/lisp/push/args:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/segs"))
		(import-unit F frontend/lisp/reader/proof/stays:F)
		(import-unit F frontend/lisp/reader/proof/classes:F)
		(import-unit F frontend/lisp/reader/proof/onto:F)
		(import-unit F frontend/lisp/push/args:F)

		# -- The rule
		(def F lrn_run ((V R S C A class)) class #"pr V (pr R (pr S (pr C A)))")
		(def F lrn_segEdge ((M B Q class) (i y set) (dummy v r s c l a b d set)) wff
			(flat #"E. v E. s E. c (((pNat s /\ pNat c) /\ ~ paLT c s) /\ y = lrn_run v v s c lm_nil) \/
				E. v E. r E. s E. c E. l E. a E. b E. d (((lrn_is M B Q a b d /\ (pNat c /\ ~ paLT c b)) /\
					(lrn_slot M B a u2 r /\ lrn_run v (lrn_at B a) s a l e. i)) /\ y = lrn_run v r s c (lm_pair d l))"))
		(def F lrn_segRule ((M B Q class) (dummy i y set)) class #"relationClass i y (lrn_segEdge M B Q i y)")
		(def F lrn_seg ((M B Q V R S C A class)) wff #"sx_ind (lrn_segRule M B Q) (lrn_run V R S C A)")
		(theorem F lrnSegEdgeC ((M B Q class) (i y j x set)) #"i = j /\ y = x -> (lrn_segEdge M B Q i y <-> lrn_segEdge M B Q j x)" (proof (by congr)))
		(theorem F lrnSegAt ((M B Q class) (i y set)) #"iterEdge i y (lrn_segRule M B Q) <-> lrn_segEdge M B Q i y"
			`(!! relationAt i1 y1 @ exp @ Lsyl lrnSegEdgeC (iand ,(eqs 'anl) ,(eqs 'anr))))
		(theorem F lrnIsC ((M B Q X E D Y F C class)) #"X = Y /\ (E = F /\ D = C) -> (lrn_is M B Q X E D <-> lrn_is M B Q Y F C)" (proof (by congr)))
		(theorem F lrnSegC ((M B Q V R S C A W T U D E class))
			#"V = W /\ (R = T /\ (S = U /\ (C = D /\ A = E))) -> (lrn_seg M B Q V R S C A <-> lrn_seg M B Q W T U D E)" (proof (by congr)))
		(define parts '(lrn_slot lrn_is lrn_list lrn_kept lrn_less))
		(define same '(same lrnSlotC lrnAtC lrnIsC lrnListC lrnSegC))
		(define (decided . more) `(:steps (by decide ,@parts ,@more ,same)))
		(define refl4 `(iand ,refl (iand ,refl ,refl)))
		(theorem F lrnSegGrows((M B Q class) (r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lrn_segEdge M B Q r y -> lrn_segEdge M B Q s y" (decided))
		(theorem F lrnSegMono ((M B Q class)) #"sx_mono (lrn_segRule M B Q)" (grows 'lrnSegAt 'lrnSegGrows))
		(theorem F lrnSegNoneStep ((M B Q class) (v s c y i set)) #"((pNat s /\ pNat c) /\ ~ paLT c s) /\ y = lrn_run v v s c lm_nil -> lrn_segEdge M B Q i y" (decided))
		(theorem F pub lrn_segNone ((M B Q class) (v s c set)) #"(pNat s /\ pNat c) /\ ~ paLT c s -> lrn_seg M B Q v v s c lm_nil"
			(close-0 'lrnSegAt 'lrnSegNoneStep '(v v s c 0 . 0)))
		(define more-facts #"(lrn_is M B Q a b d /\ (pNat c /\ ~ paLT c b)) /\ lrn_slot M B a u2 r")
		(define before #"lrn_run v (lrn_at B a) s a l")
		(theorem F lrnSegMoreStep ((M B Q class) (v r s c l a b d u z y i set))
			(str "(((((" more-facts #") /\ u = " before #") /\ z = " before #") /\ y = lrn_run v r s c (lm_pair d l)) /\ u es. i) /\ z es. i -> lrn_segEdge M B Q i y") (decided))
		(theorem F pub lrn_segMore ((M B Q class) (v r s c l a b d set)) (str "(" more-facts #") /\ lrn_seg M B Q v (lrn_at B a) s a l -> lrn_seg M B Q v r s c (lm_pair d l)")
			(close-1 'lrnSegAt 'lrnSegMoreStep '(v r s c 2 d . l) 'anl 'anr))

		# -- A list may begin before its first node
		(define hyp #"(A. u (u es. i -> u ec. sxuOf (lrn_rule M B Q)) /\ lrnStep M B Q i z) /\ z = ")
		(theorem F lrnLater ((S T A class)) #"((pNat S /\ pNat T) /\ pNat A) /\ (~ paLT S T /\ ~ paLT A S) -> ~ paLT A T" (proof (by lia :cert ((0 1) (1 1)))))
		(def F local lrnEarlier ((T S class)) wff #"pNat T /\ ~ paLT S T")
		(theorem F lrnEarlierC ((T S A B class)) #"T = A /\ S = B -> (lrnEarlier T S <-> lrnEarlier A B)" (proof (by congr)))
		(define (later s a) `(Lsyl lrnLater (iand (iand (iand ,s (Lsyl anl anl)) ,(fst a)) (iand (Lsyl anr anl) ,(snd a)))))
		(theorem F lrnFromNone ((M B Q class) (t s e set)) #"lrnEarlier t s /\ ((pNat s /\ pNat e) /\ ~ paLT e s) -> lrn_list M B Q (Tb1 u1) mz t e lm_nil"
			`(Lsyl lrn_none (iand (iand (Lsyl anl anl) ,(snd (fst 'anr))) ,(later (fst (fst 'anr)) `(iand ,(snd (fst 'anr)) ,(snd 'anr))))))
		(theorem F lrnFromMore ((M B Q class) (t w s e p r a b c d set))
			#"lrnEarlier t s /\ (((p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\ lrn_slot M B a u2 r) /\ (lrn_is M B Q a b c /\ lrn_list M B Q w r b e d)) -> lrn_list M B Q w p t e (lm_pair c d)"
			(let ((at-a (snd (fst (fst 'anr)))) (nat-a '(Lsyl anl (Lsyl anl (Lsyl lrn_isEnds (Lsyl anl (Lsyl anr anr)))))))
				`(Lsyl lrn_more (iand (iand (iand ,(fst (fst (fst 'anr))) (iand (Lsyl anl anl) ,(later (fst at-a) `(iand ,nat-a ,(snd at-a))))) ,(snd (fst 'anr))) ,(snd 'anr)))))
		(theorem F lrnFromLast ((M B Q class) (t s e p a b d set))
			#"lrnEarlier t s /\ (((p = lrn_at B a /\ (pNat s /\ ~ paLT a s)) /\ ((pNat e /\ ~ paLT e b) /\ lrn_slot M B a u2 mz)) /\ lrn_is M B Q a b d) -> lrn_list M B Q u4 p t e d"
			(let ((at-a (snd (fst (fst 'anr)))) (nat-a '(Lsyl anl (Lsyl anl (Lsyl lrn_isEnds (Lsyl anr anr))))))
				`(Lsyl lrn_last (iand (iand (iand ,(fst (fst (fst 'anr))) (iand (Lsyl anl anl) ,(later (fst at-a) `(iand ,nat-a ,(snd at-a))))) ,(snd (fst 'anr))) ,(snd 'anr)))))
		(theorem F lrnIsOut ((M B Q class) (x e d set)) #"lrn_node x e d e. sxuOf (lrn_rule M B Q) -> lrn_is M B Q x e d" 'sxuOfAt)
		(theorem F lrnListOut ((M B Q class) (w p s e d set)) #"lrn_row w p s e d e. sxuOf (lrn_rule M B Q) -> lrn_list M B Q w p s e d" 'sxuOfAt)
		(theorem F lrnListFromStep((M B Q class) (w p s t e d i z set) (bound u set)) (str "(" hyp #"lrn_row w p s e d) /\ lrnEarlier t s -> lrn_list M B Q w p t e d")
			(decided 'lrnEarlier '(through lrnIsOut lrnListOut lrnFromNone lrnFromMore lrnFromLast)))
		(theorem F pub lrn_listFrom ((M B Q class) (w p s t e d set)) #"lrn_list M B Q w p s e d /\ (pNat t /\ ~ paLT s t) -> lrn_list M B Q w p t e d"
			'(imp (!! sxuInv z i u lrnMono (exp (Lsyl (!! lrnListFromStep u) (anim1 (anim1 (anim2 (bi1i lrnAt)))))))))

		# -- By induction all that a segment has
		(def F local lrnClosed ((M B Q V S A W E D class) (dummy t set)) wff #"E. t (lrn_list M B Q W V S E t /\ lrn_onto A D t)")
		(def F local lrnCloseOne ((M B Q V R S C A W E D class)) wff #"lrn_list M B Q W R C E D -> lrnClosed M B Q V S A W E D")
		(def F local lrnCloses ((M B Q V R S C A class) (dummy w e d set)) wff #"A. w A. e A. d lrnCloseOne M B Q V R S C A w e d")
		(def F local lrnEnds2 ((S C class)) wff #"(pNat S /\ pNat C) /\ ~ paLT C S")
		(def F local lrnKeepSeg ((M N B Q R V T S C A class)) wff #"lrn_kept M N B S C C /\ lrn_less Q R -> lrn_seg N B R V T S C A")
		(def F local lrnSegHas ((M N B Q R V T S C A class)) wff #"(lrnEnds2 S C /\ lrnCloses M B Q V T S C A) /\ lrnKeepSeg M N B Q R V T S C A")
		(theorem F lrnCloseOneC ((M B Q V R S C A W E D X F G class))
			#"W = X /\ (E = F /\ D = G) -> (lrnCloseOne M B Q V R S C A W E D <-> lrnCloseOne M B Q V R S C A X F G)" (proof (by congr)))
		(theorem F lrnClosesAt ((M B Q V R S C A class) (w e d set)) #"lrnCloses M B Q V R S C A -> lrnCloseOne M B Q V R S C A w e d"
			(use-all '(w1 e1 d1) '(w e d) 'lrnCloseOneC))
		(theorem F lrnClosedC ((M B Q V S A W E D T U class)) #"T = U -> (lrn_list M B Q W V S E T /\ lrn_onto A D T <-> lrn_list M B Q W V S E U /\ lrn_onto A D U)" (proof (by congr)))
		(theorem F lrnClosedPut ((M B Q V S A W E D class) (t set) (bound u set)) #"lrn_list M B Q W V S E t /\ lrn_onto A D t -> lrnClosed M B Q V S A W E D"
			`(!! xPut u xSetS (mpbird (Lsyl lrnClosedC anr) anl)))
		(theorem F lrnClosesPair ((M B Q V R S C A class) (w e x d set)) #"lrnCloses M B Q V R S C A -> lrnCloseOne M B Q V R S C A w e (lm_pair x d)"
			`(!! opsUse d1 (La1i ,(tset '(2 x . d))) (mpbid (Lsyl lrnCloseOneC (iand ,refl (iand ,refl anr))) (Lsyl lrnClosesAt anl))))
		(theorem F lrnSegNoneHas ((M N B Q R class) (v s c set) (bound w e d t set)) #"lrnEnds2 s c -> lrnSegHas M N B Q R v v s c lm_nil"
			`(iand (iand Lid
				(!! iald w (!! iald e (!! iald d (exp (Lsyl (!! lrnClosedPut t) (iand
					(Lsyl lrn_listFrom (iand anr (iand ,(fst (fst 'anl)) ,(snd 'anl)))) (La1i lrn_ontoNil))))))))
				(Lsyl ax_1 lrn_segNone)))
		(theorem F lrnSegOut ((S A B C class)) #"((pNat S /\ pNat A) /\ ~ paLT A S) /\ (((pNat A /\ pNat B) /\ paLT A B) /\ (pNat C /\ ~ paLT C B)) -> ((pNat S /\ pNat C) /\ ~ paLT C S) /\ paLT A C"
			(proof (by lia :cert ((#false ((0 1) (1 1) (2 1))) ((1 1) (2 1))))))
		(theorem F lrnMoreAt ((M B Q class) (w e r a b c d set))
			#"(pNat a /\ lrn_slot M B a u2 r) /\ (lrn_is M B Q a b c /\ lrn_list M B Q w r b e d) -> lrn_list M B Q w (lrn_at B a) a e (lm_pair c d)"
			`(!! opsUse p1 (La1i lqaAddSet) (mpbid (Lsyl lrnListC (iand ,refl (iand anr ,refl4)))
				(Lsyl lrn_more (iand (iand (iand anr (iand (Lsyl anl (Lsyl anl anl)) (Lsyl ordIrrefl (Lsyl anl (Lsyl anl anl))))) (Lsyl anr (Lsyl anl anl))) (Lsyl anr anl))))))
		(define more-all (str "(" more-facts #") /\ lrnSegHas M N B Q R v (lrn_at B a) s a l"))
		(define is-a (fst (fst 'anl)))
		(define ends-a `(Lsyl lrn_isEnds ,is-a))
		(define ends-c (snd (fst 'anl)))
		(define ends-s (fst (fst 'anr)))
		(theorem F lrnSegMoreEnds ((M N B Q R class) (v r s c l a b d set)) (str more-all #" -> lrnEnds2 s c /\ paLT a c") `(Lsyl lrnSegOut (iand ,ends-s (iand ,ends-a ,ends-c))))
		(theorem F lrnSegMoreCloses ((M N B Q R class) (v r s c l a b d set) (bound w e x t set)) (str more-all #" -> lrnCloses M B Q v r s c (lm_pair d l)")
			(let ((rest `(Lsyl lrn_listFrom (iand anr (iand ,(snd (fst (down ends-a))) ,(snd (down ends-c)))))) (nat-a (fst (fst (down ends-a)))))
				`(!! iald w (!! iald e (!! iald x (exp ,(open `(Lmpd
						(Lsyl lrnMoreAt (iand (iand ,nat-a ,(down (snd 'anl))) (iand ,(down is-a) ,rest)))
						(Lsyl lrnClosesPair ,(down (snd (fst 'anr)))))
					(list '(t) `(Lsyl (!! lrnClosedPut u) (iand ,(fst 'anr) (Lsyl lrn_ontoMore ,(snd 'anr))))))))))))
		# the same nodes in the memory N
		(define stay #"lrn_kept M N B s c c /\ lrn_less Q R")
		(theorem F lrnSegMoreKept ((M N B Q R class) (v r s c l a b d set)) (str "(" more-all #") /\ (" stay #") -> lrn_kept M N B a b a /\ lrn_kept M N B s a a")
			(let* ((ends-a (down ends-a)) (ends-c (down ends-c)) (ends-s (down ends-s)) (a (fst (fst ends-a))) (b (snd (fst ends-a))) (c (fst ends-c)) (s (fst (fst ends-s)))
					(kept (fst 'anr)) (a-c '(Lsyl anr (Lsyl lrnSegMoreEnds anl))) (cc `(Lsyl ordIrrefl ,c)) (aa `(Lsyl ordIrrefl ,a)))
				`(iand
					(Lsyl lrnNarrow (iand ,kept (iand (iand (iand ,s ,c) (iand ,a ,b)) (iand (iand ,(snd ends-s) ,(snd ends-c)) (orrd ,(snd ends-c))))))
					(Lsyl lrnNarrow (iand ,kept (iand (iand (iand ,s ,c) (iand ,s ,a)) (iand (iand (Lsyl ordIrrefl ,s) (Lsyl lrnLtNot (iand (iand ,a ,c) ,a-c))) (orrd (Lsyl lrnLtNot (iand (iand ,a ,c) ,a-c))))))))))
		(theorem F lrnSegMoreStays ((M N B Q R class) (v r s c l a b d set)) (str "(" more-all #") /\ (" stay #") -> lrn_seg N B R v r s c (lm_pair d l)")
			(let* ((kept 'lrnSegMoreKept) (less (snd 'anr)) (ends-a (down ends-a)) (a (fst (fst ends-a))))
				`(Lsyl lrn_segMore (iand (iand (iand
					(Lsyl lrn_isStays (iand ,(down is-a) (iand ,(fst kept) ,less)))
					,(down ends-c))
					(Lsyl lrnNextSlot (iand (iand ,(fst 'anr) (iand (iand ,a ,(fst (down ends-c))) (iand ,(snd (down ends-s)) (Lsyl anr (Lsyl lrnSegMoreEnds anl))))) ,(down (snd 'anl)))))
					(Lmpd (iand ,(snd kept) ,less) ,(down (snd 'anr)))))))
		(theorem F lrnSegMoreHas ((M N B Q R class) (v r s c l a b d set) (bound w e x t u set)) (str more-all #" -> lrnSegHas M N B Q R v r s c (lm_pair d l)")
			'(iand (iand (Lsyl anl lrnSegMoreEnds) (!! lrnSegMoreCloses w e x t)) (exp lrnSegMoreStays)))
		(theorem F lrnSegNoneOf ((M N B Q R class) (v s c set)) #"(pNat s /\ pNat c) /\ ~ paLT c s -> lrnSegHas M N B Q R v v s c lm_nil" '(!! lrnSegNoneHas w e d t))
		(theorem F lrnSegMoreOf ((M N B Q R class) (v r s c l a b d set)) (str more-all #" -> lrnSegHas M N B Q R v r s c (lm_pair d l)") '(!! lrnSegMoreHas w e x t u))
		(theorem F lrnSegHasC ((M N B Q R V T S C A W U D E F class))
			#"V = W /\ (T = U /\ (S = D /\ (C = E /\ A = F))) -> (lrnSegHas M N B Q R V T S C A <-> lrnSegHas M N B Q R W U D E F)" (proof (by congr)))
		(def F local lrnSegIf ((M N B Q R Y V T S C A class)) wff #"Y = lrn_run V T S C A -> lrnSegHas M N B Q R V T S C A")
		(def F local lrnSegsOf ((M N B Q R Y class) (dummy v r s c l set)) wff #"A. v A. r A. s A. c A. l lrnSegIf M N B Q R Y v r s c l")
		(def F local lrnSegs ((M N B Q R class) (dummy y set)) class #"{y | lrnSegsOf M N B Q R y}")
		(theorem F lrnSegIfC ((M N B Q R Y V T S C A W U D E F class))
			#"V = W /\ (T = U /\ (S = D /\ (C = E /\ A = F))) -> (lrnSegIf M N B Q R Y V T S C A <-> lrnSegIf M N B Q R Y W U D E F)" (proof (by congr)))
		(theorem F lrnSegsOfC ((M N B Q R X Y class)) #"X = Y -> (lrnSegsOf M N B Q R X <-> lrnSegsOf M N B Q R Y)" (proof (by congr)))
		(theorem F lrnSegsAt ((M N B Q R class) (y set)) #"y ec. lrnSegs M N B Q R <-> lrnSegsOf M N B Q R y" '(!! mBeta y1 (Lsyl lrnSegsOfC (bi2i mSetEq))))
		(theorem F lrnSegsAll ((M N B Q R class) (y v r s c l set)) #"lrnSegsOf M N B Q R y -> lrnSegIf M N B Q R y v r s c l"
			(use-all '(v1 r1 s1 c1 l1) '(v r s c l) 'lrnSegIfC))
		(theorem F lrnSegsUse ((M N B Q R class) (v r s c l set)) #"lrn_run v r s c l e. lrnSegs M N B Q R -> lrnSegHas M N B Q R v r s c l"
			`(!! opsUse y1 (La1i ,(tset '(v r s c . l))) (Lmpd anr (Lsyl lrnSegsAll (Lsyl (bi1i lrnSegsAt) (Lsyl sx_elAt (mpbird (Lsyl lnInC (iand anr ,refl)) anl)))))))
		(theorem F lrnSegMemberC ((M N B Q R V T S C A U class)) #"T = U -> (lrn_run V T S C A e. lrnSegs M N B Q R <-> lrn_run V U S C A e. lrnSegs M N B Q R)" (proof (by congr)))
		(theorem F lrnSegsIn ((M N B Q R class) (v a s c l set)) #"lrn_run v (lrn_at B a) s c l e. lrnSegs M N B Q R -> lrnSegHas M N B Q R v (lrn_at B a) s c l"
			`(!! opsUse r1 (La1i lqaAddSet) (mpbid (Lsyl lrnSegHasC (iand ,refl (iand anr ,refl4))) (Lsyl lrnSegsUse (mpbird (Lsyl lrnSegMemberC anr) anl)))))
		(theorem F lrnSegStep ((M N B Q R class) (i y v r s c l set) (bound z set))
			#"(A. z (z es. i -> z ec. lrnSegs M N B Q R) /\ lrn_segEdge M B Q i y) /\ y = lrn_run v r s c l -> lrnSegHas M N B Q R v r s c l"
			`(:steps (by decide ,@parts lrnSegHas (through lrnSegsIn lrnSegMoreOf) (back lrnSegNoneOf) (same lrnSegHasC ,@(cdr same)))))
		(theorem F lrnSegsAny ((M N B Q R X class)) #"sx_ind (lrn_segRule M B Q) X -> X e. lrnSegs M N B Q R"
			`(!! sx_indInd2 i y z (exp (Lsyl (bi2i lrnSegsAt) (Lsyl
				(!! iald v1 (!! iald r1 (!! iald s1 (!! iald c1 (!! iald l1 (exp (!! lrnSegStep z))))))) (anim2 (bi1i lrnSegAt)))))))
		(theorem F lrnSegAll ((M N B Q R class) (v r s c l set)) #"lrn_seg M B Q v r s c l -> lrnSegHas M N B Q R v r s c l" '(Lsyl lrnSegsUse lrnSegsAny))
		(theorem F pub lrn_segEnds ((M B Q class) (v r s c l set)) #"lrn_seg M B Q v r s c l -> (pNat s /\ pNat c) /\ ~ paLT c s"
			'(Lsyl anl (Lsyl anl (! lrnSegAll _ M _ _ Q _ _ _ _ _))))
		(theorem F pub lrn_segStays ((M N B Q R class) (v r s c l set)) #"lrn_seg M B Q v r s c l /\ (lrn_kept M N B s c c /\ lrn_less Q R) -> lrn_seg N B R v r s c l"
			'(Lmpd anr (Lsyl anr (Lsyl lrnSegAll anl))))
		(theorem F lrnSegClosed ((M B Q class) (v r s c l w e d set)) #"lrn_seg M B Q v r s c l /\ lrn_list M B Q w r c e d -> lrnClosed M B Q v s l w e d"
			'(Lmpd anr (Lsyl lrnClosesAt (Lsyl anr (Lsyl anl (Lsyl (! lrnSegAll _ M _ _ Q _ _ _ _ _) anl))))))
		(theorem F pub lrn_segClose ((M B Q class) (bound t set) (v r s c l w e d set))
			#"lrn_seg M B Q v r s c l /\ lrn_list M B Q w r c e d -> E. t (lrn_list M B Q w v s e t /\ lrn_onto l d t)" 'lrnSegClosed)
))
