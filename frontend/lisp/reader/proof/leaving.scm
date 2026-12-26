# The state without a leave on top, and what `take-back` keeps of it
(define-library (frontend lisp reader proof leaving)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (frontend lisp reader proof again) F) frontend/lisp/reader/proof/again:)
		(prefix (only (frontend lisp reader proof nowhere) F) frontend/lisp/reader/proof/nowhere:)
		(prefix (only (frontend lisp reader proof backcall) F) frontend/lisp/reader/proof/backcall:)
		(only (frontend lisp source fine) add-theorem)
		(only (frontend lisp reader proof orders) between)
		(only (frontend lisp reader proof called) keep-word)
		(only (frontend lisp reader proof frees) far-of)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof blocks) mm0-name)
		(only (backend baseline proof walk) le)
		(only (frontend sx source tac) tset))
	(export F by-ends)
	(begin
		(define F (unit "frontend/lisp/reader/proof/leaving"))
		(import-unit F frontend/lisp/reader/proof/again:F)
		(import-unit F frontend/lisp/reader/proof/nowhere:F)
		(import-unit F frontend/lisp/reader/proof/backcall:F)
		(define str string-append)
		(define a-class 'blm_addSet)

		# -- What the item is
		(theorem F lrlLeaveNoDoes ((M B V E C P G K F X Y I W class) (H wff)) #"C = Tb1 u4 /\ lrl_does M B V E C P G K F X Y I W -> H"
			(let ((no (λ (d k) `(sylc absurd (La1i ,(ne 9 k)) ,(tr (sym (downs d 'anl)) (fst 'anr))))))
				(cases* 'anr
					(cases* 'anr (cases* 'anr (no 3 0) (no 3 3)) (cases* 'anr (no 3 5) (cases* 'anr (no 4 1) (no 4 2))))
					(cases* 'anr (no 2 4) (no 2 6)))))
		(theorem F lrlLeaveWeighs ((I W class)) "lrl_doesLeave I W -> W = u1" (open 'Lid (list '(n1 t1) (snd 'anr))))
		(theorem F lrlItemLeave ((M B V E C P G K F X Y I W N D Q R class)) #"C = Tb1 u4 /\ lrl_item M B V E C P G K F X Y I W N D Q R -> W = u1 /\ (Q = N /\ R = D)"
			(let ((no (λ (d k) `(sylc absurd (La1i ,(ne 9 k)) ,(tr (sym (downs d 'anl)) (fst 'anr))))))
				(cases* 'anr
					(cases* 'anr `(Lsyl lrlLeaveNoDoes (iand ,(downs 2 'anl) ,(fst 'anr))) (no 2 7))
					(cases* 'anr (no 2 8) (cases* 'anr (let ((is (snd (snd 'anr)))) `(iand (Lsyl lrlLeaveWeighs ,(fst is)) ,(snd is))) (no 3 10))))))

		# -- What the rest of the items is
		(theorem F lrlMeansPartsC ((M B V E S I J W C N D R class)) #"I = J /\ (C = N /\ D = R) -> (lrl_means M B V E S I W C D <-> lrl_means M B V E S J W N R)" (proof (by congr)))
		(theorem F lrlOneMoreC ((W A B V class)) "A = B -> (W = pAdd A V <-> W = pAdd B V)" (proof (by congr)))
		(def F local lrlMeansLeft ((M B V E S I W C D class) (dummy v set)) wff #"E. v (W = pAdd u1 v /\ lrl_means M B V E S I v C D)")
		(define item "(pr (lrl_todo c p g k f x y) s)")
		(define popped #"(c = Tb1 u4 /\ i = pr H r)")
		(theorem F lrlLeaveSame ((H class) (i r h j set) (hH "xSet H")) #"i = pr H r /\ i = pr h j -> r = j" (snd `(xInjD hH xSetS xSetS xSetS ,(tr (sym 'anl) 'anr))))
		(theorem F lrlMeansLeave ((M B V E H class) (c p g k f x y s i r w q o set) (hH "xSet H")) (str popped #" /\ lrl_means M B V E " item " i w q o -> lrlMeansLeft M B V E s r w q o")
			(open `(Lsyl (!! lrl_meansPop h1 r1 a1 v1 n1 d1) (iand (mpbird (noteqd (Lsyl Teqeq1 ,(fst 'anl))) (La1i ,(ne 9 11))) anr)) (list '(h1 r1 a1 v1 n1 d1)
				(let ((is (fst 'anr)) (item `(Lsyl lrlItemLeave (iand ,(down (fst 'anl)) ,(fst (snd 'anr))))))
					(ex '(v1) `(iand (mpbid (Lsyl lrlOneMoreC ,(fst item)) ,(snd is))
						(mpbird (Lsyl lrlMeansPartsC (iand (Lsyl (lrlLeaveSame hH) (iand ,(down (snd 'anl)) ,(fst is))) ,(snd item))) ,(snd (snd 'anr)))))))))

		# -- The records: below a leave there is an item, as no record begins where an empty stack has its cursor
		(theorem F lrlPartlyLeave ((c f p q set)) #"c = Tb1 u4 /\ lrl_partly c f p q -> q = p"
			(cases* 'anr `(sylc absurd (La1i ,(le 7 9)) (mpbid (Lsyl lrlBelowC ,(downs 1 'anl)) ,(fst 'anr))) (snd 'anr)))
		(theorem F lrlOuterNoneC ((M L S P H W G V N C X O D class)) #"H = mz /\ (V = mz /\ (N = mz /\ C = mz)) -> (lrl_outer M L S P H W G V N C X O D <-> lrl_outer M L S P mz W G mz mz mz X O D)" (proof (by congr)))
		(theorem F lrlNestedStackC ((M B V E L A S R I P H W G U N C class)) "S = R -> (lrl_nested M B V E L A S I P H W G U N C <-> lrl_nested M B V E L A R I P H W G U N C)" (proof (by congr)))
		(theorem F lrlOuterLeave ((M B V E L A Q class) (s i p o h w g u n d x j t set) (hM "xSet M") (hL "xSet L") (hA "xSet A") (hQ "xSet Q"))
			(str #"(lrl_nested M B V E L A s i o h w g u n d /\ p = o) /\ lrl_outer M L (pr Q s) p h w g u n d x j t -> lrl_outer M L s o h w g u n d x j t")
			`(Lmpd (La1i em) (eord
				(exp (Lsyl (lrl_nowhere hM hL hQ) (mpbid (Lsyl lrlOuterNoneC
					,(let ((none `(Lsyl (lrl_nestedEmpty hA) (mpbid (Lsyl lrlNestedStackC anr) ,(downs 1 (fst 'anl)))))) `(iand ,(snd (snd (fst none))) ,(snd (snd none))))) ,(downs 1 'anr))))
				(exp (Lsyl lrlOuterWaits (iand (iand (iand (La1i (xPairNe hQ)) anr) ,(downs 1 (snd 'anl))) ,(downs 1 'anr)))))))
		(theorem F lrlWrittenLeave ((M A Q Y T E Z K H class) (a c p g k f x y s i r o set) (hM "xSet M") (hH "xSet H"))
			(str popped #" /\ lrl_written M A Q Y T a E " item " i o Z K -> lrl_written M A Q Y T a E s r o Z K")
			(open 'anr (list '(p1 h1 w1 a1 v1 n1 c1 l1 t1)
				(let* ((nest (fst (snd (fst 'anr)))) (outer (snd (snd (fst 'anr)))) (c-is (down (fst 'anl))))
					(open `(Lsyl (!! lrl_nestedPop v2 j2 o2 ,a-class) (iand (mpbird (Lsyl lrlBelowC ,c-is) (La1i ,(bkM-lt 9 10))) ,nest)) (list '(v2 j2 o2)
						(let* ((old (down 'anr)) (is (fst 'anr)) (rest `(mpbird (Lsyl lrlNestedItemsC (Lsyl (lrlLeaveSame hH) (iand ,(downs 2 (snd 'anl)) ,(fst is)))) ,(snd 'anr))))
							(ex '(o2 h1 w1 a1 v1 n1 c1 l1 t1) `(iand (iand ,(fst (fst old)) (iand ,rest
								(Lsyl (lrlOuterLeave hM xSetS ,a-class ,(tset '(c p g k f x . y))) (iand (iand ,rest (Lsyl lrlPartlyLeave (iand ,(down c-is) ,(snd is)))) ,(snd (snd (fst old)))))))
								,(snd old))))))))))

		# -- All of it: the names are those of `scoped`, with the list of the scope still there
		(def F local lrlStayed ((P L M A Q O Y T F W S I J Z B class) (dummy g c d k set)) wff
			#"E. g E. c E. d E. k (((pNat W /\ pNat k) /\ (lrl_base P L M A Q O Y T F g k /\ lrl_means M (lrc_nodes A Q) (lrn_leafs Y T) (lrc_symbols A Q) S I W c d)) /\ (lrl_written M A Q Y T g O S I J Z k /\ lrl_dealt M A c d Z B))")
		(def F local lrlScopeLeft ((M A Q Y S R X W U K J L H T class)) wff
			#"((lrc_field M A blf_reader_undone U /\ ~ paLT (lrc_todos A Q) U) /\ (J = lrl_levels M (lrc_symbols A Q) Y /\ lrl_hidden M Y X K U J)) /\ (lrl_scopes M Y (lrc_undones A Q) S R X K L H T /\ lrlNumbered M A Q Y (ms L) W)")
		(def F local lrlLeaves ((P L M A Q O Y T F W S I J X Z B class) (dummy h t r a u k j l set)) wff
			#"E. h E. t E. r E. a E. u E. k E. j E. l (((I = pr (lra_leave h t) r /\ W = pAdd u1 a) /\ lrlStayed P L M A Q O Y T F a S r J Z B) /\ lrlScopeLeft M A Q Y S r X W u k j l h t)")
		(theorem F lrlLeaveKindC ((M Y A C D P G K F X R S I U J E N Z class)) "C = D -> (lrl_scopes M Y A (pr (lrl_todo C P G K F X R) S) I U J E N Z <-> lrl_scopes M Y A (pr (lrl_todo D P G K F X R) S) I U J E N Z)" (proof (by congr)))
		(theorem F lrlNumberedLevelC ((M A Q Y E D W class)) "E = D -> (lrlNumbered M A Q Y E W <-> lrlNumbered M A Q Y D W)" (proof (by congr)))
		(define rest "lrl_rest P L M A Q O Y T F w ")
		(theorem F lrlLeaveOff ((P L M A Q O Y T F Z B class) (c p g k f x y s i j n u w set) (hM "xSet M"))
			(str "(c = Tb1 u4 /\\ " rest item " i j n u Z B) -> lrlLeaves P L M A Q O Y T F w s i j x Z B")
			(open 'anr (list '(g1 c1 d1 k1) (open `(Lsyl (bi1i lrlKnownIs) ,(fst (snd 'anr))) (list '(u1 e1 j1)
				(let ((scopes (snd (fst 'anr))) (c-is (downs 2 'anl)))
					(open `(Lsyl (!! lrl_scopesPopLeave b2 l2 n2 z2 r2 ,a-class) (mpbid (Lsyl lrlLeaveKindC ,c-is) ,scopes)) (list '(b2 l2 n2 z2 r2)
						(let* ((popped `(iand ,(downs 3 'anl) ,(fst (fst 'anr)))) (old (downs 2 'anr)))
							(open `(Lsyl (lrlMeansLeave ,(tset '(6 n2 . z2))) (iand ,popped ,(snd (snd (fst old))))) (list '(v2)
								(let* ((names (downs 2 'anr)) (popped (down popped)) (old (down old)) (back (down 'anr)) (is (fst back)) (list-is (fst (fst (snd back)))) (fields (fst (fst names))) (means 'anr))
									(ex '(n2 z2 r2 v2 u1 b2 j1 l2) `(iand (iand (iand ,(fst is) ,(fst means))
										,(ex '(g1 c1 d1 k1) `(iand (iand (iand (Lsyl lrl_meansNat ,(snd means)) ,(snd (fst (fst old)))) (iand ,(fst (snd (fst old))) ,(snd means)))
											(iand (Lsyl (lrlWrittenLeave hM ,(tset '(6 n2 . z2))) (iand ,popped ,(fst (snd (snd old))))) ,(snd (snd (snd old)))))))
										(iand (iand ,(fst fields) (iand ,(snd fields) ,list-is))
											(iand ,(snd (snd back)) (mpbid (Lsyl lrlNumberedLevelC ,(snd is)) ,(snd names))))))))))))))))))
		(theorem F lrlLeaveRestC ((P L M A Q O Y T F Z B C D class) (p g k f x y s i j n u w set))
			(str "C = D -> (" rest "(pr (lrl_todo C p g k f x y) s) i j n u Z B <-> " rest "(pr (lrl_todo D p g k f x y) s) i j n u Z B)") (proof (by congr)))
		(theorem F lrlLeaveOffAt ((P L M A Q O Y T F Z B class) (p g k f x y s i j n u w set) (hM "xSet M"))
			(str rest "(pr (lrl_todo (Tb1 u4) p g k f x y) s) i j n u Z B -> lrlLeaves P L M A Q O Y T F w s i j x Z B")
			`(!! opsUse c1 (La1i ,(num-set 9)) (Lsyl (lrlLeaveOff hM) (iand anr (mpbird (Lsyl lrlLeaveRestC anr) anl)))))

		# -- What the loop writes is apart from all else: X is the end of the list then, and U that of the stack
		(define names (between F "lrl_leave" '((X undones todos) (U todos consts_at) (Z out #false))))
		(define F (car names)) (define ordered (cadr names)) (define by-ends (caddr names))
		(define (part-text e) (if (symbol? e) (if (memq e '(X U Z)) (symbol->string e) (str "(lrc_" (symbol->string e) " A Q)")) (str "(pAdd A blf_reader_" (mm0-name e) ")")))
		(define F
			(fold (λ (F s) (add-theorem F (car s) '((A Q X U Z class)) (str ordered " -> blm_far (lrl_backWrites A Q) (blm_span " (part-text (cadr s)) " " (part-text (caddr s)) ")")
					(far-of by-ends '(("undone" "undone-end") ("level" "scope")) (list 0 16) (list (cdr s))))) F
				'((lrlBackCount "count" "made") (lrlBackNodes nodes symbols) (lrlBackLow "low" "out-end") (lrlBackOut out Z) (lrlBackBlocks "blocks" "count")
					(lrlBackList undones X) (lrlBackTop "todo" "todos") (lrlBackStack todos U))))
		(define (list-line x) (str "((pNat " x #" /\ ~ paLT " x #" (lrc_undones A Q)) /\ ~ paLT (lrc_todos A Q) " x ")"))
		(define (stack-line u) (str "((pNat " u #" /\ ~ paLT " u #" (lrc_todos A Q)) /\ ~ paLT (lrc_consts_at A Q) " u ")"))
		(define changed (str #"(blm_same (lrl_backWrites A Q) M N /\ (" (list-line "X") #" /\ " (stack-line "U") "))"))
		(theorem F lrlStayedKept ((P L M N A Q O Y T F X U Z B class) (s i j w set) (hA "xSet A"))
			(str changed #" /\ lrlStayed P L M A Q O Y T F w s i j Z B -> lrlStayed P L N A Q O Y T F w s i j Z B")
			(open 'anr (list '(g1 c1 d1 k1) (open `(Lsyl lrlBaseHere ,(fst (snd (fst 'anr)))) (list '(e1)
				(let* ((old (down 'anr)) (g (downs 2 'anl)) (same (fst g)) (ready (fst (fst 'anr))) (ends (snd (fst 'anr))) (nats `(Lsyl lrc_readyNats ,ready))
						(order `(iand ,nats (iand ,(fst (snd g)) (iand ,(snd (snd g)) ,(snd ends))))) (far (λ (l) `(Lsyl ,l ,order))))
					(ex '(g1 c1 d1 k1) `(iand (iand ,(fst (fst old)) (iand
							(Lsyl (lrl_baseKept hA) (iand ,(fst (snd (fst old))) (iand (iand ,same (Lsyl lrl_mildBack ,nats)) ,(far 'lrlBackCount))))
							(Lsyl lrl_meansKept (iand (iand (iand (Lsyl lrc_nat_nodes ,nats) (Lsyl lrc_nat_symbols ,nats)) (iand ,same ,(far 'lrlBackNodes))) ,(snd (snd (fst old)))))))
						(iand (Lsyl lrl_writtenKept (iand (iand (iand (iand ,ready ,ends) ,same) (iand ,(far 'lrlBackLow) (iand ,(far 'lrlBackNodes) ,(far 'lrlBackOut)))) ,(fst (snd old))))
							(Lsyl lrl_dealtKept (iand (iand (iand ,(fst nats) ,same) ,(far 'lrlBackBlocks)) ,(snd (snd old)))))))))))))

		# -- The state behind the loop
		(theorem F lrlLeaveLia ((W A class)) #"pNat A /\ W = pAdd u1 A -> ((pNat W /\ pNat A) /\ ~ paLT W A) /\ paLT A W" (proof (by lia :cert ((#false ((0 -1))) ((0 -1))))))
		(theorem F lrlStayedSizes ((P L M A Q O Y T F W S I J Z B class)) "lrlStayed P L M A Q O Y T F W S I J Z B -> pNat W /\\ pNat W"
			(open 'Lid (list '(g1 c1 d1 k1) (let ((w (fst (fst (fst 'anr))))) `(iand ,w ,w)))))
		(theorem F lrlStayedHere ((P L M A Q O Y T F W S I J Z B class)) "lrlStayed P L M A Q O Y T F W S I J Z B -> lrlHere P L M A Q O Y"
			(open 'Lid (list '(g1 c1 d1 k1) `(Lsyl lrlBaseHere ,(fst (snd (fst 'anr)))))))
		(define behind #"(blm_same (lrl_backWrites A Q) M N /\ (lrc_field N A blf_reader_undone x /\ (lrl_scopeIs N A Q Y n l n mz /\ lrl_levels N (lrc_symbols A Q) Y = k)))")
		(define waits #"((lrc_top M A u /\ lrl_stack M (lrc_todos A Q) u s) /\ (lrl_scopes M Y (lrc_undones A Q) s r x k l h t /\ paLT (pAdd n w) lrl_mostScopes))")
		(theorem F lrlLeaveState ((P L M N A Q O Y T F X class) (w a set) (bound x n l k u s r h t j z b set) (hA "xSet A"))
			(str "(((" behind #" /\ (pNat A /\ pNat Q)) /\ ((" (list-line "x") #" /\ " (stack-line "u") #") /\ " waits #")) /\ X = lra_st r j h t z b) /\ (w = pAdd u1 a /\ lrlStayed P L M A Q O Y T F a s r j z b) -> "
				"lrl_state P L N A Q O Y T F X a")
			(let* ((g (fst 'anl)) (had (fst (fst g))) (same (fst had)) (nats (snd (fst g))) (lines (fst (snd g))) (waits (snd (snd g))) (out `(Lsyl lrc_nat_out ,nats))
					(order `(iand ,nats (iand ,(fst lines) (iand ,(snd lines) (iand ,out (Lsyl ordIrrefl ,out)))))) (far (λ (l) `(Lsyl ,l ,order)))
					(sizes `(Lsyl lrlLeaveLia (iand ,(fst `(Lsyl lrlStayedSizes ,(snd 'anr))) ,(fst 'anr)))) (undone (fst (snd had))) (scope (fst (snd (snd had)))) (levels (snd (snd (snd had)))))
				(open `(Lsyl (lrlStayedKept hA) (iand (iand ,same ,lines) ,(snd 'anr))) (list '(g1 c1 d1 k1)
					(let ((new 'anr))
						(ex '(r j h t z b) `(iand ,(down (snd 'anl)) ,(ex '(g1 s c1 d1 k1) `(iand
							(iand ,(fst (fst new)) (iand ,(fst (snd (fst new))) (iand
								,(ex '(u) `(iand (iand ,(down (keep-word by-ends order (fst (fst waits)) same (far 'lrlBackTop) "todo" '(("todo" "todos")))) ,(down (snd (snd lines))))
									,(down `(Lsyl lrl_stackKept (iand (iand ,same ,(far 'lrlBackStack)) ,(snd (fst waits)))))))
								,(snd (snd (fst new))))))
							(iand (Lsyl (bi2i lrlKnownIs) ,(ex '(x l k) `(iand
									(iand (iand (iand ,(down undone) ,(down (snd (fst lines)))) (opsSym ,(down levels)))
										,(down `(Lsyl (lrl_scopesKept ,a-class) (iand (iand ,same ,(far 'lrlBackList)) ,(fst (snd waits))))))
									,(ex '(n) `(iand ,(down scope) ,(down `(Lsyl lrlLessLia (iand (iand (iand ,(snd (fst (snd `(Lsyl lrlScopeParts ,scope)))) (La1i lrlMostNat)) ,(fst sizes)) ,(snd (snd waits))))))))))
								,(snd new)))))))))))
))
