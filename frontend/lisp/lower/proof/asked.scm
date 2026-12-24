# What the dialect may do at a call of a primitive, from the rows of `lp_table`
(define-library (frontend lisp lower proof asked)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx text terms) eqs)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof rows) lit)
		(prefix (only (frontend lisp lower proof same) F) frontend/lisp/lower/proof/same:)
		(prefix (only (frontend lisp lower proof tells) F) frontend/lisp/lower/proof/tells:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/asked"))
		(import-unit F frontend/lisp/lower/proof/same:F)
		(import-unit F frontend/lisp/lower/proof/tells:F)
		(define V 'xSetS)
		(define P3 (pS V V V))
		(define ONE (pS (num 2) V (num 0) (num 0)))

		# -- The table

		(define texts "E. t E. n (A = lm_one (lp_utf8 t) /\\ bytes_seq t n)")
		(def F lz_errs ((N A class) (dummy t n set)) wff (str "N = lp_error /\\ " texts))
		(def F local lzRowSays ((N A E V class) (dummy w t n set)) wff
			#"E = mz /\ E. w (V = lm_one w /\ lp_pure N A w) \/ (N = lp_error /\ V = mz) /\ E. t E. n ((A = lm_one (lp_utf8 t) /\ bytes_seq t n) /\ E = lm_err t)")
		(theorem F lzRowSaysC ((N A E V B D W class)) #"A = B /\ (E = D /\ V = W) -> (lzRowSays N A E V <-> lzRowSays N B D W)" (proof (by congr)))
		(def F local lzEntry ((N Y class) (dummy a e v set)) wff #"E. a E. e E. v (Y = pr a (pr e v) /\ lzRowSays N a e v)")
		(theorem F lzTableRowC ((n m y x set)) #"n = m /\ y = x -> (lzEntry n y <-> lzEntry m x)" (proof (by congr)))
		(theorem F lzEntryAt ((n y set)) #"pr n y e. lp_table <-> lzEntry n y"
			`(bitr (ax_mp xEdge bicom) (!! relationAt q1 q2 (exp (Lsyl lzTableRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))))
		(theorem F lzEntrySays ((n y a e v set)) #"lzEntry n y /\ y = pr a (pr e v) -> lzRowSays n a e v" (proof (by decide lzRowSays (same lzRowSaysC))))
		(theorem F lzTableOut ((n a e v set) (bound y set)) #"pr n (pr a (pr e v)) e. lp_table -> lzRowSays n a e v"
			`(!! opsUse y (La1i ,P3) (Lsyl lzEntrySays (iand (Lsyl (bi1i lzEntryAt) (sylc xElL (cong2 ,refl (opsSym anr)) anl)) anr))))
		(theorem F lzTableIn ((n a e v set) (bound y set)) #"lzRowSays n a e v -> pr n (pr a (pr e v)) e. lp_table"
			`(!! opsUse y (La1i ,P3) (sylc xElL (cong2 ,refl anr) (Lsyl (bi2i lzEntryAt) ,(ex '(a e v) '(iand anr anl))))))

		# -- The steps of a call

		(define call "s = lm_ap (lm_prim i) a c")
		(define step "(ll_step lp_table O P)")
		(define (never false) `(sylc absurd (La1i ,(ne 0 1)) ,false))
		(theorem F lzCallHands ((s i a c set)) (str call " -> ll_hands s") '(:steps (by decide)))
		(theorem F lzCallStops ((O P class) (s i a c set)) (str call " -> lz_mayStop " step " s") '(Lsyl lz_mayStopAt (orrd lzCallHands)))
		(theorem F lzCallSteps ((Q O P class) (s e t i a c set)) (str call " /\\ ll_go Q O P s e t -> lm_primStep Q s e t")
			'(:steps (by decide ll_op ll_list ll_enters ll_takes ll_within yb_at yb_set)))
		(theorem F lzPrimStepE ((Q S E T class) (bound n a v k set))
			#"lm_primStep Q S E T -> E. n E. a E. v E. k ((S = lm_ap (lm_prim n) a k /\ pr n (pr a (pr E v)) e. Q) /\ (v = mz /\ T = mz \/ ~ v = mz /\ T = lm_rt v k))" 'Lid)
		(theorem F lzPrimStepI ((Q S E T class) (bound n a v k set))
			#"E. n E. a E. v E. k ((S = lm_ap (lm_prim n) a k /\ pr n (pr a (pr E v)) e. Q) /\ (v = mz /\ T = mz \/ ~ v = mz /\ T = lm_rt v k)) -> lm_primStep Q S E T" 'Lid)
		(theorem F lzCallSame ((s i a c n b k set)) (str call " /\\ s = lm_ap (lm_prim n) b k -> i = n /\\ a = b") '(:steps (by decide)))
		(theorem F lzTableC ((Q class) (i a n b e v set)) #"i = n /\ a = b -> (pr i (pr a (pr e v)) e. Q <-> pr n (pr b (pr e v)) e. Q)" (proof (by congr)))
		(theorem F lzCallRow ((O P class) (s e t i a c set) (bound n b v k y set)) (str call " /\\ ll_go lp_table O P s e t -> E. v lzRowSays i a e v")
			(uses '(n b v k) '(Lsyl (!! lzPrimStepE n b v k) lzCallSteps)
				(ex '(v) `(Lsyl (!! lzTableOut y) (mpbird (Lsyl lzTableC (Lsyl lzCallSame (iand ,(fst 'anl) ,(fst (fst 'anr))))) ,(snd (fst 'anr)))))))
		(theorem F lzCallGo ((Q O P class) (s e t i a c v set) (bound n b w k set))
			(str "(" call #" /\ pr i (pr a (pr e v)) e. Q) /\ (v = mz /\ t = mz \/ ~ v = mz /\ t = lm_rt v c) -> ll_go Q O P s e t")
			`(orld (orrd (Lsyl (!! lzPrimStepI n b w k) ,(ex '(i a v c) 'Lid)))))

		# -- A primitive gives the values of its rows, and fails without a row

		(theorem F lzRowSplit ((N A E V class) (bound w set))
			#"lzRowSays N A E V -> E. w lp_pure N A w \/ lz_errs N A"
			(with-dummies (d1 d2) `(eor
				(orld ,(map-ex '(w) 'anr (snd 'anr)))
				(orrd (iand (Lsyl anl anl) ,(map-ex '(d1 d2) 'anr (fst 'anr)))))))
		(theorem F lzPrimGoesE ((Q O P S class) (bound e t set)) #"ll_goes Q O P S -> E. e E. t ll_go Q O P S e t" 'Lid)
		(theorem F lzPrimFail ((O P class) (s i a c set) (bound v e t n b w k y set))
			(str "(" call " /\\ ~ lz_errs i a) /\\ ~ E. v lp_pure i a v -> lz_mayFail " step " s")
			`(Lsyl lz_mayFailAt (iand (Lsyl lzCallHands ,(fst 'anl)) (Lsyl inot (exp
				,(uses '(e t) '(Lsyl (!! lzPrimGoesE e t) anr)
					(uses '(w) `(Lsyl (!! lzCallRow n b w k y) (iand ,(fst (fst (up 2))) anr))
						(split '(Lsyl (!! lzRowSplit v) anr)
							`(sylc absurd ,(snd (up 4)) anr)
							`(sylc absurd ,(snd (fst (up 4))) anr)))))))))
		(theorem F pub lz_primFail ((O P class) (s i a c set) (bound v set))
			(str "(" call " /\\ ~ lz_errs i a) /\\ ~ E. v lp_pure i a v -> lz_mayFail " step " s") (named '(!! lzPrimFail v q1 q2 q3 q4 q5 q6 q7)))

		(theorem F lzOneOf ((V W class)) #"V = W -> lm_one V = lm_one W" (proof (by congr)))
		(theorem F lzRtOf ((V W K class)) #"V = W -> lm_rt V K = lm_rt W K" (proof (by congr)))
		(theorem F lzOneIsNot0 ((w v set)) #"w = lm_one v -> ~ w = mz" '(:steps (by decide)))
		(theorem F lzRtHands ((s v c set)) #"s = lm_rt (lm_one v) c -> ll_hands s" '(:steps (by decide)))
		(theorem F lzStopsC ((M S T class)) #"S = T -> (lz_mayStop M S <-> lz_mayStop M T)" (proof (by congr)))
		(theorem F lzStepToC ((M T class) (s e t set)) #"e = mz /\ t = T -> (pr s (pr e t) e. M <-> pr s (pr mz T) e. M)" (proof (by congr)))
		(define back (pS (num 1) ONE V))
		(theorem F lzRtStops ((O P class) (v c set) (bound s set)) (str "T. -> lz_mayStop " step " (lm_rt (lm_one v) c)")
			`(!! opsUse s (La1i ,back) (mpbid (Lsyl lzStopsC anr) (Lsyl lz_mayStopAt (orrd (Lsyl lzRtHands anr))))))
		(theorem F lzPrimGives ((O P class) (s i a c v set) (bound e t w n b k r y set))
			(str call " /\\ lp_pure i a v -> pr s (pr mz (lm_rt (lm_one v) c)) e. " step)
			(wits `((e ,(num 0)) (w ,ONE) (t ,back))
				`(mpbid (Lsyl lzStepToC (iand ,(at 3 1) ,(at 3 3)))
					(Lsyl lzStepIn (Lsyl (!! lzCallGo n b r k) (iand
						(iand ,(fst (up 3)) (Lsyl (!! lzTableIn y) (orld (iand ,(at 3 1) ,(ex '(v) `(iand ,(at 3 2) ,(snd (up 3))))))))
						(orrd (iand (Lsyl lzOneIsNot0 ,(at 3 2)) (mEqTrd ,(at 3 3) (Lsyl lzRtOf (opsSym ,(at 3 2))))))))))))

		(define fits #"(A. v (v e. R -> lp_pure i a v) /\ (E. v lp_pure i a v -> E. v v e. R))")
		(theorem F lzAsksI ((W S E R class) (bound v set))
			(str #"lz_mayStop W S /\ (A. v (v e. R -> pr S (pr mz (lm_rt (lm_one v) E)) e. W /\ lz_mayStop W (lm_rt (lm_one v) E)) /\ (~ E. v v e. R -> lz_mayFail W S)) -> lz_asks W S E R") 'Lid)
		(theorem F lzPrimAsks ((O P R class) (s i a c set) (bound v e t w n b k r y set))
			(str "(" call " /\\ ~ lz_errs i a) /\\ " fits " -> lz_asks " step " s c R")
			`(Lsyl (!! lzAsksI v) (iand (Lsyl lzCallStops ,(fst 'anl)) (iand
				(!! iald v (exp (iand
					(Lsyl (!! lzPrimGives e t w n b k r y) (iand ,(fst (fst (up 1))) (Lmpd anr ,(all-of '(v) (fst (snd (up 1)))))))
					(Lsyl (!! lzRtStops r) (La1i tru)))))
				(exp (Lsyl lz_primFail (iand ,(fst (up 1)) (mtd anr ,(snd (snd (up 1)))))))))))
		(theorem F pub lz_primAsks ((O P R class) (s i a c set) (bound v set)) (str "(" call " /\\ ~ lz_errs i a) /\\ " fits " -> lz_asks " step " s c R")
			(named '(!! lzPrimAsks v q1 q2 q3 q4 q5 q6 q7 q8 q9)))

		# -- 1 argument, 2, and other numbers of them

		(theorem F lzUnaryX ((i x y v set)) #"x = y -> (lp_unary i x v <-> lp_unary i y v)" (proof (by congr)))
		(theorem F lzBinaryXY ((i x y a b v set)) #"x = a /\ y = b -> (lp_binary i x y v <-> lp_binary i a b v)" (proof (by congr)))
		(theorem F lzArithXY ((i x y a b v set)) #"x = a /\ y = b -> (lp_arith i x y v <-> lp_arith i a b v)" (proof (by congr)))
		(define atoms '(lp_unary lp_binary lp_arith (same lzUnaryX lzBinaryXY lzArithXY)))
		(define open-row `(:steps (by decide ,@atoms)))
		(theorem F lzPureOne ((i a x v set)) #"a = lm_one x /\ lp_pure i a v -> lp_unary i x v" open-row)
		(theorem F lzPureTwo ((i a x y v set)) #"a = lp_two x y /\ lp_pure i a v -> lp_binary i x y v \/ lp_arith i x y v" open-row)
		(theorem F lzOnePure ((i a x v set) (bound y set)) #"a = lm_one x /\ lp_unary i x v -> lp_pure i a v" (with-dummies (d1 d2 d3) `(orld ,(ex '(x) 'Lid))))
		(theorem F lzTwoPure ((i a x y v set)) #"a = lp_two x y /\ (lp_binary i x y v \/ lp_arith i x y v) -> lp_pure i a v" (with-dummies (d1 d2 d3) `(orrd ,(ex '(x y) 'Lid))))
		(theorem F lzPureRows ((i a v set) (bound x y set)) #"lp_pure i a v -> E. x (a = lm_one x /\ lp_unary i x v) \/ E. x E. y (a = lp_two x y /\ (lp_binary i x y v \/ lp_arith i x y v))" 'Lid)
		(theorem F lzErrsRow ((i a set) (bound t n set)) #"lz_errs i a -> i = lp_error /\ E. t E. n (a = lm_one (lp_utf8 t) /\ bytes_seq t n)" 'Lid)
		(theorem F lzTwoNotOne ((a x y t set)) #"a = lp_two x y /\ a = lm_one (lp_utf8 t) -> mz = u1" '(:steps (by decide)))
		(theorem F lzTwoNoErrs ((i a x y set) (bound t n set)) #"a = lp_two x y -> ~ lz_errs i a"
			`(mtd (La1i ,(ne 0 1)) (exp ,(uses '(t n) '(Lsyl anr (Lsyl (!! lzErrsRow t n) anr)) `(Lsyl lzTwoNotOne (iand ,(up 2) ,(fst 'anr)))))))

		(theorem F lzUnaryAsks ((O P class) (s i a c x set) (bound v z w set))
			(str "(" call " /\\ a = lm_one x) /\\ ~ i = " (lit 25) " -> lz_asks " step " s c (lz_unaryOf i x)")
			`(Lsyl (!! lz_primAsks v) (iand (iand ,(fst 'anl) (mtd anr (exp (Lsyl anl (Lsyl (!! lzErrsRow z w) anr)))))
				(iand
					(!! iald v (exp (Lsyl lzOnePure (iand ,(snd (up 1)) (Lsyl (!! lzUnaryHas z w) anr)))))
					,(im-ex '(v) `(Lsyl (lz_unaryIn ,V) (Lsyl lzPureOne (iand ,(snd (up 1)) anr))))))))
		(theorem F pub lz_unaryAsks ((O P class) (s i a c x set))
			(str "(" call " /\\ a = lm_one x) /\\ ~ i = " (lit 25) " -> lz_asks " step " s c (lz_unaryOf i x)") (named '(!! lzUnaryAsks q1 q2 q3)))
		(define two-asks (str call " /\\ a = lp_two x y -> lz_asks " step " s c (lz_binaryOf i x y)"))
		(theorem F lzBinaryAsks ((O P class) (s i a c x y set) (bound v z w set)) two-asks
			`(Lsyl (!! lz_primAsks v) (iand (iand anl (Lsyl lzTwoNoErrs anr))
				(iand
					(!! iald v (exp (Lsyl lzTwoPure (iand ,(snd (up 1)) (Lsyl (!! lzBinaryHas z w) anr)))))
					,(im-ex '(v) `(Lsyl (lz_binaryIn ,V) (Lsyl lzPureTwo (iand ,(snd (up 1)) anr))))))))
		(theorem F pub lz_binaryAsks ((O P class) (s i a c x y set)) two-asks (named '(!! lzBinaryAsks q1 q2 q3)))

		(define other-asks (str "(" call " /\\ ~ E. x a = lm_one x) /\\ ~ E. x E. y a = lp_two x y -> lz_mayFail " step " s"))
		(theorem F lzErrsOne ((i a set) (bound x t n set)) #"lz_errs i a -> E. x a = lm_one x"
			`(Lsyl (!! eex t (!! eex n ,(put-as 'x (pS (num 11) V) '(mEqTrd (Lsyl anl anl) (Lsyl lzOneOf (opsSym anr)))))) (Lsyl anr (!! lzErrsRow t n))))
		(theorem F lzOtherFails ((O P class) (s i a c set) (bound x y v t n set)) other-asks
			`(Lsyl (!! lz_primFail v) (iand (iand ,(fst 'anl) (mtd ,(snd 'anl) (La1i (!! lzErrsOne x t n))))
				(Lsyl inot (exp ,(uses '(v) 'anr
					(split '(Lsyl (!! lzPureRows x y) anr)
						`(sylc absurd ,(snd (fst (up 3))) ,(map-ex '(x) 'anr (fst 'anr)))
						`(sylc absurd ,(snd (up 3)) ,(map-ex '(x y) 'anr (fst 'anr))))))))))
		(theorem F pub lz_otherFails ((O P class) (s i a c set) (bound x y set)) other-asks (named '(!! lzOtherFails x y q1 q2 q3)))

		# -- `error`, whose argument is the text of the message

		(theorem F lzErrorNoRow ((i x v set)) (str "i = " (lit 25) " /\\ lp_unary i x v -> mz = u1") '(:steps (by decide)))
		(theorem F lzOneText ((a x t set)) #"a = lm_one x /\ a = lm_one (lp_utf8 t) -> x = lp_utf8 t" '(:steps (by decide)))
		(theorem F lzErrorStepC ((M class) (s e y m set)) #"e = lm_err m /\ y = mz -> (pr s (pr e y) e. M <-> pr s (pr (lm_err m) mz) e. M)" (proof (by congr)))
		(define error-asks (str "(" call " /\\ a = lm_one x) /\\ i = " (lit 25) " -> lz_tellsText " step " s x"))
		(theorem F lzErrorSays ((O P class) (s i a c x m l set) (bound e y v n b r k u t w set))
			(str "((" call " /\\ a = lm_one x) /\\ i = " (lit 25) ") /\\ (x = lp_utf8 m /\\ bytes_seq m l) -> pr s (pr (lm_err m) mz) e. " step)
			(wits `((e ,(pS (num 1) V)) (y ,(num 0)) (v ,(num 0)))
				(let ((base (λ path (apply pth (cons (up 3) path)))))
					`(mpbid (Lsyl lzErrorStepC (iand ,(at 3 1) ,(at 3 2)))
						(Lsyl lzStepIn (Lsyl (!! lzCallGo n b r k) (iand
							(iand ,(base 'anl 'anl 'anl) (Lsyl (!! lzTableIn u) (orrd (iand (iand ,(base 'anl 'anr) ,(at 3 3))
								,(ex '(m l) `(iand (iand (mEqTrd ,(base 'anl 'anl 'anr) (Lsyl lzOneOf ,(base 'anr 'anl))) ,(base 'anr 'anr)) ,(at 3 1)))))))
							(orld (iand ,(at 3 3) ,(at 3 2))))))))))
		(theorem F lzTellsI ((W S V class) (bound t n set))
			#"lz_mayStop W S /\ (A. t A. n (V = lp_utf8 t /\ bytes_seq t n -> pr S (pr (lm_err t) mz) e. W) /\ (~ E. t E. n (V = lp_utf8 t /\ bytes_seq t n) -> lz_mayFail W S)) -> lz_tellsText W S V" 'Lid)
		(theorem F lzErrorAsks ((O P class) (s i a c x set) (bound t l e y v n b r k u w z set)) error-asks
			`(Lsyl (!! lzTellsI t l) (iand (Lsyl lzCallStops ,(fst 'anl)) (iand
				(!! iald t (!! iald l (exp (!! lzErrorSays e y v n b r k u z w))))
				(exp (Lsyl (!! lz_primFail v) (iand
					(iand ,(fst (fst (up 1))) (mtd anr (exp ,(map-ex '(t l) '(Lsyl anr (Lsyl (!! lzErrsRow t l) anr))
						`(iand (Lsyl lzOneText (iand ,(snd (fst (up 3))) ,(fst 'anr))) ,(snd 'anr))))))
					(mtd (La1i ,(ne 0 1)) (exp ,(uses '(v) 'anr `(Lsyl lzErrorNoRow (iand ,(snd (up 3)) (Lsyl lzPureOne (iand ,(snd (fst (up 3))) anr))))))))))))))
		(theorem F pub lz_errorAsks ((O P class) (s i a c x set)) error-asks (named '(!! lzErrorAsks q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12)))
))
