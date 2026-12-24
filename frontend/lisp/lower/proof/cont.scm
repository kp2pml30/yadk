# What a program finds in the object of a continuation
(define-library (frontend lisp lower proof cont)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx source tac) tset meet at-of clashed)
		(only (frontend sx text terms) open)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp push over) over-classes)
		(prefix (only (model yair link env) F) model/yair/link/env:)
		(prefix (only (frontend lisp lower proof read) F) frontend/lisp/lower/proof/read:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/cont"))
		(import-unit F frontend/lisp/lower/proof/read:F)
		(import-unit F model/yair/link/env:F)
		(define V 'xSetS)

		(def F lz_contIn ((Y C H X P K class) (dummy a set)) wff #"E. a (lz_slot H X P a /\ lz_cont Y C H a K)")
		(def F lz_typedIn ((Y C H X P T V class) (dummy a set)) wff
			(flat #"E. a (lz_slot H X P a /\
				(T = ll_value /\ lz_rep Y C H a V \/ (T = ll_env /\ lz_env Y C H a V \/ T = ll_cont /\ lz_cont Y C H a V)))"))
		(def F lz_numbered ((C class) (dummy b t q set)) wff #"A. b A. t A. q (pr (lz_ofBlock b t) q e. C -> pNat b)")
		(theorem F lzNumberedAt ((C class) (bound b t q set)) #"lz_numbered C -> pr (lz_ofBlock b t) q e. C -> pNat b" (all-of '(b t q) 'Lid))
		(def F lz_entered ((C W class) (dummy b t q k set)) wff
			(flat #"A. b A. q (pr (lz_ofBody b) q e. C -> E. k ll_enters W b (ll_entry mz mz) k) /\
				A. b A. t A. q (pr (lz_ofBlock b t) q e. C -> pNat b /\ E. k pr b (pr t k) e. W)"))
		(theorem F pub lz_enteredNumbered ((C W class)) #"lz_entered C W -> lz_numbered C"
			(named '(Lsyl (!! alimi b (!! alimi t (!! alimi q (ax_mp anl imim2)))) anr)))

		# -- A pair is no number: a number but 0 has the empty set in it

		(def F local lzZeroIn ((N class) (s set)) wff #"N = mz \/ (s = mz -> s ec. N)")
		(theorem F lzZeroInC ((N M class) (s set)) #"N = M -> (lzZeroIn N s <-> lzZeroIn M s)" '(oreqd Teqeq1 (imeq2d bCEval)))
		(theorem F lzZeroS ((k s set)) #"pNat k /\ lzZeroIn k s -> lzZeroIn (ms k) s"
			`(orrd (exp (Lsyl (bi2i ldIn1) ,(split (snd 'anl) `(orrd (mEqTrd ,(snd 'anl) (opsSym anr))) `(orld (Lmpd ,(snd 'anl) anr)))))))
		(theorem F lzZeroAll ((N class) (s set) (bound i k set)) #"pNat N -> lzZeroIn N s"
			'(!! interpInd i k lzZeroInC lzZeroInC lzZeroInC lzZeroInC (ax_mp mEqId orl) (exp lzZeroS)))
		(theorem F lzNoNat ((A B class) (Q wff) (bound a y s i k set) (h #"xSet A")) #"pNat (pr A B) -> Q"
			`(!! opsUse s (La1i ,(tset 0))
				,(split '(Lsyl (!! lzZeroAll i k) anl)
					'(sylc absurd (La1i (xPairNe h)) anr)
					`(Lsyl (!! ldPairNo a y h) (iand ,(snd 'anl) (Lmpd ,(snd 'anl) anr))))))
		(theorem F lzIsNatC ((A B class)) #"A = B -> (pNat A <-> pNat B)" 'bNatCong)

		# -- The 4 kinds of continuations

		(theorem F lzCodeOfC ((C D A B Z W class)) #"C = D /\ (A = B /\ Z = W) -> (lz_code C A Z <-> lz_code D B W)" (proof (by congr)))
		(def F local lzHead ((C H X B class)) wff #"lz_word H X lz_isCont /\ lz_codeIn C H X mz B")
		(def F local lzHasCont ((I H X P K class) (dummy a set)) wff #"E. a (lz_slot H X P a /\ lz_mCont a K e. I)")
		(def F local lzIsBlock ((C H I X B D class)) wff #"lzHead C H X (lz_ofBlock B (lz_wants D)) /\ lz_mNames X u1 D e. I")
		(def F local lzIsRun ((C H I X K class)) wff #"lzHead C H X lz_atRun /\ lzHasCont I H X u1 K")
		(def F local lzIsThen ((C H I X F K class)) wff #"lzHead C H X lz_atThen /\ (lzHas I H X u1 F /\ lzHasCont I H X u2 K)")
		(theorem F lzWantsC ((D E class)) #"D = E -> lz_wants D = lz_wants E" (proof (by congr)))
		(define shut '(:steps (by decide lz_word lz_takes lz_slot lz_code lz_wants (same lzWordC lzSlotC lzCodeOfC lzWantsC))))
		(theorem F lzEndRow ((C H I class) (x set)) #"lz_contRow C H I (lz_mCont x mz) -> lzHead C H x lz_atEnd" shut)
		(def F local lzNoBlock ((B class) (dummy f set)) wff #"B = lm_kRun \/ E. f B = lm_kThen f")
		(theorem F lzBlockRow ((C H I class) (x b d set)) #"lz_contRow C H I (lz_mCont x (pr b d)) -> lzIsBlock C H I x b d \/ lzNoBlock b" shut)
		(theorem F lzRunRow ((C H I class) (x k set)) #"lz_contRow C H I (lz_mCont x (pr lm_kRun k)) -> lzIsBlock C H I x lm_kRun k \/ lzIsRun C H I x k" shut)
		(theorem F lzThenRow ((C H I class) (x f k set)) #"lz_contRow C H I (lz_mCont x (pr (lm_kThen f) k)) -> lzIsBlock C H I x (lm_kThen f) k \/ lzIsThen C H I x f k" shut)
		(theorem F lzNamesOpened ((Y C H class) (x p d set)) #"lz_mNames x p d e. lz_known Y C H -> lz_partRow H (lz_known Y C H) (lz_mNames x p d)" '(Lsyl lzNamesOpen lz_knownAt))
		(define F (fold (over-classes '(Y C H)) F
			(list
				(list 'lz_contOpen '(x k) "lz_cont Y C H x k -> lz_contRow C H (lz_known Y C H) (lz_mCont x k)")
				(list 'lzNamesOpened '(x p d) "lz_mNames x p d e. lz_known Y C H -> lz_partRow H (lz_known Y C H) (lz_mNames x p d)"))))
		(theorem F lzHasContIn ((Y C H X P K class)) #"lzHasCont (lz_known Y C H) H X P K -> lz_contIn Y C H X P K" '(!! eximi a (ax_mp lz_knownAt anim2)))
		(theorem F lzNoBlockNat ((B class) (Q wff) (bound f a y s i k set)) #"pNat B /\ lzNoBlock B -> Q"
			`(imp (Lcom12 (eori
				(exp (Lsyl (!! lzNoNat a y s i k ,(num 6)) (mpbid (Lsyl lzIsNatC anl) anr)))
				(!! eex f (exp (Lsyl (!! lzNoNat a y s i k ,(num 7)) (mpbid (Lsyl lzIsNatC anl) anr))))))))
		(theorem F lzCodeAtC ((A B S T C class) (q set)) #"A = B /\ S = T -> (pr (lz_ofBlock A S) q e. C <-> pr (lz_ofBlock B T) q e. C)" (proof (by congr)))
		(theorem F lzCodeNat ((C H X B T class) (bound a q b t set) (h #"xSet B") (hT #"xSet T")) #"lz_numbered C /\ lz_codeIn C H X mz (lz_ofBlock B T) -> pNat B"
			`(!! opsUse b (La1i h) (!! opsUse t (La1i hT)
				,(uses '(a) (snd (fst 'anl))
					(uses '(q) (snd 'anr)
						`(mpbid (Lsyl lzIsNatC ,(at 4 1))
							(Lmpd (mpbird (Lsyl lzCodeAtC (iand ,(at 4 1) ,(at 4 2))) ,(fst 'anr)) (Lsyl (!! lzNumberedAt b t q) ,(fst (up 4))))))))))
		(theorem F lzOnTypesC ((G H class)) #"G = H -> yb_types G = yb_types H" (proof (by congr)))
		(theorem F lzOnTypesIs ((G class) (g set)) #"g = G -> xSet (yb_types G)"
			'(!! opsUse t (La1i yl_typesSet) (Lsyl (!! iex t) (mEqTrd anr (Lsyl lzOnTypesC anl)))))
		(theorem F lzOnTypesSet ((G class) (bound g set)) #"xSet G -> xSet (yb_types G)" '(!! eex g lzOnTypesIs))
		(theorem F lzWantsSet ((D class) (h #"xSet D")) #"xSet (lz_wants D)"
			`(ax_mp (yl_setSet h (xSetP ,(num 0) (xSetP (xSetP ,(num 3) ,(num 0)) ,(num 0)))) (!! lzOnTypesSet g)))
		(theorem F lzNoBlockCode ((C H I X A B D class) (Q wff) (bound a q b t y s i k set) (ha #"xSet A") (hb #"xSet B") (hd #"xSet D")) #"lz_numbered C /\ lzIsBlock C H I X (pr A B) D -> Q"
			`(Lsyl (!! lzNoNat a y s i k ha) (Lsyl (!! lzCodeNat a q b t (xSetP ha hb) (lzWantsSet hd)) (iand anl ,(snd (fst 'anr))))))
		(theorem F pub lz_endAt ((Y C H class) (x set)) #"lz_cont Y C H x mz -> lz_word H x lz_isCont /\ lz_codeIn C H x mz lz_atEnd"
			`(Lsyl lzEndRow (lz_contOpenAt ,V ,(num 0))))
		(theorem F lzBlockIs ((Y C H class) (x b d set)) #"pNat b /\ lz_cont Y C H x (pr b d) -> lzIsBlock C H (lz_known Y C H) x b d"
			(split `(Lsyl lzBlockRow (Lsyl (lz_contOpenAt ,V (xSetP ,V ,V)) anr)) 'anr
				`(Lsyl (!! lzNoBlockNat f a y s i k) (iand ,(fst 'anl) anr))))
		(theorem F pub lz_blockAt ((Y C H class) (x b d set)) #"pNat b /\ lz_cont Y C H x (pr b d) -> lz_word H x lz_isCont /\ lz_codeIn C H x mz (lz_ofBlock b (lz_wants d))"
			'(Lsyl anl lzBlockIs))
		(define (by-runner row k-set a-set b-set is)
			(split `(Lsyl ,row (Lsyl (lz_contOpenAt ,V ,k-set) anr))
				`(Lsyl (!! lzNoBlockCode a q b t y s i j ,a-set ,b-set ,V) (iand ,(fst 'anl) anr))
				`(Lsyl ,is anr)))
		(theorem F pub lz_runAt ((Y C H class) (x k set))
			(flat #"lz_numbered C /\ lz_cont Y C H x (pr lm_kRun k) ->
				(lz_word H x lz_isCont /\ lz_codeIn C H x mz lz_atRun) /\ lz_contIn Y C H x u1 k")
			(by-runner 'lzRunRow (tset '((6 . 0) . k)) (num 6) (num 0) '(ax_mp lzHasContIn anim2)))
		(theorem F pub lz_thenAt ((Y C H class) (x f k set))
			(flat #"lz_numbered C /\ lz_cont Y C H x (pr (lm_kThen f) k) ->
				(lz_word H x lz_isCont /\ lz_codeIn C H x mz lz_atThen) /\ (lz_repIn Y C H x u1 f /\ lz_contIn Y C H x u2 k)")
			(by-runner 'lzThenRow (tset '((7 . f) . k)) (num 7) V '(ax_mp (ax_mp lzHasContIn (ax_mp lzHasRep anim)) anim2)))

		# -- A name of a continuation

		(def F local lzNone ((D P class) (dummy q w set)) wff #"~ E. q E. w (pr q w e. D /\ ~ paLT q P)")
		(def F local lzFirst ((D P T V class) (dummy w set)) wff #"A. w (pr P w e. D <-> w = pr T V)")
		(def F local lzTypeIs ((I Z T V class)) wff #"T = ll_value /\ lz_mValue Z V e. I \/ (T = ll_env /\ lz_mEnv Z V e. I \/ T = ll_cont /\ lz_mCont Z V e. I)")
		(def F local lzOneName ((H I X P D class) (dummy v t z set)) wff
			#"E. v E. t E. z (lzFirst D P t v /\ ((lz_slot H X P z /\ lz_mNames X (ms P) D e. I) /\ lzTypeIs I z t v))")
		(def F local lzItemRow ((H I T X P class) (dummy v a z set)) wff
			#"E. v E. a E. z (T = lz_mList X P (lm_pair v a) /\ ((lz_slot H X P z /\ lz_mValue z v e. I) /\ lz_mList X (ms P) a e. I))")
		(theorem F lzItemRowE ((H I T X P class) (bound v a z set))
			#"lzItemRow H I T X P -> E. v E. a E. z (T = lz_mList X P (lm_pair v a) /\ ((lz_slot H X P z /\ lz_mValue z v e. I) /\ lz_mList X (ms P) a e. I))" 'Lid)
		(def F local lzNoneRow ((T X P class) (dummy d set)) wff #"E. d (T = lz_mNames X P d /\ lzNone d P)")
		(theorem F lzNoneRowE ((T X P class) (bound d set)) #"lzNoneRow T X P -> E. d (T = lz_mNames X P d /\ lzNone d P)" 'Lid)
		(define more-text #"E. d E. v E. t E. z ((T = lz_mNames X P d /\ lzFirst d P t v) /\ ((lz_slot H X P z /\ lz_mNames X (ms P) d e. I) /\ lzTypeIs I z t v))")
		(def F local lzOneNameRow ((H I T X P class) (dummy d v t z set)) wff more-text)
		(theorem F lzOneNameRowE ((H I T X P class) (bound d v t z set)) (str "lzOneNameRow H I T X P -> " more-text) 'Lid)
		(theorem F lzPartRowE ((H I T class) (bound x p set))
			#"lz_partRow H I T -> E. x E. p (T = lz_mList x p lm_nil \/ lzItemRow H I T x p \/ lzNoneRow T x p \/ lzOneNameRow H I T x p)" 'Lid)
		(theorem F lzNoneC ((D E P Q class)) #"D = E /\ P = Q -> (lzNone D P <-> lzNone E Q)" (proof (by congr)))
		(theorem F lzOneNameC ((H I X Y P Q D E class)) #"X = Y /\ (P = Q /\ D = E) -> (lzOneName H I X P D <-> lzOneName H I Y Q E)" (proof (by congr)))
		(theorem F lzOneNameIn ((H I X P class) (d set) (bound v t z set))
			#"E. v E. t E. z (lzFirst d P t v /\ ((lz_slot H X P z /\ lz_mNames X (ms P) d e. I) /\ lzTypeIs I z t v)) -> lzOneName H I X P d" 'Lid)
		(theorem F lzNamesRow ((H I class) (x p d set) (bound x1 p1 d1 v1 a1 t1 z1 set)) #"lz_partRow H I (lz_mNames x p d) -> lzNone d p \/ lzOneName H I x p d"
			(let ((is (λ (tree e) (meet '(4 (x . p) . d) tree e))) (list-tree '(3 (x1 . p1) . a1)))
				(uses '(x1 p1) '(!! lzPartRowE x1 p1)
					(open 'anr
						(list '() (clashed (is '(3 (x1 . p1) 0 . 0) 'anr)))
						(list '() (uses '(v1 a1 z1) '(Lsyl (!! lzItemRowE v1 a1 z1) anr) (clashed (is '(3 (x1 . p1) 2 v1 . a1) (fst 'anr)))))
						(list '() (uses '(d1) '(Lsyl (!! lzNoneRowE d1) anr)
								(let ((eq (at-of (is '(4 (x1 . p1) . d1) (fst 'anr)))))
									`(orld (mpbird (Lsyl lzNoneC (iand ,(eq 'd) ,(eq 'p))) ,(snd 'anr))))))
						(list '() (uses '(d1 v1 t1 z1) '(Lsyl (!! lzOneNameRowE d1 v1 t1 z1) anr)
								(let ((eq (at-of (is '(4 (x1 . p1) . d1) (fst (fst 'anr))))))
									`(orrd (mpbird (Lsyl lzOneNameC (iand ,(eq 'x) (iand ,(eq 'p) ,(eq 'd))))
										(Lsyl (!! lzOneNameIn v1 t1 z1) ,(ex '(v1 t1 z1) `(iand ,(snd (fst 'anr)) ,(snd 'anr)))))))))))))

		(theorem F lzNoneE ((D P class) (bound q w set)) #"lzNone D P -> ~ E. q E. w (pr q w e. D /\ ~ paLT q P)" 'Lid)
		(theorem F lzOutC ((D P Q W R S class)) #"Q = R /\ W = S -> ((pr Q W e. D /\ ~ paLT Q P) <-> (pr R S e. D /\ ~ paLT R P))" (proof (by congr)))
		(theorem F lzNoneNot ((D P Q W class) (S wff) (bound q w set) (hq #"xSet Q") (hw #"xSet W")) #"lzNone D P /\ (pr Q W e. D /\ ~ paLT Q P) -> S"
			`(sylc absurd (Lsyl (!! lzNoneE q w) anl)
				,(put-as 'q 'hq (put-as 'w 'hw `(mpbird (Lsyl lzOutC (iand ,(snd 'anl) anr)) ,(snd (up 2)))))))
		(theorem F lzFirstOf ((D P T V class) (bound w set)) #"lzFirst D P T V -> (pr P w e. D <-> w = pr T V)" '(!! eal w))
		(theorem F lzValueAtC ((D P W S class)) #"W = S -> (pr P W e. D <-> pr P S e. D)" (proof (by congr)))
		(theorem F lzFirstIs ((D P T V W class) (bound w set) (hw #"xSet W")) #"lzFirst D P T V /\ pr P W e. D -> W = pr T V"
			`(!! opsUse w (La1i hw)
				(mEqTrd (opsSym anr) (mpbid (Lsyl (!! lzFirstOf w) ,(fst 'anl)) (mpbird (Lsyl lzValueAtC anr) ,(snd 'anl))))))
		(theorem F lzOneNameE ((H I X P D class) (bound v t z set))
			#"lzOneName H I X P D -> E. v E. t E. z (lzFirst D P t v /\ ((lz_slot H X P z /\ lz_mNames X (ms P) D e. I) /\ lzTypeIs I z t v))" 'Lid)
		(theorem F lzTypeKnown ((Y C H Z T V class))
			(flat #"lzTypeIs (lz_known Y C H) Z T V -> T = ll_value /\ lz_rep Y C H Z V \/ (T = ll_env /\ lz_env Y C H Z V \/ T = ll_cont /\ lz_cont Y C H Z V)")
			(let ((k '(ax_mp lz_knownAt anim2))) `(ax_mp (ax_mp ,k (ax_mp ,k orim)) (ax_mp ,k orim))))
		(theorem F lzTypedC ((Y C H X P Q T S V W class)) #"P = Q /\ (T = S /\ V = W) -> (lz_typedIn Y C H X P T V <-> lz_typedIn Y C H X Q S W)" (proof (by congr)))
		(theorem F lzNameAtC ((A B W D class)) #"A = B -> (pr A W e. D <-> pr B W e. D)" (proof (by congr)))
		(theorem F lzNamesC ((I X P Q D class)) #"P = Q -> (lz_mNames X P D e. I <-> lz_mNames X Q D e. I)" (proof (by congr)))
		(theorem F lzNotUnder ((P K class)) #"pNat P /\ pNat K -> ~ paLT (pAdd P K) P" (proof (by lia)))
		(def F local lzNamed ((Y C H X D T V K P class)) wff
			#"pNat P /\ (lz_mNames X P D e. lz_known Y C H /\ pr (pAdd P K) (pr T V) e. D) -> lz_typedIn Y C H X (pAdd P K) T V")
		(def F local lzNameds ((Y C H X D T V K class) (dummy p set)) wff #"A. p lzNamed Y C H X D T V K p")
		(theorem F lzNamedsC ((Y C H X D T V K J class)) #"K = J -> (lzNameds Y C H X D T V K <-> lzNameds Y C H X D T V J)" (proof (by congr)))
		(theorem F lzNamedsAt ((Y C H X D T V K class) (bound p set)) #"lzNameds Y C H X D T V K -> lzNamed Y C H X D T V K p" '(!! eal p))
		(define row `(Lsyl (!! lzNamesRow x1 p1 d1 v1 a1 t1 z1) (Lsyl (lzNamesOpenedAt ,V ,V ,V) ,(fst (snd 'anr)))))
		(theorem F lzNamed0 ((Y C H class) (x d t v p set) (bound q w x1 p1 d1 v1 a1 t1 z1 v2 t2 z2 set)) #"T. -> lzNamed Y C H x d t v mz p"
			`(exp ,(note `(mpbird (Lsyl lzNameAtC (Lsyl lzPlus0 ,(fst 'anr))) ,(snd (snd 'anr)))
				(split `(Lsyl ,row anl)
					`(Lsyl (!! lzNoneNot q w ,V (xSetP ,V ,V)) (iand anr (iand ,(snd 'anl) (Lsyl ordIrrefl ,(fst (snd (up 2)))))))
					(uses '(v2 t2 z2) '(Lsyl (!! lzOneNameE v2 t2 z2) anr)
						(let ((same (at-of (meet '(t . v) '(t2 . v2) `(Lsyl (!! lzFirstIs w (xSetP ,V ,V)) (iand ,(fst 'anr) ,(snd (up 2))))))))
							`(mpbid (Lsyl lzTypedC (iand (Lsyl lzPlus0 ,(fst (snd (up 3)))) (iand (opsSym ,(same 't)) (opsSym ,(same 'v)))))
								(Lsyl (!! iex z2) (iand ,(fst (fst (snd 'anr))) (Lsyl lzTypeKnown ,(snd (snd 'anr))))))))))))
		(theorem F lzNamedS ((Y C H class) (x d t v p k set) (bound q w x1 p1 d1 v1 a1 t1 z1 v2 t2 z2 set)) #"pNat k /\ lzNameds Y C H x d t v k -> lzNamed Y C H x d t v (ms k) p"
			`(exp ,(split row
				`(Lsyl (!! lzNoneNot q w ldrAddSet (xSetP ,V ,V)) (iand anr (iand ,(snd (snd (snd 'anl))) (Lsyl lzNotUnder (iand ,(fst (snd 'anl)) (Lsyl pSuccNat ,(fst (fst 'anl))))))))
				(uses '(v2 t2 z2) '(Lsyl (!! lzOneNameE v2 t2 z2) anr)
					`(!! opsUse q (La1i smMsSet)
						,(note `(Lsyl lzPlusS (iand (iand ,(fst (snd (up 3))) ,(fst (fst (up 3)))) anr))
							(let ((base (up 4)))
								`(mpbid (Lsyl lzTypedC (iand anr (iand ,refl ,refl)))
									(Lmpd (iand (Lsyl lzSucNat (iand ,(fst (snd base)) ,(snd 'anl)))
											(iand (mpbird (Lsyl lzNamesC ,(snd 'anl)) ,(snd (fst (snd (snd (up 2))))))
												(mpbird (Lsyl lzNameAtC anr) ,(snd (snd (snd base))))))
										(Lsyl (!! lzNamedsAt q) ,(snd (fst base))))))))))))
		(theorem F lzNamedsAll ((Y C H class) (x d t v set) (K class) (bound j k p set)) #"pNat K -> lzNameds Y C H x d t v K"
			'(!! interpInd j k lzNamedsC lzNamedsC lzNamedsC lzNamedsC (!! ax_gen p (ax_mp tru (!! lzNamed0 q w x1 p1 d1 v1 a1 t1 z1 v2 t2 z2)))
				(exp (!! iald p (!! lzNamedS q w x1 p1 d1 v1 a1 t1 z1 v2 t2 z2)))))
		(theorem F pub lz_nameAt ((Y C H class) (x b d q t v set))
			#"((pNat b /\ lz_cont Y C H x (pr b d)) /\ (pNat q /\ ~ q = mz)) /\ pr q (pr t v) e. d -> lz_typedIn Y C H x q t v"
			(let ((base (up 3)) (nat-k `(Lsyl indNatCv ,(fst (snd 'anl)))))
				`(Lmpd (Lsyl word_splitNat ,(fst (snd 'anl)))
					(eord (exp (sylc absurd ,(snd (snd (fst 'anl))) anr))
						(!! opsElim k (exp (!! opsUse p (La1i ,(num 1))
							,(note `(mEqTrd (Lsyl lzPlus1 (iand ,nat-k anr)) (opsSym ,(snd (snd 'anl))))
								`(mpbid (Lsyl lzTypedC (iand anr (iand ,refl ,refl)))
									(Lmpd (iand (Lsyl lzOneNat ,(snd 'anl))
											(iand (mpbird (Lsyl lzNamesC ,(snd 'anl)) (Lsyl anr (Lsyl lzBlockIs ,(fst (fst base)))))
												(mpbird (Lsyl lzNameAtC anr) ,(snd base))))
										(Lsyl (!! lzNamedsAt p) (Lsyl (!! lzNamedsAll j1 k1 p1) (Lsyl indNatCv ,(fst (snd (up 2))))))))))))))))
		))
