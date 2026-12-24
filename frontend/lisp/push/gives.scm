# A complete datum goes where it belongs in what is open, for the reader of the pushing as in the grammar. O is the state in which
# the run of the grammar's reader ends
(define-library (frontend lisp push gives)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend sx source tac) tset the)
		(only (frontend lisp source once) grows same-in)
		(only (frontend lisp push intro) close-0 close-1)
		(only (frontend lisp push ops) use-all)
		(only (frontend lisp push letters) mp* head-ne list-ind word is-word word-chars)
		(prefix (only (frontend lisp push classes) F) frontend/lisp/push/classes:)
		(rename (only (frontend lisp push bytes) F text-name) (F bytes)))
	(export F datum-set chars-set nil-set turn-set give-set quote-tree set-of-node)
	(begin
		(define F (unit "frontend/lisp/push/gives"))
		(import-unit F frontend/lisp/push/classes:F)
		(import-unit F bytes)
		(define datum-set 'sxd_trSet)
		(define chars-set 'sxd_spSet)
		(define nil-set (tset '(0 . 0)))
		(define (pair-set a b) `(xSetP ,(num-set 2) (xSetP ,a ,b)))
		(define (turn-set a b w) `(xSetP ,(num-set 22) (xSetP (xSetP ,a ,b) ,w)))
		(define (give-set v) `(xSetP ,(num-set 23) ,v))
		(define (pair a b) `(sylc xPairEq ,a ,b))
		(define (set-of-node name . sets) (fold (λ (acc s) `(ax_mp ,s ,acc)) name sets))
		(define (run-by alone m k n j) `(La1i (ax_mp ,alone (!! lhtAlone r1 ,m ,k ,n ,j))))

		(theorem F lhgRunC ((M K N J A B C D class) (o set)) #"(M = A /\ K = B) /\ (N = C /\ J = D) -> (lhtRun M K N J o <-> lhtRun A B C D o)" (proof (by congr)))
		(theorem F lhgRunId ((bound r set) (M K class) (o set)) #"lhtRun M K M K o" '(ax_mp tru (!! iald r (exp anr))))
		(define (rerun m k n j p) `(mpbird (Lsyl lhgRunC (iand (iand ,m ,k) (iand ,n ,j))) ,p))

		# -- Turning round what was read, the last first
		(def F local lhgTurnOne ((D E K W class) (o set)) wff
			#"sx_isLDatum E -> lhtRun (lr_turn (lpd_datum D) (lpd_datum E) W) K (lr_turn lm_nil (lpd_datum (lps_turn D E)) W) K o")
		(def F local lhgTurns ((D class) (o set) (dummy e k w set)) wff #"A. e A. k A. w lhgTurnOne D e k w o")
		(def F local lhgRevOne ((L E K W class) (o set)) wff
			#"sx_isList sxt_Nat E -> lhtRun (lr_turn (lpd_chars L) (lpd_chars E) W) K (lr_turn lm_nil (lpd_chars (lps_reverse L E)) W) K o")
		(def F local lhgRevs ((L class) (o set) (dummy e k w set)) wff #"A. e A. k A. w lhgRevOne L e k w o")
		(theorem F lhgTurnOneC ((D E K W F J X class) (o set)) #"E = F /\ (K = J /\ W = X) -> (lhgTurnOne D E K W o <-> lhgTurnOne D F J X o)" (proof (by congr)))
		(theorem F lhgRevOneC ((D E K W F J X class) (o set)) #"E = F /\ (K = J /\ W = X) -> (lhgRevOne D E K W o <-> lhgRevOne D F J X o)" (proof (by congr)))
		(theorem F lhgRevsC ((D E class) (o set)) #"D = E -> (lhgRevs D o <-> lhgRevs E o)" (proof (by congr)))
		(generate F (λ (env mutation)
			(map (λ (r) (equation env r))
				'((lhgTurnNilE (E) ((ws_isSet E) (sx_sized (sx_ldNil))) (lps_turn (sx_ldNil) E))
					(lhgTurnPairE (X R E) ((ws_isSet X) (ws_isSet R) (ws_isSet E) (sx_sized (sx_ldPair X R))) (lps_turn (sx_ldPair X R) E))))))
		(define is-set '(La1i ws_setSet))
		(define word-sized '(ax_mp sxt_NatSized sx_isListSized))
		(define (each p) `(!! iald e (!! iald k (!! iald w (exp ,p)))))
		(define (turn= a b w) `(Lsyl lhtTurnC (iand ,a (iand ,b ,w))))
		# nothing is left: NIL that it is, and SAME that the result is what there was
		(define (turn-nil nil same) `(ax_mp tru ,(each (rerun (turn= nil refl refl) refl (turn= refl same refl) refl '(La1i (!! lhgRunId r1))))))
		# 1 item X in front of D: what the item on D and on E is, that the results are the same, and the run behind it
		(define (turn-more x d e on-d on-e same run)
			`(Lsyl (!! lhtRunRun r1) (iand
				,(rerun (turn= on-d refl refl) refl refl refl
					(run-by `(lhtTurn ,x ,d ,e xSetS) (turn-set (pair-set x d) e 'xSetS) 'xSetS (turn-set d (pair-set x e) 'xSetS) 'xSetS))
				,(rerun (turn= refl (sym on-e) refl) refl (turn= refl same refl) refl run))))
		(theorem F lhgTurnsNil ((o set) (bound e k w set)) #"lhgTurns sx_ldNil o"
			(turn-nil '(La1i lpd_datumNil) `(Lsyl lwkDatumC ,(mp* 'lhgTurnNilE is-set '(La1i (ax_mp sx_isLDatum_ldNil sx_isLDatumSized))))))
		(theorem F lhgRevsNil ((o set) (bound e k w set)) #"lhgRevs sx_Nil o"
			(turn-nil '(La1i lpd_charsNil) `(Lsyl lwiCharsC ,(mp* 'lhgRevNilE is-set `(La1i (ax_mp sx_isList_Nil ,word-sized))))))
		(theorem F lhgTurnsAt ((o d x e k w set)) #"lhgTurns d o -> lhgTurnOne d (sx_ldPair x e) k w o"
			(use-all '(e1 k1 w1) (list (the '(sx_ldPair x e) (set-of-node 'sx_ldPair_set 'ws_setSet 'ws_setSet)) 'k 'w) 'lhgTurnOneC))
		(theorem F lhgRevsAt ((o d x e k w set)) #"lhgRevs d o -> lhgRevOne d (sx_Cons x e) k w o"
			(use-all '(e1 k1 w1) (list (the '(sx_Cons x e) (set-of-node 'sx_Cons_set 'ws_setSet 'ws_setSet)) 'k 'w) 'lhgRevOneC))
		(theorem F lhgTurnsPair ((o x d set) (bound e k w set)) #"(sx_isLDatum x /\ sx_isLDatum d) /\ lhgTurns d o -> lhgTurns (sx_ldPair x d) o"
			(let* ((tx '(Lsyl anl (Lsyl anl anl))) (td '(Lsyl anr (Lsyl anl anl))) (on (λ (t) (mp* 'lpd_datumPair tx t))))
				(each (turn-more datum-set datum-set datum-set (on td) (on 'anr)
					`(Lsyl lwkDatumC ,(mp* 'lhgTurnPairE is-set is-set is-set `(Lsyl sx_isLDatumSized ,(mp* 'sx_isLDatum_ldPair tx td))))
					`(Lmpd ,(mp* 'sx_isLDatum_ldPair tx 'anr) (Lsyl lhgTurnsAt (Lsyl anr anl)))))))
		(theorem F lhgRevsCons ((o x l set) (bound e k w set)) #"(x e. sxt_Nat /\ sx_isList sxt_Nat l) /\ lhgRevs l o -> lhgRevs (sx_Cons x l) o"
			(let* ((tx '(Lsyl anl (Lsyl anl anl))) (tl '(Lsyl anr (Lsyl anl anl))) (on (λ (t) (mp* 'lpd_charsCons `(Lsyl sx_isNat_elE ,tx) t)))
					(char `(xSetP ,(num-set 8) sxd_natvSet)))
				(each (turn-more char chars-set chars-set (on tl) (on 'anr)
					`(Lsyl lwiCharsC ,(mp* 'lhgRevConsE is-set is-set is-set `(Lsyl ,word-sized ,(mp* 'sx_isList_Cons tx tl))))
					`(Lmpd ,(mp* 'sx_isList_Cons tx 'anr) (Lsyl lhgRevsAt (Lsyl anr anl)))))))
		(theorem F lhgRevsAll ((o set) (L class)) #"sx_isList sxt_Nat L -> lhgRevs L o" (list-ind 'lhgRevsC '(!! lhgRevsNil e k w) '(!! lhgRevsCons e k w)))

		# -- A whole list, word, string and `#u8(...)`
		(theorem F lhgGiveC ((V W class)) #"V = W -> lr_give V = lr_give W" (proof (by congr)))
		(theorem F lhgTurnsList ((o d k set)) #"lhgTurns d o -> lhgTurnOne d sx_ldNil k mz o" (use-all '(e1 k1 w1) (list (the 'sx_ldNil 'sx_ldNil_set) 'k 0) 'lhgTurnOneC))
		(theorem F lhgTurnsBytes ((o d k set)) #"lhgTurns d o -> lhgTurnOne d sx_ldNil k lt_c8 o" (use-all '(e1 k1 w1) (list (the 'sx_ldNil 'sx_ldNil_set) 'k 56) 'lhgTurnOneC))
		(theorem F lhgRevsWord ((o d k set)) #"lhgRevs d o -> lhgRevOne d sx_Nil k lr_bar o" (use-all '(e1 k1 w1) (list (the 'sx_Nil 'sx_Nil_set) 'k 124) 'lhgRevOneC))
		(theorem F lhgRevsText ((o d k set)) #"lhgRevs d o -> lhgRevOne d sx_Nil k lr_double o" (use-all '(e1 k1 w1) (list (the 'sx_Nil 'sx_Nil_set) 'k 34) 'lhgRevOneC))
		(theorem F lhgRevsHash ((o d k set)) #"lhgRevs d o -> lhgRevOne d sx_Nil k sxt_hash o" (use-all '(e1 k1 w1) (list (the 'sx_Nil 'sx_Nil_set) 'k 35) 'lhgRevOneC))
		# the run RUN to what is turned round onto nothing by NIL, a set by BODY-SET, and then to the datum by MADE, for the mark W
		(define (whole nil run made w body-set)
			`(Lsyl (!! lhtRunRun r1) (iand ,(rerun (turn= refl (if nil `(La1i (ax_mp ,nil Teqcom)) refl) refl) refl refl refl run)
				(Lsyl (!! lhtAlone r1 ,(turn-set nil-set body-set (num-set w)) xSetS ,(give-set datum-set) xSetS)
					(Lsyl (lhtMade ,body-set ,(num-set w) ,datum-set) ,made)))))
		(theorem F lhgList ((o d k set)) #"sx_isLDatum d /\ lhgTurns d o -> lhtRun (lr_turn (lpd_datum d) lm_nil mz) k (lr_give (lpd_datum (lps_turn d sx_ldNil))) k o"
			(whole 'lpd_datumNil '(Lmpd (La1i sx_isLDatum_ldNil) (Lsyl lhgTurnsList anr)) '(La1i lhgMadeList) 0 datum-set))
		(theorem F lhgTurnsShut ((o d e k set)) #"lhgTurns d o -> lhgTurnOne d e k mz o" (use-all '(e1 k1 w1) '(e k 0) 'lhgTurnOneC))
		(theorem F lhgShut ((o d e k set)) #"sx_isLDatum e /\ lhgTurns d o -> lhtRun (lr_turn (lpd_datum d) (lpd_datum e) mz) k (lr_give (lpd_datum (lps_turn d e))) k o"
			(whole #false '(Lmpd anl (Lsyl lhgTurnsShut anr)) '(La1i lhgMadeList) 0 datum-set))
		(theorem F lhgBytes ((o d k set) (L class))
			#"(sx_isLDatum d /\ lhgTurns d o) /\ lps_octets (lps_turn d sx_ldNil) = sx_Some L -> lhtRun (lr_turn (lpd_datum d) lm_nil lt_c8) k (lr_give (lpd_datum (sx_ldBytes L))) k o"
			(whole 'lpd_datumNil `(Lmpd (La1i sx_isLDatum_ldNil) (Lsyl lhgTurnsBytes ,(snd 'anl)))
				`(Lsyl lhgMadeBytes (iand ,(mp* 'lps_turnTy (fst 'anl) '(La1i sx_isLDatum_ldNil)) anr)) 56 datum-set))
		# the letters are numbers by TYPED
		(define (letters typed at made w) (whole 'lpd_charsNil `(Lmpd (La1i sx_isList_Nil) (Lsyl ,at (Lsyl lhgRevsAll ,typed))) made w chars-set))
		(theorem F lhgMadeC ((W B V U class)) #"V = U -> (lr_made W B V <-> lr_made W B U)" (proof (by congr)))
		(theorem F lhgWord ((o l k set)) #"sx_isList sxt_Nat l -> lhtRun (lr_turn (lpd_chars l) lm_nil lr_bar) k (lr_give (lpd_datum (sx_ldSym (lps_reverse l sx_Nil)))) k o"
			(letters 'Lid 'lhgRevsWord `(mpbird (Lsyl lhgMadeC (Lsyl lpd_datumSym ,(mp* 'lps_reverseTy 'Lid '(La1i sx_isList_Nil)))) (La1i lhgMadeWord)) 124))
		(theorem F lhgHash ((o l k set) (D class)) #"sx_isList sxt_Nat l /\ lps_hashed l = sx_Some D -> lhtRun (lr_turn (lpd_chars l) lm_nil sxt_hash) k (lr_give (lpd_datum D)) k o"
			(letters 'anl 'lhgRevsHash '(Lsyl lhgMadeHash lhpHashed) 35))
		# the octets of a string stay below 128
		(def F local lhgAsciiOne ((L E class)) wff #"sx_isList lhbAscii E -> sx_isList lhbAscii (lps_reverse L E)")
		(def F local lhgAsciis ((L class) (dummy e set)) wff #"A. e lhgAsciiOne L e")
		(theorem F lhgAsciiOneC ((L E K class)) #"E = K -> (lhgAsciiOne L E <-> lhgAsciiOne L K)" (proof (by congr)))
		(theorem F lhgAsciisC ((L K class)) #"L = K -> (lhgAsciis L <-> lhgAsciis K)" (proof (by congr)))
		(theorem F lhgAsciisAt ((l set) (E class) (h #"xSet E")) #"lhgAsciis l -> lhgAsciiOne l E" (use-all '(e1) (list (the 'E 'h)) 'lhgAsciiOneC))
		(define nats '(Lsyl anl (Lsyl abs_octSeq lhbBytes)))
		(theorem F lhgAsciisNil ((bound e set)) #"lhgAsciis sx_Nil"
			`(ax_mp tru (!! iald e (exp (mpbird (Lsyl lhbListC ,(mp* 'lhgRevNilE is-set `(La1i (ax_mp sx_isList_Nil ,word-sized)))) anr)))))
		(theorem F lhgAsciisCons ((x l set) (bound e set)) #"(x e. lhbAscii /\ sx_isList lhbAscii l) /\ lhgAsciis l -> lhgAsciis (sx_Cons x l)"
			`(!! iald e (exp (mpbird (Lsyl lhbListC ,(mp* 'lhgRevConsE is-set is-set is-set `(Lsyl ,word-sized (Lsyl ,nats ,(mp* 'sx_isList_Cons '(Lsyl anl (Lsyl anl anl)) '(Lsyl anr (Lsyl anl anl)))))))
				(Lmpd ,(mp* 'sx_isList_Cons '(Lsyl anl (Lsyl anl anl)) 'anr) (Lsyl (lhgAsciisAt ,(set-of-node 'sx_Cons_set 'ws_setSet 'ws_setSet)) (Lsyl anr anl)))))))
		(theorem F lhgAsciisAll ((L class)) #"sx_isList lhbAscii L -> lhgAsciis L" (list-ind 'lhgAsciisC '(!! lhgAsciisNil e) '(!! lhgAsciisCons e)))
		(theorem F lhgAscii ((l set)) #"sx_isList lhbAscii l -> sx_isList lhbAscii (lps_reverse l sx_Nil)"
			'(Lmpd (La1i sx_isList_Nil) (Lsyl (lhgAsciisAt sx_Nil_set) lhgAsciisAll)))
		(theorem F lhgText ((o l k set))
			(str #"sx_isList lhbAscii l -> lhtRun (lr_turn (lpd_chars l) lm_nil lr_double) k (lr_give (lpd_datum (sx_ldTyped " (word text-name) #" (sx_ldBytes (lps_reverse l sx_Nil))))) k o")
			(letters nats 'lhgRevsText '(Lsyl lhgMadeText lhgAscii) 34))

		# -- What is open: X is it for the pushing, A are the datums in the innermost list, F that list, and K is it for the grammar
		(def F local lhgTopOf ((X class)) wff #"X = sx_lnTop")
		(def F local lhgHeadOf ((X A D K F class) (dummy e set)) wff
			(string-append "X = sx_lnList D K /\\ F = lr_open mz A \\/ X = sx_lnOctets D K /\\ F = lr_open lt_c8 A \\/ X = sx_lnTail D K /\\ F = lr_tail A \\/ "
				"E. e ((X = sx_lnShut e D K /\\ F = lr_shut A (lpd_datum e)) /\\ sx_isLDatum e)"))
		(theorem F lhgHeadList ((X A D K F class)) #"X = sx_lnList D K /\ F = lr_open mz A -> lhgHeadOf X A D K F" (with-dummies (e1) (nth-or 0 4 'Lid)))
		(theorem F lhgHeadOctets ((X A D K F class)) #"X = sx_lnOctets D K /\ F = lr_open lt_c8 A -> lhgHeadOf X A D K F" (with-dummies (e1) (nth-or 1 4 'Lid)))
		(theorem F lhgHeadTail ((X A D K F class)) #"X = sx_lnTail D K /\ F = lr_tail A -> lhgHeadOf X A D K F" (with-dummies (e1) (nth-or 2 4 'Lid)))
		(theorem F lhgHeadShut ((X A D K F E class) (he #"xSet E")) #"(X = sx_lnShut E D K /\ F = lr_shut A (lpd_datum E)) /\ sx_isLDatum E -> lhgHeadOf X A D K F"
			(nth-or 3 4
				`(!! xPut e1 he (iand
					(iand ,(tr (fst (fst 'anl)) (mp* 'sx_lnShut_eq (sym 'anr) refl refl)) ,(tr (snd (fst 'anl)) (pair refl (pair refl `(Lsyl lwkDatumC ,(sym 'anr))))))
					(mpbird (Lsyl sx_indCong anr) ,(snd 'anl))))))
		(def F local lhgListOf ((X A D B K F class) (o set)) wff #"(lhgHeadOf X A D K F /\ B = lpd_datum D) /\ ((sx_isLDatum D /\ lhgTurns D o) /\ sx_isLOpen K)")
		(def F local lhgMarkOf ((X K class)) wff #"X = sx_lnMark K /\ sx_isLOpen K")
		(def F local lhgStep ((o i z set) (dummy x a d b k f j set)) wff
			(string-append "E. x E. a (lhgTopOf x /\\ z = pr x (pr a (pr (lr_open u1 a) mz))) \\/ "
				"E. x E. a E. d E. b E. k E. f E. j ((pr k (pr b j) e. i /\\ lhgListOf x a d b k f o) /\\ z = pr x (pr a (pr f j))) \\/ "
				"E. x E. a E. k E. j ((pr k (pr a j) e. i /\\ lhgMarkOf x k) /\\ z = pr x (pr a (pr (lr_mark lr_quote) j)))"))
		(def F local lhgRule ((o set) (dummy i z set)) class #"relationClass i z (lhgStep o i z)")
		(def F local lhgOpen ((o set) (X A K class)) wff #"sx_ind (lhgRule o) (pr X (pr A K))")
		(theorem F lhgStepC ((o i z j x set)) #"i = j /\ z = x -> (lhgStep o i z <-> lhgStep o j x)" (proof (by congr)))
		(theorem F lhgStepAt ((o i z set)) #"iterEdge i z (lhgRule o) <-> lhgStep o i z"
			`(!! relationAt i1 z1 @ exp @ Lsyl lhgStepC (iand ,(eqs 'anl) ,(eqs 'anr))))
		(theorem F lhgListOfC ((X A D B K F Y H E C J G class) (o set))
			#"X = Y /\ (A = H /\ (D = E /\ (B = C /\ (K = J /\ F = G)))) -> (lhgListOf X A D B K F o <-> lhgListOf Y H E C J G o)" (proof (by congr)))
		(theorem F lhgMarkOfC ((X K Y J class)) #"X = Y /\ K = J -> (lhgMarkOf X K <-> lhgMarkOf Y J)" (proof (by congr)))
		(theorem F lhgTopOfC ((X Y class)) #"X = Y -> (lhgTopOf X <-> lhgTopOf Y)" (proof (by congr)))
		(define step '(:steps (by decide lhgTopOf lhgListOf lhgMarkOf (same lhgTopOfC lhgListOfC lhgMarkOfC))))
		(theorem F lhgMore ((o r s y set) (bound z set)) #"A. z (z es. r -> z ec. s) /\ lhgStep o r y -> lhgStep o s y" step)
		(theorem F lhgMono ((o set)) #"sx_mono (lhgRule o)" (grows 'lhgStepAt 'lhgMore))
		(theorem F lhgTopStep ((o x a y i set)) #"lhgTopOf x /\ y = pr x (pr a (pr (lr_open u1 a) mz)) -> lhgStep o i y" step)
		(theorem F lhgTop ((o x a set)) #"lhgTopOf x -> lhgOpen o x a (pr (lr_open u1 a) mz)" (close-0 'lhgStepAt 'lhgTopStep '(x a (0 1 . a) . 0)))
		(theorem F lhgListStep ((o x a d b k f j v z y i set))
			#"((((lhgListOf x a d b k f o /\ v = pr k (pr b j)) /\ z = pr k (pr b j)) /\ y = pr x (pr a (pr f j))) /\ v es. i) /\ z es. i -> lhgStep o i y" step)
		(theorem F lhgListIn ((o x a d b k f j set)) #"lhgListOf x a d b k f o /\ lhgOpen o k b j -> lhgOpen o x a (pr f j)"
			(close-1 'lhgStepAt 'lhgListStep '(x a f . j) 'anl 'anr))
		(define quote-tree (cons 10 (foldr (λ (c r) (ilist 2 (cons 8 c) r)) '(0 . 0) (string->bytes "quote"))))
		(theorem F lhgMarkStep ((o x a k j w z y i set))
			#"((((lhgMarkOf x k /\ w = pr k (pr a j)) /\ z = pr k (pr a j)) /\ y = pr x (pr a (pr (lr_mark lr_quote) j))) /\ w es. i) /\ z es. i -> lhgStep o i y" step)
		(theorem F lhgMarkIn ((o x a k j set)) #"lhgMarkOf x k /\ lhgOpen o k a j -> lhgOpen o x a (pr (lr_mark lr_quote) j)"
			(close-1 'lhgStepAt 'lhgMarkStep `(x a (3 . ,quote-tree) . j) 'anl 'anr))

		(def F local lhgCases ((o set) (X A K class) (dummy d k f j set)) wff
			(string-append "X = sx_lnTop /\\ K = pr (lr_open u1 A) mz \\/ "
				"E. d E. k E. f E. j ((lhgHeadOf X A d k f /\\ ((sx_isLDatum d /\\ lhgTurns d o) /\\ sx_isLOpen k)) /\\ (K = pr f j /\\ lhgOpen o k (lpd_datum d) j)) \\/ "
				"E. k E. j ((X = sx_lnMark k /\\ sx_isLOpen k) /\\ (K = pr (lr_mark lr_quote) j /\\ lhgOpen o k A j))"))
		(theorem F lhgOpenC ((o set) (X A K Y B J class)) #"X = Y /\ (A = B /\ K = J) -> (lhgOpen o X A K <-> lhgOpen o Y B J)" (proof (by congr)))
		(theorem F lhgHeadOfC ((X Y A B D K F class)) #"X = Y /\ A = B -> (lhgHeadOf X A D K F <-> lhgHeadOf Y B D K F)" (proof (by congr)))
		(theorem F lhgInv ((o set) (X A K class) (hx #"xSet X") (ha #"xSet A") (hk #"xSet K")) #"lhgOpen o X A K -> lhgCases o X A K"
			(lets
				# the parts of the edge, whose last one LAST proves to be a set
				((parts (λ (last)
							(let* ((e (tr (sym (snd 'anl)) (snd 'anr))) (one `(xInjD hx (xSetP ha hk) xSetS (xSetP xSetS ,last) ,e)) (two `(xInjD ha hk xSetS ,last ,(snd one))))
								(values (fst one) (fst two) (snd two)))))
					(member `(Lsyl sxuOfAt (sylc (!! sxuSub z) ,(fst (fst 'anl)) ,(fst (fst 'anr))))))
				(with-dummies (d5 k5 f5 j5 k6 j6)
				`(!! sxuInv x i z lhgMono
					,(open '(Lsyl (bi1i lhgStepAt) (Lsyl anr anl))
						(list '(x1 a1)
							(lets ((x a k (parts (tset '((0 1 . a1) . 0)))))
								`(orld (orld (iand ,(tr x (fst 'anr)) ,(tr k (pair (pair refl (pair refl (sym a))) refl)))))))
						(list '(x1 a1 d1 b1 k1 f1 j1)
							(lets ((x a k (parts (tset '(f1 . j1)))) (of (snd (fst 'anr))))
								`(orld (orrd ,(ex '(d1 k1 f1 j1)
									`(iand (iand (mpbird (Lsyl lhgHeadOfC (iand ,x ,a)) ,(fst (fst of))) ,(snd of))
										(iand ,k (mpbid (Lsyl lhgOpenC (iand ,refl (iand ,(snd (fst of)) ,refl))) ,member))))))))
						(list '(x1 a1 k1 j1)
							(lets ((x a k (parts `(xSetP ,(tset (cons 3 quote-tree)) xSetS))) (of (snd (fst 'anr))))
								`(orrd ,(ex '(k1 j1)
									`(iand (iand ,(tr x (fst of)) ,(snd of))
										(iand ,k (mpbird (Lsyl lhgOpenC (iand ,refl (iand ,a ,refl))) ,member))))))))))))

		# -- Giving
		(def F local lhgAt ((D R J class) (o set)) wff #"(sx_isLDatum D /\ lhgTurns D o) /\ (sx_isLOpen R /\ lhgOpen o R (lpd_datum D) J)")
		(def F local lhgGiven ((S V K class) (o set) (dummy e r j set)) wff #"S = sx_lrBad \/ E. e E. r E. j (S = sx_lrAt sx_lkNone e r /\ (lhgAt e r j o /\ lhtRun (lr_give V) K lr_none j o))")
		(theorem F lhgAtC ((D R J E S K class) (o set)) #"D = E /\ (R = S /\ J = K) -> (lhgAt D R J o <-> lhgAt E S K o)" (proof (by congr)))
		(define (eq3 f a b c) `(Lsyl ,f (iand ,a (iand ,b ,c))))
		(theorem F lhgStateC ((T D R U E S class)) #"T = U /\ (D = E /\ R = S) -> sx_lrAt T D R = sx_lrAt U E S" (proof (by congr)))
		(generate F (λ (env mutation)
			(list
				(equation env '(lhgGiveTopE (D S) ((ws_isSet D) (ws_isSet S) (sx_sized (sx_lnTop))) (lps_give D S (sx_lnTop))))
				(equation env '(lhgGiveListE (D S E K) ((ws_isSet D) (ws_isSet S) (ws_isSet E) (ws_isSet K) (sx_sized (sx_lnList E K))) (lps_give D S (sx_lnList E K))))
				(equation env '(lhgGiveOctetsE (D S E K) ((ws_isSet D) (ws_isSet S) (ws_isSet E) (ws_isSet K) (sx_sized (sx_lnOctets E K))) (lps_give D S (sx_lnOctets E K))))
				(equation env '(lhgGiveTailE (D S E K) ((ws_isSet D) (ws_isSet S) (ws_isSet E) (ws_isSet K) (sx_sized (sx_lnTail E K))) (lps_give D S (sx_lnTail E K))))
				(equation env '(lhgGiveShutE (D S A E K) ((ws_isSet D) (ws_isSet S) (ws_isSet A) (ws_isSet E) (ws_isSet K) (sx_sized (sx_lnShut A E K))) (lps_give D S (sx_lnShut A E K))))
				(equation env '(lhgGiveMarkE (D S K) ((ws_isSet D) (ws_isSet S) (ws_isSet K) (sx_sized (sx_lnMark K))) (lps_give D S (sx_lnMark K)))))))

		# -- What opens: the text, a list and a mark
		(define nil-typed-at '(La1i (iani sx_isLDatum_ldNil (!! lhgTurnsNil e1 k1 w1))))
		(define none (num-set 0))
		(define (frame-set w l) `(xSetP ,none (xSetP ,(num-set w) ,l)))
		(define (list-set kind) (set-of-node (string->symbol (str "sx_" kind "_set")) 'ws_setSet 'ws_setSet))
		(define shut-set (set-of-node 'sx_lnShut_set 'ws_setSet 'ws_setSet 'ws_setSet))
		# what opens and what is in it are sets by X-SET and A-SET, A= is for another class of the latter, and K for what is open then
		(define (opening x-set a-set a= k p)
			`(!! opsUse x1 (La1i ,x-set) (!! opsUse a1 (La1i ,a-set) (mpbid ,(eq3 'lhgOpenC (at 2 1) (if a= (tr (at 2 2) (sym `(La1i ,a=))) (at 2 2)) (k (at 2 2))) ,p))))
		# the same for a list, a set by F-SET, inside the one that AROUND is `lhgAt` of. HEAD proves which one it is from 3 equalities
		(define (framed x-set a-set a= f-set head around)
			(let ((around (downs 4 around)))
				(opening x-set a-set a= (λ (a) refl)
					`(!! opsUse f2 (La1i ,f-set) (!! opsUse b1 (La1i ,datum-set)
						(mpbid ,(eq3 'lhgOpenC refl refl (pair (at 4 3) refl)) (Lsyl lhgListIn (iand
							(iand (iand ,(head (at 4 1) (at 4 2) (at 4 3)) anr) (iand ,(fst around) ,(fst (snd around))))
							(mpbird ,(eq3 'lhgOpenC refl 'anr refl) ,(snd (snd around)))))))))))
		# HEAD for ( and `#u8(`
		(define (list-head lemma x a f) `(Lsyl ,lemma (iand ,x ,(tr f (pair refl (pair refl (sym a)))))))
		(define (open-list kind lemma w)
			`(iand ,nil-typed-at (iand ,(mp* (string->symbol (str "sx_isLOpen_" kind)) (fst (fst 'Lid)) (fst (snd 'Lid)))
				,(framed (list-set kind) nil-set 'lpd_datumNil (frame-set w nil-set) (λ (x a f) (list-head lemma x a f)) 'Lid))))
		(theorem F lhgOpenTop ((o set)) #"lhgAt sx_ldNil sx_lnTop (pr (lr_open u1 lm_nil) mz) o"
			`(ax_mp tru (iand ,nil-typed-at (iand (La1i sx_isLOpen_lnTop)
				,(opening 'sx_lnTop_set nil-set 'lpd_datumNil (λ (a) (pair (pair refl (pair refl a)) refl)) `(Lsyl lhgTop ,(at 2 1)))))))
		(theorem F lhgOpenList ((o s r j set)) #"lhgAt s r j o -> lhgAt sx_ldNil (sx_lnList s r) (pr (lr_open mz lm_nil) j) o" (open-list 'lnList 'lhgHeadList 0))
		(theorem F lhgOpenOctets ((o s r j set)) #"lhgAt s r j o -> lhgAt sx_ldNil (sx_lnOctets s r) (pr (lr_open lt_c8 lm_nil) j) o" (open-list 'lnOctets 'lhgHeadOctets 56))
		(theorem F lhgOpenTail ((o s d k j set))
			#"(sx_isLDatum s /\ lhgTurns s o) /\ lhgAt d k j o -> lhgAt s (sx_lnTail d k) (pr (lr_tail (lpd_datum s)) j) o"
			`(iand anl (iand ,(mp* 'sx_isLOpen_lnTail (fst (fst 'anr)) (fst (snd 'anr)))
				,(framed (list-set 'lnTail) datum-set #false `(xSetP ,(num-set 1) ,datum-set) (λ (x a f) `(Lsyl lhgHeadTail (iand ,x ,(tr f (pair refl (sym a)))))) 'anr))))
		(theorem F lhgOpenShut ((o s e d k j set))
			#"((sx_isLDatum s /\ lhgTurns s o) /\ sx_isLDatum e) /\ lhgAt d k j o -> lhgAt s (sx_lnShut e d k) (pr (lr_shut (lpd_datum s) (lpd_datum e)) j) o"
			`(iand ,(fst 'anl) (iand ,(mp* 'sx_isLOpen_lnShut (snd 'anl) (fst (fst 'anr)) (fst (snd 'anr)))
				,(framed shut-set datum-set #false `(xSetP ,(num-set 2) (xSetP ,datum-set ,datum-set))
					(λ (x a f) `(Lsyl (lhgHeadShut xSetS) (iand (iand ,x ,(tr f (pair refl (pair (sym a) refl)))) ,(downs 4 (snd 'anl))))) 'anr))))
		(theorem F lhgOpenMark ((o s r j set)) #"lhgAt s r j o -> lhgAt s (sx_lnMark r) (pr (lr_mark lr_quote) j) o"
			`(iand anl (iand (Lsyl sx_isLOpen_lnMark ,(fst (snd 'Lid)))
				,(opening '(ax_mp ws_setSet sx_lnMark_set) datum-set #false (λ (a) refl)
					`(Lsyl lhgMarkIn (iand (iand ,(at 2 1) ,(fst (snd (up 2)))) (mpbird ,(eq3 'lhgOpenC refl (at 2 2) refl) ,(snd (snd (up 2))))))))))

		(theorem F lhgGivenMake ((o set) (S V K E R N class) (he #"xSet E") (hr #"xSet R") (hn #"xSet N"))
			#"S = sx_lrAt sx_lkNone E R /\ (lhgAt E R N o /\ lhtRun (lr_give V) K lr_none N o) -> lhgGiven S V K o"
			(let ((e (at 3 1)) (r (at 3 2)) (j (at 3 3)))
				`(orrd (!! xPut e1 he (!! xPut r1 hr (!! xPut j1 hn
					(iand ,(tr (fst (up 3)) (eq3 'lhgStateC refl (sym e) (sym r)))
						(iand (mpbird ,(eq3 'lhgAtC e r j) ,(fst (snd (up 3)))) ,(rerun refl refl refl j (snd (snd (up 3))))))))))))
		(theorem F lhgGivenBad ((S V K class) (o set)) #"S = sx_lrBad -> lhgGiven S V K o" (with-dummies (d1 d2 d3) '(orld Lid)))
		(theorem F lhgGiveEnd ((o d s k set) (J N class) (hn #"xSet N"))
			#"((sx_isLDatum d /\ (sx_isLDatum s /\ lhgTurns s o)) /\ (sx_isLOpen k /\ lps_give d s k = sx_lrAt sx_lkNone (sx_ldPair d s) k)) /\ (lhgOpen o k (lm_pair (lpd_datum d) (lpd_datum s)) N /\ lhtRun (lr_give (lpd_datum d)) J lr_none N o) -> lhgGiven (lps_give d s k) (lpd_datum d) J o"
			(let ((td (fst (fst 'anl))) (ts (fst (snd (fst 'anl)))))
				`(Lsyl (lhgGivenMake ,(set-of-node 'sx_ldPair_set 'ws_setSet 'ws_setSet) xSetS hn) (iand ,(snd (snd 'anl)) (iand
					(iand
						(iand ,(mp* 'sx_isLDatum_ldPair td ts) (Lsyl (!! lhgTurnsPair e2 k2 w2) (iand (iand ,td ,ts) ,(snd (snd (fst 'anl))))))
						(iand ,(fst (snd 'anl)) (mpbird ,(eq3 'lhgOpenC refl (mp* 'lpd_datumPair td ts) refl) ,(fst 'anr))))
					,(snd 'anr))))))
		(theorem F lhgGivePlain ((o d s k j set))
			#"(sx_isLDatum d /\ lhgAt s k j o) /\ ~ sx_head k = sym_lnMark -> lhgGiven (lps_give d s k) (lpd_datum d) j o"
			(let* ((typed (fst 'anl)) (before (fst (snd 'anl))) (tk (fst (snd (snd 'anl)))) (v (pair-set datum-set datum-set))
					# K = K' is KIND, by which EQ says what giving there is
					(given (λ (kind eq) (tr (mp* 'lps_giveEq refl refl kind) (tr eq (eq3 'lhgStateC refl refl (sym kind))))))
					# D facts behind, STATE is what giving there is, J is known by IS, REST is behind the innermost list, W is its mark, and OPEN that it
					# is still open
					(done (λ (d state is w rest open)
						(let ((next `(xSetP ,(frame-set w v) ,rest)))
							`(Lsyl (lhgGiveEnd ,next) (iand (iand (iand ,(downs d typed) ,(downs d before)) (iand ,(downs d tk) ,state)) (iand ,open
								,(rerun refl is refl refl
									(run-by `(lhtGiveList ,datum-set ,(num-set w) ,datum-set ,rest) (give-set datum-set) `(xSetP ,(frame-set w datum-set) ,rest) none next))))))))
					# a list is open: the fact before the last one, and the last one is what list it is
					(fact (down 'anr)) (types (snd (fst fact))) (around `(iand ,(fst types) (iand ,(snd types) ,(snd (snd fact)))))
					(is (tr (fst (snd fact)) (pair (snd 'anr) refl)))
					(by (λ (eq kind n) (apply mp* (cons eq (append (make-list n is-set) (list `(mpbid (Lsyl sx_sizedEq ,kind) (Lsyl sx_isLOpenSized ,(downs 2 tk)))))))))
					(listed (λ (lemma w eq)
						(done 2 (given (fst 'anr) (by eq (fst 'anr) 4)) is w 'xSetS
							(framed 'xSetS v #false (frame-set w v) (λ (x a f) (list-head lemma (tr x (downs 4 (fst 'anr))) a f)) around)))))
				(open `(Lsyl (lhgInv xSetS ,datum-set xSetS) ,(snd (snd (snd 'anl))))
					(list '() (done 1 (given (fst 'anr) (mp* 'lhgGiveTopE is-set is-set '(La1i (ax_mp sx_isLOpen_lnTop sx_isLOpenSized)))) (snd 'anr) 1 none
						`(!! opsUse a1 (La1i ,v) (mpbid ,(eq3 'lhgOpenC refl 'anr (pair (pair refl (pair refl 'anr)) refl)) (Lsyl lhgTop ,(fst (down 'anr)))))))
					(list '(d1 k1 f1 j1)
						(open (fst (fst 'anr))
							(list '() (listed 'lhgHeadList 0 'lhgGiveListE))
							(list '() (listed 'lhgHeadOctets 56 'lhgGiveOctetsE))
							(list '()
								(let ((next `(xSetP (xSetP ,(num-set 2) (xSetP ,datum-set ,datum-set)) xSetS)))
									`(Lsyl (lhgGivenMake xSetS ,shut-set ,next) (iand
										,(tr (mp* 'lps_giveEq refl refl (fst 'anr)) (by 'lhgGiveTailE (fst 'anr) 4))
										(iand (Lsyl lhgOpenShut (iand (iand ,(downs 2 before) ,(downs 2 typed)) ,around))
											,(rerun refl is refl refl
												(run-by `(lhtGiveTail ,datum-set ,datum-set xSetS) (give-set datum-set) `(xSetP (xSetP ,(num-set 1) ,datum-set) xSetS) none next)))))))
							(list '(e1) (let ((kind (fst (fst 'anr)))) `(Lsyl lhgGivenBad ,(tr (mp* 'lps_giveEq refl refl kind) (by 'lhgGiveShutE kind 5)))))))
					(list '(k1 j1) `(sylc absurd ,(down 'anr) ,(tr `(Lsyl sx_headEq ,(fst (fst 'anr))) '(La1i sx_headNode)))))))
		(theorem F lhgGivenBack ((bound e r j set) (o set) (S T V W K J class)) #"(S = T /\ lhtRun (lr_give V) K (lr_give W) J o) /\ lhgGiven T W J o -> lhgGiven S V K o"
			(open 'anr
				(list '() `(Lsyl lhgGivenBad ,(tr (fst (fst 'anl)) 'anr)))
				(list '(e r j)
					`(orrd ,(ex '(e r j) `(iand ,(tr (fst (fst 'anl)) (fst 'anr))
						(iand ,(fst (snd 'anr)) (Lsyl (!! lhtRunRun r1) (iand ,(snd (fst 'anl)) ,(snd (snd 'anr)))))))))))

		# -- The marks before a datum, which stand for lists with it
		(def F local lhgQuoted ((D class)) class (str "sx_ldPair (sx_ldSym " (word (string->bytes "quote")) ") (sx_ldPair D sx_ldNil)"))
		(define quote-word (is-word (string->bytes "quote")))
		(define quote-typed `(La1i (ax_mp ,quote-word sx_isLDatum_ldSym)))
		(define nil-typed '(La1i sx_isLDatum_ldNil))
		(define behind-quote (mp* 'sx_isLDatum_ldPair 'Lid nil-typed))
		(theorem F lhgQuotedTy ((D class)) #"sx_isLDatum D -> sx_isLDatum (lhgQuoted D)" (mp* 'sx_isLDatum_ldPair quote-typed behind-quote))
		(theorem F lhgQuotedV ((D class)) #"sx_isLDatum D -> lpd_datum (lhgQuoted D) = lp_two lr_quote (lpd_datum D)"
			(tr (mp* 'lpd_datumPair quote-typed behind-quote)
				(pair refl (pair `(La1i (mEqTr (ax_mp ,quote-word lpd_datumSym) (ax_mp ,(word-chars (string->bytes "quote")) lwkNameC)))
					(tr (mp* 'lpd_datumPair 'Lid nil-typed) (pair refl (pair refl '(La1i lpd_datumNil))))))))
		(def F local lhgGivesOne ((D S R J class) (o set)) wff #"sx_isLDatum D /\ lhgAt S R J o -> lhgGiven (lps_give D S R) (lpd_datum D) J o")
		(def F local lhgGives ((R class) (o set) (dummy d s j set)) wff #"A. d A. s A. j lhgGivesOne d s R j o")
		(theorem F lhgGivesOneC ((D S J E T K R class) (o set)) #"D = E /\ (S = T /\ J = K) -> (lhgGivesOne D S R J o <-> lhgGivesOne E T R K o)" (proof (by congr)))
		(theorem F lhgGivesC ((R S class) (o set)) #"R = S -> (lhgGives R o <-> lhgGives S o)" (proof (by congr)))
		(theorem F lhgGivesAt ((o r d s j set)) #"lhgGives r o -> lhgGivesOne d s r j o" (use-all '(d1 s1 j1) '(d s j) 'lhgGivesOneC))
		(theorem F lhgQuotedSet ((d set)) #"xSet (lhgQuoted d)"
			(set-of-node 'sx_ldPair_set `(ax_mp (ax_mp ,quote-word sx_isLDatum_ldSym) sx_indSet) (set-of-node 'sx_ldPair_set 'ws_setSet 'sx_ldNil_set)))
		(theorem F lhgGivesQuoted ((o r d s j set)) #"lhgGives r o -> lhgGivesOne (lhgQuoted d) s r j o"
			(use-all '(d1 s1 j1) (list (the '(lhgQuoted d) 'lhgQuotedSet) 's 'j) 'lhgGivesOneC))
		(define (each p) `(!! iald d (!! iald s (!! iald j (exp ,p)))))
		(theorem F lhgGivesPlain ((o r set) (bound d s j set)) #"~ sx_head r = sym_lnMark -> lhgGives r o" (each '(Lsyl lhgGivePlain (iand anr anl))))
		(theorem F lhgHeadC ((R S class)) #"R = S -> (~ sx_head R = sym_lnMark <-> ~ sx_head S = sym_lnMark)" (proof (by congr)))
		(theorem F lhgGivesPlainOf ((o set) (R class) (bound r set) (hr #"xSet R") (h #"~ sx_head R = sym_lnMark")) #"lhgGives R o"
			'(ax_mp tru (!! opsUse r (La1i hr) (mpbid (Lsyl lhgGivesC anr) (Lsyl (!! lhgGivesPlain d1 s1 j1) (mpbird (Lsyl lhgHeadC anr) (La1i h)))))))
		(theorem F lhgGivesMark ((o r set) (bound d s j set)) #"sx_isLOpen r /\ lhgGives r o -> lhgGives (sx_lnMark r) o"
			(lets
				((mark-set '(ax_mp ws_setSet sx_lnMark_set)) (at (snd (down 'anr))) (typed (fst (down 'anr))) (rest (fst (up 2)))
					(clash (λ (kind) `(sylc absurd (La1i ,(head-ne 'lnMark kind)) ,(fst 'anr)))))
				(each
					(open `(Lsyl (lhgInv ,mark-set ,datum-set xSetS) ,(snd (snd (snd 'anr))))
						(list '() (clash 'lnTop))
						(list '(d1 k1 f1 j1)
							(open (fst (fst 'anr)) (list '() (clash 'lnList)) (list '() (clash 'lnOctets)) (list '() (clash 'lnTail))
								(list '(e1) `(Lmpd ,(fst 'anr) (exp ,(clash 'lnShut))))))
						(list '(k1 j1)
							`(Lsyl (!! lhgGivenBack e1 r1 j2) (iand
								(iand ,(mp* 'lhgGiveMarkE is-set is-set is-set `(Lsyl sx_isLOpenSized (Lsyl sx_isLOpen_lnMark ,rest)))
									,(rerun refl (fst (snd 'anr)) `(Lsyl lhgGiveC (Lsyl lhgQuotedV ,typed)) refl
										(let ((q (tset quote-tree)))
											(run-by `(lhtGiveMark ,datum-set ,q xSetS) (give-set datum-set) `(xSetP (xSetP ,(num-set 3) ,q) xSetS)
												(give-set (pair-set q (pair-set datum-set nil-set))) 'xSetS))))
								(Lmpd (iand (Lsyl lhgQuotedTy ,typed)
										(iand ,(fst at) (iand ,rest (mpbird ,(eq3 'lhgOpenC `(Lsyl sx_lnMark_inj1 ,(fst (fst 'anr))) refl refl) ,(snd (snd 'anr))))))
									(Lsyl lhgGivesQuoted ,(snd (up 2)))))))))))
		(theorem F lhgGivesAll ((o r set)) #"sx_isLOpen r -> lhgGives r o"
			(let* ((in '(!! sx_abI u v lhgGivesC))
					(plain (λ (set kind) `(!! lhgGivesPlainOf r1 ,set (ax_mp ,(sx-sym-ne kind 'lnMark) (ax_mp ,(tr (sym '(La1i sx_headNode)) 'Lid) con3)))))
					(listed (λ (kind) (let ((set (list-set kind))) `(exp (exp (sylc ,in (La1i ,set) (La1i ,(plain set kind)))))))))
				`(Lsyl (!! sx_abE u v lhgGivesC)
					(!! sx_isLOpenInd a b c
						(ax_mp ,(plain 'sx_lnTop_set 'lnTop) (ax_mp sx_lnTop_set ,in))
						,(listed 'lnList) ,(listed 'lnOctets) ,(listed 'lnTail)
						(exp (exp (exp (sylc ,in (La1i ,shut-set) (La1i ,(plain shut-set 'lnShut))))))
						(exp (sylc ,in (La1i (ax_mp ws_setSet sx_lnMark_set)) (Lsyl (!! lhgGivesMark d1 s1 j1) (iand anl (Lsyl (!! sx_abE u v lhgGivesC) (Lsyl sx_elOf anr))))))))))
		(theorem F lhgGive ((o d s r j set)) #"sx_isLDatum d /\ lhgAt s r j o -> lhgGiven (lps_give d s r) (lpd_datum d) j o"
			`(Lmpd Lid (Lsyl lhgGivesAt (Lsyl lhgGivesAll ,(fst (snd 'anr))))))
		(theorem F lhgGiveC2 ((D E S R J class) (o set)) #"D = E -> (lhgGiven (lps_give D S R) (lpd_datum D) J o <-> lhgGiven (lps_give E S R) (lpd_datum E) J o)" (proof (by congr)))
		(theorem F lhgGiveOf ((D class) (o s r j set)) #"sx_isLDatum D /\ lhgAt s r j o -> lhgGiven (lps_give D s r) (lpd_datum D) j o"
			`(!! opsUse d1 (Lsyl sx_indSet anl) (mpbid (Lsyl lhgGiveC2 anr) (Lsyl lhgGive (iand (mpbird (Lsyl sx_indCong anr) (Lsyl anl anl)) (Lsyl anr anl))))))))
