# What `Lo` of rank 2 knows of the names at the start of a block of the text: the memory has those of its entry
(define-library (backend baseline proof knowslo)
	(import (owl toplevel)
		(core file)
		(only (core mm1) with-dummies)
		(only (model amd64 mem sem) bkM-nat)
		(only (bootstrap sx lib context) tr)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) open ex el-ex leaf)
		(backend object proof tac)
		(only (backend baseline proof made) on from same sym)
		(only (backend baseline proof common) offset)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof quiets) put)
		(prefix (only (backend baseline proof stilllo) same-state) lo-)
		(prefix (only (logic nat peano ops addend) F) logic/nat/peano/ops/addend:)
		(prefix (only (backend baseline proof stilllo) F) backend/baseline/proof/stilllo:)
		(prefix (only (backend baseline proof listsets) F) backend/baseline/proof/listsets:)
		(prefix (only (backend baseline proof opened) F) backend/baseline/proof/opened:)
		(prefix (only (backend baseline proof numbering) F) backend/baseline/proof/numbering:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/knowslo"))
		(import-unit F logic/nat/peano/ops/addend:F)
		(import-unit F backend/baseline/proof/stilllo:F)
		(import-unit F backend/baseline/proof/listsets:F)
		(import-unit F backend/baseline/proof/opened:F)
		(import-unit F backend/baseline/proof/numbering:F)
		(define (str . parts) (flat (foldr string-append "" parts)))
		(define V 'xSetS)
		(define pair `(xSetP ,V ,V))
		(define triple `(xSetP ,V ,pair))
		# a case `E. NAMES R` of a disjunction, whose closed form the context doesn't keep; BODY : G /\ R -> Q
		(define (opened names body) `(Lcom12 ,(el-ex names (leaf body))))
		(define (elims names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (ialds names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))

		# --The memory at such a block
		(theorem F blp_oneMoreNot ((L class)) "pNat L -> ~ pAdd u1 L = mz" (proof (by lia)))
		(theorem F blp_oneLessLia ((L C class)) #"(pNat L /\ pNat C) /\ pAdd u1 L = pAdd u1 C -> L = C" (proof (by lia :cert ((0 1)))))
		(theorem F blp_oneLess ((L C class)) #"pNat L /\ pAdd u1 L = pAdd u1 C -> L = C"
			'(Lsyl blp_oneLessLia (iand (iand anl (Lsyl pAddNatR (mtd (Lsyl blp_oneMoreNot anl) (exp (mEqTrd (Lsyl anr anl) anr))))) anr)))
		(theorem F blp_holdsNames ((A M class) (g p j w d set) (bound c s l g1 a z i j1 w1 d1 set)) "blp_holds A M (blp_state g p j w d) -> blp_booked A M w"
			(named (open 'Lid (list '(c s l g1 a z i j1 w1 d1) `(mpbird (Lsyl blp_stillBooked ,(list-ref (lo-same-state (on 'anr 'anl 'anl) triple triple pair) 3)) ,(on 'anr 'anr 'anr))))))
		(theorem F blp_loItemAt ((A N K E G O W Y class) (m u r set) (bound y s t set) (hY "xSet Y"))
			#"pr m (pr u (pr Y r)) e. blp_lo A N K E G O W -> E. s (((blp_holds A m s /\ blp_blocks A K m u s) /\ (blp_frame A N K m /\ blp_reads A G O W m)) /\ blp_itemGoes E K Y r s)"
			(named `(ax_mp tru ,(wits '((y hY)) '(mpbid (Lsyl (!! blp_loNextFor s) anr) (La1i (!! blp_loNextGoes s t)))))))
		(define (has b s n x) (str "(pr " b " (pr " s " (pr " n " " x #")) e. E /\ (blr_lispBook M A " n " " x #" /\ ~ paLT blc_names (ms (ms " n "))))"))
		(def F local blp_named ((E A M B class) (dummy s n x set)) wff (str "E. s E. n E. x " (has "B" "s" "n" "x")))
		(theorem F blp_namedOf ((E A M B class) (bound s n x set)) (str (has "B" "s" "n" "x") " -> blp_named E A M B") (named (ex '(s n x) 'Lid)))
		(theorem F blp_namedAll ((E A M B class) (bound s n x set)) (str "blp_named E A M B -> E. s E. n E. x " (has "B" "s" "n" "x")) 'Lid)
		(theorem F blp_entryLike ((E B C S X Y class)) #"C = B /\ X = Y -> (pr C (pr S X) e. E <-> pr B (pr S Y) e. E)" (proof (by congr)))
		(theorem F blp_holdsAs ((A M S T class)) "S = T -> (blp_holds A M S <-> blp_holds A M T)" (proof (by congr)))
		(theorem F blp_blockNames ((A N K E G O W X class) (m u r e b set) (bound s t y g h p q j k u5 w m1 z c1 s1 x1 n2 x2 r5 s5 set) (hX "xSet X"))
			#"pNat b /\ pr m (pr u (pr (blt_with (blt_put blc_op_block mz mz (pAdd u1 b) mz mz mz) (pAdd u2 e) X) r)) e. blp_lo A N K E G O W -> blp_named E A m b"
			# opened: 1 the state, 2 that behind the item, 3 what the step says, 4 the entry, 5 the names of the memory
			(let* ((zero (num 0)) (block (num (offset "blc_op-block"))) (item-set `(xSetP (xSetP ,block (xSetP ,zero (xSetP ,zero (xSetP blm_addSet (xSetP ,zero (xSetP ,zero ,zero)))))) (xSetP blm_addSet hX)))
					(says (fst `(Lsyl (blp_stepOut ,block ,zero ,zero blm_addSet ,zero ,zero ,zero blm_addSet hX) (iand (La1i ,(ne (offset "blc_op-block") (offset "blc_op-start"))) ,(on 'anr 'anr)))))
					(books (on 'anr 'anl 'anr 'anr 'anr 'anl)) (held `(Lsyl blp_holdsNames (mpbid (Lsyl blp_holdsAs ,(from 1 'anr 'anl 'anl 'anl)) ,(from 3 'anr 'anl 'anl 'anl)))))
				(with-dummies ,(names-of 10) (open `(Lsyl (!! blp_loItemAt y s t ,item-set) anr) (list '(s) (open (on 'anr 'anr) (list '(t)
					(open `(Lsyl (!! blp_stepSaysAll g h p q j k u5 w m1 z r5 s5) ,says) (list '(g h p q j k u5 w m1 z)
						`(Lmpd (Lmpd ,same ,(pth books 'anl 'anl 'anr)) (eord
							(exp (sylc absurd (Lsyl blp_oneMoreNot ,(from 4 'anl)) anr))
							,(opened '(c1 s1 x1)
								`(Lmpd ,held (eord
									(exp (sylc absurd (La1i (xPairNe ,(num 1))) ,(tr (sym (from 1 'anr 'anr)) 'anr)))
									,(opened '(n2 x2)
										`(Lsyl (!! blp_namedOf s1 n2 x2) (iand
											(mpbid (Lsyl blp_entryLike (iand
													,(sym `(Lsyl blp_oneLess (iand ,(from 5 'anl) ,(from 1 'anr 'anl 'anl))))
													,(snd `(xInjD ,(num 1) ,V ,(num 1) ,pair ,(tr (sym (from 1 'anr 'anr)) (on 'anr 'anl))))))
												,(from 1 'anr 'anl 'anr))
											,(on 'anr 'anr)))))))))))))))))))

		# --What is known there
		(theorem F blr_argsKnows ((M A S L I X Y H class) (bound x z set)) "blr_knows M A S L (blr_args I X Y) -> blr_knows M A S L (blr_args I X H)"
			(named `(!! iald x (exp (Lmpd (Lmpd anr (Lsyl (!! eal x) (Lsyl (!! blr_knowsAll x z) anl))) (!! eximd z (exp (iand anrl
				(Lsyl (bi2i blr_argsAt) (Lmpd (Lsyl (bi1i blr_argsAt) anrr) (eord (exp (orld anr)) (exp (sylc absurd ,(on 'anr 'anl) ,(on 'anl 'anl 'anr))))))))))))))
		(define args "(blr_args I X Y)")
		(define then "(blr_args I X H)")
		(theorem F blp_argsRanked ((M A I X Y H class) (bound s l x y z w t c set) (hM "xSet M") (hY "xSet Y") (hH "xSet H"))
			(str "pr M " args #" e. blr_ranked A /\ (blr_room M A H /\ blr_single H) -> pr M " then " e. blr_ranked A")
			`(Lmpd (Lsyl anl (Lsyl (bi1i (!! blr_rankedIs s l x y hM (blr_argsSet hY))) anl)) (!! opsElim s (!! opsElim l (exp
				(Lsyl (blr_bookIn hM (blr_argsSet hH)) (iand
					(iand ,(on 'anr 'anl) (iand (Lsyl (!! blr_argsSingle x z w) ,(on 'anl 'anr 'anr)) (Lsyl (!! blr_argsKnows x z) ,(on 'anr 'anr 'anr))))
					(Lsyl (!! blr_argsRoom t c) ,(on 'anl 'anr 'anl)))))))))
		(define names (offset "blc_names"))
		(define key-set `(xSetN (ax_mp ,(bkM-nat names) blp_natUp)))
		(define (lows x) (str "(pr mz blc_any_type e. " x #" /\ pr u1 blc_any_type e. " x ")"))
		(define own #"(blr_lispBook M A N W /\ ~ paLT blc_names (ms (ms N)))")
		(theorem F blp_nameRanked ((M A Y N W class) (bound n x i j set) (hM "xSet M") (hY "xSet Y") (hN "xSet N") (hW "xSet W"))
			(str #"pr M Y e. blr_ranked A /\ (" own #" /\ " (lows "W") ") -> pr M (yb_set Y blr_lispKey (pr N W)) e. blr_lispRanked A")
			`(Lsyl (!! blr_rankIn n x hM (abp_setSet hY (xSetP ,key-set (xSetP hN hW))) hN hW) (iand (Lsyl (blr_rankedKey hM hY (xSetP hN hW)) anl)
				(iand (Lsyl (!! blr_putIn i j ,key-set (xSetP hN hW)) (orld (iand ,same ,same))) (iand ,(on 'anr 'anl 'anl) (iand ,(on 'anr 'anl 'anr) ,(on 'anr 'anr)))))))
		(define entered "(pr b (pr s (pr n x)) e. E -> (pNat b /\\ paLT b K) /\\ ((pNat n /\\ paLT n (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1)))))))))))) /\\ (pr mz blc_any_type e. x /\\ pr u1 blc_any_type e. x)))")
		(theorem F blp_entriesEach ((E K class) (bound b s n x set)) (str "blp_entries E K -> A. b A. s A. n A. x " entered) 'anr)
		(theorem F blp_entryLow ((E K class) (bound b s n x set)) (str #"blp_entries E K /\ pr b (pr s (pr n x)) e. E -> " (lows "x"))
			'(Lsyl anr (Lsyl anr (Lmpd anr (Lsyl (!! eal x) (Lsyl (!! eal n) (Lsyl (!! eal s) (Lsyl (!! eal b) (Lsyl (!! blp_entriesEach b s n x) anl)))))))))
		(define (ways s n w) (str "(E. " s " E. " n " E. " w " (pr B (pr " s " (pr " n " " w #")) e. E /\ Y = yb_set (blr_args F X H) blr_lispKey (pr " n " " w #")) \/ (~ E. " w " pr B " w #" e. E /\ Y = blr_args F X H))"))
		(theorem F blp_knowsWays ((E H F X B Y class) (bound s n w set)) (str "blp_knows E H F X B Y -> " (ways "s" "n" "w")) 'Lid)
		(theorem F blp_someEntryC ((E B X Y class)) "X = Y -> (pr B X e. E <-> pr B Y e. E)" (proof (by congr)))
		(theorem F blp_someEntry ((E B X class) (bound w set) (hX "xSet X")) "pr B X e. E -> E. w pr B w e. E" (named (put '(w) '(hX) 'blp_someEntryC 'Lid)))
		(theorem F blp_keySame ((G K V W class)) "V = W -> yb_set G K V = yb_set G K W" (proof (by congr)))
		(theorem F blp_keyIn ((M Y X Ev class)) "Y = X -> (pr M Y e. Ev <-> pr M X e. Ev)" (proof (by congr)))
		(theorem F blp_keyFor ((M Y G K V W Ev class)) #"Y = yb_set G K V /\ V = W -> (pr M Y e. Ev <-> pr M (yb_set G K W) e. Ev)" '(Lsyl blp_keyIn (mEqTrd anl (Lsyl blp_keySame anr))))
		(theorem F pub blp_loKnowsOn ((A V K E G Q W N class)) "blp_entries E N -> blr_knowsOn A E (blr_lispRanked A) (blp_lo A V K E G Q W)"
			(let* ((listed `(ax_mp (iani ,(bkM-nat 2) (iani ,(bkM-nat 64) (iani ,(bkM-nat 64) ,(bkM-nat 0)))) blp_listedSet)) (given (λ (k . steps) (apply from (append (list k 'anr) steps)))) (args `(blr_argsSet ,V))
					# opened: 1 the names that the entry of the block and the memory have
					(ranked (λ (k) `(Lsyl (!! blp_argsRanked s2 l2 x2 y2 z2 w2 t2 c2 ,V ,V ,V) (iand (Lsyl anl (Lsyl (!! blr_rankOut n2 x2 ,V ,args) ,(given k 'anl 'anl))) ,(given k 'anl 'anr))))))
				(with-dummies ,(names-of 4) (ialds '(m h y u r b e x k) `(exp
					,(open `(Lsyl (!! blp_namedAll s1 n1 w1) (Lsyl (!! blp_blockNames s3 t3 y3 g3 h3 p3 v3 j3 k3 u3 w3 m3 z3 c3 s4 x3 n3 x4 r6 s6 ,listed) (iand ,(on 'anr 'anr 'anr 'anl) ,(on 'anr 'anr 'anl)))) (list '(s1 n1 w1)
						`(Lmpd (Lsyl (!! blp_knowsWays s5 n5 w5) ,(given 1 'anr 'anr 'anr)) (eord
							,(opened '(s5 n5 w5)
								`(mpbird (Lsyl blp_keyFor (iand ,(on 'anr 'anr) ,(snd `(xInjD ,V ,pair ,V ,pair (Lsyl (blr_singleThen ,V ,triple ,triple) (iand ,(from 2 'anl 'anl) (iand ,(on 'anr 'anl) ,(from 1 'anr 'anl))))))))
									(Lsyl (!! blp_nameRanked n6 x6 i6 j6 ,V ,args ,V ,V) (iand ,(ranked 2) (iand ,(from 1 'anr 'anr)
										(Lsyl (!! blp_entryLow b s1 n1 w1) (iand ,(from 2 'anl) ,(from 1 'anr 'anl))))))))
							(exp (sylc absurd ,(on 'anr 'anl) (Lsyl (!! blp_someEntry w5 ,triple) ,(from 1 'anr 'anl)))))))))))))
	))
