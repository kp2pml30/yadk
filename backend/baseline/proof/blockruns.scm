# A block in front of what the induction has of its body and of the blocks behind it
(define-library (backend baseline proof blockruns)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) add-theorem)
		(only (backend baseline proof common) offset)
		(backend baseline proof regions)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof branches) at-terms)
		(except (backend baseline proof bodyruns) F)
		(only (backend baseline proof lowruns) S run-set)
		(prefix (only (backend baseline proof lones) F) backend/baseline/proof/lones:)
		(prefix (only (backend baseline proof lastruns) F) backend/baseline/proof/lastruns:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/blockruns"))
		(import-unit F backend/baseline/proof/lones:F)
		(import-unit F backend/baseline/proof/lastruns:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (all-in names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))
		(define (cut p body) `(Lmpd ,p (exp ,body)))
		(define (n k) `(La1i ,(bkM-nat k)))
		# the hypothesis H in a context with D parts more, and the I-th of these
		(define (g d h) `(Lsyl ,h ,(up d)))
		(define (from d i . way) (apply pth (cons (at d i) way)))
		(define (forall vars text) (foldr (λ (v p) (str "A. " (symbol->string v) " " p)) (str "(" (apply text (map symbol->string vars)) ")") vars))
		(define (sets names) (map (λ (v) (list (string->symbol (str "s" (symbol->string v))) (str "xSet " (symbol->string v)))) names))
		(define b-set '((b set)))
		(define lonely "(blr_lonely Ev Cn Lo)")
		(define item "(blt_with Fi E X)")
		(define whole (str "(pr " item " Ra)"))
		(define block-of "(blt_block Fi Ty Tb)")

		# --Where the row of a block writes
		(define behind '(("blocks" "args") ("places" End)))
		(define struct '(("stop" "arena")))
		(define begun '(("blocks-seen" "shift") ("body" "scope")))
		(theorem F bli_beginBehind ((A B C O S class)) "bls_order A B C O S -> blm_less (blr_beginning A B C S) (blr_behind A S)"
			(named `(Lsyl blm_lessAnd (iand blr_writesBehind ,(region-less 'Lid begun behind)))))
		(theorem F bli_beginInner ((A B C O S Z class)) #"bls_order A B C O S /\ blr_between B C Z -> blm_less (blr_beginning A B C S) (blr_inner A B S Z)"
			(named `(Lsyl blm_lessAnd (iand (Lsyl blr_innerWrites Lid) (Lsyl (!! blm_lessThen x y) (iand ,(region-less 'anl begun struct) (Lsyl blr_structInner anl)))))))

		# --Small steps
		(define (kept y m n) (sp "blr_kept A B S Z Eh" y m n))
		(theorem F bli_keptThen ((A B S Z Eh Y K M N O class) (sM "xSet M") (sN "xSet N") (sO "xSet O") (sY "xSet Y") (sK "xSet K")) (str "(" (kept "Y" "M" "N") #" /\ " (kept "K" "N" "O") #") /\ blr_links Eh -> " (kept "Y" "M" "O"))
			(named `(iand (Lsyl blm_sameThen (iand ,(on 'anl 'anl 'anl) ,(on 'anl 'anr 'anl))) (Lmpd (iand ,(on 'anl 'anl 'anr) ,(on 'anl 'anr 'anr)) (Lsyl (blr_linksAt sM sN sO sY sK) anr)))))
		(define last-word (λ (c) (str "mem_raw_loadRel M (pAdd A blf_last_block) u8 " c)))
		(theorem F bli_datedOut ((M A class) (bound g c set)) (str "blr_dated M A -> E. g E. c ((mem_raw_loadRel M (pAdd A blf_gen) u8 g /\\ " (last-word "c") #") /\ ~ paLT c g)") 'Lid)
		(theorem F bli_lastSome ((M A G class) (bound g c set)) (str #"blr_dated M A /\ mem_raw_loadRel M (pAdd A blf_gen) u8 G -> E. c (" (last-word "c") #" /\ ~ paLT c G)")
			(named `(Lmpd (Lsyl (!! bli_datedOut g c) anl) (!! opsElim g (!! eximd c (exp (iand ,(on 'anr 'anl 'anr)
				(mpbid (noteqd ,(congr 'congr_paLT same `(sylc abp_loadUniq ,(on 'anr 'anl 'anl) ,(on 'anl 'anr)))) ,(on 'anr 'anr)))))))))
		(define (dates-at m y) (str "pr " m " " y " e. Ev -> blr_dated " m " A"))
		(define F (at-terms F "bli_datesAt" '(A Ev) '() "blr_dates A Ev" '(m y) '() dates-at))
		(theorem F bli_sumsThen ((C W R T Q class) (bound u v n m k set)) #"bli_sums C W R T /\ bli_sums C W T Q -> bli_sums C W R Q"
			`(Lsyl (!! bli_sumsSet u v n k) ,(all-in '(u v n) `(exp (Lmpd (Lmpd anr (Lsyl (!! bli_sumsAt m xSetS (! xSetS v) xSetS) ,(on 'anl 'anl)))
				(!! opsElim m (exp (Lmpd anr (Lsyl (!! bli_sumsAt k xSetS xSetS xSetS) ,(on 'anl 'anl 'anr))))))))))

		# --What is paid where a block starts that wasn't read yet
		(define F (at-terms F "bli_startedAt" '(M A U) '() "blr_started M A U" '(l) '(e) (λ (l) (str "bly_has U " l " -> E. e (blr_blockWord M A " l #" e /\ blr_odd e)"))))
		(define F (at-terms F "bli_begunOnlyAt" '(A Lo) '() "blr_begunOnly A Lo" '(m u r) '() (λ (m u r) (str "pr " m " (pr " u " " r ") e. Lo -> blr_started " m " A " u))))
		(theorem F bli_freshOut ((M A L E class) (bound e set)) #"blr_fresh M A L E -> E. e (blr_blockWord M A L e /\ ~ blr_odd e)" (named 'anl))
		(theorem F bli_wordOut ((M A L E class)) "blr_blockWord M A L E -> mem_raw_loadRel M (pAdd (pAdd A blc_size_arena) (pMul u8 L)) u8 E" 'Lid)
		(theorem F bli_oddC ((D E class)) "D = E -> (blr_odd D <-> blr_odd E)" (proof (by congr)))
		(theorem F bli_freshUnread ((M A U L E class) (bound e f set) (hL "xSet L")) #"blr_fresh M A L E /\ blr_started M A U -> ~ bly_has U L"
			(named `(Lmpd (Lsyl (!! bli_freshOut e) anl) (!! opsElim e (exp (mtand ,(on 'anr 'anr) (Lmpd (Lmpd anr (Lsyl (!! bli_startedAt f hL) ,(on 'anl 'anl 'anr)))
				(!! opsElim f (exp (mpbid (Lsyl bli_oddC (sylc abp_loadUniq (Lsyl bli_wordOut ,(on 'anr 'anl)) (Lsyl bli_wordOut ,(on 'anl 'anl 'anr 'anl)))) ,(on 'anr 'anr)))))))))))
		(define (frees-text u f) (str "(~ bly_has " u #" L /\ pr " u " " f #" e. Cw) -> E. h ((pNat h /\ pr (blm_and " u #" (blt_block Fi K T)) h e. Cw) /\ ~ paLT " f " (pAdd Q h))"))
		(def F bli_frees ((Cw Fi L K T Q class) (dummy u f h set)) wff (forall '(u f) frees-text))
		(define F (at-terms F "bli_freesAt" '(Cw Fi L K T Q) '() "bli_frees Cw Fi L K T Q" '(u f) '(h) frees-text))
		(theorem F bli_freeSum ((S Fr Q H N M class)) #"((pNat S /\ pNat Fr) /\ (pNat Q /\ pNat H)) /\ ((N = pAdd S Fr /\ M = pAdd S H) /\ ~ paLT Fr (pAdd Q H)) -> ~ paLT N (pAdd Q M)"
			(proof (by lia :cert ((0 -1) (1 1) (2 1)))))
		(theorem F bli_costsFree ((C Cw Fi L K T Q U R N class) (bound s f h m s1 f1 set) (hU "xSet U"))
			#"((~ bly_has U L /\ bli_frees Cw Fi L K T Q) /\ blt_costs C Cw U R N) /\ pNat Q -> E. m (blt_costs C Cw (blm_and U (blt_block Fi K T)) R m /\ ~ paLT N (pAdd Q m))"
			(named `(Lmpd (Lsyl (!! bli_costsOut s f) ,(on 'anl 'anr)) ,(elim '(s f) `(exp
				(Lmpd (Lmpd (iand ,(pth (up 1) 'anl 'anl 'anl) ,(on 'anr 'anl 'anr)) (Lsyl (!! bli_freesAt h hU xSetS) ,(pth (up 1) 'anl 'anl 'anr))) ,(elim '(h) `(exp
					(Lmpd (La1i blm_addSet) (!! eximd m (exp (iand
						(Lsyl (!! bli_costsPut s1 f1 xSetS xSetS) (iand (iand ,(from 3 1 'anl 'anl) ,(from 3 2 'anl 'anr)) (iand (iand ,(from 3 1 'anr 'anl 'anl) ,(from 3 2 'anl 'anl)) ,(at 3 3))))
						(Lsyl bli_freeSum (iand (iand ,(from 3 1 'anr 'anl) (iand ,(pth (up 3) 'anr) ,(from 3 2 'anl 'anl))) (iand (iand ,(from 3 1 'anr 'anr) ,(at 3 3)) ,(from 3 2 'anr))))))))))))))))
		(theorem F bli_noChange ((K Q class)) #"pNat K /\ pAdd mz K = Q -> K = Q" (proof (by lia :cert ((0 1)))))

		# --What `Lo` and `Ev` give where the block starts
		(define (reads-text n k t) (str "(blm_same (blr_beginning A B C S) M " n #" /\ blr_begins M " n " A Nb L) -> pr " n " (pr (blm_and U (blt_block F " k " " t ")) R) e. Lo"))
		(def F local bli_reads ((M A B C S Nb Lo U F R L class) (dummy n k t set)) wff (forall '(n k t) reads-text))
		(define F (at-terms F "bli_readsAt" '(M A B C S Nb Lo U F R L) '() "bli_reads M A B C S Nb Lo U F R L" '(n k t) '() reads-text))
		(define (goes-text m u f e x r l)
			(str "(pr " m " (pr " u " (pr (blt_with " f " " e " " x ") " r #")) e. Lo /\ blt_starts " f " " l ") -> (blr_fresh " m " A " l " " e #" /\ A. n A. k A. t ((blm_same (blr_beginning A B C S) " m #" n /\ blr_begins " m " n A Nb " l
				") -> pr n (pr (blm_and " u " (blt_block " f " k t)) " r ") e. Lo))"))
		(define F (at-terms F "bli_blocksGoAt" '(A B C S Nb Lo) '() "blr_blocksGo A B C S Nb Lo" '(m u f e x r l) '(n k t) goes-text))
		(theorem F bli_readsSet ((M A B C S Nb Lo U F R L class) (bound n k t set)) (str (forall '(n k t) reads-text) " -> bli_reads M A B C S Nb Lo U F R L") 'Lid)
		(define F (add-theorem F 'bli_startsAt `((A B C S Nb Lo M U F E X R L class) (bound n k t set) ,@(sets '(M U F E X R L)))
			#"blr_blocksGo A B C S Nb Lo /\ (pr M (pr U (pr (blt_with F E X) R)) e. Lo /\ blt_starts F L) -> blr_fresh M A L E /\ bli_reads M A B C S Nb Lo U F R L"
			(let ((there `(Lmpd anr (Lsyl (!! bli_blocksGoAt n k t sM sU sF sE sX sR sL) anl)))) `(iand ,(fst there) (Lsyl (!! bli_readsSet n k t) ,(snd there))))))
		(define (names-text m n h f e x v l)
			(str "((pr " m " " h #" e. Ev /\ pr (pr " h " (blt_with " f " " e " " x ")) " v #" e. En) /\ ((blt_starts " f " " l #" /\ blr_fresh " m " A " l " " e #") /\ (blm_same (blr_beginning A B C S) " m " " n #" /\ blr_begins " m " " n " A Nb " l
				"))) -> (pr " n " " v #" e. Ev /\ pr " h " (pr " m " " n ") e. Eh)"))
		(define F (at-terms F "bli_namesGoAt" '(A B C S Nb Ev Eh En) '() "blr_namesGo A B C S Nb Ev Eh En" '(m n h f e x v l) '() names-text))

		# --The state at the start of the body
		(define rooms-of (λ (r q g) (sp "blr_rooms C Z Co Cc Cb" r q g)))
		(define coming #"(blr_coming M A S Zs Dp Ra /\ (mem_raw_loadRel M (pAdd A blf_body) u8 mz /\ (pr M Y e. Ev /\ pr M (pr U (pr (blt_with Fi E X) Ra)) e. Lo)))")
		(define start-hyps
			`((hOrder "Gi -> bls_order A B C O S") (hBz "Gi -> blr_between B C Z") (hF "Gi -> blt_starts Fi Bk") (hEn "Gi -> pr (pr Y (blt_with Fi E X)) Yn e. En") (hBlocks "Gi -> blr_blocksGo A B C S Nb Lo")
				(hNames "Gi -> blr_namesGo A B C S Nb Ev Eh En") (hLone "Gi -> blr_lone Cn Ev Lo") (hKnown ,(str "Gi -> " coming))))
		(define read-un (str "(blm_and U " block-of ")"))
		(define F (add-theorem F 'bli_started
			`((Gi wff) (M N A B C O S Z Nb Zs Dp Ev Eh En Lo Cn Co Cc Cb Fi E X Bk Ty Tb Ra Y Yn U Q Rn class) (bound n k t u f e x r m y set) ,@(sets '(M N U Fi E X Bk Ty Tb Ra Y Yn)) (sBl ,(str "xSet " block-of))
				,@start-hyps (hSame #"Gi -> blm_same (blr_beginning A B C S) M N /\ blr_begins M N A Nb Bk") (hOpen "Gi -> mem_raw_loadRel N (pAdd A blf_body) u8 u1") (hRooms ,(str "Gi -> " (rooms-of "Ra" "Q" "Rn"))))
			(str "Gi -> " (sp "blr_body N A C S Z Zs Dp Ev" lonely "Co Cc Cb u1 Ra Ra Yn" read-un "Q Rn") #" /\ " (kept "Y" "M" "N"))
			(let* ((lo (pth 'hKnown 'anr 'anr 'anr)) (ev (pth 'hKnown 'anr 'anr 'anl)) (starts `(Lsyl (!! bli_startsAt n k t sM sU sFi sE sX sRa sBk) (iand hBlocks (iand ,lo hF))))
					(names `(Lmpd (iand (iand ,ev hEn) (iand (iand hF ,(fst starts)) hSame)) (Lsyl (bli_namesGoAt sM sN sY sFi sE sX sYn sBk) hNames)))
					(read `(Lsyl (!! bli_lonelyBehind u f e x r m y sM sN sU (xSetP sFi (xSetP sE sX)) (blm_andSet sU sBl) sRa) (iand (iand hLone ,lo) (Lmpd hSame (Lsyl (bli_readsAt sN sTy sTb) ,(snd starts)))))))
				`(iand (iand (iand (Lmpd ,(fst 'hKnown) (Lsyl blr_comingKeep (iand hOrder (Lsyl blm_sameLess (iand (Lsyl bli_beginBehind hOrder) ,(fst 'hSame)))))) (iand hOpen (iand ,(fst names) ,read))) hRooms)
					(iand (Lsyl blm_sameLess (iand (Lsyl bli_beginInner (iand hOrder hBz)) ,(fst 'hSame))) ,(snd names))))))

		# --The row of a block, and `next` with its body
		(define (heads-of j v m g i q h s d w z f r k c rn pc jc steps) (sp "blr_heads" j v "Vf" m "A B C O S" g i q h s d w z f r "Ls Ad Nb" k "Fi E X Bk Ty Dn" c rn pc jc "bln_go P L R" steps "b"))
		(define heads-given (λ (steps)
			(str #"(((blm_ready P L M A " steps #" /\ (blr_item M A S Fi E X /\ blr_labelled M A Nb Fi)) /\ " (all-of "V" "M" "G" "H" "W" "Z" "F" "mz" "K" "Sr" "D" "I" "Q" "Rg") #") /\ (((blt_starts Fi Bk /\ blt_address Ls Bk (pAdd Ad I)) /\ blt_params Ty E X Dn) /\ "
				"((blr_fresh M A Bk E /\\ (" (last-word "Lb") #" /\ ~ paLT Lb G)) /\ ((Rg = pAdd Kc Rn /\ pNat Rn) /\ ~ paLT Kc E))))")))
		(define heads-post #"((blm_same (blr_beginning A B C S) M m /\ blr_begins M m A Nb Bk) /\ mem_raw_loadRel m (pAdd A blf_body) u8 u1)")
		(define (body-state v m k) (all-of v m "(pAdd Lb u1)" "H" "W" "Z" "F" "mz" k "(bl_enter Ty)" "Dn" "I" "Q" "Rn"))
		(define F (add-theorem F 'bli_headsOut `((J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Fi E X Bk Ty Dn Lb Rn Pc Kc P L R N class) (b set) (bound m v k set))
			(str (heads-of "J" "V" "M" "G" "I" "Q" "H" "Sr" "D" "W" "Z" "F" "Rg" "K" "Lb" "Rn" "Pc" "Kc" "N") " -> ((" (heads-given "N") #" /\ A. m A. v A. k ((" (body-state "v" "m" "k") #" /\ " heads-post ") -> " (goal-at "bln_next" "m" "N") ")) -> "
				(goal-at "bln_go" "M" "(pAdd Pc N)") ")") (named 'Lid)))
		(define (body-ends m) (sp "blr_ends J Vf" m "A B C O S (pAdd Lb u1) Ib H W Z F Ls Ad Nb Ku Zs Dp Ev Eh" lonely "Co Cc Cb Yn Rb (blm_and" read-un "Xb) Rn Wb P L R N b"))
		(define body-goes (str "Gi -> bli_goes J Vf A B C O S Z Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh " lonely " Co Cc Cb Ct Cw P L R (bl_enter Ty) Dn Yn Ra I (pr Tb Xb) Rb Ib b"))
		(define turns-hyp (str "Gi -> bli_turns J Vf A B C O S Ls Ad Nb Kw Kp Kq Zs Dp Ev Eh " lonely " Co Cc Cb P L R b"))
		(define pays-hyp #"Gi -> blt_paysEnter Ct Kp Kq /\ pNat Kw")
		(define rows-hyps
			`((hKp ,pays-hyp) (hT ,turns-hyp) (hLink "Gi -> blr_links Eh") (hB ,body-goes) (hRowed #"Gi -> blr_rowed J A L /\ blr_says A Nb Lo") (hWork "Gi -> blr_work M A S Fi E X") (hParams #"Gi -> blt_address Ls Bk (pAdd Ad I) /\ blt_params Ty E X Dn")
				(hLast ,(str "Gi -> " (last-word "Lb") #" /\ ~ paLT Lb G")) (hAll ,(str "Gi -> " (all-of "V" "M" "G" "H" "W" "Z" "F" "mz" "K" "Sr" "D" "I" "Q" "(pAdd Kc Rn)"))) (hChange #"Gi -> pNat Rn /\ ~ paLT Kc E") (hRooms ,(str "Gi -> " (rooms-of "Ra" "Q" "Rn")))))
		(define steps-in "(pAdd Wa N)")
		(define go-args '(J V Vf M A B C O S G I Q H Sr D W Z F Ls Ad Nb K Kw Ku Kp Kq Zs Dp Ev Eh En Lo Cn Co Cc Cb Ct Cw Fi E X Bk Ty Tb Dn Lb Ra Rb Y Yn U Xb Ib Rn Kc Pc Wa Wb P L R N))
		(define go-sets (append (sets '(M G H W Z F U Fi E X Bk Ty Tb Dn Ra Y Yn I Xb Q Rn Wa Wb N)) `((sBl ,(str "xSet " block-of)) (sTe "xSet (bl_enter Ty)"))))
		# mm0-c takes at most 55 bound variables in a theorem, so the lemmas share the names of what they hide
		(define start-names '(n1 k1 t1 uh f1 e1 x1 r1 m1 y1))
		(theorem F bli_startsLow ((F K class) (bound n a c d v s i set) (hK "xSet K")) "blt_starts F K -> blt_isLow F"
			`(Lmpd (!! bli_startAs n a c d v s hK) (!! opsElim s (exp (!! opsUse i ,(n 0) (Lsyl (!! bli_lowSet i s) (mpbird (Lsyl bli_lowC ,(on 'anr 'anr)) (iand ,(on 'anl 'anr) (La1i ,(bkM-lt 0 (offset "blc_up")))))))))))
		(define given-names (take start-names 7))
		(define given-args (filter (λ (x) (not (eq? x 'Pc))) go-args))
		(define more-hyps `((hNats #"Gi -> pNat Wa /\ pNat N") (hReady "Gi -> blm_ready P L M A N")))
		(define F (add-theorem F 'bli_headGiven
			`((Gi wff) (,@given-args class) (b set) (bound ,@given-names set) ,@go-sets ,@start-hyps ,@rows-hyps ,@more-hyps)
			(str "Gi -> " ((λ (Rg) (str #"(((blm_ready P L M A " steps-in #" /\ (blr_item M A S Fi E X /\ blr_labelled M A Nb Fi)) /\ " (all-of "V" "M" "G" "H" "W" "Z" "F" "mz" "K" "Sr" "D" "I" "Q" Rg) #") /\ (((blt_starts Fi Bk /\ blt_address Ls Bk (pAdd Ad I)) /\ blt_params Ty E X Dn) /\ "
				"((blr_fresh M A Bk E /\\ (" (last-word "Lb") #" /\ ~ paLT Lb G)) /\ ((" Rg #" = pAdd Kc Rn /\ pNat Rn) /\ ~ paLT Kc E))))")) "(pAdd Kc Rn)"))
			(let* ((lo (pth 'hKnown 'anr 'anr 'anr)) (nat-in '(sylc pAddNat (Lsyl anl hNats) (Lsyl anr hNats))))
				`(iand (iand (iand (Lsyl blr_allReady (iand (iand hReady ,nat-in) hAll))
							(iand (Lsyl bli_lowItem (iand hWork (Lsyl (!! bli_startsLow ,@given-names sBk) hF))) (Lmpd ,lo (Lsyl (blr_saysAt sM sU sFi sE sX sRa) ,(snd 'hRowed)))))
						hAll)
					(iand (iand (iand hF ,(fst 'hParams)) ,(snd 'hParams))
						(iand (iand (Lsyl anl (Lsyl (!! bli_startsAt n1 k1 t1 sM sU sFi sE sX sRa sBk) (iand hBlocks (iand ,lo hF)))) hLast) (iand (iand ,same ,(fst 'hChange)) ,(snd 'hChange))))))))
		(define inner-names `(m v k ,@start-names))
		(define inner-hyps
			`((hMost "Gi -> paLT Ib blc_most") (hSum ,(str "Gi -> blt_costs Ct Cw " read-un #" Ra Wa /\ blt_costs Ct Cw (blm_and " read-un " Xb) Rb Wb"))
				(hEnd ,(str "Gi -> A. m (" (kept "Y" "M" "m") " -> " (body-ends "m") ")"))))
		(define F (add-theorem F 'bli_headInner
			`((Gi wff) (,@given-args class) (b set) (bound ,@inner-names set) ,@go-sets ,@start-hyps ,@rows-hyps ,@more-hyps ,@inner-hyps)
			(str #"Gi -> A. m A. v A. k ((" (body-state "v" "m" "k") #" /\ " heads-post ") -> " (goal-at "bln_next" "m" steps-in) ")")
			(let* ((lo (pth 'hKnown 'anr 'anr 'anr)) (nat-in '(sylc pAddNat (Lsyl anl hNats) (Lsyl anr hNats)))
					(l1 (λ (h) `(Lsyl ,h anl))) (l2 (λ (h) `(Lsyl ,h ,(up 2))))
					(state `(!! bli_started ,@start-names sM ,S sU sFi sE sX sBk sTy sTb sRa sY sYn sBl ,@(map (λ (h) (l1 (car h))) start-hyps) ,(on 'anr 'anr 'anl) ,(on 'anr 'anr 'anr) ,(l1 'hRooms)))
					(next `(bli_next ,S blm_addSet sH sW sZ sF ,(num 0) sTe sDn sYn sI sTb sXb (blm_andSet sU sBl) sQ sRn sWa sWb blm_addSet sN ,(l2 'hKp) ,(l2 'hT) ,(l2 'hLink) ,(l2 'hB)
						(iand (Lsyl blr_allReady (iand (iand ,(l2 'hReady) ,(l2 nat-in)) ,(on 'anl 'anr 'anl))) ,(l2 '(Lsyl anr hNats))) (iand ,(l2 '(Lsyl anl hRowed)) (Lsyl (!! blr_lonelySays ,@(take start-names 8)) ,(l2 '(Lsyl anr hRowed))))
						,(l2 'hBz) ,(l2 'hMost) ,(l2 'hSum) (La1i (ax_mp tru (!! bli_unfusedNone x1 f1)))
						(Lsyl (bli_insideSetAt ,S ,S sTe sDn sI sQ sRn) (iand (iand ,(on 'anl 'anr 'anl) (La1i (ax_mp (ax_mp tru blr_dueNone) anr))) ,(on 'anr 'anl)))
						(Lmpd ,(on 'anr 'anr) (Lsyl (!! eal m) ,(l2 'hEnd))))))
				(all-in '(m v k) `(exp ,(cut state next))))))
		(define F (add-theorem F 'bli_headGo
			`((Gi wff) (,@go-args class) (b set) (bound ,@inner-names set) ,@go-sets ,@start-hyps ,@rows-hyps ,@more-hyps ,@inner-hyps
				(hRow ,(str "Gi -> " (heads-of "J" "V" "M" "G" "I" "Q" "H" "Sr" "D" "W" "Z" "F" "(pAdd Kc Rn)" "K" "Lb" "Rn" "Pc" "Kc" steps-in))))
			(str "Gi -> " (goal-at "bln_go" "M" (sp "(pAdd Pc" (str steps-in ")"))))
			(let ((given (map car (append go-sets start-hyps rows-hyps more-hyps))))
				`(Lmpd (iand (!! bli_headGiven ,@given-names ,@given) (!! bli_headInner ,@inner-names ,@given ,@(map car inner-hyps))) (Lsyl (!! bli_headsOut m v k) hRow)))))

		# --The blocks between 2 arms, and what comes behind them, where the names are those of the member if a block is next
		(define gap-vars '(m g a s d y z))
		(define (from-of m a i s d g lo bw is y u) (sp "blr_from J Vf" m "A B C O S" a i "H" s d "W Z F" g "Ls Ad Nb Zs Dp Ev" lo "Co Cc Cb" bw is is y u))
		(define (till-of m c y un g nc steps) (sp "blr_till J Vf" m "A B C O S" c "Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb bln_next mz" y "Js" un g nc "P L R" steps "b"))
		(define (any-text m g a s d y z)
			(str "(" (sp "blm_ready P L" m "A" z) #" /\ ((" (from-of m a "I" s d g "Lo" "mz" "Is" y "Un") #" /\ (bli_ahead (pr Un Is) -> pr " m #" Y e. Ev)) /\ A. c " (till-of m "c" y "(blm_and Un Xb)" g "Nc" z) ")) -> " (goal-at "bln_next" m (sp "(pAdd Na" (str z ")")))))
		(define any-args '(J Vf A B C O S I Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Un Is Js Xb Na Nc P L R))
		(define (any-of i h w f u is xb na) (sp "bli_named J Vf A B C O S" i "Ij" h w "Z" f "Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y" u is "Js" xb na))
		(def F bli_named ((J Vf A B C O S I Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Un Is Js Xb Na Nc P L R class) (b set) (dummy m g a s d y c z set)) wff (forall gap-vars any-text))
		(define any-is (str (any-of "I" "H" "W" "F" "Un" "Is" "Xb" "Na") " Nc P L R b"))
		(define F (at-terms F "bli_namedAt" any-args b-set any-is gap-vars '(c) any-text))
		(define F (add-theorem F 'bli_namedSet `((,@any-args class) (b set) (bound ,@gap-vars c set)) (str (forall gap-vars any-text) " -> " any-is) (named 'Lid)))
		(define blocks-args '(J Vf A B C O S Z Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Y Ra I X Js Ij))
		(define (blocks-of ra i x) (sp "bli_blocks J Vf A B C O S Z Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Y" ra i x "Js Ij b"))
		(define (blocks-text h w f u a c)
			(str #"(((blr_rowed J A L /\ blr_says A Nb Lo) /\ blr_between B C Z) /\ (paLT Ij blc_most /\ (blt_costs Ct Cw " u " Ra " a #" /\ blt_costs Ct Cw (blm_and " u " X) Js " c "))) -> " (any-of "I" h w f u "Ra" "X" a) " " c " P L R b"))
		(define blocks-first #"(((pNat I /\ pNat Ij) /\ ~ paLT Ij I) /\ bli_sums Ct Cw Ra Js)")
		(define sum-vars '(h w f u a c))
		(def F bli_blocks ((J Vf A B C O S Z Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Y Ra I X Js Ij class) (b set) (dummy h w f u a c set)) wff (str blocks-first #" /\ " (forall sum-vars blocks-text)))
		(define F (add-theorem F 'bli_blocksFirst `((,@blocks-args class) (b set) (bound ,@sum-vars set)) (str (blocks-of "Ra" "I" "X") " -> " blocks-first) (named 'anl)))
		(define F (add-theorem F 'bli_blocksSet `((,@blocks-args class) (b set) (bound ,@sum-vars set)) (str blocks-first #" /\ " (forall sum-vars blocks-text) " -> " (blocks-of "Ra" "I" "X")) (named 'Lid)))
		(def F local bli_anyblocks ((J Vf A B C O S Z Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Y Ra I X Js Ij class) (b set) (dummy h w f u a c set)) wff (forall sum-vars blocks-text))
		(define anyblocks "bli_anyblocks J Vf A B C O S Z Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Ct Cw P L R Y Ra I X Js Ij b")
		(define F (add-theorem F 'bli_blocksRest `((,@blocks-args class) (b set) (bound ,@sum-vars set)) (str (blocks-of "Ra" "I" "X") " -> " (forall sum-vars blocks-text)) (named 'anr)))
		(define F (add-theorem F 'bli_blocksAny `((,@blocks-args class) (b set)) (str (blocks-of "Ra" "I" "X") " -> " anyblocks) (named 'bli_blocksRest)))
		(define F (at-terms F "bli_blocksAt" blocks-args b-set anyblocks sum-vars '() blocks-text))

		# --What comes behind the blocks, from a later memory with fewer changes
		(define (tills-of m y rr steps) (sp "bli_tills J Vf" m "A B C O S Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb" y "Js Un" rr "Nc P L R" steps "b"))
		(define till-text (λ (m y rr steps) (str "A. c " (till-of m "c" y "Un" rr "Nc" steps))))
		(define tills-names '(J Vf M N A B C O S Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y K Js Un Rr Rn Kc Nc P L R Nn))
		(define late-text (λ (m s d g e y) (str "(" (from-of m "c" "Ij" s d g "Lo" "mz" "Js" y "Un") #" /\ (" (kept "K" "N" m) #" /\ (pNat " e #" /\ pAdd " g " " e " = Rn))) -> "
			(goal-at "bln_next" m (str "(pAdd (pAdd Nc (pMul Ku " e ")) (pAdd (pMul Ku Kc) Nn))")))))
		(define F (add-theorem F 'bli_tillSet `((,@(filter (λ (x) (not (memq x '(M Y Rr)))) tills-names) class) (b c set) (bound m s d g e y set)) (str (forall '(m s d g e y) late-text) " -> " (till-of "N" "c" "K" "Un" "Rn" "Nc" "(pAdd (pMul Ku Kc) Nn)")) (named 'Lid)))
		(define F (add-theorem F 'bli_tillsMove `((,@tills-names class) (b set) (bound c m s d g e y v k q set) ,@(sets '(M N Y K)))
			(str "(((" (kept "Y" "M" "N") #" /\ blr_links Eh) /\ (((pNat Ku /\ pNat Kc) /\ (pNat Nc /\ pNat Nn)) /\ pAdd Kc Rn = Rr)) /\ " (tills-of "M" "Y" "Rr" "Nn") ") -> " (till-text "N" "K" "Rn" "(pAdd (pMul Ku Kc) Nn)"))
			(let* ((nats (λ steps (apply on (append '(anl anl anr anl) steps)))) (ku (nats 'anl 'anl)) (kc (nats 'anl 'anr)) (gone (on 'anr 'anr 'anr)) (e (fst gone)))
				`(!! iald c (Lsyl (!! bli_tillSet m s d g e y) ,(all-in '(m s d g e y) `(exp
					(mpbid ,(congr 'congr_blp_ok same same same same same same same
							`(Lsyl bli_endsSteps (iand (iand ,(nats 'anr) (iand (sylc pMulNat ,ku ,e) (sylc pMulNat ,ku ,kc))) (Dmuladd ,ku ,e ,kc))))
						(Lmpd (iand ,(on 'anr 'anl) (iand (Lsyl (bli_keptThen sM sN ,S sY sK) (iand (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anr 'anr 'anl)) ,(on 'anl 'anl 'anl 'anr)))
								(iand (sylc pAddNat ,e ,kc) (Lsyl bli_endsSum (iand (iand (iand (Lsyl (!! blr_fromNat v k q) ,(on 'anr 'anl)) ,e) ,kc) (iand ,(snd gone) ,(on 'anl 'anl 'anr 'anr)))))))
							(Lsyl (bli_tillsAt ,S ,S ,S ,S ,S blm_addSet ,S) ,(on 'anl 'anr)))))))))))

		# --From the end of a body on, where `Ub` is read
		(define F (add-theorem F 'bli_fromLess `((J Vf M A B C O S G I H Sr D W Z F Rg Ls Ad Nb Zs Dp Ev Lo Cn Co Cc Cb Is Y Un class) (bound v k q m1 y1 set) (sM "xSet M") (sIs "xSet Is") (sUn "xSet Un"))
			(str (from-of "M" "G" "I" "Sr" "D" "Rg" lonely "mz" "Is" "Y" "Un") " -> " (from-of "M" "G" "I" "Sr" "D" "Rg" "Lo" "mz" "Is" "Y" "Un") #" /\ (pr M Y e. Ev /\ pr M (pr Un Is) e. " lonely ")")
			(let ((known (on 'anr 'anr 'anl)))
				(named `(Lmpd (!! blr_fromOut v k q) ,(elim '(v k q) `(exp (iand
					(Lsyl (!! blr_fromSet v k q) (iand ,(on 'anr 'anl) (iand (iand ,(fst known) (iand ,(pth known 'anr 'anl) (iand ,(pth known 'anr 'anr 'anl) (Lsyl (!! bli_lonelyLess m1 y1 sM (xSetP sUn sIs)) ,(pth known 'anr 'anr 'anr))))) ,(on 'anr 'anr 'anr))))
					,(pth known 'anr 'anr)))))))))
		(define rest-args '(J Vf M N A B C O S G Ib Ij H Sr D W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Cn Co Cc Cb Ct Cw P L R Y Ya Yb Rb Js Ub Xc Rg Rr Kg Wb Nc Nn))
		(define rest-steps "(pAdd Wb (pAdd (pMul Ku Kg) Nn))")
		(define rest-hyps
			`((hRest ,(str "Gi -> " (blocks-of "Rb" "Ib" "Xc"))) (hTill ,(sp "Gi -> bli_tills J Vf M A B C O S Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Ya Js (blm_and Ub Xc) Rg Nc P L R Nn b")) (hLink "Gi -> blr_links Eh")
				(hFit "Gi -> blr_fitting Cn Y") (hRowed #"Gi -> blr_rowed J A L /\ blr_says A Nb Lo") (hBz "Gi -> blr_between B C Z") (hMost "Gi -> paLT Ij blc_most") (hSums #"Gi -> blt_costs Ct Cw Ub Rb Wb /\ blt_costs Ct Cw (blm_and Ub Xc) Js Nc")))
		(define F (add-theorem F 'bli_restGo
			`((Gi wff) (,@rest-args class) (b set) (bound c m s d g e y v k q set) ,@(sets '(M N G H Sr D W F Y Ya Yb Rb Ub Rr Wb Nc)) ,@rest-hyps (hFrom ,(str "Gi -> " (from-of "N" "G" "Ib" "Sr" "D" "Rr" lonely "mz" "Rb" "Yb" "Ub")))
				(hKept ,(str "Gi -> " (kept "Ya" "M" "N"))) (hNats #"Gi -> ((pNat Ku /\ pNat Kg) /\ (pNat Nc /\ pNat Nn)) /\ pAdd Kg Rr = Rg") (hReady "Gi -> blm_ready P L N A (pAdd (pMul Ku Kg) Nn)"))
			(str "Gi -> " (goal-at "bln_next" "N" rest-steps))
			(let ((here '(Lsyl (!! bli_fromLess v k q m y sN sRb sUb) hFrom)))
				`(Lmpd (iand hReady (iand (iand ,(fst here) (exp (Lsyl (!! bli_lonelyNames m y sN (xSetP sUb sRb) sYb sY) (iand (iand (Lsyl ,(pth here 'anr 'anr) anl) anr) (iand (Lsyl ,(pth here 'anr 'anl) anl) (Lsyl hFit anl))))))
						(Lsyl (!! bli_tillsMove c m s d g e y v k q sM sN sYa sYb) (iand (iand (iand hKept hLink) hNats) hTill))))
					(Lsyl (!! bli_namedAt c sN sRr sG sSr sD sYb blm_addSet) (Lmpd (iand (iand hRowed hBz) (iand hMost hSums)) (Lsyl (bli_blocksAt sH sW sF sUb sWb sNc) (Lsyl bli_blocksAny hRest))))))))

		# --The end of the body: `ended`, and then the blocks behind it
		(theorem F bli_blockSteps ((Ke W X Y N T class)) #"(((pNat Ke /\ pNat W) /\ (pNat X /\ pNat Y)) /\ pNat N) /\ T = pAdd X Y -> pAdd Ke (pAdd W (pAdd T N)) = pAdd (pAdd W X) (pAdd Ke (pAdd Y N))"
			(proof (by lia :cert ((0 1)))))
		(theorem F bli_blockChanges ((G E K Rn Rg class)) #"((pNat G /\ pNat E) /\ pNat K) /\ (pAdd G E = Rn /\ Rg = pAdd K Rn) -> pAdd (pAdd E K) G = Rg" (proof (by lia :cert ((1 -1) (0 1)))))
		(define ends-steps "(pAdd Ke (pAdd (pMul Ku Kc) Nn))")
		(define ends-args '(J Vf M Mb A B C O S Lb Ib Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Cn Co Cc Cb Ct Cw P L R Y Ya Yn Rb Js Ub Xc Rg Rn Kc Ke Wb Nc Nn Ns))
		(define ends-names '(m n v k s d q g e y n2 c2 m2 s2 d2 g2 e2 y2 v2 k2 q2))
		(define closes-hyp (str "Gi -> bli_closes J Vf A B C O S Ls Ad Nb Zs Dp Ev Eh " lonely " Co Cc Cb Ke P L R b"))
		(define ends-sets '(M Mb Ib H W Z F Y Ya Yn Rb Ub Wb Nc))
		(define F (add-theorem F 'bli_blockEnds
			`((Gi wff) (,@ends-args class) (b set) (bound ,@ends-names set) ,@(sets ends-sets) ,@rest-hyps
				(hClose ,closes-hyp) (hStart ,(str "Gi -> " (kept "Ya" "M" "Mb"))) (hNats #"Gi -> ((pNat Ke /\ pNat Kc) /\ pNat Wb) /\ ((pNat Ku /\ pNat Nc) /\ pNat Nn)")
				(hReady "Gi -> blm_ready P L Mb A Ns") (hSub "Gi -> Rg = pAdd Kc Rn"))
			(str "Gi -> A. m (" (kept "Y" "Mb" "m") " -> " (sp "blr_ends J Vf m A B C O S (pAdd Lb u1) Ib H W Z F Ls Ad Nb Ku Zs Dp Ev Eh" lonely "Co Cc Cb Yn Rb Ub Rn Wb P L R" ends-steps "b") ")")
			(let* ((nats (λ (d . way) (apply pth (cons (g d 'hNats) way)))) (ke (λ (d) (nats d 'anl 'anl 'anl))) (kc (λ (d) (nats d 'anl 'anl 'anr))) (wb (λ (d) (nats d 'anl 'anr))) (ku (λ (d) (nats d 'anr 'anl 'anl)))
					(nc (λ (d) (nats d 'anr 'anl 'anr))) (nn (λ (d) (nats d 'anr 'anr))) (all (from 2 2 'anl 'anl)) (gone (λ (d) (from d 2 'anr 'anl))) (kg (λ (d) `(sylc pAddNat ,(fst (gone d)) ,(kc d))))
					(more (λ (d) `(sylc pAddNat (sylc pMulNat ,(ku d) ,(kg d)) ,(nn d)))) (rest-nat `(sylc pAddNat ,(wb 2) ,(more 2)))
					(ready (λ (d nat) `(Lsyl blr_allReady (iand (iand ,(g d 'hReady) ,nat) ,(from d 2 'anl 'anl)))))
					(kept-m `(Lsyl (bli_keptThen sM sMb ,S sYa sY) (iand (iand ,(g 3 'hStart) ,(from 3 1)) ,(g 3 'hLink)))) (kept-n `(Lsyl (bli_keptThen sM ,S ,S sYa sYn) (iand (iand ,kept-m ,(from 3 2 'anl 'anr)) ,(g 3 'hLink))))
					(changes `(Lsyl bli_blockChanges (iand (iand (iand (Lsyl blr_allNat ,(from 3 2 'anl 'anl)) ,(fst (gone 3))) ,(kc 3)) (iand ,(snd (gone 3)) ,(g 3 'hSub)))))
					(rest `(!! bli_restGo c2 m2 s2 d2 g2 e2 y2 v2 k2 q2 sM ,S blm_addSet sH ,S ,S sW sF sY sYa ,S sRb sUb ,S sWb sNc ,@(map (λ (h) (g 3 (car h))) rest-hyps) ,(from 3 3 'anl)
						(Lsyl (bli_keptThen sM ,S ,S sYa ,S) (iand (iand ,kept-n ,(from 3 3 'anr)) ,(g 3 'hLink))) (iand (iand (iand ,(ku 3) ,(kg 3)) (iand ,(nc 3) ,(nn 3))) ,changes)
						(Lsyl (!! blr_fromReady v2 k2 q2) (iand (iand ,(ready 3 (more 3)) ,(more 3)) ,(from 3 3 'anl))))))
				`(!! iald m (exp (Lsyl (!! bli_endsSet n v k s d q g e y) ,(all-in '(n v k s d q g e y) `(exp
					(mpbid ,(congr 'congr_blp_ok same same same same same same same
							`(Lsyl bli_blockSteps (iand (iand (iand (iand ,(ke 2) ,(wb 2)) (iand (sylc pMulNat ,(ku 2) ,(fst (gone 2))) (sylc pMulNat ,(ku 2) ,(kc 2)))) ,(nn 2)) (Dmuladd ,(ku 2) ,(fst (gone 2)) ,(kc 2)))))
						(Lmpd (iand ,(ready 2 rest-nat) (iand (Lsyl (!! blr_fromSet v k q) (iand ,all ,(from 2 2 'anr 'anr))) (!! iald n2 (exp ,rest))))
							(Lsyl (blr_closesAt ,S sUb ,S blm_addSet ,S ,S ,S sRb blm_addSet) (Lmpd (iand ,(fst (g 2 'hRowed)) ,(g 2 'hBz)) (Lsyl (bli_closesAt sIb sH sW sZ sF) ,(g 2 'hClose))))))))))))))

		# --That a block comes next
		(theorem F bli_headsSet ((F class) (bound l t set)) "blt_starts F l -> bli_heads F" (named `(orld ,(ex '(l) 'Lid))))
		(theorem F bli_startsC ((F K class) (l set)) "l = K -> (blt_starts F l <-> blt_starts F K)" (proof (by congr)))
		(theorem F bli_headsPut ((F K class) (bound l t set) (hK "xSet K")) "blt_starts F K -> bli_heads F" (wits '((l hK)) `(Lsyl (!! bli_headsSet l t) (mpbird (Lsyl bli_startsC ,(at 1 1)) ,(up 1)))))
		(theorem F bli_startsOpen ((F K E X class) (bound n a c d v s j q y set) (hE "xSet E") (hX "xSet X") (hK "xSet K")) "blt_starts F K -> blt_opens (blt_with F E X)"
			(named `(Lmpd (!! bli_startAs n a c d v s hK) (!! opsElim s (exp (Lsyl (!! bli_opensPut j q y ,(num 0) ,S (xSetP hE hX)) (iand ,(congr 'congr_pr 'anr same) (orld ,same))))))))
		(define (ahead-has u f e x r) (str "(K = pr " u " (pr (blt_with " f " " e " " x ") " r #") /\ bli_heads " f ")"))
		(theorem F bli_aheadSet ((K class) (bound u f e x r set)) (str (ahead-has "u" "f" "e" "x" "r") " -> bli_ahead K") (named (ex '(u f e x r) 'Lid)))
		(theorem F bli_aheadHasC ((K U F E X R class) (u f e x r set)) (str #"((u = U /\ f = F) /\ (e = E /\ x = X)) /\ r = R -> (" (ahead-has "u" "f" "e" "x" "r") " <-> " (ahead-has "U" "F" "E" "X" "R") ")") (proof (by congr)))
		(theorem F bli_aheadPut ((U F E X R class) (bound u f e x r set) (hU "xSet U") (hF "xSet F") (hE "xSet E") (hX "xSet X") (hR "xSet R")) "bli_heads F -> bli_ahead (pr U (pr (blt_with F E X) R))"
			(wits '((u hU) (f hF) (e hE) (x hX) (r hR)) `(Lsyl (!! bli_aheadSet u f e x r) (mpbird (Lsyl bli_aheadHasC (iand (iand (iand ,(at 5 1) ,(at 5 2)) (iand ,(at 5 3) ,(at 5 4))) ,(at 5 5))) (iand ,same ,(up 5))))))

		# --The parts of the rows: `next` with the item to come, also with an empty stack, and the row of the block
		(define whole-is "(pr (blt_with Fi E X) Is)")
		(define (gap-from m a s d g lo is y u) (sp "blr_from J Vf" m "A B C O S" a "I H" s d "W Z F" g "Ls Ad Nb Zs Dp Ev" lo "Co Cc Cb mz" is whole-is y u))
		(define stacked (λ (m) (str "(mem_raw_loadRel " m " (pAdd A blf_top) u8 (pAdd A blf_stack) -> blr_unnested " m " A B Z (blt_with Fi E X))")))
		(define enters-vars '(m u g a s d y z))
		(define (enters-text m u g a s d y z)
			(str "((" (sp "blm_ready P L" m "A" z) #" /\ " (stacked m) #") /\ (" (gap-from m a s d g "Lo" whole-is y u) #" /\ A. n ((" (gap-from "n" a s d g "Lo" "Is" y u)
				#" /\ ((blr_work n A S Fi E X /\ blr_allowed n A S Dp Fi E X) /\ " (kept y m "n") ")) -> " (goal-at "bln_go" "n" z) "))) -> " (goal-at "bln_next" m (sp "(pAdd Kb" (str z ")")))))
		(define enters-args '(J Vf A B C O S I H W Z F Ls Ad Nb Zs Dp Ev Eh Lo Co Cc Cb Fi E X Is Kb P L R))
		(def F bli_enters ((J Vf A B C O S I H W Z F Ls Ad Nb Zs Dp Ev Eh Lo Co Cc Cb Fi E X Is Kb P L R class) (b set) (dummy m u g a s d y z n set)) wff (forall enters-vars enters-text))
		(define F (at-terms F "bli_entersAt" enters-args b-set "bli_enters J Vf A B C O S I H W Z F Ls Ad Nb Zs Dp Ev Eh Lo Co Cc Cb Fi E X Is Kb P L R b" enters-vars '(n) enters-text))
		(define begins-vars '(i h w z f k e x l))
		(define (begins-text i h w z f k e x l) (str #"((blr_rowed J A L /\ blr_between B C " z #") /\ (blt_opens (blt_with " k " " e " " x #") /\ paLT " i " blc_most)) -> "
			(sp "bli_enters J Vf A B C O S" i h w z f "Ls Ad Nb Zs Dp Ev Eh Lo Co Cc Cb" k e x l "(blt_entering Kp Kq" k (str e ")") "P L R b")))
		(define begins-is "bli_begins J Vf A B C O S Ls Ad Nb Zs Dp Ev Eh Lo Co Cc Cb Kp Kq P L R b")
		(def F bli_begins ((J Vf A B C O S Ls Ad Nb Zs Dp Ev Eh Lo Co Cc Cb Kp Kq P L R class) (b set) (dummy i h w z f k e x l set)) wff (forall begins-vars begins-text))
		(define F (at-terms F "bli_beginsAt" '(J Vf A B C O S Ls Ad Nb Zs Dp Ev Eh Lo Co Cc Cb Kp Kq P L R) b-set begins-is begins-vars '() begins-text))
		(define (nests-text m u) (str "(pr " m " (pr " u " " whole-is #") e. Lo /\ blr_coming " m " A S Zs Dp " whole-is ") -> " (stacked m)))
		(def F bli_nests ((A B S Z Zs Dp Lo Fi E X Is class) (dummy m u set)) wff (forall '(m u) nests-text))
		(define F (at-terms F "bli_nestsAt" '(A B S Z Zs Dp Lo Fi E X Is) '() "bli_nests A B S Z Zs Dp Lo Fi E X Is" '(m u) '() nests-text))
		(define anyheads-vars '(v m g q h s d w z f r k l c n))
		(define (anyheads-text v m g q h s d w z f r k l c n) (heads-of "J" v m g "I" q h s d w z f r k l c "Pc" "Kc" n))
		(define anyheads-args '(J Vf A B C O S Ls Ad Nb P L R I Fi E X Bk Ty Dn Pc Kc))
		(define (anyheads-is pc kc) (sp "bli_anyheads J Vf A B C O S Ls Ad Nb P L R I Fi E X Bk Ty Dn" pc kc "b"))
		(def F bli_anyheads ((J Vf A B C O S Ls Ad Nb P L R I Fi E X Bk Ty Dn Pc Kc class) (b set) (dummy v m g q h s d w z f r k l c n set)) wff (forall anyheads-vars anyheads-text))
		(define F (at-terms F "bli_anyheadsAt" anyheads-args b-set (anyheads-is "Pc" "Kc") anyheads-vars '() anyheads-text))
		(define (cost-of c) (str "(bli_most Co " item #" mz /\ (pNat " c #" /\ (bli_most Cc " item " " c #" /\ ~ paLT " c " E)))"))
		(define headed-has
			(str "E. c E. p E. q ((" (cost-of "c") #" /\ ((pNat p /\ pNat q) /\ (bli_frees Cw Fi Bk Ty Tb q /\ ~ paLT Tc (pAdd (pAdd p Kx) (pMul Ku c))))) /\ (blr_rowed J A L -> " (anyheads-is "(pAdd p q)" "c") "))"))
		(define (headed-of kx tc) (sp "bli_headed J Vf A B C O S Ls Ad Nb Ku" kx "Co Cc Cw P L R I Fi E X Bk Ty Tb Dn" tc "b"))
		(def F bli_headed ((J Vf A B C O S Ls Ad Nb Ku Kx Co Cc Cw P L R I Fi E X Bk Ty Tb Dn Tc class) (b set) (dummy c p q set)) wff headed-has)
		(theorem F bli_headedOut ((J Vf A B C O S Ls Ad Nb Ku Kx Co Cc Cw P L R I Fi E X Bk Ty Tb Dn Tc class) (b set) (bound c p q set)) (str (headed-of "Kx" "Tc") " -> " headed-has) 'Lid)

		# --From `go` with the block at work
		(theorem F bli_roomsLike ((C Z Co Cc Cb R Q Qn Rn class)) "Q = Qn -> (blr_rooms C Z Co Cc Cb R Q Rn <-> blr_rooms C Z Co Cc Cb R Qn Rn)" (proof (by congr)))
		(define ub "(blm_and (blm_and U (blt_block Fi Ty Tb)) Xb)")
		(define block-args '(J V Vf Mo M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Kw Ku Kp Kq Ke Zs Dp Ev Eh En Lo Cn Co Cc Cb Ct Cw Fi E X Bk Ty Tb Dn Ra Rb Js Y Ya Yn U Xb Xc Ib Ij Kc Pc Wa Wb Nc P L R Nn))
		(define block-sets (append (sets '(V Mo M G H Sr D W Z F K U Fi E X Bk Ty Tb Dn Ra Rb Y Ya Yn I Ib Xb Q Rg Wa Wb Nc)) `((sBl ,(str "xSet " block-of)) (sTe "xSet (bl_enter Ty)"))))
		(define block-steps (sp "(pAdd Pc (pAdd Wa" (str ends-steps "))")))
		(define block-hyps
			`(,@(cdr start-hyps) (hDates "Gi -> blr_dates A Ev") (hKp ,pays-hyp) (hT ,turns-hyp) (hLink "Gi -> blr_links Eh") (hB ,body-goes) (hRowed #"Gi -> blr_rowed J A L /\ blr_says A Nb Lo") (hWork "Gi -> blr_work M A S Fi E X")
				(hParams #"Gi -> blt_address Ls Bk (pAdd Ad I) /\ blt_params Ty E X Dn") (hFit "Gi -> blr_fitting Cn Y") (hClose ,closes-hyp) (hRest ,(str "Gi -> " (blocks-of "Rb" "Ib" "Xc")))
				(hAll ,(str "Gi -> " (all-of "V" "M" "G" "H" "W" "Z" "F" "mz" "K" "Sr" "D" "I" "Q" "Rg"))) (hWhole ,(str "Gi -> " (rooms-of whole "Q" "Rg"))) (hCost ,(str "Gi -> " (cost-of "Kc"))) (hHeads ,(str "Gi -> " (anyheads-is "Pc" "Kc")))
				(hStart ,(str "Gi -> " (kept "Ya" "Mo" "M"))) (hTill ,(sp "Gi -> bli_tills J Vf Mo A B C O S Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Ya Js (blm_and" ub "Xc) Rg Nc P L R Nn b"))
				(hReady ,(sp "Gi -> blm_ready P L M A" ends-steps)) (hMosts #"Gi -> paLT Ib blc_most /\ paLT Ij blc_most") (hSums ,(str "Gi -> (blt_costs Ct Cw " read-un #" Ra Wa /\ blt_costs Ct Cw " ub #" Rb Wb) /\ blt_costs Ct Cw (blm_and " ub " Xc) Js Nc"))
				(hNats #"Gi -> (pNat Wa /\ (pNat Ke /\ pNat Wb)) /\ ((pNat Ku /\ pNat Nc) /\ pNat Nn)")))
		(define ends-dummies (cons 'm (map (λ (x) (string->symbol (str (symbol->string x) "e"))) (cdr ends-names))))
		(define block-names (append ends-dummies '(q6 r6 c4)))
		(define item-set '(xSetP sFi (xSetP sE sX)))
		(define F (add-theorem F 'bli_blockGo
			`((Gi wff) (,@block-args class) (b set) (bound ,@block-names set) ,@block-sets ,@block-hyps)
			(str "Gi -> " (goal-at "bln_go" "M" block-steps))
			(let* ((g2 (λ (h) (g 2 h))) (nats (λ way (apply pth (cons (g2 'hNats) way)))) (kc `(Lsyl ,(pth 'hCost 'anr 'anl) ,(up 2))) (left (from 2 1 'anl)) (nat-r (pth left 'anr 'anl)) (sum-r (pth left 'anr 'anr))
					(ends-nat `(sylc pAddNat ,(nats 'anl 'anr 'anl) (sylc pAddNat (sylc pMulNat ,(nats 'anr 'anl 'anl) ,kc) ,(nats 'anr 'anr))))
					(ends `(!! bli_blockEnds ,@ends-dummies sMo sM sIb sH sW sZ sF sY sYa sYn sRb (blm_andSet (blm_andSet sU sBl) sXb) sWb sNc ,(g2 'hRest) ,(g2 'hTill) ,(g2 'hLink) ,(g2 'hFit) ,(g2 'hRowed) ,(g2 'hBz) ,(snd (g2 'hMosts))
						(iand ,(pth (g2 'hSums) 'anl 'anr) ,(snd (g2 'hSums))) ,(g2 'hClose) ,(g2 'hStart) (iand (iand (iand ,(nats 'anl 'anr 'anl) ,kc) ,(nats 'anl 'anr 'anr)) ,(nats 'anr)) ,(g2 'hReady) (opsSym ,sum-r))))
				`(Lmpd (Lsyl (!! bli_roomsOff q6 r6 ,item-set sRa) (iand (iand hWhole (iand (Lsyl bli_allRoom hAll) (Lsyl blr_allNat hAll))) (iand (iand ,(n 0) ,(fst 'hCost)) (iand ,(pth 'hCost 'anr 'anl) ,(pth 'hCost 'anr 'anr 'anl)))))
					,(elim '(q6 r6) `(exp (Lmpd (Lsyl (!! bli_lastSome m c4) (iand (Lsyl (Lmpd ,(pth 'hKnown 'anr 'anr 'anl) (Lsyl (bli_datesAt sM sY) hDates)) anl) (Lsyl blr_allGen (Lsyl hAll anl))))
						(!! opsElim c4 (exp (!! bli_headGo ,@(take ends-dummies (length inner-names))
							sM sG sH sW sZ sF sU sFi sE sX sBk sTy sTb sDn sRa sY sYn sI sXb sQ ,S sWa sWb blm_addSet sBl sTe
							(Lsyl blr_allOrder ,(g2 'hAll)) ,@(map (λ (h) (g2 (car h))) (cdr start-hyps))
							,(g2 'hKp) ,(g2 'hT) ,(g2 'hLink) ,(g2 'hB) ,(g2 'hRowed) ,(g2 'hWork) ,(g2 'hParams) ,(on 'anr)
							(mpbird (Lsyl bli_allC (iand (iand (iand ,same ,same) (iand ,same ,same)) (iand ,sum-r ,same))) ,(g2 'hAll))
							(iand ,nat-r (Lsyl ,(pth 'hCost 'anr 'anr 'anr) ,(up 2)))
							(mpbid (Lsyl bli_roomsLike (Lsyl bli_noChange ,(pth left 'anl))) ,(from 2 1 'anr))
							(iand ,(nats 'anl 'anl) ,ends-nat) ,(g2 'hReady) ,(fst (g2 'hMosts)) ,(fst (g2 'hSums))
							,ends (Lsyl (bli_anyheadsAt sV sM sG sQ sH sSr sD sW sZ sF blm_addSet sK ,S ,S blm_addSet) ,(g2 'hHeads))))))))))))

		# --A block with its body in front of the blocks behind it
		(theorem F bli_blockFit ((P Q Kb Ke K W N A V M class))
			(str #"(((pNat P /\ pNat Q) /\ (pNat Kb /\ (pNat Ke /\ pNat K))) /\ ((pNat W /\ pNat N) /\ (pNat A /\ pNat V))) /\ "
				#"(M = pAdd A V /\ (~ paLT A (pAdd (pAdd P (pAdd Kb Ke)) K) /\ ~ paLT V (pAdd Q W))) -> ~ paLT (pAdd M N) (pAdd Kb (pAdd (pAdd P Q) (pAdd W (pAdd Ke (pAdd K N)))))")
			(proof (by lia :cert ((0 -1) (1 1) (2 1)))))
		(theorem F bli_notLessThen ((I J K class)) #"((pNat I /\ pNat J) /\ pNat K) /\ (~ paLT J I /\ ~ paLT K J) -> ~ paLT K I" (proof (by lia :cert ((0 1) (1 1)))))
		(define tills-in (λ (un) (sp "bli_tills J Vf M A B C O S Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Js" un "Rr Nc P L R N b")))
		(theorem F bli_tillsC ((J Vf M A B C O S Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Js U T Rr Nc P L R N class) (b set)) (str "U = T -> (" (tills-in "U") " <-> " (tills-in "T") ")") (proof (by congr)))
		(define runs-args '(J Vf A B C O S Z Ls Ad Nb Kw Ku Kp Kq Ke Zs Dp Ev Eh En Lo Cn Co Cc Cb Ct Cw P L R I Fi E X Bk Ty Tb Dn Ra Rb Js Y Yn Xb Xc Ib Ij))
		(define runs-hyps
			`((hKs #"Gi -> pNat Ke /\ pNat Ku") (hKp ,pays-hyp) (hF "Gi -> blt_starts Fi Bk") (hParams #"Gi -> blt_address Ls Bk (pAdd Ad I) /\ blt_params Ty E X Dn") (hEn "Gi -> pr (pr Y (blt_with Fi E X)) Yn e. En") (hFit "Gi -> blr_fitting Cn Y")
				(hLink "Gi -> blr_links Eh") (hQuiet "Gi -> blr_quiet A B C S Nb Ev Eh Lo") (hDates "Gi -> blr_dates A Ev") (hReads "Gi -> blr_begunOnly A Lo") (hBlocks "Gi -> blr_blocksGo A B C S Nb Lo") (hNames "Gi -> blr_namesGo A B C S Nb Ev Eh En") (hLone "Gi -> blr_lone Cn Ev Lo")
				(hBegin ,(str "Gi -> " begins-is)) (hNest "Gi -> bli_nests A B S Z Zs Dp Lo Fi E X Ra") (hT ,turns-hyp) (hClose ,closes-hyp)
				(hRow ,(str "Gi -> A. a (pr " item " a e. Ct -> " (headed-of "(pAdd (blt_entering Kp Kq Fi E) Ke)" "a") ")")) (hB ,body-goes) (hRest ,(str "Gi -> " (blocks-of "Rb" "Ib" "Xc")))))
		(define add-all (λ (names) (map (λ (x) (string->symbol (str (symbol->string x) "g"))) names)))
		(define go-dummies (add-all block-names))
		(define (own n) (take go-dummies n))
		(define F (add-closed F 'bli_blockRuns
			`((Gi wff) (,@runs-args class) (b set) (bound a set)
				(dummies h w f a2 c2 m u g a3 s d y z c3 v k q w1 t2 c1 p1 q5 w5 n v2 k2 q2 ,@go-dummies set)
				,@(sets '(A Z I Fi E X Bk Ty Tb Dn Ra Rb Js Y Yn Xb Ib)) (sBl ,(str "xSet " block-of)) (sTe "xSet (bl_enter Ty)") ,@runs-hyps)
			(str "Gi -> " (blocks-of whole "I" (sp "(blm_and" block-of "(blm_and Xb Xc))")))
			(let* ((body-in `(Lsyl (!! bli_goesFirst ,@(own 4)) hB)) (rest-in `(Lsyl (!! bli_blocksFirst ,@(own 6)) hRest)) (nat-i (pth body-in 'anl 'anl 'anr 'anl 'anl)) (nat-ib (pth rest-in 'anl 'anl 'anl)) (nat-ij (pth rest-in 'anl 'anl 'anr))
					(fits (pth body-in 'anl 'anl 'anr 'anr)) (fits-rest (pth rest-in 'anl 'anr))
					(sum-nat (λ (p) `(Lsyl bli_costsNat ,p))) (ub-set '(blm_andSet (blm_andSet xSetS sBl) sXb)) (same-read `(La1i (Teqtr (!! blm_andAssoc ,@(own 1)) (!! blm_andAssoc ,@(own 1)))))
					(kb (λ (d) (fst `(Lmpd ,(from d 4 'anl 'anl 'anr) (Lsyl (blt_paysEnterAt sFi sE sX ,S) ,(fst (g d 'hKp))))))) (ke (λ (d) (fst (g d 'hKs)))) (ku (λ (d) (snd (g d 'hKs))))
					# 1 is what the sums are for, 2 the state at `next`, opened in 3, 4 to 7 the ledger, 8 the state at `go`, opened in 9
					(nat-z (λ (d) (from d 2 'anl 'anl 'anr))) (nat-q (λ (d) (from d 6 'anl 'anr 'anl 'anr))) (nat-p (λ (d) `(sylc pAddNat ,(from d 6 'anl 'anr 'anl 'anl) ,(nat-q d)))) (nat-c (λ (d) (from d 6 'anl 'anl 'anr 'anl)))
					(nat-wa (λ (d) (sum-nat (from d 7 'anl)))) (nat-kc (λ (d) `(sylc pMulNat ,(ku d) ,(nat-c d))))
					(nat-ends (λ (d) `(sylc pAddNat ,(ke d) (sylc pAddNat ,(nat-kc d) ,(nat-z d))))) (nat-go (λ (d) `(sylc pAddNat ,(nat-p d) (sylc pAddNat ,(nat-wa d) ,(nat-ends d)))))
					(ij-fits `(Lsyl bli_notLessThen (iand (iand (iand ,nat-i ,nat-ib) ,nat-ij) (iand ,fits ,fits-rest))))
					(i-most `(Lsyl bli_mostLess (iand (iand (iand ,(g 7 nat-i) ,(g 7 nat-ij)) (La1i ,(bkM-nat (offset "blc_most")))) (iand ,(g 7 ij-fits) ,(from 7 1 'anr 'anl)))))
					(state (λ (d . way) (apply from (cons d (cons 3 way))))) (lo (λ (d) (state d 'anr 'anl 'anr 'anr 'anr)))
					(ahead `(Lsyl (!! bli_aheadPut ,@(own 5) ,S sFi sE sX sRa) (Lsyl (!! bli_headsPut ,@(own 2) sBk) ,(g 7 'hF)))) (ev-y `(Lmpd ,ahead ,(from 7 2 'anr 'anl 'anr)))
					(now (λ way (apply from (cons 9 (cons 9 way)))))
					(started `(Lsyl (bli_keptThen ,S ,S ,S ,S sY) (iand (iand (Lsyl (!! bli_keptSelf ,@(own 6)) (iand ,(g 9 'hQuiet) ,(state 9 'anr 'anl 'anr 'anr 'anl))) ,(from 9 8 'anr 'anr)) ,(g 9 'hLink))))
					(till `(mpbird (Lsyl bli_tillsC ,same-read) (Lsyl (!! bli_tillsSet c3) ,(from 9 2 'anr 'anr))))
					(ij-most (λ (d) (from d 1 'anr 'anl))) (ib-most `(Lsyl bli_mostLess (iand (iand ,(g 9 (fst (fst rest-in))) (La1i ,(bkM-nat (offset "blc_most")))) (iand ,(g 9 fits-rest) ,(ij-most 9)))))
					(sum-js `(mpbird (Lsyl bli_costsReadC ,same-read) ,(from 9 1 'anr 'anr 'anr))) (sums `(iand (iand ,(from 9 7 'anl) ,(from 9 5)) ,sum-js))
					(go `(!! bli_blockGo ,@go-dummies ,S ,S ,S ,S ,S ,S ,S ,S sZ ,S ,S ,S sFi sE sX sBk sTy sTb sDn sRa sRb sY ,S sYn sI sIb sXb ,S ,S ,S ,S ,S sBl sTe
						,(from 9 1 'anl 'anr) ,(g 9 'hF) ,(g 9 'hEn) ,(g 9 'hBlocks) ,(g 9 'hNames) ,(g 9 'hLone) (iand ,(now 'anr 'anl 'anl) ,(now 'anr 'anl 'anr))
						,(g 9 'hDates) ,(g 9 'hKp) ,(g 9 'hT) ,(g 9 'hLink) ,(g 9 'hB) ,(from 9 1 'anl 'anl) ,(from 9 8 'anr 'anl 'anl) ,(g 9 'hParams) ,(g 9 'hFit) ,(g 9 'hClose) ,(g 9 'hRest)
						,(now 'anl) ,(now 'anr 'anr) ,(from 9 6 'anl 'anl) (Lmpd ,(from 9 1 'anl 'anl 'anl) ,(from 9 6 'anr)) ,started ,till
						(Lsyl blr_allReady (iand (iand ,(from 9 2 'anl) ,(nat-ends 9)) ,(now 'anl))) (iand ,ib-most ,(ij-most 9)) ,sums
						(iand (iand ,(nat-wa 9) (iand ,(ke 9) ,(sum-nat (from 9 5)))) (iand (iand ,(ku 9) ,(sum-nat sum-js)) ,(nat-z 9)))))
					(entered `(Lmpd (iand (iand (Lsyl blr_allReady (iand (iand ,(from 7 2 'anl) ,(nat-go 7)) ,(state 7 'anl))) (Lmpd (iand ,(lo 7) ,(state 7 'anr 'anl 'anl)) (Lsyl (bli_nestsAt ,S ,S) ,(g 7 'hNest))))
							(iand (Lsyl (!! blr_fromSet v k q) (iand ,(state 7 'anl) (iand (iand ,(state 7 'anr 'anl 'anl) (iand ,(state 7 'anr 'anl 'anr 'anl) (iand ,ev-y ,(lo 7)))) ,(state 7 'anr 'anr))))
								(!! iald n (exp (Lmpd (Lsyl (!! blr_fromOut v2 k2 q2) ,(on 'anr 'anl)) ,(elim '(v2 k2 q2) `(exp ,go)))))))
						(Lsyl (!! bli_entersAt n ,S ,S ,S ,S ,S ,S sY blm_addSet) (Lmpd (iand (iand ,(from 7 1 'anl 'anl 'anl) ,(from 7 1 'anl 'anr)) (iand (Lsyl (!! bli_startsOpen ,@(own 9) sE sX sBk) ,(g 7 'hF)) ,i-most)) (Lsyl (bli_beginsAt sI ,S ,S sZ ,S sFi sE sX sRa) ,(g 7 'hBegin))))))
					(unread `(Lsyl (!! bli_freshUnread ,@(own 2) sBk) (iand
						(Lsyl anl (Lsyl (!! bli_startsAt ,@(own 3) ,S ,S sFi sE sX sRa sBk) (iand ,(g 6 'hBlocks) (iand ,(lo 6) ,(g 6 'hF)))))
						(Lmpd ,(lo 6) (Lsyl (bli_begunOnlyAt ,S ,S (xSetP ,item-set sRa)) ,(g 6 'hReads))))))
					(freed `(Lsyl (!! bli_costsFree ,@(own 3) w5 ,@(drop (own 5) 3) ,S) (iand (iand (iand ,unread ,(from 6 6 'anl 'anr 'anr 'anl)) ,(from 6 4 'anl 'anl 'anl)) ,(nat-q 6))))
					(cost `(iand ,(from 7 4 'anr) (iand ,(from 7 6 'anl 'anr 'anr 'anr) ,(from 7 7 'anr))))
					(main `(Lmpd (Lsyl (!! blr_fromOut v k q) ,(on 'anr 'anr 'anl 'anl)) ,(elim '(v k q) `(exp
						(Lmpd (Lsyl (!! bli_costsOff a w1 ,item-set sRa) ,(from 3 1 'anr 'anr 'anl)) ,(elim '(a w1) `(exp
							(Lmpd (Lmpd ,(from 4 4 'anl 'anl 'anl) (Lsyl (!! bli_sumsAt t2 ,S ,ub-set ,S) ,(g 4 (pth body-in 'anl 'anr)))) ,(elim '(t2) `(exp
								(Lmpd (Lsyl (!! bli_headedOut c1 p1 q5) (Lmpd ,(from 5 4 'anl 'anl 'anr) (Lsyl (!! eal a) ,(g 5 'hRow)))) ,(elim '(c1 p1 q5) `(exp
									(Lmpd ,freed (!! opsElim w5 (exp
										(Lmpd ,entered (Lsyl (!! blp_lessOk ,@(own 1) ,S ,run-set) (iand (sylc pAddNat (Lsyl bli_natSum (iand ,(from 7 4 'anl 'anr) ,(from 7 4 'anr))) ,(nat-z 7))
											(Lsyl bli_blockFit (iand (iand (iand (iand ,(from 7 6 'anl 'anr 'anl 'anl) ,(nat-q 7)) (iand ,(kb 7) (iand ,(ke 7) ,(nat-kc 7))))
												(iand (iand ,(nat-wa 7) ,(nat-z 7)) ,(from 7 4 'anl 'anr))) ,cost))))))))))))))))))))))
				`(Lsyl (!! bli_blocksSet h w f u a2 c2) (iand
					(iand (iand (iand ,nat-i ,nat-ij) ,ij-fits)
						(Lsyl (!! bli_sumsThen ,@(own 5)) (iand (Lsyl (bli_sumsMore ,item-set sRa) ,(pth body-in 'anl 'anr)) ,(snd rest-in))))
					,(all-in '(h w f u a2 c2) `(exp (Lsyl (!! bli_namedSet m g a3 s d y z c3) ,(all-in '(m g a3 s d y z) `(exp ,main))))))))))
))
