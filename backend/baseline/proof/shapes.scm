# The shapes of the lemmas of the rows and the bodies: the state between 2 items, where the run goes on, and a real row in this shape, that of `forget`
(define-library (backend baseline proof shapes)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend object proof simtac) congr)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof common) field offset ok-goal)
		(only (backend baseline proof ways) way)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof relate) core-of writes)
		(backend baseline proof regions)
		(prefix (only (backend baseline proof fixed) F) backend/baseline/proof/fixed:)
		(prefix (only (backend baseline proof shows) F) backend/baseline/proof/shows:)
		(prefix (only (backend baseline proof stack) F) backend/baseline/proof/stack:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/shapes"))
		(import-unit F backend/baseline/proof/fixed:F)
		(import-unit F backend/baseline/proof/shows:F)
		(import-unit F backend/baseline/proof/stack:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define run "(sxd_from1 (cgr_w A mz))")

		# --The state
		(def F blr_labels ((U Ls Nb class) (dummy b x y m set)) wff
			(str #"A. b ((pNat b /\ paLT b Nb) -> E. x blt_address Ls b x) /\ "
				#"A. y A. m ((sx_isNat y /\ bl_place U y = sx_pLab m) -> (pNat (natv m) /\ paLT (natv m) Nb))"))
		(def F blr_state ((J V M A B C O S G I Q H Sr D W Z F Rg Hw Ls Nb class)) wff
			(str #"(bls_core J V M A B C O S G I Q H (sx_arg1 Sr) D I sx_Nil Ls sx_Nil /\ bls_more W M A B C O Z F Rg (sx_arg2 Sr) Hw) /\ "
				#"((abl_regsOk Sr /\ natv (list_len (sx_arg2 Sr)) = Tb0 (Tb0 (Tb1 u1))) /\ blr_labels (sx_arg1 Sr) Ls Nb)"))
		(define (hole i) (str #"(pNat h /\ ~ paLT " i #" (pAdd h u4)) /\ A. p A. u (pr p u e. K -> ~ paLT h (pAdd p u4) \/ ~ paLT p (pAdd h u4))"))
		(def F blr_holes ((H K I class) (dummy h p u set)) wff (str "A. h (h ec. H -> " (hole "I") ")"))
		(def F blr_linked ((J Vf A O Ad class) (dummy w set)) wff
			(str #"(E. w ((mem_raw_loadRel J (pAdd A blf_blocks) u8 (pAdd A blc_size_arena) /\ mem_raw_loadRel J (pAdd A blf_bias) u8 w) /\ paRem (pAdd O w) (pow2 u40) Ad) /\ "
				#"(pNat Ad /\ (~ paLT u80000000 (x_len Vf) /\ paLT (pAdd Ad (x_len Vf)) u100000000))) /\ blr_fixed J A"))
		(def F blr_rest ((J V Vf M A B O I H Ls Ad Nb K class)) wff
			(str #"((blt_owed V Vf Ls Ad K I /\ blr_holes H K I) /\ blr_linked J Vf A O Ad) /\ "
				#"((pNat Nb /\ ~ paLT B (pAdd (pAdd A blc_size_arena) (pMul u8 Nb))) /\ blt_table M A Nb V Ls Ad K)"))
		(def F blr_all ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K class)) wff
			#"blr_state J V M A B C O S G I Q H Sr D W Z F Rg Hw Ls Nb /\ blr_rest J V Vf M A B O I H Ls Ad Nb K")
		(define all "J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K")
		(define core (on 'anl 'anl 'anl 'anl))
		(define more (on 'anl 'anl 'anl 'anr))
		(define order (core-of core 'order))
		(define args (field "args"))
		(theorem F pub blr_allHeld ((J V Vf M N A B C O S Sx G I Q H Sr D W Z F Rg Hw Ls Ad Nb K class) (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Z"))
			(str "blr_all " all #" /\ (blm_far Sx (blr_held A S) /\ blm_same Sx M N) -> blr_all J V Vf N A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K")
			`(iand (iand (iand (Lsyl (blr_heldCore hA hB hC hO hG) (iand ,core anr)) (Lsyl (blr_heldMore hZ) (iand (iand ,order anr) ,more))) ,(on 'anl 'anl 'anr))
				(iand ,(on 'anl 'anr 'anl) (iand ,(on 'anl 'anr 'anr 'anl) (Lsyl blr_heldTable (iand (iand (iand ,order anr) ,(on 'anl 'anr 'anr 'anl)) ,(on 'anl 'anr 'anr 'anr)))))))
		# the holes have only zeros, so an arm may be added to its one
		(def F blr_blank ((M O H class) (dummy h j set)) wff #"A. h A. j ((h ec. H /\ (pNat j /\ paLT j u4)) -> pr (pAdd (pAdd O h) j) mz e. M)")
		(theorem F blr_inFour ((H J class)) #"pNat H /\ (pNat J /\ paLT J u4) -> ~ paLT (pAdd H J) H" (proof (by lia)))
		(theorem F blr_inFourTo ((H J class)) #"pNat H /\ (pNat J /\ paLT J u4) -> paLT (pAdd H J) (pAdd H u4)" (proof (by lia :cert ((0 1)))))
		(theorem F blr_holeHas ((H J class) (e set) (bound h set)) #"e ec. H /\ (~ paLT J e /\ paLT J (pAdd e u4)) -> blo_hole H J"
			`(!! opsUse h (La1i xSetS) (Lsyl (!! iex h) (iand (mpbird (Lsyl xClel (Lsyl (bi1i mSetEq) anr)) ,(on 'anl 'anl))
				(iand (mpbird (noteqd ,(congr 'congr_paLT same 'anr)) ,(on 'anl 'anr 'anl)) (mpbird ,(congr 'congr_paLT same '(Lsyl Taddeq1 anr)) ,(on 'anl 'anr 'anr)))))))
		(theorem F blr_blankAt ((M O I H J class) (hJ "xSet J")) #"blo_blank M O I H -> (pNat J /\ blo_hole H J) -> (paLT J I /\ pr (pAdd O J) mz e. M)"
			(of-names '((j hJ)) '(imp (blo_blank M O I H) (imp (and (pNat j) (blo_hole H j)) (and (paLT j I) (wcel (pr (pAdd O j) (mz)) M)))) '(!! eal j)))
		(theorem F blr_blankIn ((V M O I H K class) (j set) (bound h k set))
			#"(blo_has V M O I H /\ (pNat O /\ blr_holes H K I)) /\ (h ec. H /\ (pNat j /\ paLT j u4)) -> pr (pAdd (pAdd O h) j) mz e. M"
			(let* ((h-nat (fst (fst `(Lmpd ,(on 'anr 'anl) (Lsyl (!! eal h) ,(on 'anl 'anr 'anr)))))) (j-nat (on 'anr 'anr 'anl)) (in-hole `(iand ,h-nat ,(on 'anr 'anr))))
				(named `(Lmpd ,(snd `(Lmpd (iand (sylc pAddNat ,h-nat ,j-nat) (Lsyl (!! blr_holeHas k) (iand ,(on 'anr 'anl) (iand (Lsyl blr_inFour ,in-hole) (Lsyl blr_inFourTo ,in-hole)))))
						(Lsyl (blr_blankAt blm_addSet) ,(on 'anl 'anl 'anr))))
					(Lsyl xElL (Lsyl xEq1 (opsSym (Lsyl blo_there (iand (iand ,(on 'anl 'anr 'anl) ,h-nat) ,j-nat)))))))))
		(theorem F pub blr_allBlank ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K class)) (str "blr_all " all " -> blr_blank M O H")
			(let ((to (fst (core-of (on 'anl 'anl 'anl) 'to))))
				(named `(!! iald h (!! iald j (exp (Lsyl (!! blr_blankIn h k) (iand (Lsyl (iand ,(fst to) (iand ,(fst (snd to)) ,(on 'anr 'anl 'anl 'anr))) anl) anr))))))))
		(theorem F blr_holeMore ((H I J class)) #"((pNat I /\ pNat J) /\ ~ paLT J I) /\ (pNat H /\ ~ paLT I (pAdd H u4)) -> ~ paLT J (pAdd H u4)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F pub blr_holesMore ((H K I J class)) #"blr_holes H K I /\ ((pNat I /\ pNat J) /\ ~ paLT J I) -> blr_holes H K J"
			(let ((hole `(Lmpd anr (Lsyl (!! eal h) anll))))
				(named `(!! iald h (exp (iand (iand ,(pth hole 'anl 'anl) (Lsyl blr_holeMore (iand anlr ,(fst hole)))) ,(snd hole)))))))
		(define (word l) (str "(pAdd (pAdd A blc_size_arena) (pMul u8 " l "))"))
		(define blocks-size #"(pNat Nb /\ ~ paLT B (pAdd (pAdd A blc_size_arena) (pMul u8 Nb)))")
		(def F blr_odd ((X class) (dummy x set)) wff #"E. x (pNat x /\ X = pAdd u1 (pMul u2 x))")
		(define F (congr-lemmas F '((blr_odd 1 #t))))
		(def F blr_blocks ((M N A Nb class) (dummy l e f set)) wff
			(str #"A. l A. e (((pNat l /\ paLT l Nb) /\ mem_raw_loadRel M " (word "l") " u8 e) -> E. f (mem_raw_loadRel N " (word "l") #" u8 f /\ (blr_odd e <-> blr_odd f)))"))
		(theorem F blr_blockSet ((N L class) (e set) (bound f set)) #"mem_raw_loadRel N L u8 e -> E. f (mem_raw_loadRel N L u8 f /\ (blr_odd e <-> blr_odd f))"
			`(Lmpd (La1i xSetS) (!! eximd f (exp (iand (mpbird ,(congr 'congr_mem_raw_loadRel same same same 'anr) anl) (bicomd ,(congr 'congr_blr_odd 'anr)))))))
		(theorem F pub blr_blocksFar ((M N A B C O S Sx Nb class))
			(str #"(bls_order A B C O S /\ (blm_far Sx (blm_span (pAdd A blc_size_arena) B) /\ blm_same Sx M N)) /\ " blocks-size " -> blr_blocks M N A Nb")
			(named `(!! iald l (!! iald e (exp (Lsyl (!! blr_blockSet f) (Lmpd anrr (Lsyl blt_wordStays (iand anl anrl)))))))))
		(def F blr_compares ((X Of class) (dummy y z set)) wff #"blt_isName X /\ E. y E. z ((blt_isName y /\ blt_isName z) /\ (Of = sx_bEq y z \/ Of = sx_bLtu y z))")
		(def F blr_due ((V Ls Kw Hw Sr D I Q Rg N Sn Dn In Qn Rn Nn class) (dummy x f r set)) wff
			(str #"Hw = mz /\ (((Sn = Sr /\ Dn = D) /\ (In = I /\ Qn = Q)) /\ (Rn = Rg /\ Nn = N)) \/ "
				#"E. x E. f E. r ((((Hw = pr x f /\ blr_compares x f) /\ r = Sr) /\ ((Sn = bl_after r x f /\ Dn = yb_set D (natv x) u1) /\ blt_text V Ls (bl_op r f) I In)) /\ "
				#"((pAdd I Q = pAdd In Qn /\ (Rg = pAdd u2 Rn /\ N = pAdd Kw Nn)) /\ ((pNat Qn /\ pNat Rn) /\ pNat Nn)))"))
		(theorem F pub blr_dueNone ((V Ls Kw Sr D I Q Rg N class)) #"T. -> mz = mz /\ blr_due V Ls Kw mz Sr D I Q Rg N Sr D I Q Rg N"
			(named `(iand ,same (orld (iand ,same (iand (iand (iand ,same ,same) (iand ,same ,same)) (iand ,same ,same)))))))
		(def F blr_item ((M A S Fi E X class) (dummy p t set)) wff
			#"E. p E. t ((mem_raw_loadRel M (pAdd A blf_item) u8 p /\ blm_far (blr_behind A S) t) /\ blt_work M t p Fi E X)")

		# --The rows of rank 0
		(define (from v k h s d i q g n)
			(str "((blr_all J " v " Vf m A B C O S G " i " " q " H " s " " d " W Z F " g " " h " Ls Ad Nb " k #" /\ "
				"(" h #" = mz /\ blr_due Vf Ls Kw " h " " s " " d " " i " " q " " g " " n #" Sn Dn In Qn Rn N)) /\ (blm_same (blt_writes A B C S) M m /\ blr_blocks M m A Nb))"))
		(define (leads v k h s d i q g n) (str (from v k h s d i q g n) " -> blp_ok P L R Y m " run " b " n))
		(define any (leads "v" "k" "h" "s" "d" "i" "q" "g" "n"))
		(def F blr_then ((J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sn Dn In Qn Rn Y P L R N class) (b set) (dummy m v k h s d i q g n set)) wff
			(str "A. m A. v A. k A. h A. s A. d A. i A. q A. g A. n (" any ")"))
		(def F blr_labelled ((M A Nb Fi class) (dummy i n a b r t set)) wff
			(str #"A. i A. n A. a A. b A. r ((Fi = pr i (pr n (pr a (pr b r))) /\ (i = blc_op_block \/ (i = blc_op_addr \/ i = blc_op_jump))) -> "
				#"(pNat b /\ paLT b Nb) /\ E. t (mem_raw_loadRel M (pAdd A blf_block_count) u8 t /\ paLT b t))"))
		(def F blr_row ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Kw Fi E X Sn Dn In Qn Rn Kt Kc Y P L R N class) (b set)) wff
			(str #"(((blm_ready P L M A N /\ (blr_item M A S Fi E X /\ blr_labelled M A Nb Fi)) /\ blr_all J V Vf M A B C O S G I Q H Sr D W Z F Rg mz Ls Ad Nb K) /\ "
				#"((pAdd I Q = pAdd In Qn /\ (pNat Qn /\ ~ paLT Qn blc_most_octets)) /\ (Rg = pAdd Kc Rn /\ pNat Rn))) /\ "
				"blr_then J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sn Dn In Qn Rn bln_next P L R N b -> blp_ok P L R Y M " run " b (pAdd Kt N)"))
		(def F blr_holds ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Fi E X Cx Of Kt Y P L R N class) (b set) (dummy m set)) wff
			(str #"(((blm_ready P L M A N /\ blr_item M A S Fi E X) /\ blr_all J V Vf M A B C O S G I Q H Sr D W Z F Rg mz Ls Ad Nb K) /\ "
				#"A. m ((blr_all J V Vf m A B C O S G I Q H Sr D W Z F Rg (pr Cx Of) Ls Ad Nb K /\ (blm_same (blt_writes A B C S) M m /\ blr_blocks M m A Nb)) -> "
				"blp_ok P L R bln_next m " run " b N)) -> blp_ok P L R Y M " run " b (pAdd Kt N)"))
		(define then "blr_then J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sn Dn In Qn Rn Y P L R N b")
		(theorem F blr_thenAll ((J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sn Dn In Qn Rn Y P L R N class) (b set) (bound m v k h s d i q g n set))
			(str then " -> A. m A. v A. k A. h A. s A. d A. i A. q A. g A. n (" any ")") 'Lid)
		(theorem F blr_thenOut ((J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sn Dn In Qn Rn Y P L R N class) (b set) (bound m v k h s d i q g n set)) (str then " -> " any)
			(fold (λ (p x) `(Lsyl (!! eal ,x) ,p)) '(!! blr_thenAll m v k h s d i q g n) '(m v k h s d i q g n)))
		(define names '(v k h s d i q g n))
		(define classes '(Va Ka Ha Sa Da Ia Qa Ra Na))
		(define text symbol->string)
		(define given (apply leads (map text classes)))
		(theorem F blr_thenC ((J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sn Dn In Qn Rn Y P L R N Va Ka Ha Sa Da Ia Qa Ra Na class) (b m v k h s d i q g n set))
			(str (foldr (λ (e r) (if r (str e #" /\ (" r ")") e)) #false (zip (λ (x c) (str (text x) " = " (text c))) names classes)) " -> ((" any ") <-> (" given "))") (proof (by congr)))
		(theorem F pub blr_thenAt ((J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sn Dn In Qn Rn Y P L R N Va Ka Ha Sa Da Ia Qa Ra Na class) (b set) (bound m v k h s d i q g n set)
				(hV "xSet Va") (hK "xSet Ka") (hH "xSet Ha") (hS "xSet Sa") (hD "xSet Da") (hI "xSet Ia") (hQ "xSet Qa") (hR "xSet Ra") (hN "xSet Na"))
			(str then " -> " given)
			(wits (zip (λ (x h) (list x h)) names'(hV hK hH hS hD hI hQ hR hN))
				`(mpbid (Lsyl blr_thenC ,(foldr (λ (i r) (if r `(iand ,(at 9 i) ,r) (at 9 i))) #false (iota 1 1 10))) (Lsyl (!! blr_thenOut m v k h s d i q g n) ,(up 9)))))

		# --What keeps the state, where no octet changes
		(theorem F blr_sameNone ((M N S class) (bound x y u set)) "blm_same mz M N -> blm_same S M N"
			(named '(Lsyl blm_sameLess (iand (!! iald x (!! iald y (La1i (!! blt_noEl u)))) Lid))))
		(theorem F blr_farNone ((T class) (bound x y v w u set)) "T. -> blm_far mz T"
			(named '(!! iald x (!! iald y (!! iald v (!! iald w (exp (Lsyl (!! blt_noEl u) anrl))))))))

		# --A real row
		(define F (way F "blw_forget" "sink-forget" '((load A "item" Pv)) '((at A 0)) '() '(none) '() (ok-goal "next" '("A"))))
		(theorem F blr_itemAt ((M A S Fi E X class) (bound p t set)) "blr_item M A S Fi E X -> E. p mem_raw_loadRel M (pAdd A blf_item) u8 p"
			(named '(!! eximi p (!! eex t (Lsyl anl anl)))))
		(define now "blr_all J V Vf M A B C O S G I Q H Sr D W Z F Rg mz Ls Ad Nb K")
		(define forgets (str #"(blm_ready P L M A N /\ " now #") /\ blr_then J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sr D I Q Rg bln_next P L R N b"))
		(theorem F blr_forgetAt ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Kw P L R N class) (b set) (bound p m v k h s d i q g n x y u w set) (hM "xSet M")
				(hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Z")
				(hV "xSet V") (hK "xSet K") (hS "xSet Sr") (hD "xSet D") (hI "xSet I") (hQ "xSet Q") (hR "xSet Rg") (hN "xSet N"))
			(str "E. p mem_raw_loadRel M (pAdd A blf_item) u8 p -> (" forgets #" -> blp_ok P L R bln_sink_forget M " run " b (pAdd u1 N))")
			`(!! eex p (exp
				(Lsyl (!! blw_forget_in m hM) (iand ,(on 'anr 'anl 'anl) (iand (!! iald m (exp
					(Lmpd (iand (iand (Lsyl (blr_allHeld hA hB hC hO hG hZ) (iand ,(on 'anl 'anr 'anl 'anr) (iand (La1i (ax_mp tru (!! blr_farNone x y v w u))) anr))) (La1i (ax_mp tru blr_dueNone)))
							(iand (Lsyl (!! blr_sameNone x y u) anr) (Lsyl blr_blocksFar (iand
								(iand (Lsyl ,(core-of (on 'anl 'anl 'anl) 'order) ,(on 'anl 'anr 'anl 'anr)) (iand (La1i (ax_mp tru (!! blr_farNone x y v w u))) anr)) ,(on 'anl 'anr 'anl 'anr 'anr 'anr 'anl)))))
						(Lsyl (!! blr_thenAt m v k h s d i q g n hV hK ,(num 0) hS hD hI hQ hR hN) ,(on 'anl 'anr 'anr))))) anl))))))
		(theorem F pub blr_forget ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Kw Fi E X P L R N class) (b set) (hM "xSet M")
				(hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Z")
				(hV "xSet V") (hK "xSet K") (hS "xSet Sr") (hD "xSet D") (hI "xSet I") (hQ "xSet Q") (hR "xSet Rg") (hN "xSet N"))
			"blr_row J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Kw Fi E X Sr D I Q Rg u1 mz bln_sink_forget P L R N b"
			(named `(Lmpd (iand (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anl 'anl 'anr)) anr)
				(Lsyl (!! blr_forgetAt p m v k h s d i q g n x y u w hM hA hB hC hO hG hZ hV hK hS hD hI hQ hR hN) (Lsyl (!! blr_itemAt p t) ,(on 'anl 'anl 'anl 'anr 'anl))))))

		# --The rows of the higher ranks, and the bodies
		(def F blr_high ((M A S Fi E X class) (dummy l s set)) wff
			(str #"mem_raw_loadRel M (pAdd A blf_item) u8 (pAdd A blf_current) /\ "
				#"(blt_head M (blm_span (pAdd A blf_current) (pAdd A blf_records)) (pAdd A blf_current) Fi E /\ (((E = mz /\ X = mz) /\ ~ blt_lists Fi) \/ E. l E. s ("
				#"(mem_raw_loadRel M (pAdd (pAdd A blf_current) blf_work_front) u8 mz /\ "
				#"(mem_raw_loadRel M (pAdd (pAdd A blf_current) blf_work_list) u8 l /\ mem_raw_loadRel M (pAdd (pAdd A blf_current) blf_work_shift) u8 s)) /\ "
				#"(blt_words M (blr_apart A (pAdd A blf_stack) S) (pAdd A blf_current) mz l s E X /\ paLT s blc_names))))"))
		(def F blr_deepest () class (number-text (* (offset "blc_most-pushes") (offset "blc_size_work"))))
		(def F blr_roomy ((M A class) (dummy p set)) wff "A. p (mem_raw_loadRel M (pAdd A blf_top) u8 p -> ~ paLT (pAdd A blf_blocks) (pAdd p blr_deepest))")
		(def F blr_inner ((A B S Z class)) class "blm_and (blm_span (pAdd A blf_stop) B) (blm_span Z (pAdd A S))")
		(def F blr_between ((B C Z class)) wff #"pNat Z /\ (~ paLT Z B /\ ~ paLT C Z)")
		(define (ends p) `(Lsyl bls_natEnd ,p))
		(define (start p) `(Lsyl blr_fieldNat (iand (Lsyl bls_natA ,p) (La1i ,(bkM-nat (field "stop"))))))
		(define arena (number-text (at-end "arena")))
		# a span below B, and that from X on where X is not below Z, given the order at P
		(define (below p) (λ (s)
			(let* ((a (at-end (car s))) (e (at-end (cadr s))) (nat (λ (k) `(Lsyl blr_fieldNat (iand (Lsyl bls_natA ,p) (La1i ,(bkM-nat k)))))) (b `(Lsyl bls_natB ,p)) (all (at-end "arena")))
				`(Lsyl blm_lessSpan (Lsyl blm_underLeft (Lsyl blm_underEnds (iand (iand (iand ,(nat a) ,(if (eq? e 'B) b (nat e))) (iand ,(start p) ,b))
					(iand (Lsyl blm_addLe (iand (iand (iand (Lsyl bls_natA ,p) (La1i ,(bkM-nat (field "stop")))) (La1i ,(bkM-nat a))) (La1i ,(le (field "stop") a))))
						,(if (eq? e 'B) `(Lsyl ordIrrefl ,b) `(Lsyl bls_upBranches (iand ,p (La1i (iani ,(bkM-nat e) ,(le e all))))))))))))))
		(define (behind p x z le) `(Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underEnds (iand (iand (iand ,x ,(ends p)) (iand ,z ,(ends p))) (iand ,le (Lsyl ordIrrefl ,(ends p))))))))
		(define (less-all ps) (foldr (λ (p r) (if r `(Lsyl blm_lessAnd (iand ,p ,r)) p)) #false ps))
		(theorem F pub blr_innerWrites ((A B C O S Z class)) #"bls_order A B C O S /\ blr_between B C Z -> blm_less (blt_writes A B C S) (blr_inner A B S Z)"
			(named (less-all (list (less-all (append (map (below 'anl) (filter (λ (s) (string? (car s))) writes)) (list (behind 'anl '(Lsyl bls_natC anl) (on 'anr 'anl) (on 'anr 'anr 'anr)))))
				((below 'anl) '("arena" B))))))
		(theorem F pub blr_pushesInner ((A B C O S Z class)) "bls_order A B C O S -> blm_less (blr_pushes A) (blr_inner A B S Z)" ((below 'Lid) '("top" "blocks")))
		(theorem F pub blr_innerMore ((A B C O S Z X class))
			#"(bls_order A B C O S /\ (blr_between B C Z /\ blr_between B C X)) /\ ~ paLT X Z -> blm_less (blr_inner A B S X) (blr_inner A B S Z)"
			(named (less-all (list ((below 'anll) '("stop" B)) (behind 'anll (on 'anl 'anr 'anr 'anl) (on 'anl 'anr 'anl 'anl) 'anr)))))
		(theorem F pub blr_branchStays ((M N A B C O S Z Q X class) (bound x set) (hQ "xSet Q"))
			(str #"((bls_order A B C O S /\ blr_between B C Z) /\ (pNat Q /\ (~ paLT Q B /\ ~ paLT Z (pAdd Q u8)))) /\ "
				#"blm_same (blr_inner A B S Z) M N -> mem_raw_loadRel M Q u8 X -> mem_raw_loadRel N Q u8 X")
			(let* ((order (on 'anl 'anl 'anl)) (z (on 'anl 'anl 'anr 'anl)) (b `(Lsyl bls_natB ,order)) (q (on 'anl 'anr 'anl)) (frame `(iand ,b ,z)))
				(named `(Lsyl (!! blt_loadStays x hQ) (iand anr (iand ,q (Lsyl blm_farClear (iand
					(Lsyl blm_farAnd (iand (Lsyl blm_farSpan (iand (iand (iand ,(start order) ,b) ,frame) (orld (Lsyl ordIrrefl ,b))))
						(Lsyl blm_farSpan (iand (iand (iand ,z ,(ends order)) ,frame) (orrd (Lsyl ordIrrefl ,z))))))
					(iand ,q (Lsyl blm_underEnds (iand (iand (iand ,q (sylc pAddNat ,q (La1i ,(bkM-nat 8)))) ,frame) ,(on 'anl 'anr 'anr))))))))))))
		(define walked (append writes '(("item" "rank") ("top" "blocks") ("body" "last-block") ("open" "opens-end") (B C))))
		(def F blr_walks ((A B C S class)) class (str "blm_and (blt_writes A B C S) " (region-text (drop walked (length writes)))))
		(theorem F pub blr_pushesWalks ((A B C O S class)) "bls_order A B C O S -> blm_less (blr_pushes A) (blr_walks A B C S)"
			(named `(Lsyl blm_lessSpan (Lsyl blm_underRight ,(region-under 'Lid '("top" "blocks") (drop walked (length writes)))))))
		(def F blr_kept ((A B S Z Eh Y M N class)) wff #"blm_same (blr_inner A B S Z) M N /\ pr Y (pr M N) e. Eh")
		(define body-stays "mem_raw_loadRel M (pAdd A blf_body) u8 x -> mem_raw_loadRel N (pAdd A blf_body) u8 x")
		(define body-word '(("body" "last-block")))
		(def F blr_bodyStays ((M N A class) (dummy x set)) wff (str "A. x (" body-stays ")"))
		(theorem F blr_bodyAll ((M N A class) (bound x set)) (str "blr_bodyStays M N A -> A. x (" body-stays ")") 'Lid)
		(theorem F pub blr_bodyFar ((M N A B C O S Sx class))
			(str #"bls_order A B C O S /\ (blm_far Sx " (region-text body-word) #" /\ blm_same Sx M N) -> blr_bodyStays M N A")
			(named `(!! iald x (Lsyl (!! blt_loadStays y blm_addSet) (iand anrr (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA anl) (La1i ,(bkM-nat (field "body")))))
				,(region-far-word 'anl "body" 'anrl body-word)))))))
		(theorem F pub blr_bodyThen ((M N O A class)) #"blr_bodyStays M N A /\ blr_bodyStays N O A -> blr_bodyStays M O A"
			(let ((of (λ (p) `(Lsyl (!! eal x) (Lsyl (!! blr_bodyAll x) ,p))))) (named `(!! iald x (exp (Lmpd (Lmpd anr ,(of 'anll)) ,(of 'anlr)))))))
		(def F blr_remains ((A B S Z Eh Y M N class)) wff #"blr_kept A B S Z Eh Y M N /\ blr_bodyStays M N A")
		(def F blr_outer ((M A S E X class) (dummy l set)) wff
			(str #"E = mz \/ E. l ((mem_raw_loadRel M (pAdd (pAdd A blf_current) blf_work_list) u8 l /\ mem_raw_loadRel M (pAdd (pAdd A blf_current) blf_work_shift) u8 mz) /\ "
				"blt_words M (blr_outside A S) (pAdd A blf_current) mz l mz E X)"))
		(def F blr_mayBe ((M A S Dp Fi E X P class)) wff
			#"pr P Fi e. Dp \/ ((P = pAdd A blf_stack /\ pr mz Fi e. Dp) /\ (blt_isLow Fi \/ blr_outer M A S E X))")
		(def F blr_allowed ((M A S Dp Fi E X class) (dummy p set)) wff "A. p (mem_raw_loadRel M (pAdd A blf_top) u8 p -> blr_mayBe M A S Dp Fi E X p)")
		(define behind-words '(("blocks" "args") ("places" End)))
		(define top-words '(("stop" "stack")))
		(define (field-nat name) `(Lsyl blr_fieldNat (iand (Lsyl bls_natA anl) (La1i ,(bkM-nat (if (number? name) name (field name)))))))
		(define (in-current f) (+ (field "current") (offset (string-append "blf_work_" f))))
		(define (in-current-text f) (str "pNat A -> pAdd (pAdd A blf_current) blf_work_" f " = pAdd A " (number-text (in-current f))))
		(theorem F blr_currentsList ((A class)) (in-current-text "list") (proof (by lia)))
		(theorem F blr_currentsShift ((A class)) (in-current-text "shift") (proof (by lia)))
		# its word F stays, as LEMMA says where it is
		(define (current-stays f lemma)
			(let ((load (congr 'congr_mem_raw_loadRel same `(Lsyl ,lemma (Lsyl bls_natA anll)) same same)) (at (in-current f)))
				`(exp (mpbird ,load (Lmpd (mpbid ,load anr) (Lsyl (!! blt_loadStays x blm_addSet) (iand anlr
					(iand (Lsyl ,(field-nat at) anl) (Lsyl ,(region-far-word 'anl at (region-far 'anl behind-words top-words) top-words) anl)))))))))
		(theorem F blr_outerKeep ((M N A B C O S E X class)) #"bls_order A B C O S /\ blm_same (blr_behind A S) M N -> blr_outer M A S E X -> blr_outer N A S E X"
			(named `(orimd (La1i Lid) (!! eximd l (animd (animd ,(current-stays "list" 'blr_currentsList) ,(current-stays "shift" 'blr_currentsShift))
				(Lsyl blt_words_keep (iand
					(Lsyl blm_sameLess (iand (Lsyl blr_behindFree (iand anl (iand ,(field-nat "stack") (Lsyl blm_addLe (iand
						(iand (iand (Lsyl bls_natA anl) (La1i ,(bkM-nat (field "stack")))) (La1i ,(bkM-nat (field "blocks")))) (La1i ,(le (field "stack") (field "blocks")))))))) anr))
					(Lsyl blr_freeOutside (iand ,(field-nat "stack") (Lsyl ordIrrefl ,(field-nat "stack")))))))))))
		(theorem F pub blr_mayKeep ((M N A B C O S Dp Fi E X P class))
			#"bls_order A B C O S /\ blm_same (blr_behind A S) M N -> blr_mayBe M A S Dp Fi E X P -> blr_mayBe N A S Dp Fi E X P"
			(named '(orimd (La1i Lid) (anim2d (orimd (La1i Lid) blr_outerKeep)))))
		(def F blr_lift ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Dp Ev Eh Lo Fi E X Is Y Un Js Yn Rn Kt Kc Bl P L R N class) (b set) (dummy m set)) wff
			(str #"(((blm_ready P L M A N /\ ((blr_high M A S Fi E X /\ blr_allowed M A S Dp Fi E X) /\ blr_roomy M A)) /\ blr_all J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K) /\ "
				#"((blr_coming M A S Zs Dp Is /\ (pr M Y e. Ev /\ pr M (pr Un (pr (blt_with Fi E X) Is)) e. Lo)) /\ (Rg = pAdd Kc Rn /\ pNat Rn))) /\ "
				#"A. m (((blr_all J V Vf m A B C O S G I Q H Sr D W Z F Rn Hw Ls Ad Nb K /\ blr_remains A B S Z Eh Y M m) /\ (blr_coming m A S Zs Dp Js /\ (pr m Yn e. Ev /\ pr m (pr Un Js) e. Lo))) -> "
				"blp_ok P L R bln_next m " run " b N) -> blp_ok P L R Bl M " run " b (pAdd Kt N)"))
		(def F blr_pays ((C K Is Q class) (dummy n set)) wff #"E. n ((pNat n /\ blt_sum C Is n) /\ ~ paLT Q (pAdd n K))")
		(def F blr_rooms ((C Z Co Cc Cb Js Q Rg class) (dummy r set)) wff
			#"(blr_pays Co blc_most_octets Js Q /\ blr_pays Cc blc_most_changes Js Rg) /\ E. r ((pNat r /\ pAdd Z r = C) /\ blr_pays Cb blc_branch_slack Js r)")
		(def F blr_body ((M A C S Z Zs Dp Ev Lo Co Cc Cb Bw Is Js Y Un Q Rg class)) wff
			(str #"(blr_coming M A S Zs Dp Is /\ (mem_raw_loadRel M (pAdd A blf_body) u8 Bw /\ (pr M Y e. Ev /\ pr M (pr Un Js) e. Lo))) /\ blr_rooms C Z Co Cc Cb Js Q Rg"))
		(def F blr_ends ((J Vf M A B C O S G Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Js Un Rr Nc P L R N class) (b set) (dummy m v k s d q g e y set)) wff
			(str #"A. m A. v A. k A. s A. d A. q A. g A. e A. y (((blr_all J v Vf m A B C O S G Ij q H s d W Z F g mz Ls Ad Nb k /\ blr_kept A B S Z Eh Y M m) /\ "
				#"((pNat e /\ pAdd g e = Rr) /\ blr_body m A C S Z Zs Dp Ev Lo Co Cc Cb u1 Js Js y Un q g)) -> "
				"blp_ok P L R bln_ended m " run " b (pAdd (pAdd Nc (pMul Ku e)) N))"))
		(def F blr_work ((M A S Fi E X class)) wff #"(blt_isLow Fi /\ blr_item M A S Fi E X) \/ (~ blt_isLow Fi /\ blr_high M A S Fi E X)")
		(def F blr_entered ((Hw Fi class) (dummy x f set)) wff #"Hw = mz \/ (~ blt_isLow Fi \/ E. x E. f (Hw = pr x f /\ blt_branch Fi x))")
		(def F blr_unfused ((Hw T class) (dummy x f set)) wff "A. x A. f (Hw = pr x f -> bl_fuse x f T = sx_Z)")
		(def F blr_says ((A Nb Lo class) (dummy m u f e x r set)) wff "A. m A. u A. f A. e A. x A. r (pr m (pr u (pr (blt_with f e x) r)) e. Lo -> blr_labelled m A Nb f)")
		(def F blt_costs ((Ct Cw U R N class) (dummy s f set)) wff #"E. s E. f ((blt_sum Ct R s /\ pr U f e. Cw) /\ ((pNat s /\ pNat f) /\ N = pAdd s f))")
		(def F blt_drawn ((F E class) (dummy i r j set)) class #"{j | j e. E /\ E. i E. r (F = pr i r /\ paLT i blc_op_fill)}")
		(def F blt_entering ((Kp Kq F E class)) class "pAdd Kp (pMul Kq (blt_drawn F E))")
		(def F blt_paysEnter ((C Kp Kq class) (dummy k e x a set)) wff #"A. k A. e A. x A. a (pr (blt_with k e x) a e. C -> pNat (blt_entering Kp Kq k e) /\ ~ paLT a (blt_entering Kp Kq k e))")
		(def F blt_dues ((Ct Cw Kp Kq U Fi E X Is N class)) wff #"pNat N /\ blt_costs Ct Cw U (pr (blt_with Fi E X) Is) (pAdd N (blt_entering Kp Kq Fi E))")
		(def F blr_runs ((J Vf A B C O S G H W Z F Ls Ad Nb Kw Ku Kp Kq Zs Dp Ev Eh Lo Co Cc Cb Ct Cw Sr D Y T Fi E X Is I Xb Js Ij Na Nc P L R N class) (b set) (dummy m v k h s d i q g n o r u set)) wff
			(str #"A. m A. v A. k A. h A. s A. d A. i A. q A. g A. n A. o A. r A. u (((((((blm_ready P L m A N /\ blr_rowed J A L) /\ blr_says A Nb Lo) /\ (blr_work m A S Fi E X /\ blr_allowed m A S Dp Fi E X)) /\ "
				#"(((blr_entered h Fi /\ blr_unfused h T) /\ (blr_between B C Z /\ (~ paLT Ij I /\ paLT Ij blc_most))) /\ (blt_dues Ct Cw Kp Kq u Fi E X Is Na /\ blt_costs Ct Cw (blm_and u Xb) Js Nc))) /\ "
				#"((blr_all J v Vf m A B C O S G i q H s d W Z F g h Ls Ad Nb k /\ blr_due Vf Ls Kw h s d i q g n Sr D I o r (pAdd Na N)) /\ "
				#"blr_body m A C S Z Zs Dp Ev Lo Co Cc Cb u1 Is (pr (blt_with Fi E X) Is) Y u o r)) /\ "
				"blr_ends J Vf m A B C O S G Ij H W Z F Ls Ad Nb Ku Zs Dp Ev Eh Lo Co Cc Cb Y Js (blm_and u Xb) r Nc P L R N b) -> blp_ok P L R bln_go m " run " b n)"))
	))
