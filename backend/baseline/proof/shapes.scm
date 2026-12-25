# The shapes of the lemmas of the rows and the bodies: the state between 2 items, where the run goes on, and a real row in this shape, that of `forget`
(define-library (backend baseline proof shapes)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof common) field ok-goal)
		(only (backend baseline proof ways) way)
		(only (backend baseline proof items) wits)
		(only (backend baseline proof relate) core-of)
		(backend baseline proof regions)
		(prefix (only (backend baseline proof shows) F) backend/baseline/proof/shows:)
		(prefix (only (backend baseline proof turns) F) backend/baseline/proof/turns:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/shapes"))
		(import-unit F backend/baseline/proof/shows:F)
		(import-unit F backend/baseline/proof/turns:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))
		(define run "(sxd_from1 (cgr_w A mz))")

		# --The state
		(def F blr_state ((J V M A B C O S G I Q H Sr D W Z F Rg Hw Ls class)) wff
			(str #"(bls_core J V M A B C O S G I Q H (sx_arg1 Sr) D I sx_Nil Ls sx_Nil /\ bls_more W M A B C O Z F Rg (sx_arg2 Sr) Hw) /\ "
				#"(abl_regsOk Sr /\ natv (list_len (sx_arg2 Sr)) = Tb0 (Tb0 (Tb1 u1)))"))
		(def F blr_all ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K class)) wff
			(str #"blr_state J V M A B C O S G I Q H Sr D W Z F Rg Hw Ls /\ (blt_owed V Vf Ls Ad K I /\ "
				#"((pNat Nb /\ ~ paLT B (pAdd (pAdd A blc_size_arena) (pMul u8 Nb))) /\ blt_table M A Nb V Ls Ad K))"))
		(def F blr_due ((V Ls Kw Hw Sr D I Q Rg N Sn Dn In Qn Rn Nn class) (dummy x f r set)) wff
			(str #"Hw = mz /\ (((Sn = Sr /\ Dn = D) /\ (In = I /\ Qn = Q)) /\ (Rn = Rg /\ Nn = N)) \/ "
				#"E. x E. f E. r (((Hw = pr x f /\ r = Sr) /\ ((Sn = bl_after r x f /\ Dn = yb_set D (natv x) u1) /\ blt_text V Ls (bl_op r f) I In)) /\ "
				#"(pAdd I Q = pAdd In Qn /\ (Rg = pAdd u2 Rn /\ N = pAdd Kw Nn)))"))
		(theorem F pub blr_dueNone ((V Ls Kw Sr D I Q Rg N class)) "T. -> blr_due V Ls Kw mz Sr D I Q Rg N Sr D I Q Rg N"
			(named `(orld (iand ,same (iand (iand (iand ,same ,same) (iand ,same ,same)) (iand ,same ,same))))))
		(def F blr_item ((M A B C S Fi E X class) (dummy p t set)) wff
			#"E. p E. t ((mem_raw_loadRel M (pAdd A blf_item) u8 p /\ blm_far (blt_writes A B C S) t) /\ blt_work M t p Fi E X)")

		# --The rows of rank 0
		(define (from v k h s d i q g n)
			(str "((blr_all J " v " Vf m A B C O S G " i " " q " H " s " " d " W Z F " g " " h " Ls Ad Nb " k #" /\ "
				"blr_due Vf Ls Kw " h " " s " " d " " i " " q " " g " " n #" Sn Dn In Qn Rn N) /\ blm_same (blt_writes A B C S) M m)"))
		(define (leads v k h s d i q g n) (str (from v k h s d i q g n) " -> blp_ok P L R Y m " run " b " n))
		(define any (leads "v" "k" "h" "s" "d" "i" "q" "g" "n"))
		(def F blr_then ((J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sn Dn In Qn Rn Y P L R N class) (b set) (dummy m v k h s d i q g n set)) wff
			(str "A. m A. v A. k A. h A. s A. d A. i A. q A. g A. n (" any ")"))
		(def F blr_row ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Kw Fi E X Sn Dn In Qn Rn Kt Kc Y P L R N class) (b set)) wff
			(str #"(((blm_ready P L M A N /\ blr_item M A B C S Fi E X) /\ blr_all J V Vf M A B C O S G I Q H Sr D W Z F Rg mz Ls Ad Nb K) /\ "
				#"((pAdd I Q = pAdd In Qn /\ pNat Qn) /\ (Rg = pAdd Kc Rn /\ pNat Rn))) /\ "
				"blr_then J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sn Dn In Qn Rn bln_next P L R N b -> blp_ok P L R Y M " run " b (pAdd Kt N)"))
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
		(define all "J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K")
		(define core (on 'anl 'anl 'anl 'anl))
		(define more (on 'anl 'anl 'anl 'anr))
		(define none '(Lsyl (!! blr_sameNone x y u) anr))
		(define order (core-of core 'order))
		(define args (field "args"))
		(theorem F blr_allIdle ((J V Vf M N A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K class) (bound x y u set)
				(hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Z"))
			(str "blr_all " all #" /\ blm_same mz M N -> blr_all J V Vf N A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K")
			(named `(iand (iand (iand (Lsyl (bls_idled hA hB hC hO hG (iani ,(bkM-nat args) ,(le args args))) (iand ,core ,none))
						(Lsyl (bls_moreStays hZ) (iand (iand ,order ,none) ,more))) ,(on 'anl 'anl 'anr))
					(iand ,(on 'anl 'anr 'anl) (iand ,(on 'anl 'anr 'anr 'anl) (Lsyl blt_tableKeep (iand (iand (iand ,order ,none) ,(on 'anl 'anr 'anr 'anl)) ,(on 'anl 'anr 'anr 'anr))))))))

		# --A real row
		(define F (way F "blw_forget" "sink-forget" '((load A "item" Pv)) '((at A 0)) '() '(none) '() (ok-goal "next" '("A"))))
		(theorem F blr_itemAt ((M A B C S Fi E X class) (bound p t set)) "blr_item M A B C S Fi E X -> E. p mem_raw_loadRel M (pAdd A blf_item) u8 p"
			(named '(!! eximi p (!! eex t (Lsyl anl anl)))))
		(define now "blr_all J V Vf M A B C O S G I Q H Sr D W Z F Rg mz Ls Ad Nb K")
		(define forgets (str #"(blm_ready P L M A N /\ " now #") /\ blr_then J Vf M A B C O S G H W Z F Ls Ad Nb Kw Sr D I Q Rg bln_next P L R N b"))
		(theorem F blr_forgetAt ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Kw P L R N class) (b set) (bound p m v k h s d i q g n x y u set) (hM "xSet M")
				(hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Z")
				(hV "xSet V") (hK "xSet K") (hS "xSet Sr") (hD "xSet D") (hI "xSet I") (hQ "xSet Q") (hR "xSet Rg") (hN "xSet N"))
			(str "E. p mem_raw_loadRel M (pAdd A blf_item) u8 p -> (" forgets #" -> blp_ok P L R bln_sink_forget M " run " b (pAdd u1 N))")
			`(!! eex p (exp
				(Lsyl (!! blw_forget_in m hM) (iand ,(on 'anr 'anl 'anl) (iand (!! iald m (exp
					(Lmpd (iand (iand (Lsyl (!! blr_allIdle x y u hA hB hC hO hG hZ) (iand ,(on 'anl 'anr 'anl 'anr) anr)) (La1i (ax_mp tru blr_dueNone))) ,none)
						(Lsyl (!! blr_thenAt m v k h s d i q g n hV hK ,(num 0) hS hD hI hQ hR hN) ,(on 'anl 'anr 'anr))))) anl))))))
		(theorem F pub blr_forget ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Kw Fi E X P L R N class) (b set) (hM "xSet M")
				(hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G") (hZ "xSet Z")
				(hV "xSet V") (hK "xSet K") (hS "xSet Sr") (hD "xSet D") (hI "xSet I") (hQ "xSet Q") (hR "xSet Rg") (hN "xSet N"))
			"blr_row J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Kw Fi E X Sr D I Q Rg u1 mz bln_sink_forget P L R N b"
			(named `(Lmpd (iand (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anl 'anl 'anr)) anr)
				(Lsyl (!! blr_forgetAt p m v k h s d i q g n x y u hM hA hB hC hO hG hZ hV hK hS hD hI hQ hR hN) (Lsyl (!! blr_itemAt p t) ,(on 'anl 'anl 'anl 'anr))))))

		# --The items to come
		(def F blr_coming ((M A B C S Zs Is class) (dummy p q t set)) wff
			(str #"E. p E. q E. t (((mem_raw_loadRel M (pAdd A blf_top) u8 p /\ mem_raw_loadRel M (pAdd A blf_next) u8 q) /\ "
				#"(mem_raw_loadRel M (pAdd A blf_stop) u8 Zs /\ blm_far (blt_writes A B C S) t)) /\ blt_comes M t (pAdd A blf_stack) Zs p q Is)"))
		(define writes (list '("pos" "out-end") '("head-frame" "args") '("change" "changes-end") '("held" "order") '("head" "spare") '("places" "arena") '(C End)))
		(define words '(("stop" "current") ("top" "stack")))
		(theorem F blr_writesFar ((A B C O S class)) (str "bls_order A B C O S -> blm_far (blt_writes A B C S) " (region-text words))
			`(Lsyl blm_farAnd (iand ,(region-far 'Lid writes words) ,(region-far 'Lid '(("arena" B)) words))))
		(theorem F pub blr_comingKeep ((M N A B C O S Zs Is class))
			#"bls_order A B C O S /\ blm_same (blt_writes A B C S) M N -> blr_coming M A B C S Zs Is -> blr_coming N A B C S Zs Is"
			(let* ((order (on 'anl 'anl))
					(stays (λ (name p) `(Lmpd ,p (Lsyl (!! blt_loadStays x blm_addSet) (iand ,(on 'anl 'anr) (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA ,order) (La1i ,(bkM-nat (field name)))))
						,(region-far-word order name `(Lsyl blr_writesFar ,order) words))))))))
				(named `(!! eximd p (!! eximd q (!! eximd t (exp
					(iand (iand (iand ,(stays "top" (on 'anr 'anl 'anl 'anl)) ,(stays "next" (on 'anr 'anl 'anl 'anr))) (iand ,(stays "stop" (on 'anr 'anl 'anr 'anl)) ,(on 'anr 'anl 'anr 'anr)))
						(Lmpd ,(on 'anr 'anr) (Lsyl blt_comesKeep (iand ,(on 'anl 'anr) ,(on 'anr 'anl 'anr 'anr))))))))))))

		# --The rows of the higher ranks, and the bodies
		(def F blr_inner ((A B S Z class)) class "blm_and (blm_span (pAdd A blf_stop) B) (blm_span Z (pAdd A S))")
		(def F blr_between ((B C Z class)) wff #"pNat Z /\ (~ paLT Z B /\ ~ paLT C Z)")
		(define (ends p) `(Lsyl bls_natEnd ,p))
		(define (start p) `(Lsyl blr_fieldNat (iand (Lsyl bls_natA ,p) (La1i ,(bkM-nat (field "stop"))))))
		(define arena (number-text (at-end "arena")))
		(theorem F blr_upB ((A B C O S K class))
			(str #"(((pNat A /\ pNat B) /\ (pNat C /\ (pNat O /\ pNat S))) /\ ((~ paLT B (pAdd A " arena #") /\ ~ paLT C B) /\ (~ paLT O C /\ ~ paLT (pAdd A S) O))) /\ "
				#"(pNat K /\ ~ paLT " arena " K) -> ~ paLT B (pAdd A K)")
			(proof (by lia :cert ((4 1) (0 1)))))
		# a span below B, and that from X on where X is not below Z, given the order at P
		(define (below p) (λ (s)
			(let* ((a (at-end (car s))) (e (at-end (cadr s))) (nat (λ (k) `(Lsyl blr_fieldNat (iand (Lsyl bls_natA ,p) (La1i ,(bkM-nat k)))))) (b `(Lsyl bls_natB ,p)) (all (at-end "arena")))
				`(Lsyl blm_lessSpan (Lsyl blm_underLeft (Lsyl blm_underEnds (iand (iand (iand ,(nat a) ,(if (eq? e 'B) b (nat e))) (iand ,(start p) ,b))
					(iand (Lsyl blm_addLe (iand (iand (iand (Lsyl bls_natA ,p) (La1i ,(bkM-nat (field "stop")))) (La1i ,(bkM-nat a))) (La1i ,(le (field "stop") a))))
						,(if (eq? e 'B) `(Lsyl ordIrrefl ,b) `(Lsyl blr_upB (iand ,p (La1i (iani ,(bkM-nat e) ,(le e all))))))))))))))
		(define (behind p x z le) `(Lsyl blm_lessSpan (Lsyl blm_underRight (Lsyl blm_underEnds (iand (iand (iand ,x ,(ends p)) (iand ,z ,(ends p))) (iand ,le (Lsyl ordIrrefl ,(ends p))))))))
		(define (less-all ps) (foldr (λ (p r) (if r `(Lsyl blm_lessAnd (iand ,p ,r)) p)) #false ps))
		(theorem F pub blr_innerWrites ((A B C O S Z class)) #"bls_order A B C O S /\ blr_between B C Z -> blm_less (blt_writes A B C S) (blr_inner A B S Z)"
			(named (less-all (list (less-all (append (map (below 'anl) (filter (λ (s) (string? (car s))) writes)) (list (behind 'anl '(Lsyl bls_natC anl) (on 'anr 'anl) (on 'anr 'anr 'anr)))))
				((below 'anl) '("arena" B))))))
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
		(def F blr_kept ((A B S Z Eh Y M N class)) wff #"blm_same (blr_inner A B S Z) M N /\ pr Y (pr M N) e. Eh")
		(def F blr_lift ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K Zs Ev Eh Lo Fi E X Is Y Js Yn Rn Kt Kc Bl P L R N class) (b set) (dummy m u set)) wff
			(str #"(((blm_ready P L M A N /\ blr_item M A B C S Fi E X) /\ blr_all J V Vf M A B C O S G I Q H Sr D W Z F Rg Hw Ls Ad Nb K) /\ "
				#"((blr_coming M A B C S Zs Is /\ pr M Y e. Ev) /\ (Rg = pAdd Kc Rn /\ pNat Rn))) /\ "
				#"A. m (((blr_all J V Vf m A B C O S G I Q H Sr D W Z F Rn Hw Ls Ad Nb K /\ blr_kept A B S Z Eh Y M m) /\ ((blr_coming m A B C S Zs Js /\ pr m Yn e. Ev) /\ A. u (pr M u e. Lo -> pr m u e. Lo))) -> "
				"blp_ok P L R bln_next m " run " b N) -> blp_ok P L R Bl M " run " b (pAdd Kt N)"))
		(def F blr_pays ((C Is Q class) (dummy n set)) wff #"E. n (blt_sum C Is n /\ ~ paLT Q n)")
		(def F blr_body ((M A B C S Zs Ev Lo Co Cc Is Js Y Un Q Rg class)) wff
			(str #"(blr_coming M A B C S Zs Is /\ (mem_raw_loadRel M (pAdd A blf_body) u8 u1 /\ "
				#"(pr M Y e. Ev /\ pr M Un e. Lo))) /\ (blr_pays Co Js Q /\ blr_pays Cc Js Rg)"))
		(def F blr_ends ((J Vf M A B C O S G Ij H W Z F Ls Ad Nb Zs Ev Eh Lo Co Cc Y Js Un P L R N class) (b set) (dummy m v k s d q g y set)) wff
			(str #"A. m A. v A. k A. s A. d A. q A. g A. y (((blr_all J v Vf m A B C O S G Ij q H s d W Z F g mz Ls Ad Nb k /\ blr_kept A B S Z Eh Y M m) /\ blr_body m A B C S Zs Ev Lo Co Cc Js Js y Un q g) -> "
				"blp_ok P L R bln_ended m " run " b N)"))
		(def F blr_runs ((J Vf A B C O S G H W Z F Ls Ad Nb Kw Zs Ev Eh Lo Co Cc Ct Sr D Y Fi E X Is I Xb Js Ij Na Nc P L R N class) (b set) (dummy m v k h s d i q g n o r u set)) wff
			(str #"A. m A. v A. k A. h A. s A. d A. i A. q A. g A. n A. o A. r A. u (((((blm_ready P L m A N /\ blr_item m A B C S Fi E X) /\ "
				#"(blr_between B C Z /\ (blt_sum Ct (pr (blt_with Fi E X) Is) Na /\ blt_sum Ct Js Nc))) /\ "
				#"((blr_all J v Vf m A B C O S G i q H s d W Z F g h Ls Ad Nb k /\ blr_due Vf Ls Kw h s d i q g n Sr D I o r (pAdd Na N)) /\ "
				#"blr_body m A B C S Zs Ev Lo Co Cc Is (pr (blt_with Fi E X) Is) Y u o r)) /\ "
				"blr_ends J Vf m A B C O S G Ij H W Z F Ls Ad Nb Zs Ev Eh Lo Co Cc Y Js (blm_and u Xb) P L R (pAdd Nc N) b) -> blp_ok P L R bln_go m " run " b n)"))
	))
