# All of `bl_args`: the walk to the second bank, the parallel move, the loads and the walk back, one behind the other
(define-library (backend amd64-baseline proof argsdo)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-ne)
		(only (backend object proof tac) at up pth fst snd)
		(backend amd64-baseline proof tac)
		(only (backend amd64-bootstrap proof sx lits) nat lt)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend amd64-baseline proof argpast) F) backend/amd64-baseline/proof/argpast:)
		(prefix (only (logic word lia) F) logic/word/lia:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/argsdo"))
		(import-unit F backend/amd64-baseline/proof/argpast:F)
		(import-unit F logic/word/lia:F)
		(define same '(La1i mEqId))
		(define new '(bi2i mSetEq))
		(define (s . xs) (string-concatenate xs))
		(define seats "(sx_B1 (sx_B0 (sx_B1 (sx_B1 sx_Z))))")
		(define set13 `(La1i (ax_mp ,(sxb-isnat 13) sx_indSet)))
		(define nat13 `(Lsyl natvNat (La1i ,(sxb-isnat 13))))
		(define past "(bl_past X bl_order)")

		# -- No register for an argument is rax

		(theorem F abj_outMore ((H T N class)) #"(sx_isNat H /\ sx_isList sxt_Nat T) /\ (xSet N /\ (~ N = natv H /\ abj_out N T)) -> abj_out N (sx_Cons H T)"
			`(Lsyl (bi2i (!! abj_outIs j)) (!! ialda j (mtd ,(pth 'anl 'anr 'anr 'anl) (exp (Lmpd
				(Lsyl (!! abj_natsInv i) (iand (iand ,(pth (up 2) 'anl) (iand (La1i xSetS) ,(pth (up 2) 'anr 'anl))) anr))
				(eord (exp (Lsyl anr anr))
					(!! opsElim i (exp (sylc absurd (Lsyl abj_outNo (iand ,(pth (up 3) 'anr 'anr 'anr)
						(Lsyl (!! abp_msNat i n i2) (mpbid (Lsyl abj_natCg (Lsyl anl anr)) ,(at 3 1))))) (Lsyl anr anr)))))))))))
		(theorem F abj_outNone ((N class)) "abj_out N sx_Nil" '(ax_mp (!! ax_gen j (mtd (La1i obq_neFT) (exp (Lsyl xNone (iand (La1i sxd_natsNil) anr))))) (bi2i (!! abj_outIs j))))
		(define order '(3 5 13 14 15 6 7 2 8 9 10 11))
		(define (list-t ns) (foldr (λ (n l) `(ax_mp ,l (ax_mp (ax_mp ,(sxb-isnat n) sx_isNat_el) sx_isList_Cons))) 'sx_isList_Nil ns))
		(define (zero-out ns)
			(if (null? ns) 'abj_outNone
				`(ax_mp (iani (iani ,(sxb-isnat (car ns)) ,(list-t (cdr ns)))
					(iani (xSetN pZeroNat) (iani (ax_mp tru (mtbird (Lsyl Teqeq2 ,(sxb-natv (car ns))) (La1i ,(bkM-ne 0 (car ns))))) ,(zero-out (cdr ns))))) abj_outMore)))
		(theorem F pub abj_zeroOut () "abj_out mz bl_order" (zero-out order))

		# -- The registers S behind the loads, for the state R, K before all

		(define others #"((pNat (x_reg R x_rax) -> pNat (x_reg S x_rax)) /\ A. n ((pNat n /\ ~ n = mz) /\ abj_out n bl_order -> x_reg S n = x_reg R n))")
		(define puts "abj_zip X bl_order (abj_puts L Q R K S)")
		(def F local abj_early ((L Q R K X S class) (dummy n set)) wff (s others #" /\ " puts))
		(theorem F abj_earlyIs ((L Q R K X S class) (bound n set)) (s "abj_early L Q R K X S <-> " others #" /\ " puts) 'biid)
		(theorem F abj_landedIs ((L Q R K X S H class) (bound n set))
			(s "abj_landed L Q R K X S H <-> " others #" /\ (" puts #" /\ abj_all " past " (natv " seats ") (abj_saves L Q R K H))") 'biid)
		(define (not-rax j e) `(Lsyl abj_notIn (iand (La1i abj_zeroOut) (iand ,j ,e))))
		(theorem F abj_earlyBut ((L Q R K X class) (p q set) (bound n j y e u set)) #"abj_early L Q R K X p /\ abl_butRax p q -> abj_early L Q R K X q"
			(let ((was '(Lsyl (bi1i (!! abj_earlyIs n)) anl)))
				`(Lsyl (bi2i (!! abj_earlyIs n)) (iand
					(iand (syld ,(pth was 'anl 'anl) (Lsyl abj_butNum anr))
						(!! ialda n ,(tr `(Lsyl abj_butAll (iand (Lsyl anr anl) (iand (La1i xSetS) ,(pth 'anr 'anl 'anr)))) `(Lmpd anr (Lsyl (!! eal n) (Lsyl ,(pth was 'anl 'anr) anl))))))
					(Lmpd ,(snd was) (!! abj_zipTo j y e (!! abj_putsI u (La1i xSetS)
						,(tr `(Lsyl abj_butAll (iand ,(pth (up 2) 'anr) (iand (La1i xSetS) ,(not-rax (pth 'anl 'anr 'anl 'anl 'anl) (pth 'anl 'anr 'anl 'anr 'anr)))))
							`(Lsyl abj_putsAt (iand (iand (La1i xSetS) ,(pth 'anl 'anr 'anr)) anr))))))))))

		# -- The memories that the parallel move may lead to

		(define (kept m) (s "((" m " e. W /\\ abl_cells u1000 K " m ") /\\ abj_all X (natv " seats ") (abj_waits L Q R K " m "))"))
		(def F local abj_keeps ((L Q R K W X class) (dummy m set)) class (s "{m | " (kept "m") "}"))
		(theorem F abj_keepsCg ((L Q R K W X M H class)) (s "M = H -> (" (kept "M") " <-> " (kept "H") ")") '(:steps (by congr)))
		(theorem F abj_keepsIs ((L Q R K W X M class)) (s "M e. abj_keeps L Q R K W X -> " (kept "M")) '(!! sx_abE x v abj_keepsCg))
		(theorem F abj_keepsI ((L Q R K W X M class)) (s "ws_isSet M -> " (kept "M") " -> M e. abj_keeps L Q R K W X") '(!! sx_abI x v abj_keepsCg))
		(theorem F abj_seatIn ((Y class)) #"pNat Y /\ paLT Y (pAdd u1000 (Tb1 (Tb0 (Tb1 u1)))) -> paLT Y u2000" (proof (by lia :cert ((0 1)))))
		(theorem F abj_seatLow ((Y I Z class)) #"((pNat Y /\ ~ paLT Y u1000) /\ (pNat I /\ pNat Z)) /\ (paLT Z u1000 /\ Z = I) -> ~ I = Y" (proof (by lia :cert (lt ((0 -1) (2 1) (1 1))))))
		(theorem F abj_seatFar ((Y I N class)) #"((pNat Y /\ paLT Y (pAdd u1000 (Tb1 (Tb0 (Tb1 u1))))) /\ (pNat I /\ ~ paLT I N)) /\ (pNat N /\ N = Tb1 (Tb0 (Tb1 u1))) -> ~ pAdd I u1000 = Y" (proof (by lia :cert (gt ((1 1) (0 -1) (2 1))))))
		(define seat #"(pNat Y /\ (~ paLT Y u1000 /\ paLT Y (pAdd u1000 abl_seats)))")
		(theorem F abj_seatKeep ((L Q R K Y class) (h m v i z set) (bound u set))
			(s "(((" seat #" /\ mem_raw_storeRel h (abp_cell Y) u8 v m) /\ (pNat i /\ ~ paLT i (natv " seats #"))) /\ (sx_isNat z /\ paLT (natv z) u1000)) /\ pr i z e. abj_waits L Q R K h -> pr i z e. abj_waits L Q R K m")
			(let* ((nY (pth 'anl 'anl 'anl 'anl 'anl)) (low (pth 'anl 'anl 'anl 'anl 'anr 'anl)) (high (pth 'anl 'anl 'anl 'anl 'anr 'anr)) (store (pth 'anl 'anl 'anl 'anr))
					(nI (pth 'anl 'anl 'anr 'anl)) (old '(Lsyl (!! abj_waitsAt u) (iand (iand (La1i xSetS) (Lsyl anr anl)) anr)))
					(keep (λ (nat ne) `(Lsyl abl_cellKeep (iand (iand (iand ,(pth (up 2) nY) ,nat) ,ne) ,(pth (up 2) store))))))
				`(!! abj_waitsI u (La1i xSetS) (iand
					(exp (Lmpd (Lmpd anr (Lsyl ,(fst old) anl)) ,(keep `(Lsyl ,nI ,(up 2)) `(Lsyl abj_seatLow (iand (iand (iand (Lsyl ,nY ,(up 2)) (Lsyl ,low ,(up 2)))
						(iand (Lsyl ,nI ,(up 2)) (Lsyl natvNat (Lsyl ,(pth 'anl 'anr 'anl) ,(up 2))))) (iand (Lsyl ,(pth 'anl 'anr 'anr) ,(up 2)) (Lsyl anr anr)))))))
					(exp (Lmpd (Lmpd anr (Lsyl ,(snd old) anl)) ,(keep `(sylc pAddNat (Lsyl ,nI ,(up 2)) (La1i ,(nat 4096))) `(Lsyl abj_seatFar (iand (iand (iand (Lsyl ,nY ,(up 2)) (Lsyl ,high ,(up 2)))
						(Lsyl ,(pth 'anl 'anl 'anr) ,(up 2))) (iand ,nat13 ,(sxb-natv 13)))))))))))
		(theorem F abj_keepsBank ((L Q R K W X class) (bound k y v m i j z u set)) #"abj_free W /\ sx_isList (abj_arg L Q R K) X -> abl_bank (abj_keeps L Q R K W X)"
			(let* ((was `(Lsyl abj_keepsIs (Lsyl sx_elOf ,(pth 'anr 'anl 'anl)))) (in-seat (pth 'anr 'anl 'anr)) (store (pth 'anr 'anr)) (nY (pth in-seat 'anl)) (low (pth in-seat 'anr 'anl)) (high (pth in-seat 'anr 'anr))
					(nJ (pth 'anr 'anl 'anl 'anl)) (nZ (pth 'anr 'anl 'anl 'anr)) (far `(Lsyl abj_farther (iand (iand ,nat13 ,nJ) ,(pth 'anr 'anl 'anr)))))
				`(!! iald k (!! iald y (!! iald v (!! ialda m (Lsyl abl_elAt (sylc abj_keepsI (La1i xSetS) (iand
					(iand
						(Lsyl abj_freeAt (iand (iand ,(pth 'anl 'anl) ,(pth was 'anl 'anl)) (iand (iand ,nY (Lsyl abj_seatIn (iand ,nY ,high))) (iand (La1i xSetS) ,store))))
						(Lsyl abj_cellsTrans (iand ,(pth was 'anl 'anr) (Lsyl abj_cellsWrite (iand (iand (iand (La1i ,(nat 4096)) ,nY) ,low) ,store)))))
					(!! abj_allI i j z (Lsyl (!! abj_seatKeep u) (iand
						(iand (iand (iand (Lsyl ,in-seat anl) (Lsyl ,store anl)) ,far)
							(Lsyl anl (Lsyl (!! abj_argIs u) (Lsyl abj_argIn (iand (iand ,nZ ,(pth 'anl 'anl 'anr)) (iand ,nJ ,(pth 'anr 'anr)))))))
						(mpbird (Lsyl abj_posCg ,(pth 'anr 'anl 'anr)) (Lsyl abj_allAt (iand (iand (Lsyl ,(snd was) anl) ,nat13) (iand (iand ,nJ ,nZ) ,(pth 'anr 'anr)))))))))))))))))

		# -- What the code J behind it all may count on

		(define ps "N C V E L T J Q R K W X")
		(define (ended q t) (s "(" t " e. W /\\ abj_landed L Q R K X " q " " t " -> abl_does N C V E L T J " q " " t ")"))
		(def F local abj_landEnd ((N C V E L T J Q R K W X class) (dummy q t set)) wff (s "A. q A. t " (ended "q" "t")))
		(theorem F abj_landEndCg ((N C V E L T J Q R K W X A B M D class)) (s "A = B /\\ M = D -> (" (ended "A" "M") " <-> " (ended "B" "D") ")") '(:steps (by congr)))
		(theorem F abj_landEndAt ((N C V E L T J Q R K W X class) (q t set)) (s "abj_landEnd " ps " -> " (ended "q" "t"))
			`(Lsyl (!! get b (bi1d (Lsyl abj_landEndCg (iand ,same ,new)))) (!! get a (bi1d (!! aleqd b (Lsyl abj_landEndCg (iand ,new ,same)))))))

		# -- The phases, from the last to the first

		(define g (s "((((sx_isPlaces Q /\\ ws_isSet J) /\\ (abj_free W /\\ k e. W)) /\\ (sx_isList (abj_arg L Q r k) X /\\ paLT (natv (list_len X)) u1000)) /\\ abj_landEnd N C V E L T J Q r k W X)"))
		(define (g-of p . path) (apply pth (cons p path)))
		(define (places p) (pth p 'anl 'anl 'anl 'anl))
		(define (set-j p) (pth p 'anl 'anl 'anl 'anr))
		(define (free p) (pth p 'anl 'anl 'anr 'anl))
		(define (args p) (pth p 'anl 'anr 'anl))
		(define (room p) `(Lsyl abj_pastRoom ,(pth p 'anl 'anr)))
		(define (set-of p) `(Lsyl sx_indSet ,p))
		(define set-order '(La1i bl_orderSet))
		(define back (s "(bl_back Q " past " " seats " J)"))
		(define loads (s "(bl_loads Q X bl_order " back ")"))
		(define moves "(bl_moves Q X bl_order)")
		(define keeps (s "(abj_keeps L Q r k W " past ")"))
		(define (back-set p) (mp* 'bl_backSet (set-of (places p)) `(sylc bl_pastSet ,(set-of (args p)) ,set-order) set13 (set-j p)))
		(define (loads-set p) (mp* 'bl_loadsSet (set-of (places p)) (set-of (args p)) set-order (back-set p)))
		(define (does code q t) (s "abl_does N C V E L T " code " " q " " t))

		(theorem F abj_fromBack ((N C V E L T J Q W X class) (r k p h set) (bound q t n j y e u set))
			(s "(" g " /\\ ((h e. W /\\ abj_all " past " (natv " seats ") (abj_waits L Q r k h)) /\\ abj_early L Q r k X p)) -> " (does back "p" "h"))
			`(Lmpd (iand (iand (iand (La1i abj_butRefl) ,(pth 'anr 'anl 'anl)) (iand ,(room 'anl) ,(pth 'anr 'anl 'anr)))
					(!! iald q (!! ialda t ,(let ((early `(Lsyl (bi1i (!! abj_earlyIs n)) (Lsyl (!! abj_earlyBut n j y e u) (iand ,(pth 'anl 'anr 'anr) ,(pth 'anr 'anl 'anl))))))
						`(Lmpd (iand ,(pth 'anr 'anl 'anr) (Lsyl (bi2i (!! abj_landedIs n)) (iand ,(fst early) (iand ,(snd early) ,(pth 'anr 'anr 'anr))))) (Lsyl abj_landEndAt ,(pth 'anl 'anl 'anr)))))))
				(Lsyl abj_backAt (iand (sylc abj_backDoes (iand (iand ,(places 'anl) ,(set-j 'anl)) ,(free 'anl)) (Lsyl abj_pastArgs ,(args 'anl))) ,set13))))

		(define moved #"(abl_butRax r q /\ abj_moved L Q q k z (bl_moves Q X bl_order) X bl_order)")
		# the arguments that were in registers when the moves began are in those for them, in the state S behind the moves
		(theorem F abj_regsNow ((L Q X class) (r k q z s set) (bound j y e u set))
			#"(sx_isList (abj_arg L Q r k) X /\ (abl_butRax r q /\ abl_butRax z s)) /\ abj_zip X bl_order (abj_regs L Q q k z) -> abj_zip X bl_order (abj_regs L Q r k s)"
			(let* ((g2 (up 3)) (typed (pth (up 2) 'anr 'anl)) (arg `(Lsyl (!! abj_argIs u) (Lsyl abj_argIn (iand (iand ,(pth typed 'anl 'anr) ,(pth g2 'anl 'anl)) (iand ,(pth typed 'anl 'anl) ,(pth typed 'anr 'anl)))))))
				`(Lmpd anr (!! abj_zipTo j y e (!! abj_regsI u (La1i xSetS)
					,(tr `(Lsyl abj_butAll (iand ,(pth g2 'anl 'anr 'anr) (iand (La1i xSetS) ,(not-rax (pth typed 'anl 'anl) (pth typed 'anr 'anr)))))
						`(Lmpd (Lsyl abj_hasTo (iand (iand anr (iand ,(pth g2 'anl 'anr 'anl) (La1i abl_cellsRefl))) ,(fst arg)))
							(Lsyl (!! eal u) (Lsyl (!! abj_regsAt u) (iand (iand (La1i xSetS) ,(pth (up 2) 'anr 'anr)) (Lsyl anr anl)))))))))))
		(theorem F abj_fromMoves ((N C V E L T J Q W X class) (r k q z s m set) (bound p t n j y e u b set))
			(s "((" g " /\\ " moved ") /\\ (abl_butRax z s /\\ m e. " keeps ")) -> " (does loads "s" "m"))
			(let* ((g1 (pth 'anl 'anl)) (but (pth 'anl 'anr 'anl)) (mov (pth 'anl 'anr 'anr)) (late (pth 'anr 'anl)) (mem `(Lsyl abj_keepsIs (Lsyl anr anr)))
					(there (λ (n-set out) `(Lsyl abj_outMovesAt (iand (Lsyl ,mov ,(up 2)) (iand ,n-set ,out)))))
					(zero '(La1i (xSetN pZeroNat))) (zero-out '(La1i abj_zeroOut))
					(rax `(exp (mpbird (Lsyl bNatCong (Lsyl abj_keptAt (iand (Lsyl anl (Lsyl anr anl)) (iand ,zero ,zero-out))))
						(Lmpd (mpbird (Lsyl bNatCong (Lsyl anr ,(there zero zero-out))) (Lmpd anr (Lsyl abj_butNum (Lsyl ,but ,(up 2))))) (Lsyl abj_butNum (Lsyl ,late ,(up 2)))))))
					(ne (pth 'anr 'anl 'anr)) (out '(Lsyl anr anr))
					(rest `(!! ialda n ,(tr `(Lsyl abj_keptAt (iand (Lsyl anl (Lsyl anr anl)) (iand (La1i xSetS) ,out)))
						`(Lsyl abj_butAll (iand (Lsyl ,late ,(up 2)) (iand (La1i xSetS) ,ne)))
						`(Lsyl anr ,(there '(La1i xSetS) out))
						`(Lsyl abj_butAll (iand (Lsyl ,but ,(up 2)) (iand (La1i xSetS) ,ne)))))))
				`(Lmpd (iand (iand ,(pth mem 'anl 'anr) (La1i abj_freesOrder)) (iand
						(Lsyl (!! abj_regsNow j y e u) (iand (iand ,(args g1) (iand ,but ,late)) (Lsyl anr (Lsyl anr (Lsyl (bi1i (!! abj_movedIs n)) ,mov)))))
						(!! iald p (exp (Lsyl (!! abj_fromBack b t n j y e u) (iand (Lsyl ,g1 anl) (iand (iand (Lsyl ,(pth mem 'anl 'anl) anl) (Lsyl ,(snd mem) anl))
							(Lsyl (bi2i (!! abj_earlyIs n)) (iand (iand ,rax ,rest) (Lsyl anr anr))))))))))
					(Lsyl abj_loadsAt (iand (sylc abj_loadsDo (iand ,(places g1) ,(back-set g1)) ,(args g1)) ,set-order)))))

		(theorem F abj_fewMoves ((A B class)) #"(pNat A /\ B = Tb0 (Tb0 (Tb1 u1))) /\ ~ paLT B A -> paLT A (Tb1 (Tb0 (Tb1 u1)))" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F abj_argsAs ((L Q X class) (r k q set) (bound x u set)) #"sx_isList (abj_arg L Q r k) X /\ abl_butRax r q -> sx_isList (abj_arg L Q q k) X"
			(let ((arg `(Lsyl (!! abj_argIs u) ,(pth 'anr 'anl))))
				`(Lmpd (iand anl anl) (!! abl_listBoth x (sylc (!! abj_argI u) (La1i xSetS) (iand ,(fst arg)
					(Lmpd ,(snd arg) (!! eximd u (exp (Lsyl abj_hasTo (iand (iand anr (iand ,(pth (up 2) 'anr) (La1i abl_cellsRefl))) (Lsyl ,(fst arg) anl))))))))))))
		(theorem F abj_fromOut ((N C V E L T J Q W X class) (r k q t set) (bound z s m p i n j y e u b v c x set))
			(s "(" g " /\\ ((abl_butRax r q /\\ t e. W) /\\ (abl_cells (abl_slot " seats ") k t /\\ abj_all " past " (natv " seats ") (abj_waits L Q r k t)))) -> "
				(does (s "(bl_all " moves " " loads ")") "q" "t"))
			(let* ((g1 (pth 'anl 'anl)) (but (pth 'anr 'anl 'anl)) (slot `(Lsyl abl_slotIn (iand (La1i ,(sxb-isnat 13)) (mpbird (Lsyl word_ltCongL ,(sxb-natv 13)) (La1i ,(lt 13 4096))))))
					(cells `(Lsyl abj_cellsLess (iand (iand (iand ,(fst slot) (La1i ,(nat 4096))) ,(pth slot 'anr 'anl)) ,(pth 'anr 'anr 'anl))))
					(parts '(Lsyl (bi1i (!! abj_movedIs n)) anr)) (par (pth parts 'anl 'anl))
					(len `(Lsyl natvNat (sylc list_lenTy (Lsyl abl_moverTy (Lsyl abl_parList ,par)) (La1i sxt_MoveSized)))))
				`(Lmpd (Lsyl (!! abj_movedAt z) (iand (sylc abj_movesDo ,(places 'anl) (Lsyl (!! abj_argsAs x u) (iand ,(args 'anl) ,but))) (La1i abj_freesOrder)))
					(!! opsElim z (exp (Lsyl abl_allDoes (iand
						(iand (iand (Lsyl (!! abj_keepsBank c y v m i j e u) (iand ,(free g1) (Lsyl abj_pastArgs ,(args g1)))) ,(loads-set g1))
							(Lsyl abj_fewMoves (iand (iand ,len (La1i abj_orderLen)) ,(pth parts 'anl 'anr))))
						(iand (iand ,par (sylc abj_keepsI (La1i xSetS) (Lsyl (iand (iand ,(pth 'anr 'anl 'anr) ,cells) ,(pth 'anr 'anr 'anr)) anl)))
							(!! iald s (!! ialda m (Lsyl (!! abj_fromMoves p b n j y e u i) (iand (iand ,(pth (up 2) 'anl) (iand (Lsyl ,but ,(up 2)) (Lsyl anr anl))) anr))))))))))))

		(theorem F abj_argsAll ((N C V E L T J Q W X class) (r k set) (bound q t z s m p i n j y e u b v c x set))
			(s g " -> " (does "(bl_args Q X J)" "r" "k"))
			(let ((moves-set (mp* 'bl_allSet (mp* 'bl_movesSet (set-of (places 'Lid)) (set-of (args 'Lid)) set-order) (loads-set 'Lid))))
				`(mpbird (Lsyl abl_doesOf (La1i abj_argsIs))
					(Lmpd (iand (iand (iand (iand (La1i abj_butRefl) ,(pth 'anl 'anl 'anr 'anr)) (La1i abl_cellsRefl)) ,(room 'Lid))
							(!! iald q (!! ialda t (!! abj_fromOut z s m p i n j y e u b v c x))))
						(Lsyl abj_outAt (iand (sylc abj_outDoes (iand (iand ,(places 'Lid) ,moves-set) ,(free 'Lid)) (Lsyl abj_pastArgs ,(args 'Lid))) ,set13))))))
		(theorem F pub abj_argsDo ((G wff) (N C V E L T J Q X W class) (r k set) (bound q t set)
				(hq #"G -> (sx_isPlaces Q /\ ws_isSet J) /\ (abj_free W /\ k e. W)") (hx #"G -> sx_isList (abj_arg L Q r k) X /\ paLT (natv (list_len X)) u1000")
				(h #"G /\ (t e. W /\ abj_landed L Q r k X q t) -> abl_does N C V E L T J q t"))
			#"G -> abl_does N C V E L T (bl_args Q X J) r k"
			'(Lsyl (!! abj_argsAll q t z s m p i n j y e u b v c x) (iand (iand hq hx) (!! iald q (!! ialda t h)))))
))
