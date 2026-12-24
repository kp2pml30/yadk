# An object gets a copy of 2 words: the map, the objects and the copies are right again
(define-library (backend collector proof fresh)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof room) F) backend/collector/proof/room:)
		(prefix (only (backend collector proof keeps) F from eight ends corners store begun-store copies-is core) backend/collector/proof/keeps:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/fresh"))
		(import-unit F backend/collector/proof/room:F)
		(import-unit F backend/collector/proof/keeps:F)
		(define F (congr-lemmas F '((cgc_begun 5 #t) (cgc_copy 10 #t))))
		(define str string-append)
		(define from backend/collector/proof/keeps:from)
		(define eight backend/collector/proof/keeps:eight)
		(define corners backend/collector/proof/keeps:corners)
		(define ends backend/collector/proof/keeps:ends)
		(define copies-is backend/collector/proof/keeps:copies-is)
		(define more #"yb_set F y n0")

		# --The map
		(theorem F cgn_at ((F class) (y n0 v w set)) (str "pr v w e. " more #" <-> v = y /\ w = n0 \/ ~ v = y /\ pr v w e. F") `(obl_setAt ,V ,V))
		(theorem F cgn_new ((F class) (y n0 set)) (str "pr y n0 e. " more) `(ax_mp tru (Lsyl (bi2i cgn_at) (orld (iand ,same ,same)))))
		(theorem F cgn_old ((F class) (y n0 v w set)) (str "cgr_none F y /\\ pr v w e. F -> pr v w e. " more) '(Lsyl (bi2i cgn_at) (orrd (iand cgr_noneAt anr))))
		(theorem F cgn_moreOf ((F class) (y n0 set)) (str "cgr_none F y -> obl_more F (" more ")") '(Lsyl (!! obl_moreSet u) (!! cgr_noneE u)))
		(theorem F cgn_objEx ((I class) (v r b s d set) (bound e set)) #"cgc_obj I v r b s d -> E. e pr v e e. I"
			(named `(Lmpd anr (!! opsElim k (exp ,(put-names '() `((e ,(pS V V V V V))) (λ (lf eq) (lf '(wcel (pr v e) I) 'anr))))))))
		(define (cases p new old) `(Lmpd (Lsyl (bi1i cgn_at) ,p) (eord (exp ,new) (exp ,old))))
		(theorem F cgn_mapObj ((I F class) (y n0 r0 b0 s0 d0 set) (bound v w e set))
			(str #"cgc_map I F /\ cgc_obj I y r0 b0 s0 d0 -> pr v w e. " more #" -> E. e pr v e e. I")
			`(exp ,(cases 'anr `(Lmpd (Lsyl (!! cgn_objEx e) ,(pth 'anl 'anl 'anr)) (!! eximd e (exp (sylc xElL (Lsyl xEq1 (Lsyl (opsSym anrl) anl)) anr))))
				(mps '(!! cgi_mapObj v w e) (pth 'anl 'anl 'anl) 'anrr))))
		(theorem F cgn_mapFun ((I F class) (y n0 set) (bound v w u set)) (str "cgc_map I F -> pr v w e. " more " -> pr v u e. " more " -> w = u")
			`(exp (exp ,(cases 'anlr
				(cases 'anlr `(mEqTrd ,(snd 'anlr) (opsSym ,(snd 'anr))) `(sylc absurd ,(fst 'anr) ,(fst 'anlr)))
				(cases 'anlr `(sylc absurd ,(fst 'anlr) ,(fst 'anr)) (mps '(!! cgi_mapFun v w u) (up 4) (snd 'anlr) (snd 'anr)))))))
		(theorem F cgn_objNn ((I class) (v r b s d set)) #"cgc_obj I v r b s d -> ~ v = mz" (named 'anl))
		(theorem F cgn_mapFunOf ((I F A B class) (v set) (hA #"xSet A") (hB #"xSet B")) #"cgc_map I F -> pr v A e. F -> pr v B e. F -> A = B"
			(of-names `((u ,V) (a hA) (b hB)) '(imp (cgc_map I F) (imp (wcel (pr u a) F) (imp (wcel (pr u b) F) (= a b)))) '(!! cgi_mapFun u a b)))
		(theorem F cgn_top_ ((W R C Q M G class)) #"obl_region W R C Q M /\ (pNat G /\ ~ paLT G (pAdd Q M)) -> ~ paLT G W" (proof (by lia :cert ((1 -1) (2 1)))))
		(theorem F cgn_top ((W R B Q M G class)) #"pNat G /\ ~ paLT G (pAdd Q M) -> cgc_tile W R B Q M -> ~ paLT G W" (named (elim '(c) '(Lsyl cgn_top_ (iand anrr anl)))))
		(theorem F cgn_copyI ((I F V N R B S D Q M class)) #"(pr V N e. F /\ cgc_obj I V R B S D) /\ cgc_tile N R B Q M -> cgc_copy I F V N R B S D Q M" 'Lid)
		(define known (str #"((cgc_map I F /\ cgc_sound I) /\ (" copies-is #" /\ pNat G))"))
		(theorem F cgn_ran ((U L I F T X Y S G class) (bound v w e r b s d q m c f t i u k l j set)) (str known #" -> pr v w e. F -> w = mz \/ ~ paLT G w")
			`(exp (casesd
				(exp (orld ,(mps `(cgn_mapFunOf ,V ,(num 0)) (pth (up 2) 'anl 'anl) 'anlr '(sylc xElL (Lsyl xEq1 (opsSym anr)) (Lsyl cgi_mapNull (Lsyl anl (Lsyl anl anll)))))))
				(exp (orrd (Lmpd ,(mps '(!! cgi_mapObj v w e) (pth (up 2) 'anl 'anl) 'anlr) ,(elim '(e) `(Lmpd ,(mps '(!! cgs_objOf v e r b s d) (pth (up 3) 'anl 'anr) '(iand anr anlr)) ,(elim '(r b s d)
					`(Lmpd ,(mps '(!! cgi_copyTile v w r b s d q m) (pth (up 4) 'anr 'anl) `(iand ,(at 4 1) anr)) ,(elim '(q m)
						(mps 'cgn_top `(iand ,(pth (up 5) 'anr 'anr) ,(pth (mps '(!! cgi_copyPlace v w r b s d q m) (pth (up 5) 'anr 'anl) `(Lsyl cgn_copyI (iand (iand ,(at 5 1) anlr) anr))) 'anl 'anr)) 'anr))))))))))))
		(define above #"(paLT G n0 /\ (cgc_obj I y r0 b0 s0 d0 /\ cgr_none F y))")
		(theorem F cgn_fresh ((U L I F T X Y S G class) (n0 set) (bound v w e r b s d q m c f t i u k l j set)) (str known #" /\ paLT G n0 -> pr v w e. F -> ~ w = n0")
			`(exp (Lmpd ,(mps '(!! cgn_ran v w e r b s d q m c f t i u k l j) 'anll 'anr) (eord
				(exp (mtd (Lsyl ordZeroLeast ,(pth (up 2) 'anl 'anr 'anr)) (exp (mpbird (Lsyl ordLtCongR (mEqTrd (opsSym anlr) anr)) ,(pth (up 3) 'anr)))))
				(exp (mtd anr (exp (mpbird (Lsyl ordLtCongR anr) ,(pth (up 3) 'anr)))))))))
		(theorem F cgn_mapInj ((U L I F T X Y S G class) (y n0 set) (bound v u w a e r b s d q m c f t i j k l set))
			(str known #" /\ paLT G n0 -> pr v w e. " more " -> pr u w e. " more " -> v = u")
			(let ((no (λ (u p eq) `(sylc absurd ,(mps (list '!! 'cgn_fresh u 'w 'e 'r 'b 's 'd 'q 'm 'c 'f 't 'i 'a 'k 'l 'j) (up 4) p) ,eq))))
				`(exp (exp ,(cases 'anlr
					(cases 'anlr `(mEqTrd ,(fst 'anlr) (opsSym ,(fst 'anr))) (no 'u (snd 'anr) (snd 'anlr)))
					(cases 'anlr (no 'v (snd 'anlr) (snd 'anr)) (mps '(!! cgi_mapInj v u w) (pth (up 4) 'anl 'anl 'anl) (snd 'anlr) (snd 'anr))))))))
		(theorem F cgn_map ((U L I F T X Y S G class) (y n0 r0 b0 s0 d0 set) (bound v u w a e r b s d q m c f t i j k l set))
			(str known #" /\ " above " -> cgc_map I (" more ")")
			`(Lsyl (!! cgi_mapMake v u w a e) (iand
				(Lsyl (bi2i (obl_setAt ,(num 0) ,(num 0))) (orrd (iand (mtd ,(pth 'anr 'anr 'anl 'cgn_objNn) (exp (opsSym anr))) ,(pth 'anl 'anl 'anl 'cgi_mapNull))))
				(iand ,(all '(v w) '(Lsyl (!! cgn_mapObj v w e) (iand (Lsyl anl anll) (Lsyl anl anrr))))
					(iand ,(all '(v w a) '(Lsyl (!! cgn_mapFun v w a) (Lsyl anl anll)))
						,(all '(v u w) '(Lsyl (!! cgn_mapInj v u w a e r b s d q m c f t i j k l) (iand anl anrl))))))))

		# --The objects: `y` keeps all but the word below octet 0
		(define below "((pNat Z /\\ pAdd Z u8 = V) /\\ mem_raw_storeRel U Z u8 X W)")
		(theorem F cgn_slotLow_ ((Z V I Q class)) #"(pNat Z /\ pAdd Z u8 = V) /\ obl_slotAt V I Q -> ~ paLT Z (pAdd Q u8)" (proof (by lia :cert ((1 1) (0 -1)))))
		(theorem F cgn_octetsHigh_ ((Z V class)) #"pNat Z /\ pAdd Z u8 = V -> ~ paLT V (pAdd Z u8)" (proof (by lia :cert ((0 1)))))
		(theorem F cgn_ownBody ((V R B Q N Z X U W L F S D class)) (str #"cgc_tile V R B Q N /\ " below " -> obl_body U L F V R B S D -> obl_body W L F V R B S D")
			(let* ((g (λ (d . steps) (apply pth (cons (up (+ d 1)) steps)))) (z (λ (d) (g d 'anr 'anl))) (st (λ (d) (g d 'anr 'anr))))
				`(exp (iand ,(mps 'obl_heldKeep '(Lsyl anl anr) `(iand ,(fst (z 0)) ,(st 0))) (iand
					(!! iald i @ !! iald x @ !! iald q @ exp @ exp @ exp @ Lmpd
						,(mps '(!! obl_slotsAt i x q y) (pth (up 3) 'anr 'anr 'anl) (at 3 1) (at 3 2) 'anr)
						(!! eximd y @ anim2d @ exp @ Lmpd anr
							,(mps 'abp_loadKeep (fst (z 4)) `(Lsyl anr (Lsyl anl ,(at 4 3))) `(orrd (Lsyl cgn_slotLow_ (iand ,(z 4) ,(at 4 3)))) (st 4))))
					(mEqTrd (Lsyl congr_bytes_slice (iand ,(pth (st 0) 'anr 'anr) (iand ,same ,same))) (mEqTrd
						,(mps 'abp_sliceKeep (fst (z 0)) (g 0 'anl 'cgi_tileNat 'anl 'anl) `(orld (Lsyl cgn_octetsHigh_ ,(z 0)))) (Lsyl anr (Lsyl anr anr)))))))))
		(theorem F cgn_ownHead ((W F V R B class) (n0 set) (bound h n set))
			#"cgc_headAt W V n0 /\ pr V n0 e. F -> E. h (cgc_headAt W V h /\ (pr V h e. F \/ ~ E. n pr V n e. F /\ cgc_head R B h))"
			`(!! xPut h ,V (iand (mpbird ,(congr 'congr_cgc_headAt same same 'anr) anll) (orld (sylc xElL (Lsyl xEq2 (opsSym anr)) anlr)))))
		(theorem F cgn_noneKeep ((F class) (y n0 v set) (bound n set)) (str #"~ v = y -> ~ E. n pr v n e. F -> ~ E. n pr v n e. " more)
			`(exp (mtd anr (Lsyl (!! eximd n (exp ,(cases 'anr '(sylc absurd anll anrl) 'anrr))) anl))))
		(theorem F cgn_otherHead ((R B Q N A X U W F class) (y n0 v set) (bound h n set))
			(str "((cgc_tile v R B Q N /\\ obl_clear Q N A u8) /\\ (pNat A /\\ mem_raw_storeRel U A u8 X W)) /\\ (cgr_none F y /\\ ~ v = y) -> E. h (cgc_headAt U v h /\\ (pr v h e. F \\/ ~ E. n pr v n e. F /\\ cgc_head R B h)) -> E. h (cgc_headAt W v h /\\ (pr v h e. "
				more " \\/ ~ E. n pr v n e. " more " /\\ cgc_head R B h))")
			`(!! eximd h (exp (iand ,(mps 'cgs_headKeep 'anll 'anrl) (Lmpd anrr (eord
				(exp (orld (Lsyl cgn_old (iand (Lsyl anl anllr) anr))))
				(exp (orrd (iand ,(mps '(!! cgn_noneKeep n) '(Lsyl anr anllr) 'anrl) anrr)))))))))
		(theorem F cgn_olds ((U L A I F O P W class) (bound y r0 b0 s0 d0 n0 z set))
			(str #"((cgc_olds U L A I F /\ cgc_apart I O P) /\ (cgc_obj I y r0 b0 s0 d0 /\ cgr_none F y)) /\ ((pNat z /\ pAdd z u8 = y) /\ mem_raw_storeRel U z u8 n0 W) -> cgc_olds W L A I (" more ")")
			(let* ((g (λ (d . steps) (apply pth (cons (up d) steps)))) (z (λ (d) (g d 'anr 'anl))) (st (λ (d) (g d 'anr 'anr)))
					(old (λ (d) (mps '(!! cgi_oldAt v r b s d h n) (g d 'anl 'anl 'anl) (at d 1))))
					(tile-of (λ (d v p) `(Lsyl anr ,(mps `(!! cgi_objTile ,@v h n) (g d 'anl 'anl 'anl) p))))
					(z-is (λ (d) `(iand ,(fst (z d)) (mEqTrd ,(snd (z d)) (opsSym ,(at d 3))))))
					(clear (mps 'obl_clearIn `(iand ,(pth (at 4 2) 'cgi_tileNat 'anr) (Lsyl anr (Lsyl cgi_tileNat anr))) `(Lsyl obl_withinAll ,(pth (at 4 2) 'cgi_tileNat 'anr))
						`(Lsyl cgs_below (iand anr ,(z 4))) (mps '(!! cgi_apartClear v r b s d q m y r0 b0 s0 d0 u l) (g 4 'anl 'anl 'anr) `(iand ,(at 4 1) ,(at 4 2)) `(iand ,(g 4 'anl 'anr 'anl) anr) (at 4 3))))
					(store `(iand (iand ,(at 4 2) ,clear) (iand ,(fst (z 4)) ,(st 4)))))
				(named (all '(v r b s d) `(exp (Lmpd ,(tile-of 1 '(v r b s d q m) 'anr) ,(elim '(q m) `(casesd
					(exp (iand
						,(mps 'cgn_ownBody `(iand ,(at 3 2) (iand ,(z-is 3) ,(st 3))) (fst (old 3)))
						(Lsyl (!! cgn_ownHead h n) (iand
							(Lsyl cgs_headI (iand ,(fst (z 3)) (iand ,(snd (z-is 3)) ,(mps 'mem_raw_storeLoad (fst (z 3)) (st 3)))))
							(Lsyl (bi2i cgn_at) (orld (iand anr ,same)))))))
					(exp (Lmpd ,(tile-of 3 '(y r0 b0 s0 d0 u l) (g 3 'anl 'anr 'anl)) ,(elim '(u l) `(iand
						,(mps 'cgs_bodyKeep store (fst (old 4)))
						,(mps '(!! cgn_otherHead h n) `(iand ,store (iand ,(g 4 'anl 'anr 'anr) ,(at 4 3))) (snd (old 4)))))))))))))))

		# --The copies: that of `y` has the octets from `G` to `J`
		(define copy1 "cgc_copy I F v n r b s d q m")
		(define more-copy1 (str "cgc_copy I (" more ") v n r b s d q m"))
		(define more-copy2 (str "cgc_copy I (" more ") w c f t e u k l"))
		(define GR (str "((" copies-is " /\\ " corners #") /\ (cgc_sound I /\ cgr_none F y)) /\ ((cgc_obj I y r0 b0 s0 d0 /\ pNat b0) /\ ((cgc_tile n0 r0 b0 G m0 /\ cgc_begun U y r0 b0 G) /\ (pNat J /\ pAdd G m0 = J)))"))
		(define (gr d which)
			(apply pth (cons (up d) (cdr (assq which '((copies anl anl anl) (corners anl anl anr) (sound anl anr anl) (none anl anr anr) (obj anr anl anl) (nat-b anr anl anr)
				(tile anr anr anl anl) (begun anr anr anl anr) (nat-j anr anr anr anl) (sum anr anr anr anr) (nat-g anl anl anr anr anr anl)))))))
		(define nat-m0 (λ (d) (pth (gr d 'tile) 'cgi_tileNat 'anr 'anr)))
		(theorem F cgn_same ((U L I F T X Y S G E J class) (y r0 b0 s0 d0 n0 m0 v r b s d set)) (str GR #" -> v = y /\ cgc_obj I v r b s d -> r = r0 /\ b = b0")
			(let ((eqs (fst (mps 'cgi_objSame (gr 1 'sound) `(iand (mpbid ,(congr 'congr_cgc_obj same 'anrl same same same same) anrr) ,(gr 1 'obj))))))
				`(exp ,eqs)))
		(theorem F cgn_copyIs ((U L I F T X Y S G E J class) (y r0 b0 s0 d0 n0 m0 v n r b s d q m set))
			(str GR " -> " more-copy1 " -> " copy1 #" \/ (v = y /\ (r = r0 /\ b = b0)) /\ (q = G /\ m = m0)")
			(let* ((copy '(Lsyl cgi_copyE anr)) (eqs (mps 'cgn_same (up 2) `(iand ,(fst (at 2 2)) ,(from 1 (pth copy 'anl 'anr)))))
					(tiles (mps 'cgi_tileSame (gr 2 'nat-b) `(iand (mpbid ,(congr 'congr_cgc_tile (snd (at 2 2)) (fst eqs) (snd eqs) same same) ,(from 1 (snd copy))) ,(gr 2 'tile)))))
				`(exp ,(cases (pth copy 'anl 'anl) `(orrd (iand (iand ,(fst (at 2 2)) ,eqs) ,tiles))
					`(orld (Lsyl cgn_copyI (iand (iand ,(snd (at 2 2)) ,(from 1 (pth copy 'anl 'anr))) ,(from 1 (snd copy)))))))))
		(theorem F cgn_wholeMore ((U L F K N R B S D class)) #"obl_more F K -> cgc_whole U L F N R B S D -> cgc_whole U L K N R B S D"
			(named `(exp (iand ,(mps 'obl_bodyMore 'anl 'anrl) anrr))))
		(theorem F cgn_wider_ ((Q M G N J class)) #"((pNat Q /\ pNat M) /\ (pNat G /\ pNat N)) /\ (~ paLT G (pAdd Q M) /\ pAdd G N = J) -> ~ paLT J (pAdd Q M)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgn_newPlace_ ((T E X Y S G J N Q M class)) (str "(" corners #" /\ (pNat J /\ (pNat N /\ pAdd G N = J))) /\ (Q = G /\ M = N) -> (~ paLT Q T /\ ~ paLT J (pAdd Q M)) /\ ~ paLT Q S") (proof (by lia :cert ((((4 1) (0 1) (5 1) (2 -1)) ((2 1) (3 1) (1 1))) ((5 1) (2 -1))))))
		(theorem F cgn_inNew_ ((G N J A class) (i set)) #"((pNat i /\ pNat N) /\ (pNat G /\ pAdd G N = J)) /\ (A = G /\ (~ paLT i G /\ paLT i J)) -> ~ paLT i A /\ paLT i (pAdd A N)" (proof (by lia :cert (((1 1) (2 1)) ((3 1) (0 -1) (1 -1))))))
		(theorem F cgn_placed ((U L I F T X Y S G E J class) (bound y r0 b0 s0 d0 n0 m0 v n r b s d q m w c f t e u k l set))
			(str GR " -> " more-copy1 #" -> ((~ paLT q T /\ ~ paLT J (pAdd q m)) /\ ((q = X /\ m = Y \/ ~ paLT X (pAdd q m) /\ cgc_whole U L (" more #") n r b s d) \/ ~ paLT q S /\ cgc_begun U v r b q)) /\ A. w A. c A. f A. t A. e A. u A. k A. l ("
				more-copy2 " -> ~ v = w -> obl_clear q m k l)")
			(let* ((old-at (λ (d) (mps '(!! cgi_copyAt v n r b s d q m w c f t e u k l) (gr d 'copies) (at d 2)))) (end (λ (d) (pth (old-at d) 'anl 'anl 'anr)))
					(nats (λ (d) (pth `(Lsyl cgi_copyE ,(at d 2)) 'anr 'cgi_tileNat 'anr)))
					(new (λ (d) `(Lsyl cgn_newPlace_ (iand (iand ,(gr d 'corners) (iand ,(gr d 'nat-j) (iand ,(nat-m0 d) ,(gr d 'sum)))) ,(snd (at d 2))))))
					(place-q (λ (d eq p) `(mpbird (noteqd (Lsyl word_ltCongL ,eq)) ,p)))
					(others (λ (old new) (all '(w c f t e u k l) `(exp (exp (Lmpd ,(mps 'cgn_copyIs (up 4) (at 4 3)) (eord (exp ,old) (exp ,new)))))))))
				`(exp (Lmpd ,(mps 'cgn_copyIs 'anl 'anr) (eord
					(exp (iand
						(iand (iand ,(pth (old-at 2) 'anl 'anl 'anl) (Lsyl cgn_wider_ (iand (iand ,(nats 2) (iand ,(gr 2 'nat-g) ,(nat-m0 2))) (iand ,(end 2) ,(gr 2 'sum)))))
							(Lmpd ,(pth (old-at 2) 'anl 'anr) (eord
								(exp (orld (Lmpd anr (eord (exp (orld anr)) (exp (orrd (iand anrl ,(mps 'cgn_wholeMore `(Lsyl cgn_moreOf ,(gr 4 'none)) 'anrr))))))))
								(exp (orrd anr)))))
						,(others (mps '(!! cgi_copyClear v n r b s d q m w c f t e u k l) (gr 5 'copies) (at 5 2) (at 5 5) (at 5 4))
							`(orld ,(place-q 5 (pth (at 5 5) 'anr 'anl) (end 5))))))
					(exp (iand
						(iand ,(fst (new 2)) (orrd (iand ,(snd (new 2)) (mpbird
							,(congr 'congr_cgc_begun same (pth (at 2 2) 'anl 'anl) (pth (at 2 2) 'anl 'anr 'anl) (pth (at 2 2) 'anl 'anr 'anr) (pth (at 2 2) 'anr 'anl)) ,(gr 2 'begun)))))
						,(others `(orrd ,(place-q 5 (pth (at 5 2) 'anr 'anl) (pth (mps '(!! cgi_copyPlace w c f t e u k l) (gr 5 'copies) (at 5 5)) 'anl 'anr)))
							`(sylc absurd ,(at 5 4) (mEqTrd ,(pth (at 5 2) 'anl 'anl) (opsSym ,(pth (at 5 5) 'anl 'anl))))))))))))
		(theorem F cgn_newHas ((U L I F T X Y S G E J class) (y r0 b0 s0 d0 n0 m0 i a set))
			(str "((" GR #") /\ (pNat i /\ (~ paLT i G /\ paLT i J))) /\ (finiteNat a /\ a = G) -> cgc_copy I (" more #") y n0 r0 b0 s0 d0 a m0 /\ ((pNat a /\ (pNat i /\ pNat m0)) /\ (~ paLT i a /\ paLT i (pAdd a m0)))")
			`(iand
				(Lsyl cgn_copyI (iand (iand (La1i cgn_new) ,(gr 2 'obj)) (mpbird ,(congr 'congr_cgc_tile same same same 'anrr same) ,(gr 2 'tile))))
				(iand (iand (Lsyl indNatCv anrl) (iand ,(fst (at 2 1)) ,(nat-m0 2)))
					(Lsyl cgn_inNew_ (iand (iand (iand ,(fst (at 2 1)) ,(nat-m0 2)) (iand ,(gr 2 'nat-g) ,(gr 2 'sum))) (iand anrr ,(snd (at 2 1))))))))
		(theorem F cgn_newOctet ((U L I F T X Y S G E J class) (y r0 b0 s0 d0 n0 m0 i set) (bound v n r b s d q m a set))
			(str GR #" -> pNat i /\ (~ paLT i G /\ paLT i J) -> E. v E. n E. r E. b E. s E. d E. q E. m (" more-copy1 #" /\ ((pNat q /\ (pNat i /\ pNat m)) /\ (~ paLT i q /\ paLT i (pAdd q m))))")
			`(exp (!! opsUseNat a ,(gr 1 'nat-g) ,(put-names '() (map (λ (x) (list x V)) '(v n r b s d q m)) (λ (lf eq)
				(lf '(and (cgc_copy I (yb_set F y n0) v n r b s d q m) (and (and (pNat q) (and (pNat i) (pNat m))) (and (not (paLT i q)) (paLT i (pAdd q m))))) 'cgn_newHas))))))
		(theorem F cgn_grow ((U L I F T X Y S G E J class) (bound y r0 b0 s0 d0 n0 m0 v n r b s d q m i w c f t e u k l set))
			(str GR " -> cgc_copies U L I (" more ") T X Y S J")
			(let ((old '(Lsyl cgi_copyE anrl)))
				`(Lsyl (!! cgi_copiesMake v n r b s d q m i w c f t e u k l) (iand
					(iand ,(all '(v n r b s d) `(exp ,(cases 'anrl
							(let ((eqs (from 1 (mps 'cgn_same (up 2) `(iand ,(fst (at 2 2)) (Lsyl anr anlr))))))
								`(!! opsUseNat a ,(gr 2 'nat-g) (!! xPut q ,V (!! xPut m ,V (mpbird
									,(congr 'congr_cgc_tile (from 3 (snd (at 2 2))) (from 2 (fst eqs)) (from 2 (snd eqs)) `(mEqTrd anlr ,(snd (at 5 3))) 'anr) ,(gr 5 'tile))))))
							(mps '(!! cgi_copyTile v n r b s d q m) (gr 2 'copies) `(iand ,(snd (at 2 2)) (Lsyl anr anlr))))))
						,(all '(v n r b s d q m) '(!! cgn_placed y r0 b0 s0 d0 n0 m0 v n r b s d q m w c f t e u k l)))
					,(all '(i) `(exp (casesd
						(exp (Lmpd ,(mps '(!! cgi_copyOctet v n r b s d q m i) (gr 2 'copies) '(iand (Lsyl anl anlr) (iand (Lsyl anl (Lsyl anr anlr)) anr)))
							,(foldr (λ (x p) `(!! eximd ,x ,p))
								`(exp (iand (Lsyl cgn_copyI (iand (iand (Lsyl cgn_old (iand ,(gr 3 'none) ,(pth old 'anl 'anl))) ,(pth old 'anl 'anr)) ,(snd old))) anrr)) '(v n r b s d q m))))
						(exp (Lmpd ,(mps '(!! cgn_newOctet v n r b s d q m a) (up 2) '(iand (Lsyl anl anlr) (iand anr (Lsyl anr (Lsyl anr anlr)))))
							,(foldr (λ (x p) `(!! eximd ,x ,p)) '(exp (iand anrl (Lsyl cgr_winI anrr))) '(v n r b s d q m)))))))))))))
