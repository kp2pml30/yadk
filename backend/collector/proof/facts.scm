# What the invariant of a copy under way says, part by part
(define-library (backend collector proof facts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof copy) F) backend/collector/proof/copy:)
		(prefix (only (backend object proof heapnew) F) backend/object/proof/heapnew:)
		(prefix (only (backend object proof counts) F) backend/object/proof/counts:))
	(export F inv)
	(begin
		(define F (unit "backend/collector/proof/facts"))
		(import-unit F backend/collector/proof/copy:F)
		(import-unit F backend/object/proof/heapnew:F)
		(import-unit F backend/object/proof/counts:F)
		(define str string-append)
		(define inv "cgc_inv U L C A I F O P T E X Y S G")
		(define F (congr-lemmas F '((cgc_obj 6 #t) (cgc_word 3 #t) (cgc_off 4 #t) (cgc_head 3 #t) (cgc_headAt 3 #t) (cgc_round 2 #t) (cgc_tile 5 #t))))

		# --The parts
		(define facts-part "cgc_facts U L C A I O P")
		(define halves-part "cgc_halves U C O P T E")
		(define map-part "cgc_map I F")
		(define olds-part "cgc_olds U L A I F")
		(define copies-part "cgc_copies U L I F T X Y S G")
		(define places-part #"(pNat X /\ pNat Y) /\ (pAdd X Y = S /\ (~ paLT X T /\ ~ paLT G S))")
		(define free-part #"E. k (obl_space U G k /\ pAdd G k = E)")
		(theorem F cgi_facts ((U L C A I F O P T E X Y S G class)) (str inv " -> " facts-part) (named 'anll))
		(theorem F cgi_halves ((U L C A I F O P T E X Y S G class)) (str inv " -> " halves-part) (named 'anlr))
		(theorem F cgi_map ((U L C A I F O P T E X Y S G class)) (str inv " -> " map-part) (named (pth 'anr 'anl 'anl)))
		(theorem F cgi_olds ((U L C A I F O P T E X Y S G class)) (str inv " -> " olds-part) (named (pth 'anr 'anl 'anr)))
		(theorem F cgi_copies ((U L C A I F O P T E X Y S G class)) (str inv " -> " copies-part) (named (pth 'anr 'anr 'anl)))
		(theorem F cgi_places ((U L C A I F O P T E X Y S G class)) (str inv " -> " places-part) (named (pth 'anr 'anr 'anr 'anl)))
		(theorem F cgi_free ((U L C A I F O P T E X Y S G class) (bound k set)) (str inv " -> " free-part) (named (pth 'anr 'anr 'anr 'anr)))
		(theorem F cgi_make ((U L C A I F O P T E X Y S G class) (bound k set))
			(str "((" facts-part #" /\ " halves-part #") /\ (" map-part #" /\ " olds-part #")) /\ (" copies-part #" /\ ((" places-part #") /\ " free-part ")) -> " inv)
			(named '(iand anll (iand anlr anr))))
		(theorem F cgi_low ((U L C A I O P class)) (str facts-part " -> cgc_low L I C") (named (pth 'anl 'anl)))
		(theorem F cgi_addrs ((U L C A I O P class)) (str facts-part " -> cgc_addrs I A") (named (pth 'anl 'anr 'anl)))
		(theorem F cgi_sound ((U L C A I O P class)) (str facts-part " -> cgc_sound I") (named (pth 'anl 'anr 'anr)))
		(theorem F cgi_apart ((U L C A I O P class)) (str facts-part " -> cgc_apart I O P") (named (pth 'anr 'anl)))
		(theorem F cgi_under ((U L C A I O P class)) (str facts-part " -> obl_under U") (named (pth 'anr 'anr)))

		# --1 object has 1 kind of content
		(theorem F cgi_soundFun ((I class) (bound o x y set)) #"cgc_sound I -> pr o x e. I -> pr o y e. I -> x = y"
			(named `(Lsyl ,(inst '(o x y)) anl)))
		(theorem F cgi_soundFunOf ((I X Y class) (o set) (hX #"xSet X") (hY #"xSet Y")) #"cgc_sound I -> pr o X e. I -> pr o Y e. I -> X = Y"
			(of-names `((e ,V) (x hX) (y hY)) '(imp (cgc_sound I) (imp (wcel (pr e x) I) (imp (wcel (pr e y) I) (= x y)))) '(!! cgi_soundFun e x y)))
		(theorem F cgi_objHas ((I class) (v r b s d set) (bound k set)) #"cgc_obj I v r b s d -> ~ v = mz /\ E. k pr v (yo_object k r b s d) e. I" 'Lid)
		(define object-set (pS V V V V V))
		(theorem F cgi_objSame ((I class) (v r b s d r2 b2 s2 d2 set))
			#"cgc_sound I -> cgc_obj I v r b s d /\ cgc_obj I v r2 b2 s2 d2 -> (r = r2 /\ b = b2) /\ (s = s2 /\ d = d2)"
			`(exp (Lmpd (Lsyl anr (Lsyl (!! cgi_objHas k) anrl)) ,(elim '(k) `(Lmpd (Lsyl anr (Lsyl (!! cgi_objHas j) (Lsyl anrr anl))) ,(elim '(j)
				`(Lsyl obl_objInj ,(mps `(cgi_soundFunOf ,object-set ,object-set) (pth (up 2) 'anl) 'anlr 'anr))))))))

		(define obj1 "cgc_obj I v r b s d")
		(define obj2 "cgc_obj I w c f t e")
		(define of1 '(v r b s d))
		(define of2 '(w c f t e))
		(theorem F cgi_apartAt ((I O P class) (bound v r b s d q n w c f t e u m set))
			(str "cgc_apart I O P -> " obj1 #" /\ cgc_tile v r b q n -> (~ paLT q O /\ ~ paLT P (pAdd q n)) /\ A. w A. c A. f A. t A. e A. u A. m ("
				obj2 #" /\ cgc_tile w c f u m -> ~ v = w -> obl_clear q n u m)")
			(inst '(v r b s d q n)))
		(theorem F cgi_apartIn ((I O P class) (bound v r b s d q n set))
			(str "cgc_apart I O P -> " obj1 #" /\ cgc_tile v r b q n -> ~ paLT q O /\ ~ paLT P (pAdd q n)")
			'(exp (Lsyl anl (imp (!! cgi_apartAt v r b s d q n w c f t e u m)))))
		(theorem F cgi_apartClear ((I O P class) (bound v r b s d q n w c f t e u m set))
			(str "cgc_apart I O P -> " obj1 #" /\ cgc_tile v r b q n -> " obj2 #" /\ cgc_tile w c f u m -> ~ v = w -> obl_clear q n u m")
			`(exp (Lsyl ,(inst '(w c f t e u m)) (Lsyl anr (imp (!! cgi_apartAt v r b s d q n w c f t e u m))))))
		(define header #"E. h (cgc_headAt U v h /\ (pr v h e. F \/ ~ E. n pr v n e. F /\ cgc_head r b h))")
		(theorem F cgi_oldAt ((U L A I F class) (bound v r b s d h n set))
			(str "cgc_olds U L A I F -> " obj1 #" -> obl_body U L A v r b s d /\ " header) (inst of1))
		(theorem F cgi_bodyRegion ((U L A V R B S D class) (bound u n set)) #"obl_body U L A V R B S D -> E. u E. n obl_region V R B u n"
			(named '(Lsyl (!! eximi u (!! eximi n anl)) anl)))

		# --The map of copies
		(theorem F cgi_mapNull ((I F class)) #"cgc_map I F -> pr mz mz e. F" (named 'anl))
		(theorem F cgi_mapObj ((I F class) (bound v n e set)) #"cgc_map I F -> pr v n e. F -> E. e pr v e e. I" (named `(Lsyl ,(inst '(v n)) anrl)))
		(theorem F cgi_mapFun ((I F class) (bound v n m set)) #"cgc_map I F -> pr v n e. F -> pr v m e. F -> n = m" (named `(Lsyl ,(inst '(v n m)) ,(pth 'anr 'anr 'anl))))
		(theorem F cgi_mapInj ((I F class) (bound v w n set)) #"cgc_map I F -> pr v n e. F -> pr w n e. F -> v = w" (named `(Lsyl ,(inst '(v w n)) ,(pth 'anr 'anr 'anr))))
		(theorem F cgi_mapMake ((I F class) (bound v w n m e set))
			#"pr mz mz e. F /\ (A. v A. n (pr v n e. F -> E. e pr v e e. I) /\ (A. v A. n A. m (pr v n e. F -> pr v m e. F -> n = m) /\ A. v A. w A. n (pr v n e. F -> pr w n e. F -> v = w))) -> cgc_map I F"
			(named 'Lid))

		# --The copies
		(define copy1 "cgc_copy I F v n r b s d q m")
		(define copy2 "cgc_copy I F w c f t e u k l")
		(define place #"(~ paLT q T /\ ~ paLT G (pAdd q m)) /\ ((q = X /\ m = Y \/ ~ paLT X (pAdd q m) /\ cgc_whole U L F n r b s d) \/ ~ paLT q S /\ cgc_begun U v r b q)")
		(define clears (str "A. w A. c A. f A. t A. e A. u A. k A. l (" copy2 " -> ~ v = w -> obl_clear q m k l)"))
		(define tiled (str #"A. v A. n A. r A. b A. s A. d (pr v n e. F /\ " obj1 " -> E. q E. m cgc_tile n r b q m)"))
		(define placed (str "A. v A. n A. r A. b A. s A. d A. q A. m (" copy1 " -> (" place #") /\ " clears ")"))
		(define octets (str #"A. i (pNat i /\ (~ paLT i T /\ paLT i G) -> E. v E. n E. r E. b E. s E. d E. q E. m (" copy1 #" /\ seq_win q m i))"))
		(theorem F cgi_copyE ((I F V N R B S D Q M class)) #"cgc_copy I F V N R B S D Q M -> (pr V N e. F /\ cgc_obj I V R B S D) /\ cgc_tile N R B Q M" 'Lid)
		(theorem F cgi_copiesMake ((U L I F T X Y S G class) (bound v n r b s d q m i w c f t e u k l set))
			(str "(" tiled #" /\ " placed #") /\ " octets " -> " copies-part) (named 'Lid))
		(theorem F cgi_copyTile ((U L I F T X Y S G class) (bound v n r b s d q m set))
			(str copies-part #" -> pr v n e. F /\ " obj1 " -> E. q E. m cgc_tile n r b q m") (named `(Lsyl ,(inst '(v n r b s d)) ,(pth 'anl 'anl))))
		(theorem F cgi_copyAt ((U L I F T X Y S G class) (bound v n r b s d q m w c f t e u k l set))
			(str copies-part " -> " copy1 " -> (" place #") /\ " clears) (named `(Lsyl ,(inst '(v n r b s d q m)) ,(pth 'anl 'anr))))
		(theorem F cgi_copyPlace ((U L I F T X Y S G class) (bound v n r b s d q m set))
			(str copies-part " -> " copy1 " -> " place) '(exp (Lsyl anl (imp (!! cgi_copyAt v n r b s d q m w c f t e u k l)))))
		(theorem F cgi_copyClear ((U L I F T X Y S G class) (bound v n r b s d q m w c f t e u k l set))
			(str copies-part " -> " copy1 " -> " copy2 " -> ~ v = w -> obl_clear q m k l")
			`(exp (Lsyl ,(inst '(w c f t e u k l)) (Lsyl anr (imp (!! cgi_copyAt v n r b s d q m w c f t e u k l))))))
		(theorem F cgi_copyOctet ((U L I F T X Y S G class) (bound v n r b s d q m i set))
			(str copies-part #" -> pNat i /\ (~ paLT i T /\ paLT i G) -> E. v E. n E. r E. b E. s E. d E. q E. m (" copy1 #" /\ seq_win q m i)")
			(named '(Lsyl (!! eal i) anr)))

		# --Sizes: what a copy takes is what its object takes
		(theorem F cgi_order ((A B class)) #"pNat A /\ pNat B -> A = B \/ (paLT A B \/ paLT B A)"
			'(Lmpd (sylc word_compare anl anr) (eord
				(exp (Lmpd (sylc obl_leNe (iand anll anlr) anr) (eord (exp (orld (opsSym anr))) (exp (orrd (orrd anr))))))
				(exp (orrd (orld anr))))))
		(theorem F cgi_roundLt ((B C D K J class))
			#"pNat B /\ (((pNat K /\ C = pMul u8 K) /\ ~ paLT C B) /\ ((pNat J /\ D = pMul u8 J) /\ paLT K J)) -> ~ paLT D (pAdd B u8)"
			(proof (by lia :cert ((2 1) (0 1) (3 8) (1 -1)))))
		(theorem F cgi_roundEq ((C D K J class)) #"(C = pMul u8 K /\ D = pMul u8 J) /\ K = J -> C = D" '(mEqTrd anll (mEqTrd (Lsyl Tmuleq2 anr) (opsSym anlr))))
		(theorem F cgi_roundE ((B C class) (bound k set)) #"cgc_round B C -> E. k (pNat k /\ C = pMul u8 k) /\ (~ paLT C B /\ paLT C (pAdd B u8))" 'Lid)
		(theorem F cgi_roundSame ((B C D class)) #"pNat B -> cgc_round B C /\ cgc_round B D -> C = D"
			(let ((c (λ (d) `(Lsyl (!! cgi_roundE k) (Lsyl anl ,(at (+ d 1) 1))))) (e (λ (d) `(Lsyl (!! cgi_roundE j) (Lsyl anr ,(at (+ d 1) 1))))))
				`(exp (Lmpd (Lsyl anl ,(c 0)) ,(elim '(k) `(Lmpd (Lsyl anl ,(e 1)) ,(elim '(j)
					`(Lmpd (Lsyl cgi_order (iand ,(fst (at 3 2)) ,(fst (at 3 3)))) (eord
						(exp (Lsyl cgi_roundEq (iand (iand ,(snd (at 4 2)) ,(snd (at 4 3))) anr)))
						(eord
							(exp (sylc absurd (Lsyl cgi_roundLt (iand ,(up 4) (iand (iand ,(at 4 2) ,(pth (c 3) 'anr 'anl)) (iand ,(at 4 3) anr)))) ,(pth (e 3) 'anr 'anr)))
							(exp (sylc absurd (Lsyl cgi_roundLt (iand ,(up 4) (iand (iand ,(at 4 3) ,(pth (e 3) 'anr 'anl)) (iand ,(at 4 2) anr)))) ,(pth (c 3) 'anr 'anr)))))))))))))
		(theorem F cgi_regionSize ((V R W C D Q N Q2 N2 class))
			#"obl_region V R C Q N /\ (obl_region W R D Q2 N2 /\ C = D) -> N = N2 /\ pAdd Q W = pAdd Q2 V" (proof (by lia :cert (((3 -1) (1 1) (2 1) (4 1) (0 -1)) ((0 1) (2 -1))))))
		(theorem F cgi_tileSize ((V W R B Q N Q2 N2 class))
			#"pNat B -> cgc_tile V R B Q N /\ cgc_tile W R B Q2 N2 -> N = N2 /\ pAdd Q W = pAdd Q2 V"
			(named `(exp (Lmpd anrl ,(elim '(c) `(Lmpd (Lsyl anrr anl) ,(elim '(d)
				`(Lsyl cgi_regionSize (iand ,(snd (at 2 1)) (iand ,(snd (at 2 2)) ,(mps 'cgi_roundSame (pth (up 2) 'anl) `(iand ,(fst (at 2 1)) ,(fst (at 2 2))))))))))))))
		(theorem F cgi_samePlace_ ((V Q Q2 class)) #"(pNat V /\ (pNat Q /\ pNat Q2)) /\ pAdd Q V = pAdd Q2 V -> Q = Q2" (proof (by lia :cert ((0 1)))))
		(theorem F cgi_tileNat ((V R B Q N class)) #"cgc_tile V R B Q N -> (pNat V /\ pNat R) /\ (pNat Q /\ pNat N)"
			(named '(!! eex c (iand (Lsyl anl (Lsyl anl anr)) (Lsyl obl_regionNat anr)))))
		(theorem F cgi_tileSame ((V R B Q N Q2 N2 class)) #"pNat B -> cgc_tile V R B Q N /\ cgc_tile V R B Q2 N2 -> Q = Q2 /\ N = N2"
			`(exp (iand
				(Lsyl cgi_samePlace_ (iand (iand (Lsyl anl (Lsyl anl (Lsyl cgi_tileNat anrl))) (iand (Lsyl anl (Lsyl anr (Lsyl cgi_tileNat anrl))) (Lsyl anl (Lsyl anr (Lsyl cgi_tileNat anrr)))))
					(Lsyl anr (imp cgi_tileSize))))
				(Lsyl anl (imp cgi_tileSize)))))
		(theorem F cgi_roundI ((B C class) (bound k set)) #"(pNat k /\ C = pMul u8 k) /\ (~ paLT C B /\ paLT C (pAdd B u8)) -> cgc_round B C"
			(named '(iand (Lsyl (!! iex k) anl) anr)))
		(theorem F cgi_mulNat ((C K class)) #"pNat K /\ C = pMul u8 K -> pNat C" `(mpbird (Lsyl bNatCong anr) (sylc pMulNat (La1i ,(bkM-nat 8)) anl)))
		(theorem F cgi_roundNat ((B C class)) #"cgc_round B C -> pNat C" (named '(Lsyl (!! eex k cgi_mulNat) anl)))
		(theorem F cgi_tileI ((V R B Q N class) (bound c set)) #"cgc_round B c /\ obl_region V R c Q N -> cgc_tile V R B Q N" (named '(!! iex c)))
		(theorem F cgi_regionRound_ ((V R B U N C class))
			#"obl_region V R B U N /\ pNat C -> ((pNat V /\ pNat R) /\ (pNat C /\ (pNat U /\ pNat (pAdd (pAdd (pMul u8 R) u8) C)))) /\ (pAdd (pAdd U (pMul u8 R)) u8 = V /\ pAdd U (pAdd (pAdd (pMul u8 R) u8) C) = pAdd V C)"
			(proof (by lia :cert (#false (((0 1)) ((0 1)))))))
		# each count has its multiple of 8, and each region its tile
		(theorem F cgi_roundOf ((B C K E class)) #"pNat B /\ (((pNat K /\ pNat E) /\ (paLT E u8 /\ pAdd (pMul u8 K) E = pAdd B (Tb1 (Tb1 u1)))) /\ C = pMul u8 K) -> ~ paLT C B /\ paLT C (pAdd B u8)"
			(proof (by lia :cert (((0 -1) (1 -1) (2 1)) ((1 1) (0 1))))))
		(theorem F cgi_roundSome ((B class) (bound c set)) #"pNat B -> E. c cgc_round B c"
			(let ((q-nat '(Lsyl indNatCv (Lsyl anl (Lsyl anl anr)))) (g (λ (p) `(Lsyl ,p anl))))
				`(Lmpd (Lsyl (!! obl_quo q e) (iand (sylc pAddNat Lid (La1i ,(bkM-nat 7))) (La1i (iani ,(bkM-nat 8) ,(bkM-lt 0 8))))) ,(elim '(q e)
					`(!! opsUseNat a (sylc pMulNat (La1i ,(bkM-nat 8)) ,q-nat) (Lsyl (!! xPut c ,V (mpbird ,(congr 'congr_cgc_round same 'anr) anl)) (Lsyl (!! cgi_roundI q) (iand (iand ,(g q-nat) anrr)
						(Lsyl cgi_roundOf (iand (Lsyl anl anl) (iand (iand (iand ,(g q-nat) (Lsyl indNatCv (Lsyl anr (Lsyl anl anlr)))) (Lsyl anr anlr)) anrr)))))))))))
		(theorem F cgi_regionRound ((V R B U N C class)) #"obl_region V R B U N /\ pNat C -> obl_region V R C U (pAdd (pAdd (pMul u8 R) u8) C)" 'cgi_regionRound_)
		(theorem F cgi_tileOf ((V R B U N class) (bound q m set)) #"obl_region V R B U N -> E. q E. m cgc_tile V R B q m"
			(named `(Lmpd (Lsyl (!! cgi_roundSome c) ,(pth 'anl 'anr 'anl)) ,(elim '(c)
				`(!! opsUseNat a (Lsyl anl (Lsyl obl_regionNat anl)) (!! opsUseNat b (Lsyl anr (Lsyl obl_regionNat (Lsyl cgi_regionRound (iand anll (Lsyl cgi_roundNat (Lsyl anr anl))))))
					(Lsyl (!! xPut q ,V (!! xPut m ,V (mpbird ,(congr 'congr_cgc_tile same same same 'anlr 'anr) anll))) (Lsyl (!! cgi_tileI c) (iand (Lsyl anr anll) (mpbird ,(congr 'congr_obl_region same same same '(Lsyl anr anlr) '(Lsyl anr anr))
						(Lsyl cgi_regionRound (iand ,(up 3) (Lsyl cgi_roundNat (Lsyl anr anll))))))))))))))
		(theorem F cgi_objTile ((U L A F I class) (bound v r b s d q m h n set))
			(str "cgc_olds U L A I F -> " obj1 #" -> pNat b /\ E. q E. m cgc_tile v r b q m")
			`(exp (Lmpd (Lsyl (!! cgi_bodyRegion u e) (Lsyl anl (imp (!! cgi_oldAt v r b s d h n)))) ,(elim '(u e) `(Lsyl (iand ,(pth 'anl 'anr 'anl) cgi_tileOf) anr)))))

		# 1 object, copied or not, has 1 place for each of its 2 regions
		(theorem F cgi_objTiles ((I class) (v r b s d r2 b2 s2 d2 p p2 q m q2 m2 set))
			(str "cgc_sound I /\\ (pNat b /\\ p = p2) -> " obj1 #" /\ cgc_tile p r b q m -> cgc_obj I v r2 b2 s2 d2 /\ cgc_tile p2 r2 b2 q2 m2 -> q = q2 /\ m = m2")
			(let ((eqs (fst (mps 'cgi_objSame (pth (up 2) 'anl) '(iand (Lsyl anl anlr) anrl)))))
				`(exp (exp ,(mps 'cgi_tileSame (pth (up 2) 'anr 'anl) `(iand (Lsyl anr anlr) (mpbird ,(congr 'congr_cgc_tile (pth (up 2) 'anr 'anr) (fst eqs) (snd eqs) same same) anrr)))))))
		(theorem F cgi_clearLt1 ((A K B L Z class) (i j set)) #"(word_below K i /\ pAdd A i = Z) /\ ((word_below L j /\ pAdd B j = Z) /\ (pNat A /\ pNat B)) -> paLT B (pAdd A K)" (proof (by lia :cert ((1 1) (0 -1) (2 1)))))
		(theorem F cgi_clearNot ((A K B L Z class) (i j set))
			#"obl_clear A K B L /\ (pNat A /\ pNat B) -> word_below K i /\ pAdd A i = Z -> ~ (word_below L j /\ pAdd B j = Z)"
			`(exp (mtd (La1i (notnot1 tru)) (exp (Lmpd ,(pth (up 2) 'anl) (eord
				(exp (sylc absurd anr (Lsyl cgi_clearLt1 (iand (Lsyl anlr anl) (iand anlr ,(pth (up 3) 'anr))))))
				(exp (sylc absurd anr (Lsyl cgi_clearLt1 (iand anlr (iand (Lsyl anlr anl) (iand ,(pth (up 3) 'anr 'anr) ,(pth (up 3) 'anr 'anl)))))))))))))))
