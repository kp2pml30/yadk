# The new object after a collection: the block `cg_make`
(define-library (backend collector proof making)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym)
		(only (backend collector proof cells) eight)
		(prefix (only (backend collector proof asked) F) backend/collector/proof/asked:)
		(prefix (only (backend collector proof settled) F) backend/collector/proof/settled:)
		(prefix (only (backend collector proof paged) F) backend/collector/proof/paged:)
		(prefix (only (backend collector proof numbers) F) backend/collector/proof/numbers:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/making"))
		(import-unit F backend/collector/proof/asked:F)
		(import-unit F backend/collector/proof/settled:F)
		(import-unit F backend/collector/proof/paged:F)
		(import-unit F backend/collector/proof/numbers:F)
		(define str string-append)
		(define g (λ (d . path) (apply pth (cons (up d) path))))
		(define (uses names p body) `(Lmpd ,p ,(elim names body)))
		(define made-parts (str
			#"((obl_store n m h L (yb_set a N N) E D /\ (obl_split m M e /\ cgm_extra e L C S (yb_set a N N) h E D)) /\ "
			#"((cgf_heap f I i /\ cgc_addrs i a) /\ yo_makes i J K N h)) /\ "
			#"((cgm_both M U O P T (pAdd T S) X (pAdd (pMul u8 R) u8) t w /\ cgc_sent w L f X Z R) /\ (mem_raw_storeRel w X u8 N x /\ obl_split n M x))"))
		(define made-is (str "E. f E. i E. h E. a E. m E. e E. w E. x E. t (" made-parts ")"))
		(def F cgd_made ((M U L C S A I O P T X R Z J K n G N E D class) (dummy f i h a m e w x t set)) wff made-is)
		(theorem F cgmg_madeI ((M U L C S A I O P T X R Z J K n G N E D class) (bound f i h a m e w x t set)) (str made-parts " -> cgd_made M U L C S A I O P T X R Z J K n G N E D")
			(ex '(f i h a m e w x t) 'Lid))

		# --The heap with the object, by its address
		(theorem F cgmg_extraEnd ((E L C S A I P Q W class)) "P = W -> (cgm_extra E L C S A I P Q <-> cgm_extra E L C S A I W Q)" '(:steps (by congr)))
		(theorem F cgmg_grown ((F L C S class) (m n i v p q e o x y j w z h set) (bound b t u f set))
			(str #"(((obl_store m n i L v p q /\ obl_split n F e) /\ pNat C) /\ cgm_extra e L C S v i p q) /\ "
				#"(((cgc_tile o x y p j /\ pAdd p j = w) /\ ((pNat x /\ pNat y) /\ ~ (x = mz /\ y = mz))) /\ ((cgc_head x y h /\ ~ paLT q w) /\ (pNat z /\ pAdd z u8 = o))) -> "
				#"E. b E. t E. u E. f (((yo_makes i x y o b /\ mem_raw_storeRel m z u8 h t) /\ obl_split u F f) /\ (obl_store t u b L (yb_set v o o) w q /\ cgm_extra f L C S (yb_set v o o) b w q))")
			(let* ((tile (λ (d) (g d 'anr 'anl 'anl 'anl))) (sum (λ (d) (g d 'anr 'anl 'anl 'anr))) (some (λ (d) (g d 'anr 'anl 'anr)))
					(room (λ (d) `(mpbird (noteqd ,(congr 'congr_paLT same (sum d))) ,(g d 'anr 'anr 'anl 'anr))))
					# 1 the size of its octets, 2 the rest of the last word, 3 the store with it, 4 its slots and octets
					(spot (λ (d) `(iand (Lsyl anr ,(at d 1)) (iand (iand ,(pth (some d) 'anl 'anr) (Lsyl indNatCv (Lsyl anl ,(at d 2)))) (Lsyl anr ,(at d 2)))))))
				(named (uses '(c1) (tile 0) (uses '(l1)
					(mps '(!! cgc_left l1) `(iand ,(pth (some 1) 'anl 'anr) (Lsyl cgi_roundNat (Lsyl anl ,(at 1 1)))) `(Lsyl anl (Lsyl anr (Lsyl (!! cgi_roundE j9) (Lsyl anl ,(at 1 1))))))
					`(Lmpd ,(mps '(!! obl_storeNew b) (g 2 'anl 'anl 'anl 'anl) `(iand (iand (Lsyl cge_inside ,(spot 2)) (Lsyl cge_innerFits_ ,(spot 2))) (iand (Lsyl anr (Lsyl anr (Lsyl cgi_tileNat ,(tile 2)))) ,(room 2))) (pth (some 2) 'anr))
						(!! eximd b (exp ,(uses '(k1 s1 d1) `(Lsyl (!! cgq_made k1 s1 d1 e1) (iand ,(pth (at 3 3) 'anl 'anl) ,(some 3)))
							`(Lmpd (Lsyl (!! cge_grown t u f)
									(iand ,(g 4 'anl) (iand (iand (iand (iand ,(tile 4) (iand ,(pth (some 4) 'anl 'anr) ,(pth (some 4) 'anr))) ,(pth (at 4 4) 'anr 'anl 'anr)) ,(pth (at 4 4) 'anr 'anr))
										(iand (iand ,(g 4 'anr 'anr 'anl 'anl) ,(room 4)) ,(g 4 'anr 'anr 'anr)))))
								(!! eximd t (!! eximd u (!! eximd f (exp (iand (iand (iand ,(pth (at 5 3) 'anl 'anl) ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr))
									(iand (mpbid ,(congr 'congr_obl_store same same same same same (sum 5) same) ,(pth 'anr 'anr 'anl))
										(mpbid (Lsyl cgmg_extraEnd ,(sum 5)) ,(pth 'anr 'anr 'anr))))))))))))))))))

		# --A store of the output as one of the collector's memory, where the program has nothing
		(theorem F cgmg_storeOne ((M A K X W1 W2 class)) #"mem_raw_storeRel M A K X W1 /\ mem_raw_storeRel M A K X W2 -> W1 = W2" `(mEqTrd ,(pth 'anl 'anr 'anr) (opsSym ,(pth 'anr 'anr 'anr))))
		(theorem F cgmg_follow ((M W O P T E D N Q X class) (u w v set) (bound z z2 set))
			(str #"(cgm_both M W O P T E D N u w /\ obl_apart M Q u8) /\ ((((pNat O /\ pNat P) /\ (pNat T /\ pNat E)) /\ (pNat D /\ pNat N)) /\ (pNat Q /\ (obl_within Q u8 D N \/ cgm_inside O P T E Q))) -> "
				"mem_raw_storeRel u Q u8 X v -> E. z (mem_raw_storeRel w Q u8 X z /\\ cgm_both M W O P T E D N v z)")
			`(exp (Lmpd ,(mps `(!! abp_storeSet z ,V) (g 1 'anr 'anr 'anl) `(iand (iand ,(pth 'anr 'anl 'anl)
						,(mps 'cga_sameRead `(Lsyl cgu_sliceSame (Lsyl cgu_sameSym (Lsyl cgu_apartSame (iand (Lsyl anl ,(g 1 'anl 'anl)) ,(g 1 'anl 'anr))))) (pth 'anr 'anl 'anr))) ,(pth 'anr 'anr 'anl)))
				(!! eximd z (exp (iand anr ,(uses '(z2) (mps '(!! cgm_bothStore z2) (g 2 'anl 'anl) (g 2 'anr) 'anr)
					`(mpbid ,(congr 'congr_cgm_both same same same same same same same same `(Lsyl cgmg_storeOne (iand (Lsyl anl anr) ,(at 3 1))) same) (Lsyl anr anr)))))))))
		(theorem F cgmg_in_ ((Q K G L I class)) #"(((pNat Q /\ pNat K) /\ (pNat G /\ pNat L)) /\ pNat I) /\ ((~ paLT Q G /\ ~ paLT (pAdd G L) (pAdd Q K)) /\ (~ paLT I Q /\ paLT I (pAdd Q K))) -> ~ paLT I G /\ paLT I (pAdd G L)"
			(proof (by lia :cert (((0 1) (2 1)) ((3 1) (1 1))))))
		(theorem F cgmg_apartIn ((M G L Q K class) (bound i b set)) #"obl_apart M G L /\ (obl_within Q K G L /\ (pNat G /\ pNat L)) -> obl_apart M Q K"
			(let* ((in (λ path (apply pth (append '(anl anr anl) path)))) (nats (pth 'anl 'anr 'anr)) (win `(Lsyl cgr_winNat (iand ,(in 'anl 'anl) anr))))
				(named `(!! iald i (exp ,(mps '(!! obl_apartAt i b) 'anll `(Lsyl cgr_winI (iand (iand ,(fst nats) (iand ,(fst win) ,(snd nats)))
					(Lsyl cgmg_in_ (iand (iand (iand ,(in 'anl) ,nats) ,(fst win)) (iand ,(in 'anr) ,(snd win))))))))))))

		# --The numbers: the object takes the L octets from G to E; Z is where its counts are, Y the end of the half
		(define roots "(pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 u1)))))))")
		(define (nums y) (str
			#"((((pNat g /\ pNat q) /\ (pNat J /\ pNat B)) /\ ((pNat o /\ pNat l) /\ (pNat c /\ (pNat z /\ pNat " y #")))) /\ "
			#"((z = pAdd g (pMul u8 J) /\ obl_region o J c g l) /\ (pAdd g l = e /\ (X = " roots #" /\ pNat T)))) /\ "
			#"((~ paLT q e /\ ~ paLT u800000000000 q) /\ ((~ paLT g T /\ ~ paLT " y #" (pAdd q u8)) /\ ~ paLT T (pAdd B u10000)))"))
		(define ctx (nums "Y"))
		(define word "u10000000000000000")
		(theorem F cgmg_end ((T Y class) (g q J B o l c z e X set)) (str ctx " -> pAdd z u8 = o") (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgmg_in ((T Y class) (g q J B o l c z e X set)) (str ctx #" -> ~ paLT z g /\ ~ paLT (pAdd g l) (pAdd z u8)") (proof (by lia :cert (((0 -1)) ((0 1) (1 1) (2 -1))))))
		(theorem F cgmg_before ((T Y class) (g q J B o l c z e X set)) (str ctx " -> ~ paLT q (pAdd z u8)") (proof (by lia :cert ((0 1) (1 1) (2 -1) (3 1) (5 1)))))
		(theorem F cgmg_half ((T Y class) (g q J B o l c z e X set)) (str ctx #" -> ~ paLT z T /\ ~ paLT Y (pAdd z u8)") (proof (by lia :cert (((0 -1) (7 1)) ((0 1) (1 1) (2 -1) (3 1) (5 1) (8 1))))))
		(theorem F cgmg_words ((T Y class) (g q J B o l c z e X set)) (str ctx " -> paLT (pMul u8 J) " word #" /\ (paLT z " word #" /\ (paLT o " word " /\\ paLT X " word "))")
			(proof (by lia :cert (((1 1) (2 -1) (3 1) (5 1) (6 1)) (((0 1) (1 1) (2 -1) (3 1) (5 1) (6 1)) (((2 -1) (3 1) (5 1) (6 1)) ((4 1) (9 1) (7 1) (3 1) (5 1) (6 1))))))))
		(theorem F cgmg_page ((T Y class) (g q J B o l c z e X set)) (str ctx " -> ~ paLT z " roots #" /\ (~ paLT q " roots #" /\ ~ paLT u800000000000 B)")
			(proof (by lia :cert (((9 1) (7 1) (0 -1)) (((9 1) (7 1) (3 1) (5 1)) ((9 1) (7 1) (3 1) (5 1) (6 1)))))))
		(theorem F cgmg_some ((T Y class) (g q J B o l c z e X set)) (str ctx " -> ~ q = mz") (proof (by lia :cert (gt ((1 1) (2 -1) (3 1) (5 1))))))
		(theorem F cgmg_root ((T Y class) (g q J B o l c z e X set)) (str ctx #" -> ~ paLT X (pAdd B u8) /\ ~ paLT X " roots) (proof (by lia :cert (((4 -1)) ((4 -1))))))
		(theorem F cgmg_off ((T Y R class) (g q J B o l c z e X set)) (str ctx #" /\ (pNat R /\ ~ paLT (pAdd B u10000) (pAdd X (pAdd (pMul u8 R) u8))) -> ~ paLT z (pAdd X (pMul u8 R)) /\ ~ paLT (pAdd B u10000) (pAdd X u8)")
			(proof (by lia :cert (((10 1) (9 1) (7 1) (0 -1)) ((4 1))))))
		(theorem F cgmg_first ((X R class)) #"pNat X /\ pNat R -> ~ paLT X X /\ ~ paLT (pAdd X (pAdd (pMul u8 R) u8)) (pAdd X u8)" (proof (by lia)))
		# the numbers at P
		(define (num p . path) (apply pth (cons p (append '(anl anl) path))))
		(define (z-of p) (num p 'anr 'anr 'anr 'anl))
		(define (fact lemma p . path) (apply pth (cons `(Lsyl ,lemma ,p) path)))

		# --The state with the object
		(define free #"((obl_store n m i L a G D /\ (obl_split m M e /\ cgm_extra e L C S a i G D)) /\ (cgf_heap f I i /\ cgc_addrs i a)) /\ (cgm_both M U O P T (pAdd T S) X (pAdd (pMul u8 R) u8) n w /\ cgc_sent w L f X Z R)")
		(theorem F cgmg_freeE ((M U L C S A I O P T X R Z n G D class) (bound f i a m e w set)) (str "cgd_free M U L C S A I O P T X R Z n G D -> E. f E. i E. a E. m E. e E. w (" free ")") 'Lid)
		(theorem F cgmg_freeEnd ((M U L C S A I O P T X R Z n G D class)) #"cgd_free M U L C S A I O P T X R Z n G D -> (pNat G /\ pNat D) /\ (~ paLT D G /\ ~ paLT u800000000000 D)"
			(named (uses '(f i a m e w) '(!! cgmg_freeE f i a m e w) `(Lsyl obl_storeEnd ,(pth 'anr 'anl 'anl 'anl)))))
		(define size #"((((pNat J /\ pNat K) /\ ~ (J = mz /\ K = mz)) /\ cgc_head J K h) /\ ((cgc_tile o J K g l /\ pAdd g l = e) /\ ~ paLT q e))")
		(define tail #"((pNat C /\ ((pNat R /\ cgc_fills Z R) /\ obl_within X (pAdd (pMul u8 R) u8) B u10000)) /\ ((cgm_sides B O P T (pAdd T S) /\ (~ paLT g T /\ ~ paLT (pAdd T S) (pAdd q u8))) /\ (obl_apart M X u8 /\ obl_apart M g l)))")
		(theorem F cgmg_state ((M U L C S A I O P T R Z class) (n B g e q J K h o l X c z set) (bound t y set))
			(str #"((cgd_free M U L C S A I O P T X R Z n g q /\ cgc_word n q B) /\ (" size #" /\ " tail #")) /\ (" (nums "(pAdd T S)") ") -> "
				#"E. t E. y (mem_raw_storeRel n z u8 h t /\ (mem_raw_storeRel t X u8 o y /\ cgd_made M U L C S A I O P T X R Z J K y g o e q))")
			(let* ((nm (λ (d) (g d 'anr))) (sz (λ (d . path) (apply g (cons d (append '(anl anr anl) path))))) (tl (λ (d . path) (apply g (cons d (append '(anl anr anr) path)))))
					(tile (λ (d) (sz d 'anr 'anl 'anl))) (z-nat (λ (d) (z-of (nm d)))) (within (λ (d . path) (apply tl (append (list d 'anl 'anr 'anr) path)))) (x-nat (λ (d) (within d 'anl 'anl))) (r-nat (λ (d) (tl d 'anl 'anr 'anl 'anl)))
					(off (λ (d) `(Lsyl cgmg_off (iand ,(nm d) (iand ,(r-nat d) ,(within d 'anr 'anr))))))
					(q-nat (λ (d) (num (nm d) 'anl 'anl 'anr))) (o-nat (λ (d) (num (nm d) 'anr 'anl 'anl)))
					# 1 before, 2 with the object, 3 with the root, 4 and 5 the same for the collector's memory
					(old (λ (d . path) (apply pth (cons (at d 1) path)))) (new (λ (d . path) (apply pth (cons (at d 2) path)))) (all-in (λ (d . path) (apply pth (cons (at d 3) path))))
					(sides (λ (d) (tl d 'anr 'anl 'anl 'anl)))
					(where (λ (d q in) `(iand (iand (iand (Lsyl anr (Lsyl anl ,(sides d))) (Lsyl anr ,(sides d))) (Lsyl anl ,(within d))) (iand ,q ,in)))))
				(named (uses '(f1 i1 a1 m1 e1 w1) `(Lsyl (!! cgmg_freeE f1 i1 a1 m1 e1 w1) ,(pth 'anl 'anl 'anl)) `(Lmpd
					(Lsyl (!! cgmg_grown h2 t u2 e2) (iand (iand (iand (iand ,(old 1 'anl 'anl 'anl) ,(old 1 'anl 'anl 'anr 'anl)) ,(tl 1 'anl 'anl)) ,(old 1 'anl 'anl 'anr 'anr))
						(iand (iand ,(sz 1 'anr 'anl) ,(sz 1 'anl 'anl)) (iand (iand ,(sz 1 'anl 'anr) ,(sz 1 'anr 'anr)) (iand ,(z-nat 1) ,(fact 'cgmg_end (nm 1)))))))
					(!! opsElim h2 (!! eximd t (!! opsElim u2 (!! opsElim e2 (exp (Lmpd
						(Lsyl (!! cgd_rooted y u3 e3) (iand
							(iand (iand ,(new 2 'anr 'anl) (iand ,(new 2 'anl 'anr) ,(new 2 'anr 'anr))) (iand ,(fact 'cgmg_some (nm 2))
								,(mps 'cgs_wordKeep `(iand (iand (iand ,(z-nat 2) ,(q-nat 2)) (orld ,(fact 'cgmg_before (nm 2)))) ,(new 2 'anl 'anl 'anr)) (g 2 'anl 'anl 'anr))))
							(iand (iand ,(x-nat 2) (iand ,(fact 'cgmg_root (nm 2) 'anl) (Lsyl anr ,(off 2)))) (Lsyl obl_ltBits (iand ,(o-nat 2) ,(fact 'cgmg_words (nm 2) 'anr 'anr 'anl))))))
						(!! eximd y (!! opsElim u3 (!! opsElim e3 (exp ,(uses '(w2)
							(mps '(!! cgmg_follow w2 z8) `(iand (iand ,(old 3 'anr 'anl) (Lsyl (!! cgmg_apartIn i8 b8) (iand ,(tl 3 'anr 'anr 'anr)
									(iand (iand (iand ,(z-nat 3) ,eight) ,(fact 'cgmg_in (nm 3))) (iand ,(num (nm 3) 'anl 'anl 'anl) ,(num (nm 3) 'anr 'anl 'anr))))))
								,(where 3 (z-nat 3) `(orrd (orrd ,(fact 'cgmg_half (nm 3))))))
								(new 3 'anl 'anl 'anr))
							(uses '(x2)
								(mps '(!! cgmg_follow x2 z8) `(iand (iand ,(snd (at 4 4)) ,(tl 4 'anr 'anr 'anl)) ,(where 4 (x-nat 4) `(orld (iand (iand ,(x-nat 4) ,eight) (Lsyl cgmg_first (iand ,(x-nat 4) ,(r-nat 4)))))))
									(all-in 4 'anl))
								`(iand ,(new 5 'anl 'anl 'anr) (iand ,(all-in 5 'anl) (Lsyl (!! cgmg_madeI f1 i1 h2 a1 u3 e3 w2 x2 t) (iand
									(iand ,(all-in 5 'anr) (iand ,(old 5 'anl 'anr) ,(new 5 'anl 'anl 'anl)))
									(iand (iand ,(snd (at 5 4))
											,(mps 'cgm_sentStore `(iand ,(old 5 'anr 'anr) ,(tl 5 'anl 'anr 'anl 'anr)) `(iand (iand (iand ,(x-nat 5) ,(r-nat 5)) ,(z-nat 5)) (orld (Lsyl anl ,(off 5)))) (fst (at 5 4))))
										(iand ,(fst (at 5 5)) ,(pth (at 5 5) 'anr 'anl))))))))))))))))))))))))

		# --The run of the block
		(theorem F cgmg_shl_ ((J Z class)) (str #"(pNat J /\ pNat Z) /\ (Z = pMul u8 J /\ paLT Z " word #") -> ((pNat J /\ pNat Z) /\ pNat mz) /\ (pAdd (pMul " word #" mz) Z = pMul u8 J /\ paLT Z " word ")")
			(proof (by lia :cert (#false (((0 1)) ((1 1)))))))
		# where the run goes on with the object
		(define goes-on "cgd_made M U L C S A I O P T X R Z J K y G N E D -> cgr_leads P0 L0 R0 W y B b")
		(def F local cgmg_on ((P0 L0 R0 M U L C S A I O P T X R Z J K G N E D W B b class) (dummy y set)) wff (str "A. y (" goes-on ")"))
		(theorem F cgmg_onAt ((P0 L0 R0 M U L C S A I O P T X R Z J K G N E D W B b class) (bound y set))
			(str "cgmg_on P0 L0 R0 M U L C S A I O P T X R Z J K G N E D W B b -> " goes-on) (inst '(y)))
		(define args "(sxd_from1 (cgr_w e (cgr_w q (cgr_w X (cgr_w (pAdd O1 X) (cgr_w K1 mz))))))")
		(define (run-stmt on) (str
			#"((cgr_has P0 L0 N0 V cg_make /\ (cgd_free M U L C S A I O P T X R Z n g q /\ mem_raw_storeRel v q u8 B n)) /\ " size #") /\ "
			#"((cgd_asked v B X J K W1 O1 K1 W3 Y2 O2 K2 /\ X = " roots #") /\ " tail ") -> " on
			" -> cgr_ok P0 L0 R0 V v (sxd_from1 (cgr_w B (cgr_w g (cgr_w e (cgr_w q mz))))) b"))
		(theorem F cgmg_run ((P0 L0 R0 N0 V M U L C S A I O P T R Z W3 Y2 O2 K2 class) (b v n B g e q J K h o l X W1 O1 K1 set))
			(run-stmt (str "cgmg_on P0 L0 R0 M U L C S A I O P T X R Z J K g o e q W1 " args " b"))
			# 1 the ends, 2 the octets of the object, 3 where its counts are, 4 the numbers, 5 the memories, 6 the counts, 7 the slots
			(let* ((stored (λ (d) (g d 'anl 'anl 'anl 'anr 'anr))) (sz (λ (d . path) (apply g (cons d (append '(anl anl anr) path))))) (tl (λ (d . path) (apply g (cons d (append '(anl anr anr) path)))))
					(x-is (λ (d) (g d 'anl 'anr 'anl 'anr))) (within (λ (d . path) (apply tl (append (list d 'anl 'anr 'anr) path)))) (sides (λ (d . path) (apply tl (append (list d 'anr 'anl 'anl) path))))
					(ends (λ (d . path) (apply pth (cons (at d 1) path)))) (region (λ (d) (snd (at d 2)))) (nm (λ (d) (at d 4))) (sums 'cge_sumSet)
					(b-nat (λ (d) (sides d 'anl 'anl 'anl))) (z-nat (λ (d) (z-of (nm d)))) (word-n (λ (d) (mps 'mem_raw_storeLoad (ends d 'anl 'anr) (stored d))))
					(st1 (λ (d) (pth (at d 5) 'anl))) (st2 (λ (d) (pth (at d 5) 'anr 'anl))) (bits (λ (nat lt) `(Lsyl obl_ltBits (iand ,nat ,lt))))
					(keep (λ (nat-a off st old) `(Lsyl cgd_askedStore (iand (iand (iand (iand ,(b-nat 7) ,nat-a) (orrd ,off)) ,st) ,old))))
					(asked-n (keep (ends 7 'anl 'anr) (fact 'cgmg_page (nm 7) 'anr 'anl) (stored 7) (g 7 'anl 'anr 'anl 'anl)))
					(asked-y (keep (within 7 'anl 'anl) (fact 'cgmg_root (nm 7) 'anr) (st2 7) (keep (z-nat 7) (fact 'cgmg_page (nm 7) 'anl) (st1 7) asked-n)))
					(field (λ (k asked . path) `(Lsyl cgd_field (iand (iand (iand ,(b-nat 7) ,(fact 'cgmg_page (nm 7) 'anr 'anr)) (La1i (iani ,(bkM-nat k) ,(bkM-lt k 81)))) ,(apply pth (cons asked (cons 'anl path))))))))
				(named `(exp (Lmpd (Lsyl cgmg_freeEnd ,(pth 'anl 'anl 'anl 'anr 'anl)) (exp ,(uses '(c1) (sz 1 'anr 'anl 'anl)
					`(!! opsUseNat z1 (sylc pAddNat ,(ends 2 'anl 'anl) (sylc pMulNat ,eight ,(sz 2 'anl 'anl 'anl 'anl))) (Lmpd
						(iand (iand
								(iand (iand ,(ends 3 'anl) (iand ,(sz 3 'anl 'anl 'anl 'anl) ,(b-nat 3)))
									(iand (iand ,(pth (region 3) 'anl 'anl 'anl) ,(pth (region 3) 'anl 'anr 'anr 'anr)) (iand ,(pth (region 3) 'anl 'anr 'anl) (iand (Lsyl indNatCv (Lsyl anl anr)) ,(sides 3 'anl 'anr 'anr)))))
								(iand (iand (Lsyl anr anr) ,(region 3)) (iand ,(sz 3 'anr 'anl 'anr) (iand ,(x-is 3) ,(sides 3 'anl 'anr 'anl)))))
							(iand (iand ,(sz 3 'anr 'anr) ,(ends 3 'anr 'anr)) (iand ,(tl 3 'anr 'anl 'anr) ,(sides 3 'anr 'anl 'anr 'anr))))
						(exp ,(uses '(t1 y1) `(Lsyl (!! cgmg_state t1 y1)(iand (iand (iand ,(g 4 'anl 'anl 'anl 'anr 'anl) ,(word-n 4)) (iand ,(sz 4) ,(tl 4))) anr))
							(uses '(a1 b1) `(Lsyl (!! cgd_counted a1 b1 t8 q8 p8) (iand ,(sz 5 'anl 'anl 'anl) ,(sz 5 'anl 'anr)))
								`(!! opsUseNat s1 (sylc pMulNat ,eight ,(sz 6 'anl 'anl 'anl 'anl))
									,(let* ((s-is '(Lsyl anr anr)) (s-nat '(Lsyl indNatCv (Lsyl anl anr))) (s-lt `(mpbird ,(congr 'congr_paLT s-is same) ,(fact 'cgmg_words (nm 7) 'anl))) (z-lt (fact 'cgmg_words (nm 7) 'anr 'anl)))
										(mps `(cgr_make ,V ,V ,V ,V ,V ,V ,V ,V ,sums ,V ,sums ,V ,V ,V ,V ,V ,V ,V ,V ,sums ,V ,sums ,V ,sums ,sums ,V)
											`(iand ,(g 7 'anl 'anl 'anl 'anl) (iand
												(iand (iand ,(stored 7) (iand ,(field 8 asked-n 'anl 'anl 'anl) ,(field 16 asked-n 'anl 'anl 'anr)))
													(iand ,(at 7 6) (iand (iand (Lsyl (!! cgr_shlI q9 p9) (Lsyl cgmg_shl_ (iand (iand ,(sz 7 'anl 'anl 'anl 'anl) ,s-nat) (iand ,s-is ,s-lt))))
														(iand (mEqTrd (Lsyl Taddeq2 ,s-is) ,(sym (snd (at 7 3)))) ,(bits (z-nat 7) z-lt))) ,(st1 7))))
												(iand (iand (iand ,(fact 'cgmg_end (nm 7)) ,(bits (num (nm 7) 'anr 'anl 'anl) (fact 'cgmg_words (nm 7) 'anr 'anr 'anl)))
														(iand (iand ,(sym (x-is 7)) ,(bits (within 7 'anl 'anl) (fact 'cgmg_words (nm 7) 'anr 'anr 'anr))) ,(st2 7)))
													(iand ,(field 32 asked-y 'anl 'anr 'anl) (iand (iand ,(field 40 asked-y 'anl 'anr 'anr 'anl) (iand ,same ,(pth asked-y 'anr 'anl))) ,(field 72 asked-y 'anl 'anr 'anr 'anr))))))
											(mps '(!! cgmg_onAt y1) (g 7 'anr) (pth (at 7 5) 'anr 'anr)))))))))))))))))
		(theorem F pub cgd_making ((P0 L0 R0 N0 V M U L C S A I O P T R Z W3 Y2 O2 K2 class) (b v n B g e q J K h o l X W1 O1 K1 set) (bound y set))
			(run-stmt (str "A. y (cgd_made M U L C S A I O P T X R Z J K y g o e q -> cgr_leads P0 L0 R0 W1 y " args " b)")) 'cgmg_run)
	))
