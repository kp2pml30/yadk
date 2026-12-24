(define-library (example link twice)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx baseline proof tac) uses map-ex up at fst snd ex same pS num named note split wits put-as cong2 tr2)
		(frontend sx baseline proof exec)
		(only (model yair link step) V vars inj iands)
		(only (example link acc) ac-sets)
		(prefix (only (example link linked) F) example/link/linked:)
		(prefix (only (example link tail) F) example/link/tail:))
	(export F tw-prog tw-blocks)
	(begin
		(define F (unit "example/link/twice"))
		(import-unit F example/link/linked:F)
		(import-unit F example/link/tail:F)
		(define Z '(xSetN pZeroNat))
		(define (str . xs) (foldr string-append "" xs))
		(def F tw_new () class #"yb_jump (Tb1 u2) (sxd_from1 (sxd_cons u1 (sxd_cons u2 (sxd_cons (Tb1 u1) mz))))")
		(def F tw_add () class #"yb_let (Tb1 u2) (yb_add u2 u2) (yb_jump u8 (sxd_from1 (sxd_cons u1 (sxd_cons (Tb1 u2) (sxd_cons (Tb1 u1) (sxd_cons u4 mz))))))")
		(def F tw_get () class #"yb_jump (Tb1 u4) (sxd_from1 (sxd_cons u1 (sxd_cons u2 (sxd_cons (Tb1 u1) mz))))")
		(def F tw_prog () class #"yb_set (yb_set (yb_set mz (Tb0 (Tb0 (Tb1 u1))) (pr ac_tNew tw_new)) (Tb1 (Tb0 (Tb1 u1))) (pr ac_tAdd tw_add)) (Tb0 (Tb1 (Tb1 u1))) (pr ac_tGet tw_get)")
		(def F tw_of ((A class)) class #"pr (Tb1 u8) A")
		(def F tw_N ((dummy w t set)) class #"{w | E. t ((w = pr (Tb0 (Tb0 (Tb1 u1))) (pr ac_tNew (tw_of ac_cNew)) \/ w = pr (Tb1 (Tb0 (Tb1 u1))) (pr ac_tAdd (tw_of (ac_cAdd t)))) \/ w = pr (Tb0 (Tb1 (Tb1 u1))) (pr ac_tGet (tw_of (ac_cGet t))))}")
		(def F tw_Q ((J class) (dummy w c y e set)) class #"{w | E. c E. y E. e (w = pr (tw_of c) (pr y (tw_of e)) /\ pr c (pr y e) e. ac_Q J)}")
		(def F tw_sameR ((J F class) (dummy w c y f z t set)) class #"{w | E. c E. y E. f E. z (w = pr (tw_of c) (pr y (pr (tw_of f) z)) /\ (pr c (pr y (pr f z)) e. ac_R J F /\ ~ E. t c = ac_cAdd t))}")
		(def F tw_twice ((N D class)) wff #"yb_bits u40 D /\ paRem (pAdd N N) (pow2 u40) D")
		(def F tw_addR ((J F class) (dummy w h m g i x t n d set)) class #"{w | E. h E. m E. g E. i E. x E. t E. n E. d (w = pr (tw_of (ac_cAdd t)) (pr (yl_at h m g) (pr (tw_of (ac_ev u4 mz)) (pr (Tb1 u1) (yl_at i m (ac_vObj t x))))) /\ ((yb_at g u2 (yb_bv u40) n /\ yb_at g u4 yo_any x) /\ (tw_twice n d /\ ac_sum J F t d h i)))}")
		(def F tw_R ((J F class)) class #"yl_or (tw_sameR J F) (tw_addR J F)")
		(def F tw_C ((J F class) (dummy w a b set)) class #"{w | E. a E. b (w = pr (tw_of a) b /\ yl_eventOf (ac_Q J) (ac_R J F) b)}")

		(define AT (pS (pS V V) V))
		(define (of s) (pS (num 17) s))
		(define (at-of vs cond?) `(!! mBeta x ,(foldr (λ (v k) `(!! exeqd ,v ,k)) (if cond? '(aneq1d (Lsyl Teqeq1 (bi2i mSetEq))) '(Lsyl Teqeq1 (bi2i mSetEq))) vs)))
		# T e. {..} by AT, for its names VS
		(define (in-set at set p) `(!! opsUse w1 (La1i ,set) (Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i ,at) ,p)))))
		(define (out-of at) `(Lsyl (bi1i ,at) (Lsyl ylMem (iand anr anl))))
		(theorem F twNAt ((w set) (bound t set)) #"w ec. tw_N <-> E. t ((w = pr (Tb0 (Tb0 (Tb1 u1))) (pr ac_tNew (tw_of ac_cNew)) \/ w = pr (Tb1 (Tb0 (Tb1 u1))) (pr ac_tAdd (tw_of (ac_cAdd t)))) \/ w = pr (Tb0 (Tb1 (Tb1 u1))) (pr ac_tGet (tw_of (ac_cGet t))))"
			(let ((e '(Lsyl Teqeq1 (bi2i mSetEq)))) `(!! mBeta x (!! exeqd t (oreqd (oreqd ,e ,e) ,e)))))
		(define (one k) (pS (num 16) (num k) V))
		(define ROWS (list (list 12 (ac-sets 'new) (of (pS (num 16) Z Z))) (list 13 (ac-sets 'add) (of (one 1))) (list 14 (ac-sets 'get) (of (one 2)))))
		(define (row-in b side) (let ((r (assq b ROWS))) `(ax_mp tru ,(in-set '(!! twNAt t) (pS (num b) (cadr r) (caddr r)) `(Lsyl (!! iex t) ,side)))))
		(theorem F twNNew ((bound t set)) #"pr (Tb0 (Tb0 (Tb1 u1))) (pr ac_tNew (tw_of ac_cNew)) e. tw_N" (row-in 12 '(orld (orld anr))))
		(theorem F twNAdd ((bound t set)) #"pr (Tb1 (Tb0 (Tb1 u1))) (pr ac_tAdd (tw_of (ac_cAdd t))) e. tw_N" (row-in 13 '(orld (orrd anr))))
		(theorem F twNGet ((bound t set)) #"pr (Tb0 (Tb1 (Tb1 u1))) (pr ac_tGet (tw_of (ac_cGet t))) e. tw_N" (row-in 14 '(orrd anr)))
		(theorem F twNOut ((S class) (b c set) (bound t set) (hS #"xSet S"))
			#"pr b (pr S c) e. tw_N -> E. t (((b = Tb0 (Tb0 (Tb1 u1)) /\ S = ac_tNew) /\ c = tw_of ac_cNew \/ (b = Tb1 (Tb0 (Tb1 u1)) /\ S = ac_tAdd) /\ c = tw_of (ac_cAdd t)) \/ (b = Tb0 (Tb1 (Tb1 u1)) /\ S = ac_tGet) /\ c = tw_of (ac_cGet t))"
			(named (wits `((w1 ,(pS V 'hS V)))
				(map-ex '(t) (out-of '(!! twNAt t))
					(let ((arm (λ (d b)
								(let* ((r (assq b ROWS)) (e (inj V (pS 'hS V) (num b) (pS (cadr r) (caddr r)) (tr2 (at d 1) 'anr))) (f (inj 'hS V (cadr r) (caddr r) (snd e))))
									`(iand (iand ,(fst e) ,(fst f)) ,(snd f))))))
						`(Lmpd anr (orimd (exp ,(split 'anr `(orld ,(arm 4 12)) `(orrd ,(arm 4 13)))) (exp ,(arm 3 14)))))))))

		(theorem F twQAt ((J class) (w set) (bound c y e set)) #"w ec. tw_Q J <-> E. c E. y E. e (w = pr (tw_of c) (pr y (tw_of e)) /\ pr c (pr y e) e. ac_Q J)" (at-of '(c y e) #t))
		(theorem F twQIn ((J C Y E class) (hC #"xSet C") (hY #"xSet Y") (hE #"xSet E")) #"pr C (pr Y E) e. ac_Q J -> pr (tw_of C) (pr Y (tw_of E)) e. tw_Q J"
			(named (in-set '(!! twQAt c1 y1 e1) (pS (of 'hC) 'hY (of 'hE)) (put-as 'c1 'hC (put-as 'y1 'hY (put-as 'e1 'hE
				(let ((c `(opsSym ,(at 3 1))) (y `(opsSym ,(at 3 2))) (e `(opsSym ,(at 3 3))))
					`(iand (mEqTrd ,(snd (up 3)) ,(cong2 `(Lsyl xEq2 ,c) (cong2 y `(Lsyl xEq2 ,e))))
						(sylc xElL ,(cong2 c (cong2 y e)) ,(fst (up 3)))))))))))
		(theorem F twQOut ((J X class) (c e set) (bound c2 e2 set) (hX #"xSet X")) #"pr c (pr X e) e. tw_Q J -> E. c2 E. e2 ((c = tw_of c2 /\ e = tw_of e2) /\ pr c2 (pr X e2) e. ac_Q J)"
			(named (wits `((w1 ,(pS V 'hX V)))
				(uses '(c1 y1 e1) (out-of '(!! twQAt c1 y1 e1))
					(let* ((p (inj V (pS 'hX V) (of V) (pS V (of V)) (tr2 (at 2 1) (fst 'anr)))) (q (inj 'hX V V (of V) (snd p))))
						(put-as 'c2 V (put-as 'e2 V
							(let ((c `(opsSym ,(at 2 1))) (e '(opsSym anr)) (l (λ (p) (list 'Lsyl p (up 2)))))
								`(iand (iand (mEqTrd ,(l (fst p)) (Lsyl xEq2 ,c)) (mEqTrd ,(l (snd q)) (Lsyl xEq2 ,e)))
									(sylc xElL ,(cong2 c (cong2 (l `(opsSym ,(fst q))) e)) ,(l (snd 'anr))))))))))))

		(theorem F twSameAt ((J F class) (w set) (bound c y f z t set)) #"w ec. tw_sameR J F <-> E. c E. y E. f E. z (w = pr (tw_of c) (pr y (pr (tw_of f) z)) /\ (pr c (pr y (pr f z)) e. ac_R J F /\ ~ E. t c = ac_cAdd t))" (at-of '(c y f z) #t))
		(theorem F twAddAt ((J F class) (w set) (bound h m g i x1 t n d set))
			#"w ec. tw_addR J F <-> E. h E. m E. g E. i E. x1 E. t E. n E. d (w = pr (tw_of (ac_cAdd t)) (pr (yl_at h m g) (pr (tw_of (ac_ev u4 mz)) (pr (Tb1 u1) (yl_at i m (ac_vObj t x1))))) /\ ((yb_at g u2 (yb_bv u40) n /\ yb_at g u4 yo_any x1) /\ (tw_twice n d /\ ac_sum J F t d h i)))"
			(at-of '(h m g i x1 t n d) #t))
		(theorem F twNotAddC ((A B class) (bound t set)) #"A = B -> (~ E. t A = ac_cAdd t <-> ~ E. t B = ac_cAdd t)" (proof (by congr)))
		(define (or-in side set p) `(Lsyl (bi2i (!! ylOrAt z9 x9 ,set)) (,side ,p)))
		(theorem F twRSame ((J F C Y E W class) (bound t set) (hC #"xSet C") (hY #"xSet Y") (hE #"xSet E") (hW #"xSet W"))
			#"pr C (pr Y (pr E W)) e. ac_R J F /\ ~ E. t C = ac_cAdd t -> pr (tw_of C) (pr Y (pr (tw_of E) W)) e. tw_R J F"
			(let ((set (pS (of 'hC) 'hY (of 'hE) 'hW)))
				(named (or-in 'orld set (in-set '(!! twSameAt c1 y1 e1 w2 t) set (put-as 'c1 'hC (put-as 'y1 'hY (put-as 'e1 'hE (put-as 'w2 'hW
					(let ((c `(opsSym ,(at 4 1))) (y `(opsSym ,(at 4 2))) (e `(opsSym ,(at 4 3))) (w `(opsSym ,(at 4 4))))
						`(iand (mEqTrd ,(snd (up 4)) ,(cong2 `(Lsyl xEq2 ,c) (cong2 y (cong2 `(Lsyl xEq2 ,e) w))))
							(iand (sylc xElL ,(cong2 c (cong2 y (cong2 e w))) ,(fst (fst (up 4))))
								(mpbid (Lsyl twNotAddC ,c) ,(snd (fst (up 4))))))))))))))))
		(theorem F twRAdd ((J F class) (bound h m g i x1 t n d set))
			#"(yb_at g u2 (yb_bv u40) n /\ yb_at g u4 yo_any x1) /\ (tw_twice n d /\ ac_sum J F t d h i) -> pr (tw_of (ac_cAdd t)) (pr (yl_at h m g) (pr (tw_of (ac_ev u4 mz)) (pr (Tb1 u1) (yl_at i m (ac_vObj t x1))))) e. tw_R J F"
			(let ((set (pS (of (one 1)) AT (of (pS (num 16) (num 4) Z)) (num 3) (pS V V) (ac-sets 'objs))))
				(named (or-in 'orrd set (in-set '(!! twAddAt h m g i x1 t n d) set (ex '(h m g i x1 t n d) '(iand anr anl)))))))

		(theorem F twEvC ((Q R E H class)) #"E = H -> (yl_eventOf Q R E <-> yl_eventOf Q R H)" (proof (by congr)))
		(theorem F twCAt ((J F class) (w set) (bound a b set)) #"w ec. tw_C J F <-> E. a E. b (w = pr (tw_of a) b /\ yl_eventOf (ac_Q J) (ac_R J F) b)" (at-of '(a b) #t))
		(theorem F twCIn ((J F class) (a b set)) #"yl_eventOf (ac_Q J) (ac_R J F) b -> pr (tw_of a) b e. tw_C J F"
			(named (in-set '(!! twCAt a1 b1) (pS (of V) V) (put-as 'a1 V (put-as 'b1 V
				`(iand (mEqTrd ,(snd (up 2)) ,(cong2 `(Lsyl xEq2 (opsSym ,(at 2 1))) '(opsSym anr)))
					(mpbird (Lsyl twEvC anr) ,(fst (up 2)))))))))

		# The blocks: types and bodies
		(define new '(oJump 5 (1 2 3)))
		(define add '(oLet 5 (bAdd 64 2 2) (oJump 8 (1 5 3 4))))
		(define get '(oJump 9 (1 2 3)))
		(define blocks (list (list 14 (ac-sets 'get) get) (list 13 (ac-sets 'add) add) (list 12 (ac-sets 'new) new)))
		(define prog (map (λ (b) (list (car b) `(La1i ,(pS (cadr b) (set-of-body (caddr b)))) #t)) blocks))
		(define tw-prog prog)
		(define tw-blocks blocks)

		(define N1 "(yl_or P1 tw_prog)")
		(define T (str "(yl_step " N1 " ac_N mz (ac_Q J) (ac_R J F))"))
		(define K "(yl_cause (tw_Q J) (tw_R J F) (tw_C J F))")
		(define H1 (str "(pr (pr e u) l e. " K " /\\ e = tw_of e2)"))
		(define AT-G "(pr (yl_at h m g) ")
		(define SAME " /\\ (skv_is g k W /\\ skv_is a k W))")

		# The histories: E is the call of the library, I and F1 are events of `acc`
		(define (event i) (str "yl_eventOf (ac_Q J) (ac_R J F) " i))
		(theorem F twHist ((J F class) (e u l e2 i set)) (str H1 " /\\ " (event "i") " -> ~ i = mz /\\ pr (pr e u) (pr i l) e. " K)
			(named `(iand
				,(uses '(y) '(Lsyl (!! maEvent y c x v) anr) `(mpbird (noteqd (Lsyl Teqeq1 anr)) (La1i (xPairNe ,(num 16)))))
				(Lsyl (yl_causeMore ,V) (iand ,(fst 'anl) (sylc xElL (Lsyl xEq1 (opsSym ,(snd 'anl))) (Lsyl twCIn anr)))))))
		(define HISTS (str "(" H1 " /\\ " (event "i") ") /\\ " (event "f")))
		(theorem F twTwo ((J F class) (e u l e2 i f set)) (str HISTS " -> ~ f = mz /\\ pr (pr e u) (pr f (pr i l)) e. " K)
			(named (wits `((l1 ,(vars 2)))
				(let ((q `(Lsyl twHist (iand (iand (sylc xElL (Lsyl xEq2 (opsSym anr)) ,(snd `(Lsyl twHist ,(fst (up 1))))) ,(snd (fst (fst (up 1))))) ,(snd (up 1))))))
					`(iand ,(fst q) (sylc xElL (Lsyl xEq2 (Lsyl xEq2 anr)) ,(snd q)))))))
		# An answer of `acc` is one of the library
		(define (go-to p) (str " -> ~ f = mz /\\ E. v E. r E. w ((pr c " AT-G "(pr v (pr r (yl_at o p q)))) e. tw_R J F /\\ (skv_is g r w /\\ skv_is a k w)) /\\ pr (pr v (pr e u)) (pr f (pr i l)) e. " K ")"))
		(theorem F twGo ((J F W class) (e u l e2 i f c h m g a k o p q v1 set) (bound v r w set) (hW #"xSet W"))
			(str "(" HISTS ") /\\ (pr c " AT-G "(pr v1 (pr k (yl_at o p q)))) e. tw_R J F" SAME (go-to 0))
			(named (note '(Lsyl twTwo anl)
				`(iand ,(fst 'anr) ,(put-as 'v V (put-as 'r V (put-as 'w 'hW
					(let ((l (λ (p) (list 'Lsyl p (up 3)))) (v `(opsSym ,(at 3 1))) (r `(opsSym ,(at 3 2))) (w '(opsSym anr)))
						`(iand
							(iand (sylc xElL (Lsyl xEq2 (Lsyl xEq2 ,(cong2 v `(Lsyl xEq1 ,r)))) ,(l (fst (snd 'anl))))
								(iand (mpbid (Lsyl congr_skv_is ,(iands same r w)) ,(l (fst (snd (snd 'anl))))) (mpbid (Lsyl congr_skv_is ,(iands same same w)) ,(l (snd (snd (snd 'anl)))))))
							(sylc xElL (Lsyl xEq1 (Lsyl xEq1 ,v))
								,(wits `((l3 ,(vars 3)) (u3 ,(vars 2)))
									`(sylc xElL ,(cong2 `(Lsyl xEq2 anr) (at 2 1)) (Lsyl (yl_causeOwn ,V) (iand
										(sylc xElL ,(cong2 '(opsSym anr) `(opsSym ,(at 2 1))) ,(list 'Lsyl (snd 'anr) (up 5)))
										(Lsyl (ylEvR ,AT ,(pS V (pS V V) V)) ,(list 'Lsyl (fst (snd 'anl)) (up 5)))))))))))))))))
		(theorem F twGoSame ((J F W class) (e u l e2 i f c d h m g a k o p q set) (bound v r w t set) (hW #"xSet W"))
			(str "((" HISTS ") /\\ (c = tw_of d /\\ ~ E. t d = ac_cAdd t)) /\\ (pr d " AT-G "(pr f (pr k (yl_at o p q)))) e. ac_R J F" SAME (go-to 0))
			(named (wits `((v1 ,(of V)))
				`(Lsyl (!! twGo v r w hW) (iand ,(fst (fst (up 1)))
					(iand (sylc xElL ,(cong2 `(opsSym ,(fst (snd (fst (up 1))))) '(Lsyl xEq2 (Lsyl xEq1 (opsSym anr))))
							(Lsyl (!! twRSame t ,V ,AT ,V ,(pS V (pS V V) V)) (iand ,(fst (snd (up 1))) ,(snd (snd (fst (up 1)))))))
						,(snd (snd (up 1)))))))))
))
