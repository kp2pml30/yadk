# The ways of a `ref_new` without a collection: the step of the program, and the output on to where the program is then
(define-library (backend collector proof ways)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(only (backend object proof text) numeral)
		(only (backend object proof simtac) V nat mps congr elim)
		(prefix (only (backend collector proof aimed) F) backend/collector/proof/aimed:)
		(prefix (only (backend collector proof reached) F) backend/collector/proof/reached:)
		(prefix (only (backend collector proof roomy) F) backend/collector/proof/roomy:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/ways"))
		(import-unit F backend/collector/proof/aimed:F)
		(import-unit F backend/collector/proof/reached:F)
		(import-unit F backend/collector/proof/roomy:F)
		(define str string-append)
		(define (show t)
			(cond ((symbol? t) (symbol->string t)) ((null? (cdr t)) (symbol->string (car t)))
				(else (str "(" (symbol->string (car t)) (string-concatenate (map (λ (a) (str " " (show a))) (cdr t))) ")"))))
		(define (tb n) (cond ((= n 0) '(mz)) ((= n 1) '(u1)) ((= 1 (remainder n 2)) `(Tb1 ,(tb (quotient n 2)))) (else `(Tb0 ,(tb (quotient n 2))))))
		(define (sx n) (show (numeral n)))
		(define (n k) (show (tb k)))
		(define tr 'sxd_trSet)
		(define args-set `(obl_argsSetC ,V ,V))
		(define names-set '(ax_mp (ax_mp sxd_spSet sxd_from1Set) sxd_from1Set))
		(define (made-set o . names) `(abp_setSet (obl_argsSetC ,V ,(if (null? names) V (car names))) (xSetP ,(num 1) (xSetP ,(pS (num 2) (num 0)) ,(pS (num 1) o)))))

		(def F cgmk_here ((X Y Z R D L N O class) (c1 d1 w m n i g v p q o h k f r b u a c d x y j l set)) wff
			(str #"(((cgm_roomed R /\ ((cgm_matched X Y Z /\ yb_layout Z D) /\ obl_fitsEnv g)) /\ (obl_store m n i L v p q /\ cgm_extra w L (natv (sx_arg1 R)) (natv (sx_arg2 R)) v i p q)) /\ "
				#"(cgf_near o w h k f i n g /\ (cgh_asks (yod_prog X) f r b u a c d x y j l /\ cgh_asks (yod_prog X) g r b u a c d x y j l))) /\ "
				#"((((sx_isNat N /\ sx_isList sxt_Nat c1) /\ cgop_users (sxd_nats c1)) /\ ((sx_isNat O /\ sx_isList sxt_Nat d1) /\ cgop_users (sxd_nats d1))) /\ "
				#"((u = natv N /\ a = sxd_from1 (sxd_from1 (sxd_nats c1))) /\ (c = natv O /\ d = sxd_from1 (sxd_nats d1))))"))
		(define here "cgmk_here X Y Z R D L N O c1 d1 w m n i g v p q o h k f r b u a c d x y j l")
		(define args2 "(sxd_from1 (sxd_from1 (sxd_nats c1)))")
		(define (part . path) (λ (p . more) (apply pth (cons p (append path more)))))
		(define roomed (part 'anl 'anl 'anl 'anl))
		(define base (part 'anl 'anl 'anl 'anr))
		(define store (part 'anl 'anl 'anr 'anl))
		(define extra (part 'anl 'anl 'anr 'anr))
		(define near (part 'anl 'anr 'anl))
		(define split (part 'anl 'anr 'anl 'anr 'anl))
		(define asks (part 'anl 'anr 'anr 'anl))
		(define ghost (part 'anl 'anr 'anr 'anr))
		(define block1 (part 'anr 'anr 'anl 'anl))
		(define args1 (part 'anr 'anr 'anl 'anr))
		(define block2 (part 'anr 'anr 'anr 'anl))
		(define args2-is (part 'anr 'anr 'anr 'anr))

		(theorem F cgmk_jump1 ((X Y Z R D L N O class) (c1 d1 w m n i g v p q o h k f r b u a c d x y j l set))
			(str here " -> cgmk_jump (yod_prog X) g N c1 " args2 " (yo_newArgs g " args2 " mz) j")
			(named `(iand ,(pth 'anr 'anl 'anl) (iand (mpbid ,(congr 'congr_yb_argsOk same (args1 'Lid)) ,(ghost 'Lid 'anr 'anl 'anl 'anl))
				(mpbid ,(congr 'congr_yo_enters same (block1 'Lid) (congr 'congr_yo_newArgs same (args1 'Lid) same) same) ,(ghost 'Lid 'anr 'anl 'anr))))))
		(theorem F cgmk_jump2 ((X Y Z R D L N O class) (c1 d1 w m n i g v p q o h k f r b u a c d x y j l set))
			(str here " -> cgmk_jump (yod_prog X) g O d1 (sxd_from1 (sxd_nats d1)) (yb_args g (sxd_from1 (sxd_nats d1))) l")
			(named `(iand ,(pth 'anr 'anl 'anr) (iand (mpbid ,(congr 'congr_yb_argsOk same (args2-is 'Lid)) ,(ghost 'Lid 'anr 'anr 'anl))
				(mpbid ,(congr 'congr_yo_enters same (block2 'Lid) (congr 'congr_yb_args same (args2-is 'Lid)) same) ,(ghost 'Lid 'anr 'anr 'anr))))))

		# -- From the ghost to the program

		(theorem F cgmk_lift1 ((Z D R Y L class) (o w m t k b z set))
			"cgf_states o w b z -> cgr_goes Z D (cgm_at R Y L w) m t k z -> cgr_goes Z D (cgm_rel R Y L) m t k b"
			(named `(exp (exp (!! opsUse a1 (La1i ,(pS V V V)) (sylc xElL (Lsyl xEq1 anr)
				,(mps 'cgm_byGhost (up 3) `(sylc xElL (Lsyl xEq1 (opsSym anr)) (Lmpd anlr ,(pth (up 2) 'anr))))))))))
		(theorem F cgmk_lift ((Z D R Y L K C class) (o w m t b z set) (hK "xSet K"))
			#"cgf_states o w b z /\ z = C -> cgr_goes Z D (cgm_at R Y L w) m t K C -> cgr_goes Z D (cgm_rel R Y L) m t K b"
			`(exp (sylc ,(of-names '((k hK)) '(imp _ (imp (cgr_goes _ _ _ _ _ k _) (cgr_goes _ _ _ _ _ k _))) 'cgmk_lift1) anll
				(mpbird ,(congr 'congr_cgr_goes same same same same same same 'anlr) anr))))
		(define arrives "pr (yo_state h k f (yo_new r b u a c d)) (pr mz s) e. yo_step (yod_prog X)")
		(define (arrived eq p) `(sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym ,eq))) ,p))
		(theorem F pub cgmk_toFail ((X Y Z R D L N O class) (c1 d1 w m n i g v p q o h k f r b u a c d x y j l set) (bound s t set))
			(str here #" /\ ~ (x = mz /\ y = mz) -> E. s (" arrives #" /\ A. t (obl_env L v (cgop_low g) t p q -> cgr_goes Z D (cgm_rel R Y L) m t (sxd_term (ol_fail O d1)) s))")
			# 1 the state of the program, 2 the names of the output, 3 the state of the ghost
			(let* ((h (λ (d) (pth (up d) 'anl))))
				(named `(!! xPut s ,(pS V V args-set V) (iand
					,(arrived 'anr `(Lsyl cgh_failed (iand ,(asks (h 1)) ,(pth (up 1) 'anr))))
					(!! iald t (exp (!! opsUse z1 (La1i ,(pS V V args-set V)) ,(mps `(cgmk_lift ,tr)
						`(iand (Lsyl (cgf_statesI ,args-set ,args-set ,V) (iand (Lsyl cgh_nearArgs (iand (iand ,(near (h 3)) ,(asks (h 3) 'anr 'anr 'anl)) ,(split (h 3)))) (iand ,(pth (up 2) 'anr) anr)))
							(mEqTrd anr ,(congr 'congr_yo_state same same (congr 'congr_yb_args same (args2-is (h 3))) same)))
						`(Lsyl cgmk_failed (iand (iand ,(base (h 3)) (iand (iand ,(store (h 3)) anlr) ,(extra (h 3)))) (Lsyl cgmk_jump2 ,(h 3)))))))))))))

		(theorem F cgmk_madeSet2 ((P W V T O class) (A h m g i n r b u a c d x y k l j q set) (bound o e f set) (hT "xSet T") (hO "xSet O"))
			#"(cgh_asks P g r b u a c d x y k l /\ cgf_near A W h m (yb_args g a) i n T) /\ (yo_makes i x y O j /\ obl_split q m V) -> E. o E. e E. f (pr (yo_state h m g (yo_new r b u a c d)) (pr mz (yo_state e m (yo_newArgs g a o) k)) e. yo_step P /\ cgf_near f V e m (yo_newArgs g a o) j q (yb_set T u1 (pr yo_any (yo_ofObj O))))"
			(of-names '((t hT) (v hO))
				'(imp (and (and _ (cgf_near _ _ _ _ _ _ _ t)) (and (yo_makes _ _ _ v _) _)) (ex o (ex e (ex f (and _ (cgf_near _ _ _ _ _ _ _ (yb_set t _ (pr _ (yo_ofObj v)))))))))
				'(!! cgh_made o e f)))
		# with the object `O` the program goes to its 1st target, on to a state whose ghost has it too
		(theorem F cgmk_goes ((X Y Z R D L N O W2 G class) (c1 d1 w m n i g v p q o h k f r b u a c d x y j l i2 n2 set) (bound s z e s2 o2 set) (hO "xSet G"))
			(str here #" /\ (yo_makes i x y G i2 /\ obl_split n2 k W2) -> E. s E. z E. e ((" arrives #" /\ z = yo_state i2 n2 (yo_newArgs g " args2 #" G) j) /\ cgf_states e W2 s z)")
			# 1 the ghost's step, 2 the state of the program, 3 that of the ghost
			(let ((h (pth 'anl)))
				(named `(Lmpd (Lsyl (!! cgmk_madeSet2 o1 s2 e1 ,args-set hO) (iand (iand ,(asks 'anl) (Lsyl cgh_nearArgs (iand (iand ,(near 'anl) ,(asks 'anl 'anr 'anl 'anl 'anl)) ,(split 'anl)))) anr))
					,(elim '(o1 s2 e1) `(!! xPut s ,(pS V V (made-set V) V) (!! xPut z ,(pS V V (made-set 'hO names-set) V) (!! xPut e ,V (iand (iand ,(arrived (pth (up 2) 'anr) (pth (at 4 1) 'anl)) anlr) (mpbird (La1i Lbiid) (Lsyl (cgf_statesI ,(made-set V) ,(made-set 'hO) ,V) (iand
							(mpbird ,(congr 'congr_cgf_near '(Lsyl Lid anr) same same same same same same same) ,(pth (at 4 1) 'anr))
							(iand ,(pth (up 2) 'anr) (mEqTrd anlr ,(congr 'congr_yo_state same same `(opsSym ,(congr 'congr_yo_newArgs same (args1 (pth (up 4) 'anl)) same)) same)))))))))))))))
		(theorem F pub cgmk_toNone ((X Y Z R D L N O class) (c1 d1 w m n i g v p q o h k f r b u a c d x y j l set) (bound s t set))
			(str here #" /\ (x = mz /\ y = mz) -> E. s (" arrives #" /\ A. t (obl_env L v (cgop_low g) t p q /\ yb_at t " (n 4086) " (yb_bv u40) mz -> cgr_goes Z D (cgm_rel R Y L) m t (sxd_term (ol_made N " (sx 1) " " (sx 4086) " c1)) s))")
			(let* ((h (pth (up 2) 'anl)))
				(named `(Lmpd (Lsyl (!! cgmk_goes s z1 e1 s2 o2 ,(num 0)) (iand anl (iand (Lsyl obl_makesNone anr) ,(split 'anl)))) (!! eximd s (!! opsElim z1 (!! opsElim e1 (exp (iand ,(pth (at 1 1) 'anl 'anl)
					(!! iald t (exp
						,(mps `(cgmk_lift ,tr) `(iand ,(pth (at 2 1) 'anr) ,(pth (at 2 1) 'anl 'anr))
							`(Lsyl cgmk_none (iand (iand ,(base h) (iand (iand ,(store h) ,(pth (at 2 2) 'anl)) ,(extra h))) (iand ,(pth (at 2 2) 'anr) (Lsyl cgmk_jump1 ,h))))))))))))))))
		(theorem F pub cgmk_toMade ((X Y Z R D L N O class) (c1 d1 w m n i g v p q o h k f r b u a c d x y j l e w2 p2 z h2 set) (bound m2 s t set))
			(str here #" /\ (((cgc_tile w2 x y p e /\ pAdd p e = p2) /\ ~ (x = mz /\ y = mz)) /\ ((cgc_head x y h2 /\ ~ paLT q p2) /\ (pNat z /\ pAdd z u8 = w2))) -> "
				"E. m2 E. s ((" arrives #" /\ mem_raw_storeRel m z u8 h2 m2) /\ A. t (obl_env L v (cgop_low g) t p q /\ (yb_at t " (n 4085) #" (yb_bv u40) p2 /\ yb_at t " (n 4088) " (yb_bv u40) w2) -> "
				"cgr_goes Z D (cgm_rel R Y L) m2 t (sxd_term (ol_made N " (sx 4085) " " (sx 4088) " c1)) s))")
			# 1 the state with the object, 2 the step, 3 the names of the output, 4 the state of the ghost, 5 the names of the program
			(let* ((h (λ (d) (pth (up d) 'anl))) (new (λ (d . path) (apply pth (cons (at d 1) path)))))
				(named `(Lmpd
					(Lsyl (!! cgmk_grown b1 a1 m2 n1 f1) (iand (iand (iand (iand ,(store 'anl) ,(split 'anl)) (Lsyl anl (Lsyl cgp_roomC ,(roomed 'anl)))) ,(extra 'anl))
						(iand (iand ,(pth 'anr 'anl 'anl) (iand ,(asks 'anl 'anl 'anr) ,(pth 'anr 'anl 'anr))) ,(pth 'anr 'anr))))
					(!! opsElim b1 (!! opsElim a1 (!! eximd m2 (!! opsElim n1 (!! opsElim f1 (exp (Lmpd
						(Lsyl (!! cgmk_goes s z1 e1 s2 o2 ,V) (iand ,(h 1) (iand ,(new 1 'anl 'anl 'anl) ,(new 1 'anl 'anr 'anr))))
						(!! eximd s (!! opsElim z1 (!! opsElim e1 (exp (iand (iand ,(pth 'anr 'anl 'anl) ,(new 2 'anl 'anr 'anl))
							(!! iald t (exp
								,(mps `(cgmk_lift ,tr) `(iand ,(pth (at 3 2) 'anr) ,(pth (at 3 2) 'anl 'anr))
									`(Lsyl cgmk_made (iand (iand ,(base (h 3)) ,(new 3 'anr))
										(iand (iand (iand ,(pth (at 3 3) 'anl) ,(new 3 'anl 'anl 'anr)) ,(pth (at 3 3) 'anr)) (Lsyl cgmk_jump1 ,(h 3))))))))))))))))))))))))
		))
