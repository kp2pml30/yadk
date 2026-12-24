# The code of a `ref_new` up to where the program is then, or to its `cg_full`
(define-library (backend collector proof picked)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof text) numeral)
		(only (backend object proof simtac) V nat mps congr elim)
		(only (backend collector proof walktac) bv64)
		(prefix (only (backend collector proof ways) F) backend/collector/proof/ways:)
		(prefix (only (backend collector proof newruns) F) backend/collector/proof/newruns:)
		(prefix (only (backend collector proof fullrun) F) backend/collector/proof/fullrun:)
		(prefix (only (backend collector proof ahead) F) backend/collector/proof/ahead:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/picked"))
		(import-unit F backend/collector/proof/ways:F)
		(import-unit F backend/collector/proof/newruns:F)
		(import-unit F backend/collector/proof/fullrun:F)
		(import-unit F backend/collector/proof/ahead:F)
		(define str string-append)
		(define (show t)
			(cond ((symbol? t) (symbol->string t)) ((null? (cdr t)) (symbol->string (car t)))
				(else (str "(" (symbol->string (car t)) (string-concatenate (map (λ (a) (str " " (show a))) (cdr t))) ")"))))
		(define (tb n) (cond ((= n 0) '(mz)) ((= n 1) '(u1)) ((= 1 (remainder n 2)) `(Tb1 ,(tb (quotient n 2)))) (else `(Tb0 ,(tb (quotient n 2))))))
		(define (sx n) (show (numeral n)))
		(define (n k) (show (tb k)))
		(def F local cgmk_madeWay ((P B Z D R M G K Q X Y V W class) (dummy m2 s z h2 set)) wff (str #"E. m2 E. s E. z E. h2 ((~ paLT Q W /\ (cgc_head X Y h2 /\ (pAdd z u8 = V /\ mem_raw_storeRel M z u8 h2 m2))) /\ "
			#"(pr B (pr mz s) e. yo_step P /\ cgn_to Z D R m2 G " (n 4085) " W " (n 4088) " V K s))"))
		(define F (congr-lemmas F '((cgn_sizes 6 #t) (cgn_on 7 #t))))

		(define full "(cg_full Y (ol_x s1) (ol_x s2) N c1 O d1)")
		(define rel "(cgm_rel R Y L)")
		(define state #"((cgmk_here X Y Z R D L N O c1 d1 w m n i g v p q o h k f r b u a c d x y j l /\ obl_env L v g t p q) /\ ((sx_isProgram Y /\ obl_inBody (sx_oNew s1 s2 N c1 O d1) K g) /\ ((r = natv s1 /\ b = natv s2) /\ (cgop_user (natv s1) /\ cgop_user (natv s2)))))")
		(define arrives "pr (yo_state h k f (yo_new r b u a c d)) (pr mz s) e. yo_step (yod_prog X)")
		(define small #"((paLT x u80000000 /\ paLT y u100000000) /\ ~ (x = mz /\ y = mz))")
		(define full-goes (str "cgn_on Z D (cgmk_ahead (yod_prog X) " rel ") m t (sxd_term " full ") (yo_state h k f (yo_new r b u a c d))"))
		(define made (str "(sxd_term (ol_made N " (sx 4085) " " (sx 4088) " c1))"))
		(define none (str "(sxd_term (ol_made N " (sx 1) " " (sx 4086) " c1))"))

		(define made-way (str "cgmk_madeWay (yod_prog X) (yo_state h k f (yo_new r b u a c d)) Z D " rel " m t " made " q x y v2 w2"))
		(theorem F cgmk_onwardE ((Z D R M G K B class) (bound s set) (hB #"xSet B")) #"cgn_on Z D R M G K B -> E. s (s = B /\ cgn_on Z D R M G K s)"
			`(!! xPut s hB (iand anr (mpbird ,(congr 'congr_cgn_on same same same same same same 'anr) anl))))
		(theorem F cgmk_behind ((S P R B class) (e t set) (bound s set)) #"t = B /\ obl_goes S (cgmk_ahead P R) e t -> E. s (pr B (pr mz s) e. yo_step P /\ obl_goes S R e s)"
			`(Lmpd (Lsyl (!! cgmk_aheadGoes s) anr) (!! eximd s (exp (iand (mpbid ,(congr 'congr_wcel `(sylc xPairEq anll ,same) same) anrl) anrr)))))

		# -- What the runs ask for, of STATE at P

		(define (here p) (pth p 'anl 'anl))
		(define (env p) (pth p 'anl 'anr))
		(define (y-ty p) (pth p 'anr 'anl 'anl))
		(define (in-body p) (pth p 'anr 'anl 'anr))
		(define (part p i) (let ((at-i (foldr (λ (_ p) (snd p)) `(Lsyl obl_formNew ,(pth (in-body p) 'anl 'anl)) (iota 0 1 i)))) (if (= i 5) at-i (fst at-i))))
		(define asked (λ (p . path) (apply pth (append (list (here p) 'anl 'anr 'anr 'anr) path))))
		(theorem F cgmk_partIs ((X Y Z R D L N O K class) (c1 d1 w m n i g v p q o h k f r b u a c d x y j l s1 s2 t set)) (str state " -> cgn_part Z D t p q")
			`(iand ,(pth (here 'Lid) 'anl 'anl 'anl 'anr 'anl 'anr) ,(pth (env 'Lid) 'anr)))
		(theorem F cgmk_countsAre ((X Y Z R D L N O K class) (c1 d1 w m n i g v p q o h k f r b u a c d x y j l s1 s2 t set)) (str state " -> cgn_counts t (ol_x s1) (ol_x s2) x y")
			(let* ((count (λ (i eq user at)
						(let ((ty (part 'Lid i)))
							(cons `(iand (Lsyl ol_xTy ,ty) (Lsyl cgop_lowered (iand ,ty ,user)))
								`(mpbird ,(congr 'congr_yb_at same `(Lsyl obl_xVal ,ty) same same)
									,(mps `(obl_wordUp ,(num 64) ,V ,nat) (env 'Lid) `(mpbid ,(congr 'congr_yb_at same eq same same) ,at)))))))
					(slots (count 0 (pth 'anr 'anr 'anl 'anl) (pth 'anr 'anr 'anr 'anl) (asked 'Lid 'anl 'anl 'anl)))
					(octets (count 1 (pth 'anr 'anr 'anl 'anr) (pth 'anr 'anr 'anr 'anr) (asked 'Lid 'anl 'anl 'anr))))
				(named `(iand (iand ,(car slots) ,(car octets)) (iand ,(cdr slots) ,(cdr octets))))))
		(theorem F cgmk_targetsAre ((X Y Z R D L N O K class) (c1 d1 w m n i g v p q o h k f r b u a c d x y j l s1 s2 t set)) (str state #" -> (cgn_target N c1 /\ cgn_target O d1) /\ sx_isBTerm " full)
			`(iand (iand (iand ,(part 'Lid 2) ,(part 'Lid 3)) (iand ,(part 'Lid 4) ,(part 'Lid 5)))
				,(mps 'cg_fullTy (y-ty 'Lid) `(Lsyl ol_xTy ,(part 'Lid 0)) `(Lsyl ol_xTy ,(part 'Lid 1)) (part 'Lid 2) (part 'Lid 3) (part 'Lid 4) (part 'Lid 5))))

		# -- The ways by the names that a run keeps

		(define low-env "obl_env L V (cgop_low G) u Y Q")
		(define at2 #"(yb_at u A1 (yb_bv u40) X1 /\ yb_at u A2 (yb_bv u40) X2)")
		(def F local cgmk_by1 ((L V G Y Q P D R M K C A2 X2 class) (dummy u set)) wff (str "A. u (" low-env #" /\ yb_at u A2 (yb_bv u40) X2 -> cgr_goes P D R M u K C)"))
		(def F local cgmk_by2 ((L V G Y Q P D R M K C A1 X1 A2 X2 class) (dummy u set)) wff (str "A. u (" low-env #" /\ " at2 " -> cgr_goes P D R M u K C)"))
		(theorem F cgmk_by1At ((L V G Y Q P D R M K C A2 X2 class) (bound u set)) (str "cgmk_by1 L V G Y Q P D R M K C A2 X2 -> " low-env #" /\ yb_at u A2 (yb_bv u40) X2 -> cgr_goes P D R M u K C") '(!! eal u))
		(theorem F cgmk_by2At ((L V G Y Q P D R M K C A1 X1 A2 X2 class) (bound u set)) (str "cgmk_by2 L V G Y Q P D R M K C A1 X1 A2 X2 -> " low-env #" /\ " at2 " -> cgr_goes P D R M u K C") '(!! eal u))
		(theorem F cgmk_failsAt ((L V G Y Q P D R M K C class) (bound u set)) (str "cgx_fails P D R M L V (cgop_low G) Y Q K C -> " low-env " -> cgr_goes P D R M u K C") '(!! eal u))
		# WAY with the facts GIVEN of the names that the run has besides
		(define (by-names way given)
			(let ((rest (if given '(Lsyl anl anlr) 'anlr)))
				(named `(!! iald t2 (exp (exp (Lmpd anr (Lmpd ,(let ((low `(Lsyl (!! cgop_envLow i1 v1) (iand (Lsyl anl anll) (iand anr ,rest))))) (if given `(iand ,low ,given) low))
					(Lsyl (!! ,way t2) (Lsyl anr anll))))))))))
		(theorem F cgmk_on ((L P D R M K C class) (v g t p q set))
			#"obl_env L v g t p q /\ cgx_fails P D R M L v (cgop_low g) p q K C -> cgn_on P D R M t K C" (by-names 'cgmk_failsAt #f))
		(theorem F cgmk_toBoth ((L P D R M K C A X B Y class) (v g t p q set))
			#"obl_env L v g t p q /\ cgmk_by2 L v g p q P D R M K C A X B Y -> cgn_to P D R M t A X B Y K C" (by-names 'cgmk_by2At (pth 'anlr 'anr)))
		(theorem F cgmk_toOne ((L P D R M K C A X B Y class) (v g t p q set))
			#"obl_env L v g t p q /\ cgmk_by1 L v g p q P D R M K C B Y -> cgn_to P D R M t A X B Y K C" (by-names 'cgmk_by1At (pth 'anlr 'anr 'anr)))

		# -- With counts that pass

		(theorem F cgmk_madeWayI ((P B Z D R M G K Q X Y V W class) (bound m2 s z h2 set))
			(str #"E. m2 E. s E. z E. h2 ((~ paLT Q W /\ (cgc_head X Y h2 /\ (pAdd z u8 = V /\ mem_raw_storeRel M z u8 h2 m2))) /\ (pr B (pr mz s) e. yo_step P /\ cgn_to Z D R m2 G " (n 4085) " W " (n 4088) " V K s)) -> cgmk_madeWay P B Z D R M G K Q X Y V W") 'Lid)
		(theorem F cgmk_madeWayE ((P B Z D R M G K Q X Y V W class) (bound m2 s z h2 set))
			(str #"cgmk_madeWay P B Z D R M G K Q X Y V W -> E. m2 E. s E. z E. h2 ((~ paLT Q W /\ (cgc_head X Y h2 /\ (pAdd z u8 = V /\ mem_raw_storeRel M z u8 h2 m2))) /\ (pr B (pr mz s) e. yo_step P /\ cgn_to Z D R m2 G " (n 4085) " W " (n 4088) " V K s))") 'Lid)
		(theorem F cgmk_roomOr ((X Y Z R D L N O K class) (c1 d1 w m n i g v p q o h k f r b u a c d x y j l s1 s2 t set) (bound v2 j2 w2 set))
			(str "(" state #" /\ (" small " -> " full-goes #")) /\ " small #" -> E. v2 E. j2 E. w2 (cgn_sizes v2 x y p j2 w2 /\ ((paLT q w2 /\ " full-goes #") \/ " made-way "))")
			# 1 the sizes, 2 that there is room, 3 the step, 4 and 5 the names of the place and of the counts
			(let* ((g (λ (d) (pth (up d) 'anl 'anl))) (size (λ (d . path) (apply pth (cons (at d 1) path)))))
				(named `(Lmpd
					(Lsyl (!! cgq_sizes v2 j2 w2 z1 h1) (iand (Lsyl anl (Lsyl cgq_bounds ,(pth (here (g 0)) 'anl 'anl 'anr 'anl))) (iand ,(asked (g 0) 'anl 'anr) anr)))
					(!! eximd v2 (!! eximd j2 (!! eximd w2 (!! opsElim z1 (!! opsElim h1 (exp (iand anrl (casesd
						(exp (orld (iand anr (Lmpd ,(pth (up 2) 'anr) ,(pth (up 2) 'anl 'anr)))))
						(exp (orrd (Lsyl (!! cgmk_madeWayI m2 s z h2) (Lmpd
							(Lsyl (!! cgmk_toMade m2 s t2) (iand ,(here (g 2)) (iand (iand (iand ,(size 2 'anl 'anr 'anl) ,(size 2 'anl 'anr 'anr 'anl)) ,(size 2 'anl 'anl 'anr))
								(iand (iand ,(size 2 'anr 'anl) anr) ,(size 2 'anr 'anr)))))
							(!! eximd m2 (!! eximd s (exp (!! xPut z ,V (!! xPut h2 ,V (iand
								(iand ,(at 5 2) (iand (mpbird ,(congr 'congr_cgc_head same same 'anr) ,(size 5 'anr 'anl))
									(iand (mEqTrd ,(congr 'congr_pAdd 'anlr same) ,(size 5 'anr 'anr 'anr))
										(mpbird ,(congr 'congr_mem_raw_storeRel same 'anlr same 'anr same) ,(pth (at 5 3) 'anl 'anr)))))
								(iand ,(pth (at 5 3) 'anl 'anl) (Lsyl cgmk_toBoth (iand ,(env (g 5)) ,(pth (at 5 3) 'anr))))))))))))))))))))))))))

		(define state-set (pS V V V (num 12) V V (pS V V) (pS V V)))
		(define goes "obl_goes (yb_step Z D) (cgm_rel R Y L) e s")
		(theorem F pub cgmk_picked ((X Y Z R D L N O K class) (c1 d1 w m n i g v p q o h k f r b u a c d x y j l s1 s2 t e set) (bound s set))
			(str "(" state #" /\ (" small " -> " full-goes #")) /\ e = yb_state m t (sxd_term (cg_ref_new Y K s1 s2 N c1 O d1)) -> E. s (" arrives #" /\ " goes ")")
			(let* ((g (λ (d) (pth (up d) 'anl 'anl))) (cond-of (λ (d) (pth (up d) 'anl))) (ybenv (λ (d) (pth (env (g d)) 'anl 'anl)))
					(is (λ (d code) `(iand ,(ybenv d) (mEqTrd ,(pth (up d) 'anr) ,(congr 'congr_yb_state same same `(Lsyl congr_sxd_term ,code))))))
					# by the fact COUNTS-SMALL at the depth D, whose way on is that of RUNS: (RUN HYP SIZES REST CODE)
					(onward (λ (d small full-run made-run)
						`(Lmpd (Lsyl (!! cgmk_roomOr v2 j2 w2) (iand ,(cond-of d) ,small)) ,(elim '(v2 j2 w2) `(Lmpd anrr (eord
							(exp (Lmpd (Lsyl (!! cgmk_onwardE t9 ,state-set) anrr) (!! opsElim t9 (exp (Lsyl (!! cgmk_behind s) (iand anrl ,(full-run (+ d 3) (pth (at (+ d 3) (+ d 1)) 'anl) (pth (at (+ d 3) (+ d 2)) 'anl) 'anrr)))))))
							(exp (Lmpd (Lsyl (!! cgmk_madeWayE m2 s z h2) anr) (!! opsElim m2 (!! eximd s (!! opsElim z (!! opsElim h2 (exp (iand ,(pth 'anr 'anr 'anl)
								,(made-run (+ d 3) (pth (at (+ d 3) (+ d 1)) 'anl) (pth 'anr 'anl) (pth 'anr 'anr 'anr))))))))))))))))
					(general (λ (d) `(iand (iand (Lsyl cgmk_partIs ,(g d)) (Lsyl cgmk_countsAre ,(g d))) (Lsyl cgmk_targetsAre ,(g d)))))
					(known (λ (d) `(iand (iand (Lsyl cgmk_partIs ,(g d)) (iand ,(pth (at d 1) 'anl 'anl 'anl 'anl) ,(pth (at d 1) 'anl 'anl 'anr 'anl))) (iand ,(pth `(Lsyl cgmk_targetsAre ,(g d)) 'anl 'anl) ,(pth `(Lsyl cgmk_targetsAre ,(g d)) 'anr)))))
					(value (λ (d) (list
						(mps `(cgq_knownSlots ,V) (in-body (g d)) (pth (at d 1) 'anl 'anl 'anl) `(mpbid ,(congr 'congr_yb_at same (pth (g d) 'anr 'anr 'anl 'anl) same same) ,(asked (g d) 'anl 'anl 'anl)))
						(mps `(cgq_knownOctets ,V) (in-body (g d)) (pth (at d 1) 'anl 'anl 'anr) `(mpbid ,(congr 'congr_yb_at same (pth (g d) 'anr 'anr 'anl 'anr) same same) ,(asked (g d) 'anl 'anl 'anr))))))
					(bits-of (λ (d) (let ((bit (λ (which) (mps `(obl_fitsAt ,V ,V) (pth (here (g d)) 'anl 'anl 'anl 'anr 'anr) (asked (g d) 'anl 'anl which))))) `(iand ,(bit 'anl) ,(bit 'anr)))))
					(sizes-by (λ (d p) `(mpbid ,(congr 'congr_cgn_sizes same (car (value d)) (cadr (value d)) same same same) ,p))))
				(named `(Lmpd
					(Lsyl (!! cgn_refNew i1 j1) (iand (iand ,(y-ty (g 0)) ,(pth (in-body (g 0)) 'anr 'anl)) (iand (iand ,(part (g 0) 0) ,(part (g 0) 1)) ,(pth `(Lsyl cgmk_targetsAre ,(g 0)) 'anl))))
					(eord
						,(elim '(i1 j1)
							(onward 1 `(mpbird (aneqd (aneqd ,(congr 'congr_paLT (car (value 1)) same) ,(congr 'congr_paLT (cadr (value 1)) same)) (noteqd (aneqd (Teqeqd ,(car (value 1)) ,same) (Teqeqd ,(cadr (value 1)) ,same))))
									,(mps 'cgn_sizedIs `(iand ,(pth (at 1 1) 'anl 'anl 'anl 'anl) ,(pth (at 1 1) 'anl 'anl 'anr 'anl)) (pth (at 1 1) 'anl 'anr)))
								(λ (d sizes way on) (mps `(cgn_knownFull ,V) (known d) `(iand ,(sizes-by d sizes) ,way) on (is d (pth (at d 1) 'anr))))
								(λ (d sizes way on) (mps `(cgn_knownMade ,V) (known d)
									`(iand (iand ,(sizes-by d sizes) ,(fst way)) (iand (mpbid ,(congr 'congr_cgc_head (car (value d)) (cadr (value d)) same) ,(pth way 'anr 'anl)) ,(pth way 'anr 'anr))) on (is d (pth (at d 1) 'anr))))))
						(exp (casesd
							# nothing
							(exp (Lmpd (Lsyl (!! cgmk_toNone s t2) (iand ,(here (g 2)) anr)) (!! eximd s (exp (iand anrl
								,(mps `(cgn_newNone ,V) (general 3) (at 3 2) `(Lsyl cgmk_toOne (iand ,(env (g 3)) anrr)) (is 3 (at 3 1))))))))
							(exp (casesd
								(exp ,(onward 3 '(iand anr anlr)
									(λ (d sizes way on) (mps `(cgn_newFull ,V) (general d) `(iand ,sizes ,way) on (is d (at d 1))))
									(λ (d sizes way on) (mps `(cgn_newMade ,V) (general d) `(iand (iand ,sizes ,(fst way)) ,(snd way)) on (is d (at d 1))))))
								# too many
								(exp (Lmpd (Lsyl (!! cgmk_toFail s t2) (iand ,(here (g 3)) anlr)) (!! eximd s (exp (iand anrl
									,(mps `(cgn_newFail ,V) (general 4) `(iand ,(bits-of 4) ,(at 4 3)) `(Lsyl cgmk_on (iand ,(env (g 4)) anrr)) (is 4 (at 4 1)))))))))))))))))
		))
