# The compiler as a whole, for a program of the Lisp's dialect: what is to be proved, and that it follows from what each part of the proof says
(define-library (backend baseline proof whole)
	(import (owl toplevel)
		(core file)
		(only (core form) assert-text)
		(backend object proof tac)
		(only (backend object proof simtac) mps elim)
		(prefix (only (backend baseline proof shapes) F) backend/baseline/proof/shapes:)
		(prefix (only (backend baseline proof bodies) F) backend/baseline/proof/bodies:)
		(prefix (only (backend baseline proof records) F) backend/baseline/proof/records:)
		(prefix (only (backend baseline proof filed) F) backend/baseline/proof/filed:)
		(prefix (only (backend baseline proof fits) F) backend/baseline/proof/fits:)
		(prefix (only (backend baseline proof known) F) backend/baseline/proof/known:)
		(prefix (only (backend object proof export lower) F) backend/object/proof/export/lower:)
		(prefix (only (frontend lisp compiler linux) F) frontend/lisp/compiler/linux:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/whole"))
		(import-unit F backend/baseline/proof/shapes:F)
		(import-unit F backend/baseline/proof/bodies:F)
		(import-unit F backend/baseline/proof/records:F)
		(import-unit F backend/baseline/proof/filed:F)
		(import-unit F backend/baseline/proof/fits:F)
		(import-unit F backend/baseline/proof/known:F)
		(import-unit F backend/object/proof/export/lower:F)
		(import-unit F frontend/lisp/compiler/linux:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))

		# --The input and the arena
		(def F blt_part ((J S T class)) class "pAdd (pMul (pAdd J u1) S) T")
		(def F blt_records ((N J class) (dummy k set)) wff #"E. k ((pNat J /\ pNat k) /\ (pAdd (pMul u40 J) k = N /\ paLT k u40))")
		(def F blt_need ((N Z class) (dummy j set)) wff
			(str #"E. j (blt_records N j /\ "
				"Z = pAdd (pAdd (pAdd (pAdd blc_size_arena (blt_part j u8 u8)) (blt_part j blc_branch_share blc_branch_slack)) "
				"(blt_part j blc_change_share_large blc_change_slack)) (blt_part j blc_out_share_large blc_out_slack))"))
		(def F blt_room ((M A I N K class) (dummy z set)) wff
			(str #"(((pNat I /\ pNat N) /\ ~ paLT u800000000000 (pAdd I N)) /\ blm_area M A K) /\ "
				#"(blm_far (blm_span A (pAdd A K)) (blm_span I (pAdd I N)) /\ E. z ((pNat z /\ blt_need N z) /\ ~ paLT K z))"))
		(def F blt_written ((M A K V O class) (dummy o set)) wff
			(str #"E. o (((pNat o /\ mem_raw_loadRel O (pAdd A blf_out) u8 o) /\ mem_raw_loadRel O (pAdd A blf_pos) u8 (pAdd o (x_len V))) /\ "
				#"bytes_slice O o (x_len V) = V) /\ blm_same (blm_span A (pAdd A K)) M O"))

		# --The programs that are shown
		(def F blt_bottom ((X class) (dummy z b k t set)) class #"{z | E. b E. k E. t (pr b (pr k t) e. X /\ z = pr b (pr (sxd_from1 (sxd_ty k)) (sxd_term t)))}")
		(def F blt_objects ((X class) (dummy z b k t set)) class #"{z | E. b E. k E. t (pr b (pr k t) e. X /\ z = pr b (pr (sxd_from1 (yod_ty k)) (yod_term t)))}")
		(def F blt_fitsObjects ((X class) (dummy b p i x h set)) wff
			(str #"E. b ((sx_isList sxt_OBlock b /\ E. p ol_program b = sx_Some p) /\ "
				#"A. i A. x (pr i x e. X <-> E. h (pr i h e. sxd_elems b /\ x = pr (sx_arg1 h) (sx_arg2 h))))"))

		# --What is chosen: the items with the blocks that they are, and the ELF with where all is in it
		(def F blt_isStart ((F class) (dummy t set)) wff "E. t F = pr blc_op_start t")
		(def F blt_header () class "Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))")
		(define (word f x) (str "mem_raw_loadRel O (pAdd A blf_" f ") u8 " x))
		(define (header f x) (str "mem_raw_loadRel M (pAdd I blf_header_" f ") u8 " x))
		(def F blr_cleared ((M O A I N K class) (dummy r h j x v w set)) wff
			(str "E. r E. h E. j (((" (header "rank" "r") #" /\ " (header "blocks" "h") #") /\ (blt_records N j /\ (blr_fixed O A /\ blr_headed O A r h (pAdd j u2)))) /\ "
				"(((" (word "block_count" "(pAdd h u1)") #" /\ (" (word "stage" "mz") #" /\ " (word "wide" "mz") #")) /\ (" (word "last_block" "mz") #" /\ " (word "scope" "mz") #")) /\ "
				"(" (word "blocks_seen" "mz") #" /\ (" (word "lambda" "mz") #" /\ " (word "lambda_end" "mz") #")))) /\ "
				#"(A. x A. v A. w (blr_isKnown x -> bla_words M (blr_knownName A x) v w -> bla_words O (blr_knownName A x) mz w) /\ blm_same (blm_span A (pAdd A K)) M O)"))
		(define (start f) (str "(pr (blt_with " f " mz mz) R)"))
		(def F blt_source ((M A I N K Nb Rr En Y Dp Ev Lo R Q class) (dummy o f set)) wff
			(str #"((blt_comes M (blr_apart A (pAdd A blf_stack) K) (blr_outside A K) (pAdd A blf_stack) (pAdd I N) Dp (pAdd A blf_stack) (pAdd I u40) R /\ "
				#"blz_shows Rr En (blz_is u1 Y R Q mz)) /\ (blt_fitsObjects Q /\ (blr_says A Nb Lo /\ (pNat Nb /\ ~ paLT (pAdd N u80) (pMul u40 Nb))))) /\ "
				#"A. o A. f (blr_cleared M o A I N K /\ blt_isStart f -> "
				#"(pr o Y e. Ev /\ pr o (pr mz " (start "f") #") e. Lo) /\ blr_mayBe o A K Dp f mz mz (pAdd A blf_stack))"))
		(def F blt_roomy ((N Co Cc Cb Js class) (dummy j z c q g s set)) wff
			(str #"A. j A. z A. c A. q A. g A. s ((blt_records N j /\ ((pNat q /\ pAdd (pAdd blc_head_size q) u10 = blt_part j blc_out_share_large blc_out_slack) /\ "
				#"((pNat g /\ (pNat s /\ paLT s blc_size_change)) /\ pAdd (pMul blc_size_change g) s = blt_part j blc_change_share_large blc_change_slack))) /\ "
				#"(pNat z /\ pAdd z (blt_part j blc_branch_share blc_branch_slack) = c) -> blr_rooms c z Co Cc Cb Js q g)"))
		(def F blt_layout ((N Nb Rr En Y Co Cc Cb Ct R X J L V T class) (dummy f b c x set)) wff
			(str #"(((bly_labels L /\ bly_elf V J) /\ (paLT J blc_most /\ blt_address L mz (pAdd u400000 blt_header))) /\ "
				#"(blt_fits X /\ (A. b ((pNat b /\ paLT b Nb) <-> E. c pr b c e. X) /\ A. b ((pNat b /\ paLT b Nb) -> E. x blt_address L b x)))) /\ "
				"A. f (blt_isStart f -> blt_shows V L u400000 Rr En (blt_is u1 mz mz Y " (start "f") #" blt_header X mz J) /\ "
				"(blt_sum Ct " (start "f") #" T /\ blt_roomy N Co Cc Cb " (start "f") "))"))
		(def F blr_begun ((P L M A I N K Nb Y Dp Ev Lo Co Cc Cb R Ls V Nx O class) (dummy f j b c o q g s d w u r k h x set)) wff
			(str "E. f E. j E. b E. c E. o E. q E. g E. s E. d E. w E. u E. r ("
				#"(((blm_ready P L O A Nx /\ blr_rowed j A L) /\ ((blt_isStart f /\ blr_high O A K f mz mz) /\ blr_allowed O A K Dp f mz mz)) /\ "
				#"(blr_all j V V O A b c o K mz blt_header q mz s d w b u r mz Ls u400000 Nb mz /\ "
				"blr_body O A c K b (pAdd I N) Dp Ev Lo Co Cc Cb mz R " (start "f") #" Y mz q r)) /\ (blm_same (blm_span A (pAdd A K)) M O /\ "
				"E. k E. h E. x ((" (header "rank" "k") #" /\ " (header "blocks" "h") #") /\ (blt_records N x /\ blr_headed j A k h (pAdd x u2)))))"))

		# --What is to be proved
		(def F blt_given ((P L M A I N K W Nx class)) wff
			#"(((yb_layout P L /\ blb_has P) /\ pNat Nx) /\ blt_room M A I N K) /\ (blv_records M I N (blv_lisp W) /\ (blv_validLisp W /\ lcc_wellMade W))")
		(def F blt_plan ((P L M A I N K W Nb Rr En Y Dp Ev Lo Co Cc Cb Ct R Q X J Ls V T Nx class)) wff
			#"blt_given P L M A I N K W Nx /\ (blt_source M A I N K Nb Rr En Y Dp Ev Lo R Q /\ blt_layout N Nb Rr En Y Co Cc Cb Ct R X J Ls V T)")
		(define run "(sxd_from1 (cgr_w A mz))")
		(define compile "blp_ok P L Rn bln_compile M (sxd_from1 (cgr_w A (cgr_w I (cgr_w N (cgr_w K mz))))) b ")
		(def F blt_done ((P L Rn M A K V Nx class) (b set) (dummy o set)) wff (str "A. o (blt_written M A K V o -> blp_ok P L Rn bln_compiled o " run " b Nx)"))
		(def F blt_compiles ((P L Rn M A I N K V Rt Bs Nx class) (b set)) wff (str "blt_done P L Rn M A K V Nx b -> " compile "(pAdd (pAdd (pMul Rt N) Bs) Nx)"))
		(define events "(ll_traces lp_table lp_operations W)")
		(def F blt_translates ((P L Rn M A I N K W Rt Bs Nx class) (b set) (dummy v set)) wff
			(str "E. v (refines (elf_regTraces v) (lm_linux " events #") /\ blt_compiles P L Rn M A I N K v Rt Bs Nx b)"))

		# --The parts of the run
		(define enters "blt_enters P L Rn M A I N K Nb Y Dp Ev Lo Co Cc Cb R Ls V T Kf Nx b")
		(def F blt_enters ((P L Rn M A I N K Nb Y Dp Ev Lo Co Cc Cb R Ls V T Kf Nx class) (b set) (dummy m set)) wff
			(str "A. m (blr_begun P L M A I N K Nb Y Dp Ev Lo Co Cc Cb R Ls V Nx m -> blp_ok P L Rn bln_enter m " run " b (pAdd (pAdd T Kf) Nx))"))
		(def F blt_compileRuns ((P L Rn M A I N K Nb Y Dp Ev Lo Co Cc Cb R Ls V T Kc Kf Nx class) (b set)) wff (str enters " -> " compile "(pAdd Kc (pAdd (pAdd T Kf) Nx))"))
		(def F blt_loopRuns ((P L Rn M A I N K Nb Y Dp Ev Lo Co Cc Cb R Ls V T Kf Nx class) (b set)) wff (str "blt_done P L Rn M A K V Nx b -> " enters))
		(def F blt_linear ((N T Kc Kf Rt Bs class)) wff #"((pNat Kc /\ pNat (pAdd T Kf)) /\ pNat (pAdd (pMul Rt N) Bs)) /\ ~ paLT (pAdd (pMul Rt N) Bs) (pAdd Kc (pAdd T Kf))")

		# --The parts give it
		(define given "blt_given P L M A I N K W Nx")
		(define source "blt_source M A I N K k Rr En Y Dp Ev Lo r q")
		(define plan "blt_plan P L M A I N K W k Rr En Y Dp Ev Lo Co Cc Cb Ct r q x j l v n Nx -> ")
		(define objects "(yo_traces (blt_objects q))")
		(define bottom "(yb_traces (blt_bottom x))")
		(theorem F blt_stepsLia ((Z K S X class)) #"(((pNat K /\ pNat S) /\ pNat Z) /\ ~ paLT Z (pAdd K S)) /\ pNat X -> ~ paLT (pAdd Z X) (pAdd K (pAdd S X))" (proof (by lia :cert ((0 1)))))
		(define (cell x) `(xSetP (xSetP ,(num 0) ,(num 64)) ,x))
		(define (listed . xs) (foldr (λ (x p) `(ax_mp ,p (ax_mp ,(cell x) sxd_consSet))) (num 0) xs))
		(define (add-public F name binders text proof)
			(put F 'decls (cons (list 'theorem name 'pub (assert-text "theorem" name binders text) (cons proof binders)) (get F 'decls '()))))
		(define F (add-public F 'blt_lispOf `((P L Rn M A I N K W Co Cc Cb Kc Kf Rt Bs Nx class) (bound r q x j l v n k e set) (b set) (Rr En Y Dp Ev Lo (class k e)) (Ct (class k e l v))
				(hM "xSet M") (hA "xSet A") (hI "xSet I") (hN "xSet N") (hK "xSet K")
				(hsource ,(str given " -> E. r E. q E. k E. e (" source #" /\ refines " objects " (lm_linux " events "))"))
				(hlayout ,(str given #" /\ " source " -> E. v E. x E. l E. j E. n (blt_layout N k Rr En Y Co Cc Cb Ct r x j l v n" #" /\ refines " bottom " " objects ")"))
				(hopen ,(str plan "blt_compileRuns P L Rn M A I N K k Y Dp Ev Lo Co Cc Cb r l v n Kc Kf Nx b"))
				(hloop ,(str plan "blt_loopRuns P L Rn M A I N K k Y Dp Ev Lo Co Cc Cb r l v n Kf Nx b"))
				(hsum ,(str plan "blt_linear N n Kc Kf Rt Bs"))
				(helf ,(str plan "refines (elf_regTraces v) " bottom)))
			(str given " -> blt_translates P L Rn M A I N K W Rt Bs Nx b")
			(let* ((at (λ (d . steps) (apply pth (cons (up d) steps)))) (planned (λ (d) `(iand ,(at d 'anl 'anl) (iand ,(at d 'anl 'anr 'anl) ,(at d 'anr 'anl)))))
					(use (λ (d h) `(Lsyl ,h ,(planned d)))) (steps (use 1 'hsum)) (nx (at 1 'anl 'anl 'anl 'anl 'anr)))
				(named `(Lmpd hsource ,(elim '(r q k e)
					`(Lmpd (Lsyl hlayout (iand anl ,(on 'anr 'anl))) (!! eximd v ,(elim '(x l j n)
						`(iand ,(mps 'refines_trans (use 0 'helf) (mps 'refines_trans (at 0 'anr 'anr) (at 0 'anl 'anr 'anr)))
							(exp (Lmpd
								(Lmpd (Lmpd anr ,(use 1 'hloop)) ,(use 1 'hopen))
								(Lsyl (!! blp_lessOk i hM (ax_mp ,(listed 'hA 'hI 'hN 'hK) sxd_from1Set))
									(iand (sylc pAddNat ,(pth steps 'anl 'anr) ,nx) (Lsyl blt_stepsLia (iand ,steps ,nx))))))))))))))))
		(theorem F pub blt_textOf ((P L Rn M A I N K W X Rt Bs Nx class) (bound v p set) (b set))
			(str #"(lm_text X p /\ refines " events #" (lm_limited lp_table lp_operations p)) /\ blt_translates P L Rn M A I N K W Rt Bs Nx b -> "
				#"E. v (E. p (lm_text X p /\ refines (elf_regTraces v) (lm_linux (lm_limited lp_table lp_operations p))) /\ blt_compiles P L Rn M A I N K v Rt Bs Nx b)")
			(named `(Lmpd anr (!! eximd v (exp (iand
				,(ex '(p) `(iand ,(on 'anl 'anl 'anl) (Lsyl lccOnLinux (iand (iand (La1i refines_id) ,(on 'anr 'anl)) (iand ,(on 'anl 'anl 'anr) (La1i lcc_mayStop))))))
				,(on 'anr 'anr)))))))
	))
