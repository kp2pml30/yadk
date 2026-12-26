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
		(prefix (only (frontend lisp compiler linux) F) frontend/lisp/compiler/linux:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/whole"))
		(import-unit F backend/baseline/proof/shapes:F)
		(import-unit F backend/baseline/proof/bodies:F)
		(import-unit F backend/baseline/proof/records:F)
		(import-unit F backend/baseline/proof/filed:F)
		(import-unit F frontend/lisp/compiler/linux:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))

		# --The input and the arena
		(def F blt_part ((J S T class)) class "pAdd (pMul (pAdd J u1) S) T")
		(def F blt_need ((N Z class) (dummy j k set)) wff
			(str #"E. j E. k (((pNat j /\ pNat k) /\ (pAdd (pMul u40 j) k = N /\ paLT k u40)) /\ "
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
		(def F blt_isStart ((F class) (dummy t set)) wff "E. t F = pr blc_op_start t")
		(def F blt_header () class "Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 u2)))))")
		(define start "(pr (blt_with f mz mz) R)")
		(def F blt_plan ((M A I N K Nb Rr En Y Dp Lo Ct R Q X J L V T class) (dummy f b x set)) wff
			(str #"(((blt_comes M (blr_apart A (pAdd A blf_stack) K) (blr_outside A K) (pAdd A blf_stack) (pAdd I N) Dp (pAdd A blf_stack) (pAdd I u40) R /\ "
				#"blz_shows Rr En (blz_is u1 Y R Q mz)) /\ (bly_labels L /\ bly_elf V J)) /\ "
				#"(blt_address L mz (pAdd u400000 blt_header) /\ (A. b ((pNat b /\ paLT b Nb) -> E. x blt_address L b x) /\ blr_says A Nb Lo))) /\ "
				"A. f (blt_isStart f -> blt_shows V L u400000 Rr En (blt_is u1 mz mz Y " start #" blt_header X mz J) /\ blt_sum Ct " start " T)"))
		(def F blr_begun ((P L M A I N K Nb Y Dp Ev Lo Co Cc Cb R Ls V Nx O class) (dummy f j b c o q g s d w u r set)) wff
			(str "E. f E. j E. b E. c E. o E. q E. g E. s E. d E. w E. u E. r ("
				#"(((blm_ready P L O A Nx /\ blr_rowed j A L) /\ ((blt_isStart f /\ blr_high O A K f mz mz) /\ blr_allowed O A K Dp f mz mz)) /\ "
				#"(blr_all j V V O A b c o K mz blt_header q mz s d w b u r mz Ls u400000 Nb mz /\ "
				"blr_body O A c K b (pAdd I N) Dp Ev Lo Co Cc Cb mz R " start #" Y mz q r)) /\ blm_same (blm_span A (pAdd A K)) M O)"))

		# --What is to be proved
		(def F blt_given ((P L M A I N K W Nx class)) wff
			#"(((yb_layout P L /\ blb_has P) /\ pNat Nx) /\ blt_room M A I N K) /\ (blv_records M I N (blv_lisp W) /\ (blv_validLisp W /\ lcc_wellMade W))")
		(define run "(sxd_from1 (cgr_w A mz))")
		(define args "(sxd_from1 (cgr_w A (cgr_w I (cgr_w N (cgr_w K mz)))))")
		(def F blt_compiles ((P L Rn M A I N K V Rt Bs Nx class) (b set) (dummy o set)) wff
			(str "A. o (blt_written M A K V o -> blp_ok P L Rn bln_compiled o " run " b Nx) -> blp_ok P L Rn bln_compile M " args " b (pAdd (pAdd (pMul Rt N) Bs) Nx)"))
		(define events "(ll_traces lp_table lp_operations W)")
		(def F blt_translates ((P L Rn M A I N K W Rt Bs Nx class) (b set) (dummy v set)) wff
			(str "E. v (refines (elf_regTraces v) (lm_linux " events #") /\ blt_compiles P L Rn M A I N K v Rt Bs Nx b)"))

		# --The parts give it
		(define given "blt_given P L M A I N K W Nx")
		(define plan "blt_plan M A I N K k Rr En Y Dp Lo Ct r q x j l v n")
		(define known (str given #" /\ " plan " -> "))
		(define begun "blr_begun P L M A I N K k Y Dp Ev Lo Co Cc Cb r l v Nx m")
		(define entered (str "blp_ok P L Rn bln_enter m " run " b (pAdd (pAdd n Kf) Nx)"))
		(theorem F blt_stepsLia ((Z K S X class)) #"(((pNat K /\ pNat S) /\ pNat Z) /\ ~ paLT Z (pAdd K S)) /\ pNat X -> ~ paLT (pAdd Z X) (pAdd K (pAdd S X))" (proof (by lia :cert ((0 1)))))
		(define (word x) `(xSetP (xSetP ,(num 0) ,(num 64)) ,x))
		(define (listed . xs) (foldr (λ (x p) `(ax_mp ,p (ax_mp ,(word x) sxd_consSet))) (num 0) xs))
		(define (add-public F name binders text proof)
			(put F 'decls (cons (list 'theorem name 'pub (assert-text "theorem" name binders text) (cons proof binders)) (get F 'decls '()))))
		(define F (add-public F 'blt_lispOf `((P L Rn M A I N K W Dp Ev Co Cc Cb Ct Y Kc Kf Rt Bs Nx class) (bound r q x j l v n k e m o set) (b set) (Rr En Lo (class k e))
				(hM "xSet M") (hA "xSet A") (hI "xSet I") (hN "xSet N") (hK "xSet K")
				(hin ,(str given " -> E. v E. r E. q E. x E. j E. l E. n E. k E. e " plan))
				(hopen ,(str known "A. m (" begun " -> " entered ") -> blp_ok P L Rn bln_compile M " args " b (pAdd Kc (pAdd (pAdd n Kf) Nx))"))
				(hloop ,(str known begun #" /\ A. o (blt_written M A K v o -> blp_ok P L Rn bln_compiled o " run " b Nx) -> " entered))
				(hsum ,(str known #"((pNat Kc /\ pNat (pAdd n Kf)) /\ pNat (pAdd (pMul Rt N) Bs)) /\ ~ paLT (pAdd (pMul Rt N) Bs) (pAdd Kc (pAdd n Kf))"))
				(helf ,(str known "refines (elf_regTraces v) (yb_traces (blt_bottom x))"))
				(hobjects ,(str known "refines (yb_traces (blt_bottom x)) (yo_traces (blt_objects q))"))
				(hlisp ,(str known "refines (yo_traces (blt_objects q)) (lm_linux " events ")")))
			(str given " -> blt_translates P L Rn M A I N K W Rt Bs Nx b")
			(let* ((use (λ (d h) `(Lsyl ,h ,(up d)))) (steps (use 1 'hsum)) (nx (on 'anl 'anl 'anl 'anl 'anr)))
				(named `(Lmpd hin (!! eximd v ,(elim '(r q x j l n k e)
					`(iand ,(mps 'refines_trans (use 0 'helf) (mps 'refines_trans (use 0 'hobjects) (use 0 'hlisp)))
						(exp (Lmpd
							(Lmpd (!! iald m (exp (Lmpd (iand anr ,(on 'anl 'anr)) ,(use 2 'hloop)))) ,(use 1 'hopen))
							(Lsyl (!! blp_lessOk i hM (ax_mp ,(listed 'hA 'hI 'hN 'hK) sxd_from1Set))
								(iand (sylc pAddNat ,(pth steps 'anl 'anr) ,nx) (Lsyl blt_stepsLia (iand ,steps ,nx))))))))))))))
		(theorem F pub blt_textOf ((P L Rn M A I N K W X Rt Bs Nx class) (bound v p set) (b set))
			(str #"(lm_text X p /\ refines " events #" (lm_limited lp_table lp_operations p)) /\ blt_translates P L Rn M A I N K W Rt Bs Nx b -> "
				#"E. v (E. p (lm_text X p /\ refines (elf_regTraces v) (lm_linux (lm_limited lp_table lp_operations p))) /\ blt_compiles P L Rn M A I N K v Rt Bs Nx b)")
			(named `(Lmpd anr (!! eximd v (exp (iand
				,(ex '(p) `(iand ,(on 'anl 'anl 'anl) (Lsyl lccOnLinux (iand (iand (La1i refines_id) ,(on 'anr 'anl)) (iand ,(on 'anl 'anl 'anr) (La1i lcc_mayStop))))))
				,(on 'anr 'anr)))))))
	))
