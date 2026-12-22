(define-library (backend amd64 step stepByte)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 step slots) F) backend/amd64/step/slots:)
		(prefix (only (backend amd64 step adv) F) backend/amd64/step/adv:)
		(prefix (only (backend amd64 step slotByte) F) backend/amd64/step/slotByte:)
		(only (model amd64 mem sem) bkM-add bkM-lt bkM-nat bkM-ne)
		(only (backend amd64 block bkLcong) bkLc-cong)
		(only (backend amd64 step stepK) bkLc-tab)
		(only (backend amd64 step auto) apart)
		(only (backend amd64 step slotByte) env-slot)
		(only (backend amd64 step stepOp) bkP3-phI bkP3-next bkP3-plus)
		(only (backend amd64 block dcell) sApp sElim sExps sH)
		(only (backend amd64 block stepMem) bkP2-ex bkP2-or))
	(export F)
	(begin
		(define F (unit "backend/amd64/step/stepByte"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/step/slots:F)
		(import-unit F backend/amd64/step/adv:F)
		(import-unit F backend/amd64/step/slotByte:F)
		# Byte loads and stores, helper prefix `p4cB_by`
		(theorem F p4cB_byJ ((L D M T Q class) (c0 r m set) (X Y class)) #"X = Y -> (p4c_phByte L D c0 X M T Q r m <-> p4c_phByte L D c0 Y M T Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (bkLc-cong bkLc-tab 'p4c_phByte 3))))
		(theorem F p4cB_byM ((L D J T Q class) (c0 r m set) (X Y class)) #"X = Y -> (p4c_phByte L D c0 J X T Q r m <-> p4c_phByte L D c0 J Y T Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (bkLc-cong bkLc-tab 'p4c_phByte 4))))
		(theorem F p4cB_byT ((L D J M Q class) (c0 r m set) (X Y class)) #"X = Y -> (p4c_phByte L D c0 J M X Q r m <-> p4c_phByte L D c0 J M Y Q r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13) (bkLc-cong bkLc-tab 'p4c_phByte 5))))
		(theorem F p4cB_byQ ((L D J M T class) (c0 r m set) (X Y class)) #"X = Y -> (p4c_phByte L D c0 J M T X r m <-> p4c_phByte L D c0 J M T Y r m)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14) (bkLc-cong bkLc-tab 'p4c_phByte 6))))
		(theorem F p4cB_byPhI ((L D class) (c0 r m j M T q set) (K class))
			#"K = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) /\ (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_phByte L D c0 j M T q r m -> p4c_ph L D c0 K r m"
			(mm1-proof (bkP3-phI 'p4cB_byJ 'p4cB_byM 'p4cB_byT 'p4cB_byQ (λ (p) (bkP2-or '(orr orr) p)))))
		(theorem F p4cB_byNext ((L D class) (c0 r m k j M T q set) (C C1 class))
			#"p4c_src L D -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = C -> pNat C -> pAdd C u1 = C1 -> paLT C1 (p4c_size L j M T) -> p4c_phByte L D c0 j M T C1 r m -> p4c_ph L D c0 (ms k) r m"
			(mm1-proof (bkP3-next 'p4cB_byPhI 'p4cB_byQ)))
		(theorem F p4cB_byPlus ((L D class) (c0 r m k j M T q set) (C N C1 class))
			#"p4c_src L D -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> word_below (bk_gl L j M) T -> q = C -> pNat C -> pNat N -> pAdd C N = C1 -> paLT C1 (p4c_size L j M T) -> paLT (pAdd k N) (p4c_total L) /\ (p4c_phByte L D c0 j M T C1 r m -> p4c_ph L D c0 (pAdd k N) r m)"
			(mm1-proof (bkP3-plus 'p4cB_byPhI 'p4cB_byQ)))
		# The machine is at slot `q` of a byte access at address `va` (argument `y`) to the heap declared at `i` (argument `x`)
		(def F local p4cB_node ((L J M T class) (f a k x y set) (dummy z set)) wff
			#"bk_node L J M T = ir_op f a k /\ (p4c_load f /\ a = ir_l2 x y) \/ E. z (bk_node L J M T = ir_eff f a k /\ (p4c_store f /\ a = ir_l3 x y z))")
		(def F local p4cB_by ((L D class) (c0 tr p r m t k j M T q f a k1 x y i g w s vm va set)) wff
			#"p4cB_env L D c0 tr p r m t k j M T q /\ p4cB_node L j M T f a k1 x y /\ p4c_here L D c0 j M T g w s m /\ (p4c_direct L D j M T x i /\ (ir_look g x vm /\ ir_look g y va))")
		(define by (λ (i) (sH 4 i)))
		(define env (λ (i) `(Lsyl ,(sH 8 i) ,(by 1))))
		(define direct `(Lsyl anl ,(by 4)))
		(define look-x `(Lsyl anrl ,(by 4)))
		(define look-y `(Lsyl anrr ,(by 4)))
		(define at (list `(Lsyl anl ,(env 1)) `(Lsyl anl ,(env 7)) `(Lsyl anr ,(env 7)) `(Lsyl anl ,(env 8))))
		# The arguments: the frame is not full, the address is a word
		(theorem F p4cB_byArg ((L D class) (c0 tr p r m t k j M T q f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> ~ paLT bk_fs (bk_en L j M T) /\ p4c_arg L j M T y (ir_tWord ir_w64)"
			(let ((at1 (map (λ (p) `(Lsyl ,p anl)) at)) (at2 (map (λ (p) `(Lsyl ,p (Lsyl anl anl))) at)))
				(with-dummies (aux1) `(iand ,(apply sApp `(p4cS_fenDir ,@at ,direct))
					(Lmpd ,(by 2)
						(eord
							(exp ,(sApp 'p4cS_fargLoad `(Lsyl anr ,(apply sApp `(p4cS_fokN ,@at1 (Lsyl anl anr) (Lsyl orr (Lsyl orr (Lsyl anrl anr)))))) '(Lsyl anrl anr) '(Lsyl anrr anr)))
							,(sElim '(z)
								`(Lsyl anl ,(sApp 'p4cS_fargStore (apply sApp `(p4cS_fstOk ,@at1 (Lsyl anl anr) (Lsyl anrl anr))) '(Lsyl anrr anr))))))))))
		(theorem F p4cB_byVal ((L D class) (c0 tr p r m t k j M T q f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> x_word va"
			`(Lsyl (iand (Lsyl indNatCv anl) anr) ,(sApp 'p4cS_fwordArg (by 3) '(Lsyl anr p4cB_byArg) look-y)))
		# The length of a heap is below `2^63`, and so is the bound on an address
		(theorem F p4cB_byLen ((L D class) (c0 tr p r m t k j M T q f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> x_word (p4_hlen D i) /\ paLT (p4_hlen D i) bk_half64"
			(let*
				((ok (env 1)) (wb `(Lsyl anl ,direct)) (wl `(sylc p4cH_lenWord ,ok ,wb)) (nl `(Lsyl anl ,wl)) (na '(La1i p4cH_haNat)))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14) `(iand ,wl
					,(sApp 'bkL_leLt nl
						`(mpbird (oreqd (Lsyl ordLtCongR (Daddcom ,na ,nl)) (Lsyl Teqeq2 (Daddcom ,na ,nl))) (sylc bkL_addLe ,nl ,na))
						(sApp 'ordTrans `(sylc pAddNat ,na ,nl) `(sylc p4cH_end ,ok ,wb) `(La1i ,(bkM-lt 2147483648 9223372036854775808))))))))
		(theorem F p4cB_byLim ((L D class) (c0 tr p r m t k j M T q f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> x_word (p4c_lim f (p4_hlen D i)) /\ paLT (p4c_lim f (p4_hlen D i)) bk_half64"
			(let* ((nz '(Lsyl anl (Lsyl anl p4cB_byLen))) (lt '(Lsyl anr p4cB_byLen)) (le `(Lsyl p4cH_limLe ,nz)))
				`(iand (Lsyl p4cH_limWord (Lsyl anl p4cB_byLen))
					(Lmpd (Lsyl anr ,le)
						(eord (exp (bkS_Tsyl3 ordTrans (Lsyl (Lsyl anl ,le) anl) anr (Lsyl ,lt anl)))
							(exp (mpbird (Lsyl word_ltCongL anr) (Lsyl ,lt anl))))))))
		(theorem F p4cB_bySize ((L J M T class) (f a k x y set)) #"p4cB_node L J M T f a k x y -> p4c_size L J M T = Tb0 (Tb1 u4)"
			'(eori (sylc p4c_sizeLoad anl anrl) (!! eex z (sylc p4c_sizeStore anl anrl))))
		(theorem F p4cB_byIns ((L D E class) (c0 tr p r m t k j M T q f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> p4c_gcode (p4c_xa L (bk_en L j M T) x) (p4c_xa L (bk_en L j M T) y) (p4c_lim f (p4_hlen D i)) q E -> p4c_ins L D j M T q E"
			(let ((one (λ (th) (sApp th '(Lsyl anl anr) '(Lsyl anrl anr) '(Lsyl anrr anr) `(Lsyl ,direct (Lsyl anl anl)) '(Lsyl orl (Lsyl orl (Lsyl anr anl)))))))
				`(exp (Lsyl orr (Lmpd (Lsyl ,(by 2) anl) (eord (exp ,(one 'p4cI_insLoad)) ,(sElim '(z) (one 'p4cI_insStore))))))))
		# The state of phase `Q` with the bank `R`
		(def F local p4cB_st ((L D class) (f a x y i g w va set) (Q R class) (dummy z u set)) wff
			#"p4c_gst va (p4c_lim f (p4_hlen D i)) (p4c_ha L D i) Q (x_reg R x_rcx) (x_reg R x_rax) (x_reg R x_rdx) \/ (Q = Tb1 u8 /\ (paLT va (p4c_lim f (p4_hlen D i)) /\ (p4c_loaded (bk_prog L) f va (x_reg R x_rax) w \/ ((x_reg R x_rdx = p4c_ha L D i /\ x_reg R x_rcx = va) /\ E. z E. u ((a = ir_l3 x y z /\ ir_look g z u) /\ x_reg R x_rax = u)))))")
		(theorem F p4cB_byMk ((L D Q class) (c0 tr p r m t k j M T q r2 set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> p4cB_st L D f a x y i g w va Q r2 -> p4c_phByte L D c0 j M T Q r2 m"
			(with-dummies (aux1 aux2) `(exp
				,(foldr (λ (v p) `(Lsyl (!! iex ,v) ,p)) `(iand (iand (Lsyl ,(by 2) anl) (Lsyl ,(by 3) anl)) (iand (Lsyl ,(by 4) anl) anr)) '(f a k1 x y i g w s vm va)))))
		# From phase `C` on to the next slot, or past 2 slots
		(theorem F p4cB_byTo ((L D C C1 class) (c0 tr p r m t k j M T q r2 set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> q = C -> pNat C -> pAdd C u1 = C1 -> paLT C1 (Tb0 (Tb1 u4)) -> p4cB_st L D f a x y i g w va C1 r2 -> p4c_ph L D c0 (ms k) r2 m"
			(let ((h (λ (p) `(Lsyl ,p ,(sH 6 1)))))
				(sExps 6
					(sApp 'p4cB_byNext (h `(Lsyl anl ,(env 1))) (h (env 6)) (h (env 7)) (h `(Lsyl anl ,(env 8))) (sH 6 2) (sH 6 3) (sH 6 4)
						`(mpbird (Lsyl ordLtCongR (Lsyl p4cB_bySize ,(h (by 2)))) ,(sH 6 5)) `(sylc p4cB_byMk ,(sH 6 1) ,(sH 6 6))))))
		(theorem F p4cB_byJump ((L D C C1 class) (c0 tr p r m t k j M T q r2 set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> q = C -> pNat C -> pAdd C (Tb1 u1) = C1 -> paLT C1 (Tb0 (Tb1 u4)) -> paLT (pAdd k (Tb1 u1)) (p4c_total L) /\ (p4cB_st L D f a x y i g w va C1 r2 -> p4c_ph L D c0 (pAdd k (Tb1 u1)) r2 m)"
			(let ((h (λ (p) `(Lsyl ,p ,(sH 5 1)))))
				(sExps 5
					`(Lmpd ,(sApp 'p4cB_byPlus (h `(Lsyl anl ,(env 1))) (h (env 6)) (h (env 7)) (h `(Lsyl anl ,(env 8))) (sH 5 2) (sH 5 3) `(La1i ,(bkM-nat 3)) (sH 5 4)
								`(mpbird (Lsyl ordLtCongR (Lsyl p4cB_bySize ,(h (by 2)))) ,(sH 5 5)))
						(exp (iand (Lsyl anl anr) (exp (Lmpd (sylc p4cB_byMk (Lsyl ,(sH 5 1) (Lsyl anl anl)) anr) (Lsyl anrr anl)))))))))
		# Places of the alternatives: the first `n - 1 - i` left, then right
		(define (pick n i)
			(append (map (λ (x) 'orl) (iota 0 1 (- n (+ i 1)))) (if (= i 0) '() '(orr))))
		(define (guarded? i) (or (and (> i 4) (< i 9)) (> i 13)))
		# Hypothesis 2 is `q = i` with the state if any, behind the bound on the address in the phases that keep one
		(define (bare? i) (memq i '(0 3 5 12 14)))
		(define (q= i)
			(let ((h (if (guarded? i) '(Lsyl anr anr) 'anr))) (if (bare? i) h `(Lsyl anl ,h))))
		(define (state i) (if (guarded? i) '(Lsyl anr (Lsyl anr anr)) '(Lsyl anr anr)))
		(define (ins i)
			(sApp 'p4cB_byIns 'anl
				(bkP2-or (cond ((< i 5) (append '(orl orl) (pick 5 i))) ((< i 11) (append '(orl orr) (pick 6 (- i 5)))) (else (cons 'orr (pick 5 (- i 11)))))
					`(iand ,(q= i) (La1i mEqId)))))
		# The state of phase `i`: `low` is the bound, `st` the registers
		(define (gst i low st)
			(let ((p (if st `(iand (La1i mEqId) ,st) '(La1i mEqId))))
				(cond
					((< i 5) (bkP2-or (append '(orl orl orl) (pick 5 i)) p))
					((< i 9) (bkP2-or (append '(orl orl orr) (pick 6 0)) `(iand ,low ,(bkP2-or (pick 4 (- i 5)) p))))
					((< i 14) (bkP2-or (append '(orl orl orr) (pick 6 (- i 8))) p))
					(else `(Lsyl orl (Lsyl orr (iand ,low ,(bkP2-or (pick 3 (- i 14)) p))))))))
		(define (next i up st)
			(sApp 'p4cB_byTo (up 'anl) (up (q= i)) `(La1i ,(bkM-nat i)) `(La1i ,(bkM-add i 1)) `(La1i ,(bkM-lt (+ i 1) 18)) st))
		(define (e i) `(Lsyl ,(env i) anl))
		(define (up2 p) `(anwll ,p))
		(define (up1 p) `(anwl ,p))
		(define low-rcx `(La1i (iani ,(bkM-nat 1) ,(bkM-lt 1 8))))
		(define (reg n) `(La1i ,(bkM-nat n)))
		(define (reg< n) `(La1i ,(bkM-lt n 16)))
		# A load, a constant and a difference keep the registers other than `j`
		(define (keep n j) (sApp 'bkK_movO (reg n) 'anr `(La1i ,(bkM-ne n j))))
		(define (keep-ar n ar) (sApp 'bkP3_arO (reg n) ar `(La1i ,(bkM-ne n 1)) `(La1i ,(bkM-ne n 16))))
		# The address in rcx
		(define (load-y i low st)
			(let ((xa (sApp 'p4cK_xaLt (e 1) '(Lsyl anr (Lsyl p4cB_byArg anl)) '(Lsyl anl (Lsyl p4cB_byArg anl)))))
				(env-slot 'p4cK_ld e (ins i) low-rcx `(Lsyl anl ,xa) `(Lsyl anr ,xa)
					`(!! iald r2
						(!! iald y1
							(exp
								(exp
									,(next i up2
											(gst (+ i 1) (and low (up2 low))
												(st
													`(mEqTrd (Lsyl anl anr)
														,(sApp 'p4cK_argW (up2 `(Lsyl ,(by 3) anl)) (up2 '(Lsyl anr (Lsyl p4cB_byArg anl))) (up2 `(Lsyl ,look-y anl)) 'anlr))))))))))))
		(define low '(Lsyl anl anr))
		(theorem F p4cB_by0 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> q = mz -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4) (sExps 2 (load-y 0 #f (λ (v) v)))))
		(theorem F p4cB_by5 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> paLT va bk_half64 /\ q = Tb1 u2 -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4) (sExps 2 (load-y 5 low (λ (v) v)))))
		(theorem F p4cB_by15 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> paLT va (p4c_lim f (p4_hlen D i)) /\ (q = Tb1 (Tb1 (Tb1 u1)) /\ x_reg r x_rdx = p4c_ha L D i) -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4) (sExps 2 (load-y 15 low (λ (v) `(iand (mEqTrd ,(keep 2 1) ,(up2 (state 15))) ,v))))))
		# The top bit of the address, and the way out to address 0
		(theorem F p4cB_quotQ ((X T Xc Yc class)) #"Xc = Yc -> (bk_quot63 X Xc T <-> bk_quot63 X Yc T)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'bk_quot63 1))))
		(define (shift i st)
			(env-slot 'p4cK_shr e (ins i) `(La1i ,(bkM-nat 63)) `(La1i ,(bkM-lt 63 64))
				`(!! iald r2 (!! iald q2 (!! iald t2 (exp ,(next i up1 (gst (+ i 1) (and (guarded? (+ i 1)) (up1 low)) (st '(Lsyl anll (Lsyl anrr anr)))))))))))
		(theorem F p4cB_by1 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> q = u1 /\ x_reg r x_rcx = va -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3)
				(sExps 2
					(shift 1 (λ (dst) `(Lsyl (!! iex t2) (mpbird (Lsyl p4cB_quotQ ,dst) (bkU_shiftQ (Lsyl anl anr) (mEqTrd (opsSym ,(up1 (state 1))) (Lsyl anrl anr))))))))))
		(theorem F p4cB_lowA ((X C class) (bound t set)) #"E. t bk_quot63 X C t -> x_word X -> C = mz -> paLT X bk_half64"
			(list '!! 'eex 't (sExps 3 `(mpbird (bkU_topIff (bkU_qTop ,(sH 3 2) ,(sH 3 1))) ,(sH 3 3)))))
		(define (jrcxz i yes no)
			(let ((jump (sApp 'p4cB_byJump 'anl (q= i) `(La1i ,(bkM-nat i)) `(La1i ,(bkM-add i 3)) `(La1i ,(bkM-lt (+ i 3) 18)))))
				(env-slot 'p4cK_jrcxz e (ins i) `(Lsyl anl ,jump) `(exp (Lmpd ,yes ,(up1 `(Lsyl anr ,jump)))) `(exp ,(next i up1 no)))))
		(theorem F p4cB_by2 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va t0 set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> q = u2 /\ E. t0 bk_quot63 va (x_reg r x_rcx) t0 -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				(sExps 2
					(jrcxz 2
						(gst 5 (sApp 'p4cB_lowA (up1 (state 2)) '(Lsyl p4cB_byVal (Lsyl anl anl)) 'anr) #f)
						(gst 3 #f #f)))))
		(define (zero i) (env-slot 'p4cK_movI e (ins i) (reg 1) (reg< 1) '(La1i (iani pZeroNat word_m64Positive)) `(!! iald r2 (exp ,(next i up1 (gst (+ i 1) #f '(Lsyl anl anr)))))))
		(theorem F p4cB_by3 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> q = Tb1 u1 -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4) (sExps 2 (zero 3))))
		(theorem F p4cB_by12 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> q = Tb0 (Tb0 (Tb1 u1)) -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4) (sExps 2 (zero 12))))
		(theorem F p4cB_by4 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> q = u4 /\ x_reg r x_rcx = mz -> p4c_next L D c0 tr t"
			(with-dummies () (sExps 2 (env-slot 'p4cK_jmpDead e (ins 4) (state 4)))))
		(theorem F p4cB_by13 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> q = Tb1 (Tb0 (Tb1 u1)) /\ x_reg r x_rcx = mz -> p4c_next L D c0 tr t"
			(with-dummies () (sExps 2 (env-slot 'p4cK_jmpDead e (ins 13) (state 13)))))
		# The comparison: below `2^63` the top bit of address minus length is its result `c`, and rcx = `1 - c`
		(theorem F p4cB_lt ((A Z D Q T class))
			#"x_word A -> x_word Z -> paLT A bk_half64 -> paLT Z bk_half64 -> bk_ltDiff A Z D -> bk_quot63 D Q T -> bk_ltResult A Z Q"
			(sExps 6 `(Lmpd (ibid (exp (Lsyl ,(sH 6 4) anl)) (exp (Lsyl ,(sH 6 3) anl))) (bkU_hiDiff ,(sH 6 1) ,(sH 6 2) ,(sH 6 5) ,(sH 6 6)))))
		(theorem F p4cB_ltNot ((A Z X C N class))
			#"bk_ltResult A Z C -> X = u1 -> a64_wrap (pAdd X N) = a64_wrap C -> N = mz -> paLT A Z"
			(let ((id (λ (n) `(ax_mp ,(bkM-lt n 18446744073709551616) (ax_mp ,(bkM-nat n) bkM_wrapId)))) (up (λ (k) `(Lsyl ,(sH 4 k) anl))))
				(sExps 4
					`(Lmpd ,(sH 4 1)
						(eord (exp (Lsyl anl anr))
							(exp
								(sylc absurd (La1i ,(bkM-ne 1 0))
									(mEqTrd (opsSym (La1i ,(id 1)))
										(mEqTrd (Lsyl bkM_wrapCong (opsSym (mEqTrd (Lsyl Taddeq1 ,(up 2)) (mEqTrd (Lsyl Taddeq2 ,(up 4)) (La1i ,(bkM-add 1 0))))))
											(mEqTrd ,(up 3) (mEqTrd (Lsyl bkM_wrapCong (Lsyl anr anr)) (La1i ,(id 0)))))))))))))
		(theorem F p4cB_ltC ((A Z Xc Yc class)) #"Xc = Yc -> (bk_ltResult A Z Xc <-> bk_ltResult A Z Yc)"
			(mm1-proof (bkLc-cong bkLc-tab 'bk_ltResult 2)))
		(define (const i word st)
			(env-slot 'p4cK_movI e (ins i) (reg 0) (reg< 0) word `(!! iald r2 (exp ,(next i up1 (gst (+ i 1) (up1 low) (st '(Lsyl anl anr))))))))
		(define (sub i st)
			(env-slot 'p4cP3_slSub e (ins i) (reg 0) (reg< 0) (reg 1) (reg< 1) `(!! iald r2 (exp ,(next i up1 (gst (+ i 1) (up1 low) st))))))
		(theorem F p4cB_by6 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> paLT va bk_half64 /\ (q = Tb0 (Tb1 u1) /\ x_reg r x_rcx = va) -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4)
				(sExps 2 (const 6 '(Lsyl anl (Lsyl p4cB_byLim anl)) (λ (v) `(iand (mEqTrd ,(keep 1 0) ,(up1 (state 6))) ,v))))))
		(theorem F p4cB_by7 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> paLT va bk_half64 /\ (q = Tb1 (Tb1 u1) /\ (x_reg r x_rcx = va /\ x_reg r x_rax = p4c_lim f (p4_hlen D i))) -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3)
				(sExps 2
					(sub 7
						`(iand (Lsyl anrl anr)
							(mEqTrd (Lsyl bkM_wrapCong (Lsyl Taddeq1 (opsSym (Lsyl anr ,(up1 (state 7)))))) (mEqTrd (Lsyl anrr anr) (Lsyl bkM_wrapCong (Lsyl anl ,(up1 (state 7)))))))))))
		(theorem F p4cB_by8 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> paLT va bk_half64 /\ (q = u8 /\ bk_ltDiff va (p4c_lim f (p4_hlen D i)) (x_reg r x_rcx)) -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4)
				(sExps 2
					(shift 8
						(λ (dst)
							`(mpbird (Lsyl p4cB_ltC ,dst)
								,(sApp 'p4cB_lt '(Lsyl p4cB_byVal (Lsyl anl anl)) '(Lsyl anl (Lsyl p4cB_byLim (Lsyl anl anl))) (up1 low) '(Lsyl anr (Lsyl p4cB_byLim (Lsyl anl anl)))
									(up1 (state 8)) '(bkU_shiftQ (Lsyl anl anr) (Lsyl anrl anr)))))))))
		(theorem F p4cB_by9 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> q = Tb1 u4 /\ bk_ltResult va (p4c_lim f (p4_hlen D i)) (x_reg r x_rcx) -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4)
				(sExps 2 (const 9 `(La1i (iani tu1 ,(bkM-lt 1 18446744073709551616))) (λ (v) `(iand (mpbird (Lsyl p4cB_ltC ,(keep 1 0)) ,(up1 (state 9))) ,v))))))
		(theorem F p4cB_by10 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> q = Tb0 (Tb1 u2) /\ (bk_ltResult va (p4c_lim f (p4_hlen D i)) (x_reg r x_rcx) /\ x_reg r x_rax = u1) -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3)
				(sExps 2 (sub 10 (sApp 'p4cB_ltNot `(Lsyl anl ,(up1 (state 10))) `(Lsyl anr ,(up1 (state 10))) '(Lsyl anrr anr))))))
		(theorem F p4cB_by11 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> q = Tb1 (Tb1 u2) /\ (x_reg r x_rcx = mz -> paLT va (p4c_lim f (p4_hlen D i))) -> p4c_next L D c0 tr t"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7)
				(sExps 2 (jrcxz 11 (gst 14 `(Lmpd anr ,(up1 (state 11))) #f) (gst 12 #f #f)))))
		# The base of the heap: the cell of the handle holds the address of the heap declared at it
		(theorem F p4cB_byBase ((L D class) (c0 tr p r m t k j M T q f a k1 x y i g w s vm va y1 set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> a64_rd m (p4c_xa L (bk_en L j M T) x) y1 -> y1 = p4c_ha L D i"
			(let*
				((b (λ (p) `(Lsyl ,p (Lsyl anl anl)))) (src (b `(Lsyl anl ,(env 1)))) (wb (b `(Lsyl anl ,direct))) (hp `(Lsyl p4cL_srcHeaps ,src))
					(same `(Lsyl (bi2i mSetEq) (sylc ir_lookFun (Lsyl anl anr) ,(b look-x)))))
				(with-dummies (aux1 aux2 aux3 aux4)
					(sExps 2
						`(Lmpd (bkS_Tsyl3 p4cP2_argE ,(up1 (by 3)) ,(up1 `(Lsyl p4cS_dirArg ,direct)) anr)
							,(sElim '(v)
								`(mEqTrd (Lsyl anr anr)
									(mEqTrd (La1i (p4cS_encMem ir_catS2))
										(Lsyl p4cL_haCong
											,(sApp 'p4cH_hix hp wb `(mEqTrd (sylc p4cH_handle ,hp ,wb) (opsSym (mEqTrd ,same ,(sApp 'p4cS_dirVal src (b (by 3)) (b direct) (b look-x)))))))))))))))
		(theorem F p4cB_by14 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> paLT va (p4c_lim f (p4_hlen D i)) /\ q = Tb0 (Tb1 (Tb1 u1)) -> p4c_next L D c0 tr t"
			(let ((xa (sApp 'p4cK_xaLt (e 1) `(Lsyl p4cS_dirArg (Lsyl ,direct anl)) '(Lsyl anl (Lsyl p4cB_byArg anl)))))
				(with-dummies (aux1 aux2 aux3 aux4)
					(sExps 2
						(env-slot 'p4cK_ld e (ins 14) `(La1i (iani ,(bkM-nat 2) ,(bkM-lt 2 8))) `(Lsyl anl ,xa) `(Lsyl anr ,xa)
							`(!! iald r2 (!! iald y1 (exp (exp ,(next 14 up2 (gst 15 (up2 low) '(mEqTrd (Lsyl anl anr) (sylc p4cB_byBase (anwll anl) anlr)))))))))))))
		# The access
		(theorem F p4cB_wr8C ((M V W A B class)) #"A = B -> (p4_wr8 M A V W <-> p4_wr8 M B V W)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8) (bkLc-cong bkLc-tab 'p4_wr8 1))))
		(theorem F p4cB_wr8V ((M A W V X class)) #"V = X -> (p4_wr8 M A V W <-> p4_wr8 M A X W)"
			(mm1-proof (mm1-with-dummies (aux1) (bkLc-cong bkLc-tab 'p4_wr8 2))))
		(theorem F p4cB_encSt ((L D X class) (f set)) #"p4c_enc L D (p4c_stTy f) X = X"
			'(cases (mEqTrd (Lsyl p4cS_fencCong wr_iteT) (La1i (p4cS_encWord ir_catS2)))
				(mEqTrd (Lsyl p4cS_fencCong wr_iteF) (La1i (p4cS_encWord ir_catS1)))))
		(theorem F p4cB_byIdx ((L D class) (c0 tr p r m t k j M T q f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> paLT va (p4c_lim f (p4_hlen D i)) -> x_reg r x_rdx = p4c_ha L D i /\ x_reg r x_rcx = va -> p4_idx r = pAdd (p4c_ha L D i) va"
			(let*
				((b (λ (p) `(Lsyl ,p (Lsyl anl anl)))) (ok (b (env 1))) (wb (b `(Lsyl anl ,direct))) (na '(La1i p4cH_haNat)) (nv (b '(Lsyl anl p4cB_byVal)))
					(nl (b '(Lsyl anl (Lsyl anl p4cB_byLen)))) (ns `(sylc pAddNat ,na ,nv)))
				(with-dummies (aux1 aux2) (sExps 3
					`(mEqTrd (Lsyl bkM_wrapCong (mEqTrd (Lsyl Taddeq1 (Lsyl anl anr)) (Lsyl Taddeq2 (Lsyl anr anr))))
						(sylc bkM_wrapId ,ns
							,(sApp 'ordTrans ns (sApp 'wrW_ltAddL nv na (sApp 'p4cH_limLt nl nv '(Lsyl anr anl)))
								(sApp 'ordTrans `(sylc pAddNat ,na ,nl) `(sylc p4cH_end ,ok ,wb) `(La1i ,(bkM-lt 2147483648 18446744073709551616))))))))))
		(define (up3 p) `(Lsyl ,p (Lsyl anl (Lsyl anl anl))))
		(define (up4 p) (up1 (up3 p)))
		(define (last up st) (sApp 'p4cB_byTo (up 'anl) (up (q= 16)) `(La1i ,(bkM-nat 16)) `(La1i ,(bkM-add 16 1)) `(La1i ,(bkM-lt 17 18)) `(Lsyl orr (iand (La1i mEqId) (iand ,(up low) ,st)))))
		(define (e1 i) (up1 (e i)))
		(define node '(Lsyl anl anr))
		(define f= '(Lsyl anrl anr))
		(define a= '(Lsyl anrr anr))
		(define (stargs up) `(Lsyl anr ,(sApp 'p4cS_fargStore (apply sApp `(p4cS_fstOk ,@(map (λ (p) (up `(Lsyl ,p anl))) at) ,node ,f=)) a=)))
		(theorem F p4cB_by16 ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> paLT va (p4c_lim f (p4_hlen D i)) /\ (q = u10 /\ (x_reg r x_rdx = p4c_ha L D i /\ x_reg r x_rcx = va)) -> p4c_next L D c0 tr t"
			(let*
				((nv '(Lsyl anl (Lsyl p4cB_byVal anl)))
					(slot (λ (th up op) `(Lsyl orr ,(sApp th (up node) (up f=) (up a=) (up (up1 `(Lsyl ,direct anl))) `(Lsyl orl (Lsyl orr (iand ,(up (up1 (q= 16))) ,op)))))))
					(idx (sApp 'p4cB_byIdx 'anl low (state 16))) (xa (sApp 'p4cK_xaLt (e1 1) (stargs up1) (up1 '(Lsyl anl (Lsyl p4cB_byArg anl)))))
					(mems `(Lsyl anr (Lsyl anr (Lsyl anr (Lsyl ,(by 3) anl))))) (wb `(Lsyl anl (Lsyl ,direct anl)))
					(narrow '(Lsyl wr_iteF (Lsyl p4c_wide8 (Lsyl orl anr)))) (wide '(Lsyl wr_iteT (Lsyl orl anr)))
					(lt (λ (lim) `(mpbid (Lsyl ordLtCongR ,lim) ,(up2 low))))
					(hb (sApp 'p4cM_memsLoad (up2 mems) (up2 wb) `(iand (Lsyl bkS_Tfin ,(up2 nv)) ,(lt narrow))))
					(op
						(sApp 'p4cM_memsLoad64 (up3 (e 1)) (up3 mems) (up3 wb) (up3 nv) (up1 (lt wide))
							`(mpbid (bkM_rdD (La1i mEqId) ,(up3 idx) (La1i mEqId)) (Lsyl p4cB_rdAt anr)))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
					(sExps 2
						`(Lmpd (Lsyl ,(by 2) anl)
							(eord
								(exp
									(Lmpd ,f=
										(eord
											(exp
												,(sApp 'p4cB_load8 (up2 `(Lsyl ,(by 1) anl)) (slot 'p4cI_insLoad up1 `(opsSym ,narrow))
													`(!! iald r2
														(exp
															,(last up3
																`(Lsyl orl
																	(Lsyl orl
																		(iand (Lsyl anr anl)
																			(mpbird
																				(Lsyl fem_hbCongB
																					(mEqTrd (Lsyl anl anr)
																						(Lsyl x_atCong
																							(Lsyl x_offsetCong (mEqTrd (Lsyl Taddeq1 ,(up3 idx)) (Dadd02 (sylc pAddNat (La1i p4cH_haNat) ,(up3 nv))))))))
																				,(up1 hb))))))))))
											(exp
												,(sApp 'p4cB_load64 (up2 `(Lsyl ,(by 1) anl)) (slot 'p4cI_insLoad up1 `(opsSym ,wide))
													`(!! iald r2
														(exp
															,(last up3 `(Lsyl orl (Lsyl orr (iand (Lsyl anr anl) (iand (Lsyl bkM_rdWord (Lsyl p4cB_rdAt anr)) ,op))))))))))))
								,(sElim '(z)
									(env-slot 'p4cK_ld e1 (slot 'p4cI_insStore (λ (p) p) '(La1i mEqId)) `(La1i (iani pZeroNat ,(bkM-lt 0 8))) `(Lsyl anl ,xa) `(Lsyl anr ,xa)
										`(!! iald r2
											(!! iald y1
												(exp
													(exp
														(Lmpd ,(sApp 'p4cP2_argE (up3 `(Lsyl ,(by 3) anl)) (up2 (stargs up1)) 'anlr)
															,(sElim '(u)
																(last up4
																	`(Lsyl orr
																		(iand ,(up1 `(iand (mEqTrd ,(keep 2 0) ,(up3 `(Lsyl anl ,(state 16)))) (mEqTrd ,(keep 1 0) ,(up3 `(Lsyl anr ,(state 16))))))
																			(Lsyl (!! iex z) (Lsyl (!! iex u)
																					(iand (iand ,(up3 a=) (Lsyl anl anr))
																						(mEqTrd ,(up1 '(Lsyl anl anr)) (mEqTrd (Lsyl anr anr) (La1i p4cB_encSt)))))))))))))))))))))))
		# The result of a load goes to its frame cell, a store changes the heap
		(define fit `(Lsyl anl ,(apply sApp `(p4cS_fokN ,@(map (λ (p) (up1 `(Lsyl ,p anl))) at) ,node (Lsyl orr (Lsyl orr ,f=))))))
		(define (done up q isop)
			(sApp 'p4cP3_fin (up (e 1)) (up (e 6)) (up (e 7)) (up `(Lsyl anl ,(e 8))) (up q) `(La1i ,(bkM-nat 17))
				`(mEqTrd (La1i ,(bkM-add 17 1)) (opsSym (Lsyl p4cB_bySize ,(up `(Lsyl ,(by 2) anl))))) isop 'anr))
		(define (adv th up in as . more)
			(apply sApp `(,th ,@(map up (list (e 1) `(Lsyl anl ,(e 7)) `(Lsyl anr ,(e 7)) `(Lsyl anl ,(e 8)) `(Lsyl ,(by 3) anl))) ,(in node) ,(in f=) ,as
					,@(map (λ (p) (up `(Lsyl ,p anl))) (list direct look-x look-y)) ,@more)))
		(theorem F p4cB_by17L ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> q = Tb1 u8 /\ (paLT va (p4c_lim f (p4_hlen D i)) /\ p4c_loaded (bk_prog L) f va (x_reg r x_rax) w) -> p4c_next L D c0 tr t"
			(let*
				((ld '(Lsyl anr (Lsyl anr anr))) (en '(La1i bkS_enNat))
					(cl (sApp 'p4cK_caLt (e1 1) en (sApp 'wrW_ltAddR en '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) fit))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(sExps 2
						`(Lmpd (Lsyl ,(by 2) anl)
							(eord
								(exp
									,(env-slot 'p4cK_st e1 `(Lsyl orr ,(sApp 'p4cI_insLoad node f= a= (up1 `(Lsyl ,direct anl)) `(Lsyl orr (iand ,(up1 '(Lsyl anl anr)) (La1i mEqId)))))
										`(La1i (iani pZeroNat ,(bkM-lt 0 8))) `(Lsyl anl ,cl) `(Lsyl anr ,cl) `(Lsyl p4cP2_caNlt ,en)
										`(!! iald m2
											(exp (Lmpd ,(adv 'p4c_advLoad up2 up1 (up1 a=) (up2 ld) 'anr) ,(sElim '(g2 s2) (done up3 '(Lsyl anl anr) `(Lsyl orl (Lsyl bkS_isOpI ,(up2 node))))))))))
								,(sElim '(z) `(sylc absurd (Lsyl p4c_loadNotStore (Lsyl (orim anl anl) ,(up1 ld))) ,f=))))))))
		(theorem F p4cB_by17S ((L D class) (c0 tr p r m t k j M T q z u set) (bound f a k1 x y i g w s vm va set))
			#"p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> (q = Tb1 u8 /\ (paLT va (p4c_lim f (p4_hlen D i)) /\ (x_reg r x_rdx = p4c_ha L D i /\ x_reg r x_rcx = va))) /\ ((a = ir_l3 x y z /\ ir_look g z u) /\ x_reg r x_rax = u) -> p4c_next L D c0 tr t"
			(let*
				((q17 '(Lsyl anl (Lsyl anl anr))) (lt '(Lsyl anl (Lsyl anr (Lsyl anl anr)))) (l3 '(Lsyl anl (Lsyl anl (Lsyl anr anr)))) (lz '(Lsyl anr (Lsyl anl (Lsyl anr anr))))
					(nv '(Lsyl anl (Lsyl p4cB_byVal anl)))
					(val
						(sApp 'p4cS_fvalSt f=
							(sApp 'p4cS_fargVal (up1 `(Lsyl ,(by 3) anl))
								`(Lsyl anr ,(sApp 'p4cS_fargStore (apply sApp `(p4cS_fstOk ,@(map (λ (p) (up1 `(Lsyl ,p anl))) at) ,node ,f=)) (up1 l3))) (up1 lz))))
					(u8 `(mpbid (Lsyl p4cM_at8 anr) ,(up1 val))) (nu `(Lsyl anl ,u8)) (rax '(Lsyl anr (Lsyl anr anr)))
					(al `(mEqTrd ,(up2 `(Lsyl wrCode_loCong ,rax)) (Lsyl wrLe_loEq (iand ,nu (word_remSelfD ,nu (La1i word_mod8Nat) (Lsyl anr ,u8))))))
					(idx (up3 (sApp 'p4cB_byIdx 'anl lt '(Lsyl anr (Lsyl anr (Lsyl anl anr))))))
					# the slot lemma `th`, the instruction `op`, the write `wr` with the kind and the instruction's own write
					(one
						(λ (th op at wr)
							(let ((wr `(mpbird (Lsyl ,at (Lsyl anr anl)) (mpbid ,wr anr))))
								(sApp th (up2 `(Lsyl ,(by 1) anl))
									`(Lsyl orr ,(sApp 'p4cI_insStore (up1 node) (up1 f=) (up1 a=) (up2 `(Lsyl ,direct anl)) `(Lsyl orr (iand ,(up2 q17) (opsSym ,op)))))
									`(!! iald m2
										(exp
											(iand ,(sApp 'p4cM_lowMem (sApp 'p4cM_wrLows (up2 f=) (up3 nv) wr) (up3 (e 4)))
												(Lmpd ,(adv 'p4c_advStore up3 up2 (up3 l3) (up3 lz) (up3 lt) wr)
													,(sElim '(w2 s2) (done up4 q17 `(Lsyl orr (Lsyl bkL_isEffI ,(up3 node))))))))))))))
				(with-dummies ()
					(sExps 2
						`(Lmpd (Lsyl ,(by 2) anl)
							(eord (exp (p4c_clash bkP2_l23 ,a= ,(up1 l3)))
								,(sElim '(z1)
									`(Lmpd ,f=
										(eord
											(exp ,(one 'p4cB_store8 '(Lsyl wr_iteF (Lsyl p4c_wide8 (Lsyl orr anr))) 'p4cM_at8 `(bitrd (Lsyl p4cB_wr8C ,idx) (Lsyl p4cB_wr8V ,(up1 al)))))
											(exp ,(one 'p4cB_store64 '(Lsyl wr_iteT (Lsyl orr anr)) 'p4cM_at64 `(bkM_wrD (La1i mEqId) ,idx ,(up3 rax)))))))))))))
		(theorem F p4cB_by17E ((L D class) (c0 tr p r m t k j M T q set) (bound f a k1 x y i g w s vm va z u set))
			#"E. z E. u ((a = ir_l3 x y z /\ ir_look g z u) /\ x_reg r x_rax = u) -> p4cB_by L D c0 tr p r m t k j M T q f a k1 x y i g w s vm va -> q = Tb1 u8 /\ (paLT va (p4c_lim f (p4_hlen D i)) /\ (x_reg r x_rdx = p4c_ha L D i /\ x_reg r x_rcx = va)) -> p4c_next L D c0 tr t"
			'(!! eex z (!! eex u (exp (exp (sylc p4cB_by17S anlr (iand anr anll)))))))
		(theorem F p4c_stepByte ((L D class) (c0 w tr p r m t k j M T q set))
			#"p4c_ok L D -> p4c_init L D c0 w -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = p4c_idx L j M T q -> (word_below (bk_nb L) j /\ word_below (ms (bk_n L j)) M) -> (word_below (bk_gl L j M) T /\ word_below (p4c_size L j M T) q) -> p4c_phByte L D c0 j M T q r m -> p4c_next L D c0 tr t"
			(let*
				((g (λ (i) (up1 (sH 9 i)))) (env (foldl '(3 4 5 6 7 8 9) (g 1) (λ (a i) `(iand ,a ,(g i)))))
					(bye `(iand (iand (iand ,env (Lsyl anll anr)) (Lsyl anlr anr)) (Lsyl anrl anr)))
					(one (λ (i) `(exp ,(sApp (list-ref '(p4cB_by0 p4cB_by1 p4cB_by2 p4cB_by3 p4cB_by4 p4cB_by5 p4cB_by6 p4cB_by7 p4cB_by8 p4cB_by9 p4cB_by10 p4cB_by11 p4cB_by12 p4cB_by13 p4cB_by14 p4cB_by15 p4cB_by16) i)
									(if (guarded? i) (up3 bye) (up2 bye)) (if (guarded? i) '(iand (Lsyl anl anlr) anr) 'anr)))))
					(any (λ (i n) (fold (λ (a i) `(eord ,a ,(one i))) (one i) (iota (+ i 1) 1 (+ i n)))))
					(bound (λ (i n) `(exp (Lmpd (Lsyl anr anr) ,(any i n))))))
				(with-dummies (aux1 aux2 aux3)
					(sExps 9
						(bkP2-ex '(f a k1 x y i g w9 s vm va)
							`(Lmpd (Lsyl anrr anr)
								(eord
									(exp
										(Lmpd anr
											(eord
												(eord ,(any 0 5) ,(fold (λ (a i) `(eord ,a ,(one i))) (bound 5 4) '(9 10 11 12 13)))
												,(bound 14 3))))
									(exp
										(Lmpd (Lsyl anr (Lsyl anr anr))
											(eord (exp ,(sApp 'p4cB_by17L (up2 bye) '(iand (Lsyl anl anlr) (iand (Lsyl anl (Lsyl anr anlr)) anr))))
												(exp ,(sApp 'p4cB_by17E '(Lsyl anr anr) (up2 bye) '(iand (Lsyl anl anlr) (iand (Lsyl anl (Lsyl anr anlr)) (Lsyl anl anr)))))))))))))))))