# Forward run of the 16-phase bounds check of the heap loads and stores
(define-library (e2e forward guard)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (e2e forward un) F) un:)
		(only (model amd64 mem sem) bkM-add bkM-lt bkM-nat bkM-suc)
		(only (backend amd64 block dcell) sApp sElim sExps sH sUp)
		(only (e2e forward lt) p4t-natJ p4t-rv p4t-bs p4t-put p4t-bank))
	(export F)
	(begin
		(define F (unit "e2e/forward/guard"))
		(import-unit F un:F)
		(theorem F p4t_hlen ((L D J M T X class) (i set))
			#"p4c_ok L D -> p4c_direct L D J M T X i -> x_word (p4_hlen D i) /\ paLT (p4_hlen D i) bk_half64"
			(let*
				((ok (sH 2 1)) (wb `(Lsyl anl ,(sH 2 2))) (wl `(sylc p4cH_lenWord ,ok ,wb)) (nl `(Lsyl anl ,wl)) (na '(La1i p4cH_haNat)))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14)
					(sExps 2
						`(iand ,wl
							,(sApp 'bkL_leLt nl
								`(mpbird (oreqd (Lsyl ordLtCongR (Daddcom ,na ,nl)) (Lsyl Teqeq2 (Daddcom ,na ,nl))) (sylc bkL_addLe ,nl ,na))
								(sApp 'ordTrans `(sylc pAddNat ,na ,nl) `(sylc p4cH_end ,ok ,wb) `(La1i ,(bkM-lt 2147483648 9223372036854775808)))))))))
		# The checked bound is at most the length
		(theorem F p4t_lim ((L D J M T X class) (f i set))
			#"p4c_ok L D -> p4c_direct L D J M T X i -> x_word (p4c_lim f (p4_hlen D i)) /\ paLT (p4c_lim f (p4_hlen D i)) bk_half64"
			(let* ((len (sApp 'p4t_hlen (sH 2 1) (sH 2 2))) (le `(Lsyl p4cH_limLe (Lsyl anl (Lsyl anl ,len)))))
				(sExps 2
					`(iand (Lsyl p4cH_limWord (Lsyl anl ,len))
						(Lmpd (Lsyl anr ,le)
							(eord (exp (bkS_Tsyl3 ordTrans (Lsyl (Lsyl anl ,le) anl) anr (Lsyl (Lsyl anr ,len) anl)))
								(exp (mpbird (Lsyl word_ltCongL anr) (Lsyl (Lsyl anr ,len) anl)))))))))
		(theorem F p4t_gIns ((L D class) (j M T f a k x y i set) (Q E class) (bound z set))
			#"p4cB_node L j M T f a k x y -> p4c_direct L D j M T x i -> p4c_gcode (p4c_xa L (bk_en L j M T) x) (p4c_xa L (bk_en L j M T) y) (p4c_lim f (p4_hlen D i)) Q E -> p4c_ins L D j M T Q E"
			(let ((one (lambda (th) (sApp th '(Lsyl anl anr) '(Lsyl anrl anr) '(Lsyl anrr anr) `(Lsyl ,(sH 3 2) anl) `(Lsyl orl (Lsyl orl (Lsyl ,(sH 3 3) anl)))))))
				(sExps 3 `(Lsyl orr (Lmpd ,(sH 3 1) (eord (exp ,(one 'p4cI_insLoad)) ,(sElim '(z) (one 'p4cI_insStore))))))))
		(theorem F p4t_add30 ((P class))
			#"pNat P -> pAdd (pAdd P u2) (Tb0 (Tb0 (Tb1 (Tb1 u1)))) = pAdd (pAdd (pAdd P bk_ten) bk_ten) bk_ten"
			(let ((n (lambda (k) `(La1i ,(bkM-nat k)))) (ad (lambda (a b) `(Lsyl Taddeq2 (La1i ,(bkM-add a b))))))
				`(mEqTrd (Daddass Lid ,(n 2) ,(n 28))
					(mEqTrd ,(ad 2 28)
						(opsSym
							(mEqTrd (Lsyl Taddeq1 (Daddass Lid ,(n 10) ,(n 10)))
								(mEqTrd (Lsyl Taddeq1 ,(ad 10 10)) (mEqTrd (Daddass Lid ,(n 20) ,(n 10)) ,(ad 20 10)))))))))
		(theorem F p4t_div0 ((X class)) #"x_word X -> paLT X bk_half64 -> n1f_div X (a64_pow2 bk_sh63) mz X"
			(sExps 2
				`(iand (iand (La1i pZeroNat) (iand (Lsyl anl ,(sH 2 1)) (mpbird (Lsyl ordLtCongR (La1i bkU_pw63)) ,(sH 2 2))))
					(opsSym (mEqTrd (Lsyl Taddeq1 (Dmul01 (La1i (mpbir (bNatCong bkU_pw63) tu8000000000000000)))) (Dadd01 (Lsyl anl ,(sH 2 1))))))))
		(theorem F p4t_ltRes1 ((A Z Q class)) #"bk_ltResult A Z Q -> paLT A Z -> Q = u1"
			(sExps 2 `(Lmpd ,(sH 2 1) (eord (exp (Lsyl anr anr)) (exp (sylc absurd (Lsyl anl anr) (Lsyl ,(sH 2 2) anl)))))))
		(theorem F p4t_subEx ((A class) (bound v c n9 set))
			#"x_word v -> x_word A -> E. c (x_word c /\ a64_wrap (pAdd A c) = a64_wrap v)"
			(let* ((SD 'anr) (xv (sUp 2 (sH 2 1))))
				(with-dummies ()
					(sExps 2
						`(Lmpd (Lsyl bkLc_natSet (Lsyl anl ,(sH 2 2)))
							,(sElim '(n9)
								`(Lmpd (Lsyl bkS_shcSub (iand (Lsyl p4t_wbW ,(sUp 1 (sH 2 1))) (Lsyl p4t_wbW (mpbird (Lsyl hWordCong anr) ,(sUp 1 (sH 2 2))))))
									(!! eximd c
										(exp
											(iand (Lsyl bkP3_w64W (Lsyl anr (Lsyl anl (Lsyl anl ,SD))))
												(mEqTrd (Lsyl bkM_wrapCong (Lsyl Taddeq1 (opsSym (Lsyl anr anl))))
													(mEqTrd ,(sApp 'bkM_wrapEq `(iand (Lsyl anl ,xv) (Lsyl anr ,SD)))
														(opsSym ,(sApp 'bkM_wrapId `(Lsyl anl ,xv) `(Lsyl anr ,xv)))))))))))))))
		(theorem F p4t_exB ((Y class) (p r set) (bound tr set) (P R M H V class) (bound b2 set))
			#"x_reg R x_rdx = H -> x_reg R x_rcx = V -> ir_isSet R -> p4f_seen Y p r tr P R M -> E. b2 (((x_reg b2 x_rdx = H /\ x_reg b2 x_rcx = V) /\ ir_isSet b2) /\ p4f_seen Y p r tr P b2 M)"
			(let ((u (lambda (i) (sUp 1 (sH 4 i)))))
				(sExps 4
					`(Lmpd ,(sH 4 3)
						(!! eximd b2
							(exp
								(iand
									(iand (iand (mEqTrd (Lsyl bkR_atCongM anr) ,(u 1)) (mEqTrd (Lsyl bkR_atCongM anr) ,(u 2))) (La1i ir_setIsSet))
									(mpbird ,(sApp 'p4t_seenCongSM 'anr '(La1i mEqId)) ,(u 4)))))))))
		# Passed check, from phase 0 to phase 16: rdx holds the heap base, rcx the address
		(theorem F p4t_segG ((L D Y class) (p r set) (bound tr set) (j M T b m f a k x y i va hb Dv Qd Td set) (bound b2 set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4cB_node L j M T f a k x y -> p4c_direct L D j M T x i -> p4c_mem L D m -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> a64_rd m (p4c_xa L (bk_en L j M T) y) va -> a64_rd m (p4c_xa L (bk_en L j M T) x) hb -> pNat (p4c_xa L (bk_en L j M T) y) /\ paLT (p4c_xa L (bk_en L j M T) y) u80000000 -> pNat (p4c_xa L (bk_en L j M T) x) /\ paLT (p4c_xa L (bk_en L j M T) x) u80000000 -> x_word va -> pNat hb -> paLT va (p4c_lim f (p4_hlen D i)) -> x_word Dv -> a64_wrap (pAdd (p4c_lim f (p4_hlen D i)) Dv) = a64_wrap va -> n1f_div Dv (a64_pow2 bk_sh63) Qd Td -> E. b2 (((x_reg b2 x_rdx = hb /\ x_reg b2 x_rcx = va) /\ ir_isSet b2) /\ p4f_seen Y p r tr (bk_addr (p4c_idx L j M T u10)) b2 m)"
			(let* ((h (lambda (i) (sH 18 i)))
					(src `(Lsyl anl ,(h 1)))
					(natQ (lambda (n) `(La1i ,(p4t-natJ n))))
					(sizeLt (lambda (n) `(mpbird (Lsyl ordLtCongR (Lsyl p4cB_bySize ,(h 5))) (La1i ,(bkM-lt n 18)))))
					(orls (lambda (n p) (let loop ((n n) (p p)) (if (= n 0) p (loop (- n 1) `(orld ,p))))))
					(inj (lambda (i k p) (if (= i 0) (orls (- k 1) p) (orls (- k 1 i) `(orrd ,p)))))
					(gc (lambda (n)
							(let ((d '(La1i (iani mEqId mEqId))))
								(cond ((< n 5) (inj 0 3 (inj n 5 d))) ((< n 11) (inj 1 3 (inj (- n 5) 6 d))) (else (inj 2 3 (inj (- n 11) 5 d)))))))
					(slot (lambda (n) (sApp 'p4t_slotQ (h 1) (h 7) (h 2) (h 3) (h 4) (natQ n) (sizeLt n) (sApp 'p4t_gIns (h 5) (h 6) (gc n)))))
					(nK (lambda (n) (sApp 'p4t_idxNatQ src (h 2) (h 3) (h 4) (natQ n) (sizeLt n))))
					(nP (lambda (n) `(Lsyl bk_addrNat ,(nK n))))
					(NX (lambda (n)
							`(mEqTrd ,(sApp 'p4t_nextSlot src (h 2) (h 3) (h 4) (natQ n) (nK n))
								(Lsyl bkL_addrCong (Lsyl p4cLc_k_idx_4 (La1i ,(bkM-suc n)))))))
					(walk (lambda (n J N nops a64 c s)
							(sApp 'p4t_walk src (h 2) (h 3) (h 4) (natQ n) (sizeLt n) `(La1i ,(bkM-suc n)) `(Lsyl p4f_old ,a64) (slot n)
								`(La1i ,(bkM-nat J)) `(La1i ,(bkM-nat N)) `(La1i ,(bkM-add J N)) nops (p4t-bs c) '(La1i ir_setIsSet) s)))
					(low (lambda (g) `(La1i (iani ,(p4t-natJ g) ,(bkM-lt g 8)))))
					(ld (lambda (n g A V rd c s)
							(walk n 8 2 '(La1i p4t_nopsAbs) (sApp 'p4t_loadD (slot n) (low g) `(Lsyl anl ,A) `(Lsyl anr ,A) V rd) c s)))
					(sh (lambda (n div c s)
							(walk n 4 6 '(La1i p4t_nopsE4) (sApp 'p4t_shrD (slot n) `(La1i ,(bkM-nat 63)) `(La1i ,(bkM-lt 63 64)) div) c s)))
					(sb (lambda (n wv eq c s) (walk n 3 7 '(La1i p4t_nopsE3) (sApp 'p4t_subRD (slot n) wv eq) c s)))
					(mv (lambda (n g V c s)
							(let* ((ins (sApp 'p4t_moveD (slot n) `(La1i ,(p4t-natJ g)) `(La1i ,(bkM-lt g 16)) V))
									(st (sApp 'p4t_adv ins `(Lsyl bkLc_natSet (sylc pAddNat ,(nP n) (La1i ,(bkM-nat 10)))) (p4t-bs c) '(La1i ir_setIsSet) s)))
								`(mpbid (Lsyl p4t_seenCongP ,(NX n)) ,st))))
					(jz (lambda (n c s)
							(let* ((t (+ n 3))
									(EQ `(mEqTrd ,(sApp 'p4t_add30 (nP n))
											(mEqTrd (Lsyl Taddeq1 (Lsyl Taddeq1 ,(NX n))) (mEqTrd (Lsyl Taddeq1 ,(NX (+ n 1))) ,(NX (+ n 2))))))
									(RL (sApp 'p4cK_ripLt (h 1) (nK t) (sApp 'p4t_idxLtQ src (h 2) (h 3) (h 4) (natQ t) (sizeLt t)) '(La1i pZeroNat) `(La1i ,(bkM-lt 0 10))))
									(W `(Lsyl anr ,(sApp 'bkK_31w `(Lsyl anl ,RL) `(Lsyl anr ,RL))))
									(LT `(mpbird (Lsyl word_ltCongL (mEqTrd ,EQ (opsSym (Dadd02 ,(nP t))))) ,W))
									(tk (sApp 'p4t_takeD (slot n) (nP n) `(La1i ,(bkM-nat 28)) `(La1i ,(bkM-lt 28 128)) LT (p4t-rv c 1)))
									(st (sApp 'p4t_adv tk `(Lsyl bkLc_natSet (mpbird (Lsyl bNatCong ,EQ) ,(nP t))) (p4t-bs c) '(La1i ir_setIsSet) s)))
								`(mpbid (Lsyl p4t_seenCongP ,EQ) ,st))))
					(HL (sApp 'p4t_lim (h 1) (h 6)))
					(nva `(Lsyl anl ,(h 13))) (nhl `(Lsyl anl (Lsyl anl ,HL))) (nDv `(Lsyl anl ,(h 16))) (nQd `(Lsyl anll ,(h 18)))
					(n1 '(La1i tu1)) (nz '(La1i pZeroNat))
					(VALOW (sApp 'ordTrans nva (h 15) `(Lsyl anr ,HL)))
					(Q1 (sApp 'p4t_ltRes1
							(sApp 'p4cB_lt (h 13) `(Lsyl anl ,HL) VALOW `(Lsyl anr ,HL) `(iand ,(h 16) ,(h 17)) `(p4t_quot ,(h 18)))
							(h 15)))
					(c1 (p4t-put '() 1 nva)) (c2 (p4t-bank c1 1 nz)) (c3 (p4t-put c2 1 nva)) (c4 (p4t-put c3 0 nhl))
					(c5 (p4t-bank c4 1 nDv)) (c6 (p4t-bank c5 1 nQd)) (c7 (p4t-put c6 0 n1)) (c8 (p4t-bank c7 1 nz))
					(c9 (p4t-put c8 2 (h 14))) (c10 (p4t-put c9 1 nva))
					(s0 (ld 0 1 (h 11) nva (h 9) c1 (h 8)))
					(s1 (sh 1 (sApp 'p4t_divX (p4t-rv c1 1) (sApp 'p4t_div0 (h 13) VALOW)) c2 s0))
					(s2 (jz 2 c2 s1))
					(s5 (ld 5 1 (h 11) nva (h 9) c3 s2))
					(s6 (mv 6 0 nhl c4 s5))
					(s7 (sb 7 (h 16)
							`(mEqTrd (Lsyl bkM_wrapCong (Lsyl Taddeq1 ,(p4t-rv c4 0))) (mEqTrd ,(h 17) (opsSym (Lsyl bkM_wrapCong ,(p4t-rv c4 1)))))
							c5 s6))
					(s8 (sh 8 (sApp 'p4t_divX (p4t-rv c5 1) (h 18)) c6 s7))
					(s9 (mv 9 0 n1 c7 s8))
					(s10 (sb 10 '(La1i (iani pZeroNat word_m64Positive))
							`(mEqTrd (Lsyl bkM_wrapCong (mEqTrd (Lsyl Taddeq1 ,(p4t-rv c7 0)) (Dadd02 ,n1)))
								(Lsyl bkM_wrapCong (opsSym (mEqTrd ,(p4t-rv c7 1) ,Q1))))
							c8 s9))
					(s11 (jz 11 c8 s10))
					(s14 (ld 14 2 (h 12) (h 14) (h 10) c9 s11))
					(s15 (ld 15 1 (h 11) nva (h 9) c10 s14)))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20)
					(sExps 18 (sApp 'p4t_exB (p4t-rv c10 2) (p4t-rv c10 1) (p4t-bs c10) s15)))))))
