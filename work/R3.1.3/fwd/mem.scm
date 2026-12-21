# Copied from R3.4b/bktMem.scm for the byte backend; this is the source
(define-library (R3.1.3 fwd mem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd src) F) src:)
		(only (model amd64 mem sem) bkM-lt bkM-nat)
		(only (R3.1.3 stagebe R3.2.3 bk dcell) sApp sCat sElim sExps sH sIexs)
		(only (R3.1.3 stagebe R3.2.3 bk flow) sOr)
		(only (R3.1.3 stagebe R3.2.3 x xsLib) xs-clt xs-cnat)
		(only (R3.1.3 fwd walk) p4t-eq)
		(only (R3.1.3 fwd src) p4t-and p4t-ls p4t-lv p4t-ol p4t-p p4t-qn))
	(export F p4t-canon p4t-segMem p4t-stepGet p4t-stepSet)
	(begin
		(define F (unit "R3.1.3/fwd/mem"))
		(import-unit F src:F)
		# Slot facts of a table access node, without fresh bound variables at every use
		(theorem F p4t_nopsAbs ((O G A class)) #"p4t_nops (bk_eAbs O G A) u8"
			'(!! ax_gen a bk_padAbs))
		(theorem F p4t_nopsE4 ((B C D E class)) #"p4t_nops (bk_e4 B C D E) u4"
			'(!! ax_gen a bk_padE4))
		(theorem F p4t_getSize ((L J M T class) (bound f a k e x y set))
			#"bk_node L J M T = ir_op f a k -> f = ir_fGet e -> a = ir_l2 x y -> p4c_size L J M T = Tb1 u4"
			(with-dummies (aux1)
				(sExps 3 (sApp 'p4cP2_size (list 'orld (list 'iand (sH 3 1) (list 'iand (sH 3 2) (sH 3 3))))))))
		(theorem F p4t_divLow ((Y X D class))
			#"Y = X -> pNat X -> paLT X (bk_ncell D) -> n1f_div Y (a64_pow2 (bk_dk D)) mz X"
			(mm1-proof
				(let* ((NC (list 'sylc 'bkS_nltNat (sH 3 2) (sH 3 3))))
					(refine
						(sExps 3
							(list 'iand (list 'iand '(La1i pZeroNat) (list 'iand (sH 3 2) (sH 3 3)))
								(list 'mEqTrd (sH 3 1) (list 'opsSym (list 'mEqTrd (list 'Lsyl 'Taddeq1 (list 'Dmul01 NC)) (list 'Dadd01 (sH 3 2)))))))))))
		(theorem F p4t_dk ((L D class)) #"p4c_ok L D -> pNat (bk_dk (p4_old D)) /\ paLT (bk_dk (p4_old D)) u40"
			(mm1-proof
				(let* ((OKD '(Lsyl anl (Lsyl anr (Lsyl anl (Lsyl anr (Lsyl anr (Lsyl anl Lid))))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21)
						(list 'iand (list 'Lsyl 'anll OKD)
							(list 'bkS_Tsyl3 'ordTrans (list 'Lsyl 'anll OKD) (list 'Lsyl 'anlr OKD)
								(list 'La1i (bkM-lt 32 64))))))))
		(theorem F p4t_getInsM ((L D J M T Q class) (bound f a k e x y set) (E (class x y)))
			#"p4c_mcode L D (bk_en L J M T) x y Q E -> bk_node L J M T = ir_op f a k -> f = ir_fGet e -> a = ir_l2 x y -> p4c_ins L D J M T Q E"
			(with-dummies (aux1)
				(sExps 4
					(sApp 'p4cP2_insM (sH 4 1)
						(list 'orld (list 'iand (sH 4 2) (list 'iand (sH 4 3) (sH 4 4))))))))
		(theorem F p4t_setSize ((L J M T class) (bound f a k e x y z set))
			#"bk_node L J M T = ir_eff f a k -> f = ir_eSet e -> a = ir_l3 x y z -> p4c_size L J M T = Tb1 u4"
			(sExps 3
				(sApp 'p4cP2_size
					(list 'orrd
						(list 'Lsyl '(!! iex z) (list 'iand (sH 3 1) (list 'iand (sH 3 2) (sH 3 3))))))))
		(theorem F p4t_setInsM ((L D J M T Q class) (bound f a k e x y z set) (E (class x y)))
			#"p4c_mcode L D (bk_en L J M T) x y Q E -> bk_node L J M T = ir_eff f a k -> f = ir_eSet e -> a = ir_l3 x y z -> p4c_ins L D J M T Q E"
			(sExps 4
				(sApp 'p4cP2_insM (sH 4 1)
					(list 'orrd
						(list 'Lsyl '(!! iex z) (list 'iand (sH 4 2) (list 'iand (sH 4 3) (sH 4 4))))))))
		(theorem F p4t_stxW ((M P R W class))
			#"bk_slot M P bk_eStx -> a64_wr M (a64_idx R) (x_reg R x_rax) W -> a64_ins M P R (pAdd P u4) R W"
			(sExps 2
				(list 'orrd
					(list 'orrd
						(list 'orrd
							(list 'iand (sApp 'p4t_idxBytesD (sH 2 1) (list 'La1i (bkM-nat 137))) (list 'iand '(La1i (iani mEqId mEqId)) (sH 2 2))))))))
		# Templates `get` and `set`: index into rcx, `SHR` by `K` gives 0 under the range, `JRCXZ` skips the address-0 arm,
		# index and table address reloaded; `get` then `LDX` and the store of the cell into the result cell, `set` the load of
		# the value and `STX`
		(define p4t-canon '(mz u1 u2 (Tb1 u1) u4 (Tb1 u2) (Tb0 (Tb1 u1)) (Tb1 (Tb1 u1)) u8))
		(define (p4t-segMem set)
			(mm1-lazy
				(let ((qn p4t-qn))
					(let ((ol p4t-ol))
						(let ((nh (if (mm1-truthy set) 16 13)))
							(letrec
								((H (lambda (d i) (if (= d 0) (sH nh i) (list 'Lsyl (sH nh i) (mm1-apply-variadic p4t-p (p4t-ls d)))))))
								(letrec ((src (lambda (d) (list 'Lsyl 'anl (H d 1))))) (letrec ((SIZE (lambda (d) (sApp (if (mm1-truthy set) 'p4t_setSize 'p4t_getSize) (H d 5) (H d 6) (H d 7))))) (letrec ((sizeLt (lambda (d q) (mm1-lazy (tac-bind (tac-bind (xs-clt q 9) (lambda (%v172) (tac-return (list 'La1i %v172)))) (lambda (%v173) (tac-return (list 'mpbird (list 'Lsyl 'ordLtCongR (SIZE d)) %v173)))))))) (letrec ((natQ (lambda (q) (mm1-lazy (tac-bind (xs-cnat q) (lambda (%v175) (tac-return (list 'La1i %v175)))))))) (letrec ((QE (lambda (q c) (mm1-lazy (tac-bind (tac-bind (p4t-eq q c) (lambda (%v178) (tac-return (list 'La1i %v178)))) (lambda (%v179) (tac-return (list 'iand %v179 '(La1i mEqId))))))))) (letrec ((INS (lambda (d n) (mm1-lazy (tac-bind (mm1-call qn n) (lambda (q) (let ((c (mm1-nth n p4t-canon))) (if (< n 7) (tac-bind (if (= n 0) (tac-bind (QE q c) (lambda (%v188) (mm1-call ol 6 %v188))) (tac-bind (tac-bind (QE q c) (lambda (%v189) (tac-return (list 'orrd %v189)))) (lambda (%v190) (mm1-call ol (- 6 n) %v190)))) (lambda (%v191) (tac-return (sApp (if (mm1-truthy set) 'p4t_setInsM 'p4t_getInsM) %v191 (H d 5) (H d 6) (H d 7))))) (tac-bind (if (= n 7) (tac-bind (tac-bind (QE q c) (lambda (%v192) (tac-return (list 'orrd %v192)))) (lambda (%v193) (tac-return (list 'orld %v193)))) (tac-bind (QE q c) (lambda (%v194) (tac-return (list 'orrd %v194))))) (lambda (%v195) (tac-return (sApp (if (mm1-truthy set) 'p4cP2_insS 'p4cP2_insG) (H d 5) (H d 6) (H d 7) %v195)))))))))))) (letrec ((slot (lambda (d n mem) (mm1-lazy (tac-bind (tac-bind (mm1-call qn n) (lambda (%v201) (natQ %v201))) (lambda (%v203) (tac-bind (tac-bind (mm1-call qn n) (lambda (%v202) (sizeLt d %v202))) (lambda (%v204) (tac-bind (INS d n) (lambda (%v205) (tac-return (sApp 'p4t_slotQ (H d 1) mem (H d 2) (H d 3) (H d 4) %v203 %v204 %v205)))))))))))) (letrec ((nK (lambda (d n) (mm1-lazy (tac-bind (tac-bind (mm1-call qn n) (lambda (%v210) (natQ %v210))) (lambda (%v212) (tac-bind (tac-bind (mm1-call qn n) (lambda (%v211) (sizeLt d %v211))) (lambda (%v213) (tac-return (sApp 'p4t_idxNatQ (src d) (H d 2) (H d 3) (H d 4) %v212 %v213)))))))))) (letrec ((nP (lambda (d n) (mm1-lazy (tac-bind (nK d n) (lambda (%v215) (tac-return (list 'Lsyl 'bk_addrNat %v215)))))))) (letrec ((next (lambda (d n) (mm1-lazy (tac-bind (tac-bind (mm1-call qn n) (lambda (%v219) (natQ %v219))) (lambda (%v220) (tac-bind (nK d n) (lambda (%v221) (tac-return (sApp 'p4t_nextSlot (src d) (H d 2) (H d 3) (H d 4) %v220 %v221)))))))))) (letrec ((moveTo (lambda (d n s) (mm1-lazy (tac-bind (tac-bind (tac-bind (next d n) (lambda (%v225) (tac-return (list 'opsSym %v225)))) (lambda (%v226) (tac-return (list 'Lsyl 'p4t_seenCongP %v226)))) (lambda (%v227) (tac-return (list 'mpbird %v227 s)))))))) (letrec ((adv (lambda (d ins n len S W s) (mm1-lazy (tac-bind (tac-bind (tac-bind (nP d n) (lambda (%v231) (tac-return (list 'sylc 'pAddNat %v231 len)))) (lambda (%v232) (tac-return (list 'Lsyl 'bkLc_natSet %v232)))) (lambda (%v233) (tac-return (sApp 'p4t_adv ins %v233 S W s)))))))) (letrec ((pads (lambda (d sl n J N S W s nops) (mm1-lazy (tac-bind (nP d n) (lambda (%v244) (tac-bind (tac-bind (xs-cnat J) (lambda (%v241) (tac-return (list 'La1i %v241)))) (lambda (%v245) (tac-bind (tac-bind (xs-cnat N) (lambda (%v242) (tac-return (list 'La1i %v242)))) (lambda (%v246) (tac-bind (tac-bind (p4t-eq (list 'pAdd J N) 'bk_ten) (lambda (%v243) (tac-return (list 'La1i %v243)))) (lambda (%v247) (tac-return (sApp 'p4t_pads sl %v244 S W %v245 %v246 %v247 nops s)))))))))))))) (letrec ((GA (lambda (d) (sApp 'p4cP2_getA (src d) (H d 2) (H d 3) (H d 4) (H d 5) (H d 6) (H d 7))))) (letrec ((nd0 (lambda (d) (list 'mEqTrd (H d 5) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (H d 6) (list 'sylc 'ir_pairEq (H d 7) '(La1i mEqId)))))))) (letrec ((SA (lambda (d) (sApp 'p4cS_fsetA (src d) (H d 2) (H d 3) (H d 4) (nd0 d))))) (letrec ((AX (lambda (d) (if (mm1-truthy set) (list 'Lsyl 'anl (SA d)) (list 'Lsyl 'anrl (GA d)))))) (letrec ((AY (lambda (d) (if (mm1-truthy set) (list 'Lsyl 'anrl (SA d)) (list 'Lsyl 'anrr (GA d)))))) (letrec ((enLe (lambda (d) (if (mm1-truthy set) (sApp 'p4cS_fenTab (src d) (H d 2) (H d 3) (H d 4) (AX d)) (sApp 'bkK_asym '(La1i bkS_enNat) (list 'Lsyl 'anl (GA d))))))) (letrec ((XA (lambda (d) (sApp 'p4cK_xaLt (H d 1) (AX d) (enLe d))))) (letrec ((YA (lambda (d) (sApp 'p4cK_xaLt (H d 1) (AY d) (enLe d))))) (letrec ((ZA (lambda (d) (sApp 'p4cK_xaLt (H d 1) (list 'Lsyl 'anrr (SA d)) (enLe d))))) (letrec ((wd (lambda (p) (list 'Lsyl 'bk_rdWord p)))) (letrec ((nvi (lambda (d) (list 'Lsyl 'anl (wd (H d 10)))))) (letrec ((nvt (lambda (d) (list 'Lsyl 'anl (wd (H d 11)))))) (letrec ((nu (lambda (d) (list 'Lsyl 'anl (wd (H d 13)))))) (let ((sM '(La1i ir_setIsSet))) (letrec ((ns (lambda (n) (if (= n 0) '(La1i (bkLc_natSet pZeroNat)) (list 'La1i (list 'bkLc_natSet (bkM-nat n))))))) (letrec ((R1s (lambda (d) (sApp 'a64f_bankSet '(La1i ir_setIsSet) (ns 1) (list 'Lsyl 'bkLc_natSet (nvi d)))))) (letrec ((R2s (lambda (d) (sApp 'a64f_bankSet (sApp 'a64f_bankSet (R1s d) '(La1i (xi_natSet tu10)) '(La1i (xi_natSet pZeroNat))) (ns 1) '(La1i (xi_natSet pZeroNat)))))) (letrec ((R5s (lambda (d) (sApp 'a64f_bankSet (R2s d) (ns 1) (list 'Lsyl 'bkLc_natSet (nvi d)))))) (letrec ((R6s (lambda (d) (sApp 'a64f_bankSet (R5s d) (ns 2) (list 'Lsyl 'bkLc_natSet (nvt d)))))) (letrec ((R7s (lambda (d) (sApp 'a64f_bankSet (R6s d) (ns 0) (list 'Lsyl 'bkLc_natSet (nu d)))))) (let ((low0 (list 'La1i (list 'iani 'pZeroNat (bkM-lt 0 8))))) (let ((low1 (list 'La1i (list 'iani (bkM-nat 1) (bkM-lt 1 8))))) (let ((low2 (list 'La1i (list 'iani (bkM-nat 2) (bkM-lt 2 8))))) (let ((padAbs '(La1i p4t_nopsAbs))) (let ((padE4 '(La1i p4t_nopsE4))) (letrec ((NEgt (lambda (a b) (list 'La1i (list 'mt (list 'mpbid '(Lsyl ordLtCongR Lid) (list 'La1i (bkM-lt b a))) (list 'ordIrrefl (bkM-nat b))))))) (letrec ((NEq (lambda (a b) (if (< b a) (NEgt a b) (list 'Lsyl '(con3 Teqcom) (NEgt b a)))))) (tac-bind (tac-bind (slot 0 0 (H 0 8)) (lambda (%v248) (tac-return (sApp 'p4t_loadD %v248 low1 (list 'Lsyl 'anl (YA 0)) (list 'Lsyl 'anr (YA 0)) (nvi 0) (H 0 10))))) (lambda (ld0) (tac-bind (tac-bind (tac-bind (slot 0 0 (H 0 8)) (lambda (%v249) (tac-bind (adv 0 ld0 0 '(La1i tu8) (R1s 0) sM (H 0 9)) (lambda (%v250) (pads 0 %v249 0 'u8 'u2 (R1s 0) sM %v250 padAbs))))) (lambda (%v251) (moveTo 0 0 %v251))) (lambda (s1) (let ((DK (list 'Lsyl 'anl (list 'Lsyl 'p4t_dk (H 0 1))))) (let ((DKL (list 'Lsyl 'anr (list 'Lsyl 'p4t_dk (H 0 1))))) (let ((rcx1 (sApp 'bankValue (list 'La1i (bkM-nat 1)) (nvi 0)))) (let ((DIV (sApp 'p4t_divLow rcx1 (nvi 0) (H 0 12)))) (tac-bind (tac-bind (slot 0 1 (H 0 8)) (lambda (%v252) (tac-return (sApp 'p4t_shrD %v252 DK DKL DIV)))) (lambda (sh) (tac-bind (tac-bind (tac-bind (slot 0 1 (H 0 8)) (lambda (%v253) (tac-bind (adv 0 sh 1 '(La1i tu4) (R2s 0) sM s1) (lambda (%v254) (pads 0 %v253 1 'u4 '(Tb0 (Tb1 u1)) (R2s 0) sM %v254 padE4))))) (lambda (%v255) (moveTo 0 1 %v255))) (lambda (s2) (let ((z2 (sApp 'bankValue (list 'La1i (bkM-nat 1)) '(La1i pZeroNat)))) (tac-bind (tac-bind (tac-bind (nP 0 2) (lambda (%v257) (tac-bind (tac-bind (xs-cnat '(Tb0 (Tb0 (Tb1 (Tb1 u1))))) (lambda (%v256) (tac-return (list 'La1i %v256)))) (lambda (%v258) (tac-return (list 'Daddass %v257 '(La1i tu2) %v258)))))) (lambda (%v289) (tac-bind (tac-bind (tac-bind (tac-bind (p4t-eq '(pAdd u2 (Tb0 (Tb0 (Tb1 (Tb1 u1))))) '(pAdd bk_ten (pAdd bk_ten bk_ten))) (lambda (%v259) (tac-return (list 'La1i %v259)))) (lambda (%v260) (tac-return (list 'Lsyl 'Taddeq2 %v260)))) (lambda (%v287) (tac-bind (tac-bind (tac-bind (tac-bind (nP 0 2) (lambda (%v263) (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v261) (tac-return (list 'La1i %v261)))) (lambda (%v264) (tac-bind (tac-bind (xs-cnat '(pAdd bk_ten bk_ten)) (lambda (%v262) (tac-return (list 'La1i %v262)))) (lambda (%v265) (tac-return (list 'Daddass %v263 %v264 %v265)))))))) (lambda (%v266) (tac-return (list 'opsSym %v266)))) (lambda (%v285) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (nP 0 2) (lambda (%v268) (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v267) (tac-return (list 'La1i %v267)))) (lambda (%v269) (tac-return (list 'sylc 'pAddNat %v268 %v269)))))) (lambda (%v272) (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v270) (tac-return (list 'La1i %v270)))) (lambda (%v273) (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v271) (tac-return (list 'La1i %v271)))) (lambda (%v274) (tac-return (list 'Daddass %v272 %v273 %v274)))))))) (lambda (%v275) (tac-return (list 'opsSym %v275)))) (lambda (%v282) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (next 0 2) (lambda (%v276) (tac-return (list 'Lsyl 'Taddeq1 %v276)))) (lambda (%v277) (tac-bind (next 0 3) (lambda (%v278) (tac-return (list 'mEqTrd %v277 %v278)))))) (lambda (%v279) (tac-return (list 'Lsyl 'Taddeq1 %v279)))) (lambda (%v280) (tac-bind (next 0 4) (lambda (%v281) (tac-return (list 'mEqTrd %v280 %v281)))))) (lambda (%v283) (tac-return (list 'mEqTrd %v282 %v283)))))) (lambda (%v284) (tac-return (list 'mEqTrd (list 'opsSym (list 'Taddeq2d (list 'La1i (list 'Teqcom '(Teqtr (Taddeq1 mEqId) mEqId))))) %v284)))) (lambda (%v286) (tac-return (list 'mEqTrd %v285 %v286)))))) (lambda (%v288) (tac-return (list 'mEqTrd %v287 %v288)))))) (lambda (%v290) (tac-return (list 'mEqTrd %v289 %v290)))))) (lambda (eq5) (tac-bind (tac-bind (nK 0 5) (lambda (%v295) (tac-bind (tac-bind (tac-bind (mm1-call qn 5) (lambda (%v291) (natQ %v291))) (lambda (%v293) (tac-bind (tac-bind (mm1-call qn 5) (lambda (%v292) (sizeLt 0 %v292))) (lambda (%v294) (tac-return (sApp 'p4t_idxLtQ (src 0) (H 0 2) (H 0 3) (H 0 4) %v293 %v294)))))) (lambda (%v296) (tac-return (sApp 'p4cK_ripLt (H 0 1) %v295 %v296 '(La1i pZeroNat) (list 'La1i (bkM-lt 0 10)))))))) (lambda (RL) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (nP 0 5) (lambda (%v297) (tac-return (list 'Dadd02 %v297)))) (lambda (%v298) (tac-return (list 'opsSym %v298)))) (lambda (%v299) (tac-return (list 'mEqTrd eq5 %v299)))) (lambda (%v300) (tac-return (list 'Lsyl 'word_ltCongL %v300)))) (lambda (%v301) (tac-return (list 'mpbird %v301 (list 'Lsyl 'anr (sApp 'bkK_31w (list 'Lsyl 'anl RL) (list 'Lsyl 'anr RL))))))) (lambda (END) (tac-bind (tac-bind (slot 0 2 (H 0 8)) (lambda (%v303) (tac-bind (nP 0 2) (lambda (%v304) (tac-bind (tac-bind (xs-cnat '(Tb0 (Tb0 (Tb1 (Tb1 u1))))) (lambda (%v302) (tac-return (list 'La1i %v302)))) (lambda (%v305) (tac-return (sApp 'p4t_takeD %v303 %v304 %v305 (list 'La1i (bkM-lt 28 128)) END z2)))))))) (lambda (tk) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (nP 0 2) (lambda (%v306) (tac-return (list 'sylc 'pAddNat %v306 '(La1i tu2))))) (lambda (%v307) (tac-return (list 'Lsyl 'bkS_TaddNat %v307)))) (lambda (%v308) (tac-return (list 'Lsyl 'bkLc_natSet %v308)))) (lambda (%v309) (tac-return (sApp 'p4t_adv tk %v309 (R2s 0) sM s2)))) (lambda (%v310) (tac-return (list 'mpbird (list 'Lsyl 'p4t_seenCongP (list 'opsSym eq5)) %v310)))) (lambda (s5) (tac-bind (tac-bind (slot 0 5 (H 0 8)) (lambda (%v311) (tac-return (sApp 'p4t_loadD %v311 low1 (list 'Lsyl 'anl (YA 0)) (list 'Lsyl 'anr (YA 0)) (nvi 0) (H 0 10))))) (lambda (ld5) (tac-bind (tac-bind (tac-bind (slot 0 5 (H 0 8)) (lambda (%v312) (tac-bind (adv 0 ld5 5 '(La1i tu8) (R5s 0) sM s5) (lambda (%v313) (pads 0 %v312 5 'u8 'u2 (R5s 0) sM %v313 padAbs))))) (lambda (%v314) (moveTo 0 5 %v314))) (lambda (s6) (tac-bind (tac-bind (slot 0 6 (H 0 8)) (lambda (%v315) (tac-return (sApp 'p4t_loadD %v315 low2 (list 'Lsyl 'anl (XA 0)) (list 'Lsyl 'anr (XA 0)) (nvt 0) (H 0 11))))) (lambda (ld6) (tac-bind (tac-bind (tac-bind (slot 0 6 (H 0 8)) (lambda (%v316) (tac-bind (adv 0 ld6 6 '(La1i tu8) (R6s 0) sM s6) (lambda (%v317) (pads 0 %v316 6 'u8 'u2 (R6s 0) sM %v317 padAbs))))) (lambda (%v318) (moveTo 0 6 %v318))) (lambda (s7) (letrec ((rdx6 (lambda (d) (sApp 'bankValue (list 'La1i (bkM-nat 2)) (nvt d))))) (letrec ((rcx6 (lambda (d) (list 'mEqTrd (sApp 'bkK_movO (list 'La1i (bkM-nat 1)) (sApp 'x_putMove (list 'La1i (bkM-nat 2)) (nvt d)) (NEq 1 2)) (sApp 'bankValue (list 'La1i (bkM-nat 1)) (nvi d)))))) (let ((IDX (list 'Lsyl 'bkM_wrapCong (list 'Taddeqd (rdx6 0) (list 'Lsyl 'Tmuleq2 (rcx6 0)))))) (let ((RD7 (list 'mpbid (list 'bkM_rdD 'sem_ceqidd (list 'opsSym IDX) 'sem_ceqidd) (H 0 13)))) (tac-bind (if (mm1-truthy set) (tac-bind (tac-bind (slot 0 7 (H 0 8)) (lambda (%v319) (tac-return (sApp 'p4t_loadD %v319 low0 (list 'Lsyl 'anl (ZA 0)) (list 'Lsyl 'anr (ZA 0)) (nu 0) (H 0 13))))) (lambda (ld7) (tac-bind (tac-bind (slot 0 7 (H 0 8)) (lambda (%v320) (tac-bind (adv 0 ld7 7 '(La1i tu8) (R7s 0) sM s7) (lambda (%v321) (pads 0 %v320 7 'u8 'u2 (R7s 0) sM %v321 padAbs))))) (lambda (%v322) (moveTo 0 7 %v322))))) (tac-bind (tac-bind (slot 0 7 (H 0 8)) (lambda (%v323) (tac-return (sApp 'p4t_ldxD %v323 RD7)))) (lambda (ldx) (tac-bind (tac-bind (slot 0 7 (H 0 8)) (lambda (%v324) (tac-bind (adv 0 ldx 7 '(La1i tu4) (R7s 0) sM s7) (lambda (%v325) (pads 0 %v324 7 'u4 '(Tb0 (Tb1 u1)) (R7s 0) sM %v325 padE4))))) (lambda (%v326) (moveTo 0 7 %v326)))))) (lambda (S8) (letrec ((ENC (lambda (d) (sApp 'wrW_ltAddR '(La1i bkS_enNat) '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) (list 'Lsyl 'anl (GA d)))))) (letrec ((CA (lambda (d) (if (mm1-truthy set) (sApp 'p4cK_caLt (H d 1) (H d 15) (H d 16)) (sApp 'p4cK_caLt (H d 1) '(La1i bkS_enNat) (ENC d)))))) (let ((WR0 (if (mm1-truthy set) (sApp 'p4t_storeW (H 0 1) (H 0 8) (H 0 15) (H 0 16) (wd (H 0 13))) (sApp 'p4t_storeW (H 0 1) (H 0 8) '(La1i bkS_enNat) (ENC 0) (wd (H 0 13)))))) (let ((WR (list 'Lsyl WR0 'anl))) (let ((rax7 (sApp 'bankValue '(La1i pZeroNat) (nu 1)))) (let ((caNlt (if (mm1-truthy set) (list 'Lsyl 'p4cP2_caNlt (H 1 15)) '(La1i (ax_mp bkS_enNat p4cP2_caNlt))))) (let ((mem2 (sApp 'p4c_wrMem (H 1 8) (list 'mpbird '(Lsyl p4t_cWr3 anr) WR) (list 'Lsyl 'anl (CA 1)) caNlt))) (letrec ((keep7 (lambda (j p) (list 'mEqTrd (sApp 'bkK_movO (list 'La1i (bkM-nat j)) (sApp 'x_putMove '(La1i pZeroNat) (nu 1)) (NEq j 0)) p)))) (letrec ((IDX8 (lambda () (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Taddeqd (keep7 2 (rdx6 1)) (list 'Lsyl 'Tmuleq2 (keep7 1 (rcx6 1))))) (H 1 14))))) (tac-bind (if (mm1-truthy set) (tac-bind (slot 1 8 (H 1 8)) (lambda (%v327) (tac-return (sApp 'p4t_stxW %v327 (list 'mpbid (list 'bkM_wrD '(La1i mEqId) (list 'opsSym (IDX8)) (list 'opsSym rax7)) WR))))) (tac-bind (slot 1 8 (H 1 8)) (lambda (%v328) (tac-return (sApp 'p4t_storeD %v328 low0 (list 'Lsyl 'anl (CA 1)) (list 'Lsyl 'anr (CA 1)) (list 'mpbid (list 'bkM_wrD '(La1i mEqId) '(La1i mEqId) (list 'opsSym rax7)) WR)))))) (lambda (st) (tac-bind (tac-bind (adv 1 st 8 (if (mm1-truthy set) '(La1i tu4) '(La1i tu8)) (R7s 1) '(Lsyl (!! iex w2) anr) (list 'Lsyl S8 'anl)) (lambda (%v329) (tac-return (list 'mpbird (sApp 'p4t_seenCongSM '(La1i mEqId) 'anr) %v329)))) (lambda (stw) (tac-bind (tac-bind (if (mm1-truthy set) (tac-bind (slot 1 8 mem2) (lambda (%v330) (pads 1 %v330 8 'u4 '(Tb0 (Tb1 u1)) (R7s 1) sM stw padE4))) (tac-bind (slot 1 8 mem2) (lambda (%v331) (pads 1 %v331 8 'u8 'u2 (R7s 1) sM stw padAbs)))) (lambda (%v332) (moveTo 1 8 %v332))) (lambda (s9) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call qn 9) (lambda (%v333) (p4t-eq '(Tb1 u4) %v333))) (lambda (%v334) (tac-return (list 'La1i %v334)))) (lambda (%v335) (tac-return (list 'Lsyl 'p4cLc_k_idx_4 %v335)))) (lambda (%v336) (tac-return (list 'Lsyl 'bkL_addrCong %v336)))) (lambda (%v337) (tac-return (list 'Lsyl 'p4t_seenCongP %v337)))) (lambda (%v338) (tac-return (list 'mpbird %v338 s9)))) (lambda (s9u) (tac-return (sExps nh (list 'Lmpd (list 'Lsyl 'bytes_materialize (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl WR0)))) (sElim '(w2) (list 'iand WR (list 'mpbid (sApp 'p4t_seenCongSM '(La1i mEqId) 'anr) s9u))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		# Template `get`: the native segment, loading the cell at the table address plus eight times the index
		(theorem F p4t_segGet
			((L D Y class) (p r set) (bound tr set) (j M T b m vi set) (bound f a x y k e set)
				(vt u (class e)))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_op f a k -> f = ir_fGet e -> a = ir_l2 x y -> p4c_mem L D m -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> a64_rd m (p4c_xa L (bk_en L j M T) y) vi -> a64_rd m (p4c_xa L (bk_en L j M T) x) vt -> paLT vi (bk_ncell (p4_old D)) -> a64_rd m (a64_wrap (pAdd vt (pMul u8 vi))) u -> a64_wr m (p4c_ca L (bk_en L j M T)) u (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 u) u8) /\ p4f_seen Y p r tr (bk_addr (p4c_idx L j M T (Tb1 u4))) (x_put (x_put (x_put (n1f_bank (x_put b x_rcx vi) x_rcx mz) x_rcx vi) x_rdx vt) x_rax u) (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 u) u8)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36) (p4t-segMem #false))))
		# Template `set`: the native segment, writing the encoded value into table cell `C`
		(theorem F p4t_segSet
			((L D Y class) (p r set) (bound tr set) (j M T b m vi vt vz set) (bound f a x y z k e set)
				(C class))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_eff f a k -> f = ir_eSet e -> a = ir_l3 x y z -> p4c_mem L D m -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> a64_rd m (p4c_xa L (bk_en L j M T) y) vi -> a64_rd m (p4c_xa L (bk_en L j M T) x) (p4c_enc L D (ir_tTable ir_w64 e) vt) -> paLT vi (bk_ncell (p4_old D)) -> a64_rd m (p4c_xa L (bk_en L j M T) z) (p4c_enc L D e vz) -> a64_wrap (pAdd (p4c_enc L D (ir_tTable ir_w64 e) vt) (pMul u8 vi)) = p4c_ca L C -> pNat C -> paLT C (bk_ncells (p4_old D)) -> a64_wr m (p4c_ca L C) (p4c_enc L D e vz) (seq_write m (p4cM_off L C) (wr_le64 (p4c_enc L D e vz)) u8) /\ p4f_seen Y p r tr (bk_addr (p4c_idx L j M T (Tb1 u4))) (x_put (x_put (x_put (n1f_bank (x_put b x_rcx vi) x_rcx mz) x_rcx vi) x_rdx (p4c_enc L D (ir_tTable ir_w64 e) vt)) x_rax (p4c_enc L D e vz)) (seq_write m (p4cM_off L C) (wr_le64 (p4c_enc L D e vz)) u8)"
			(mm1-proof (mm1-with-dummies (aux1) (p4t-segMem #true))))
		# The end of a straight-line node step: the native run at the next node's slot, the explicit next position, the source
		# successor's walk and outcomes give the goal from the hypothesis at the next slot
		(theorem F p4t_finStep
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g2 w2 s3 W z n k s s2 c o set) (B Q class))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_isOp (bk_node L j M T) \/ bk_isEff (bk_node L j M T) -> p4c_size L j M T = Q -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T Q)) B W -> ir_isSet B -> p4c_mem L D W -> p4c_here L D c0 j (bk_fwM M T) (bk_fwT T) g2 w2 s3 W -> zEmpty z -> zEmpty n -> ir_state z k g2 w2 n s2 -> bk_node L j (bk_fwM M T) (bk_fwT T) = k -> p4t_ready (bk_prog L) c s -> yReach (ir_int word_V (bk_prog L)) s s2 -> A. o (ir_out word_V (bk_prog L) s o <-> ir_out word_V (bk_prog L) s2 o) -> ir_out word_V (bk_prog L) s o -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M T Q) -> p4t_goal L D c0 Y p r tr o"
			(mm1-proof
				(let*
					((h
							(lambda (D i)
								(if (= D 0) (sH 20 i) (list 'Lsyl (sH 20 i) (mm1-apply-variadic p4t-p (p4t-ls D))))))
						(lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs))))
					(letrec ((H3 (lambda xs (mm1-apply-spread lv 1 1 xs))))
						(let ((t3k (list 'mEqTrd (H3 'anr 'anl) (h 1 14))))
							(let
								((st3 (list 'mpbid (list 'Lsyl 'sem_stCq (sApp 'bkS_demptyEq (H3 'anl 'anr) (h 1 12))) (list 'mpbid (list 'Lsyl 'sem_stCb (list 'Lsyl '(bi1i mSetEq) t3k)) (list 'mpbid (list 'Lsyl 'sem_stCp (sApp 'bkS_demptyEq (H3 'anl 'anl) (h 1 11))) (H3 'anr 'anr))))))
								(let ((s3s2 (sApp 'bkS_sstFun st3 (h 1 13)))) (let ((here2 (list 'Lsyl (list 'mpbid (list 'Lsyl 'p4cSc_hereCs s3s2) (h 1 10)) 'anl))) (let ((NX (sApp 'p4c_idxNext (list 'Lsyl 'anl (h 2 1)) (h 2 2) (h 2 3) (h 2 4) (h 2 5)))) (let ((eqK (list 'mEqTrd (list 'Lsyl 'p4cLc_k_idx_4 (list 'opsSym (h 2 6))) (list 'Lsyl 'anl NX)))) (let ((seenN (list 'mpbird (sApp 'p4t_seenCongSM (lv 2 2) '(La1i mEqId)) (list 'mpbid (list 'Lsyl 'p4t_seenCongP (list 'Lsyl 'bkL_addrCong eqK)) (h 2 7))))) (let ((NODE (sApp 'p4t_mkNode (h 2 1) (h 2 2) (list 'Lsyl 'anl (list 'Lsyl 'anr NX)) (list 'Lsyl 'anr (list 'Lsyl 'anr NX)) seenN (h 2 9) here2 (sApp 'p4t_readyStep (h 2 15) (h 2 16))))) (let ((OUT2 (list 'mpbid (list 'Lsyl '(!! eal o) (h 2 17)) (h 2 18)))) (let ((IH (list 'mpbid (list 'Lsyl 'p4t_qCong eqK) (h 2 20)))) (let ((GOAL (list 'Lmpd OUT2 (list 'Lmpd NODE (list 'Lmpd (h 2 19) (list 'Lsyl '(!! eal o) (list 'Lsyl '(!! eal s2) (list 'Lsyl '(!! eal c) IH)))))))) (refine (sExps 20 (list 'Lmpd (list 'Lsyl 'p4t_hereState (h 0 10)) (sElim '(z3 n3 t3) (list '!! 'opsUse 'b3 (h 1 8) GOAL))))))))))))))))))))
		# A table `set` node: the source successor with its outcomes and walk, and the walk to the state where the effect
		# applies to its collected arguments (the value first, then index and table)
		(theorem F p4t_rSet ((bound u d s2 o p cr q sr set) (P class) (e x y y3 a b c k t g w s z n set))
			#"zEmpty z -> zEmpty n -> ir_look g x a -> ir_look g y b -> ir_look g y3 c -> wW word_V c64 b -> ir_val word_V P e c -> E. u (table_cell w a b u /\ ir_val word_V P e u) -> t = ir_eff (ir_eSet e) (ir_l3 x y y3) k -> ir_state z t g w n s -> E. d E. s2 (((table_update w a b c d /\ ir_state z k g d n s2) /\ A. o (ir_out word_V P s o <-> ir_out word_V P s2 o)) /\ (yReach (ir_int word_V P) s s2 /\ E. p E. cr E. q E. sr ((((yT1 p /\ cr = ir_pair cz (ir_kEff (ir_eSet e) k)) /\ q = ir_pair c (ir_l3 b a w)) /\ ir_state p cr g w q sr) /\ yReach (ir_int word_V P) s sr)))"
			(mm1-proof
				(let* ((KS '(ir_pairIsSet ir_n1IsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))))
					(letrec
						((g
								(lambda (D h . xs) (mm1-apply-variadic p4t-p (sCat (p4t-ls D) (sCat (if (= h 1) (p4t-ls 9) (sCat (p4t-ls (- 10 h)) '(anr))) xs))))))
						(letrec ((lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs))))
							(let ((FE (lambda (D) (lv D 1))))
								(let ((SRC (sApp 'bkS_srcSet (g 1 1) (g 1 2) (g 1 3) (g 1 4) (g 1 5) (g 1 6) (g 1 7) (g 1 8) (g 1 9) (g 1 10)))) (let ((tf (list 'sylc 'bkS_deqR (g 2 9) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (FE 2) '(La1i mEqId)))))) (let ((ENTER (sApp '(p4t_sEnterE (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)))) (g 2 10) (g 2 1) tf))) (let ((ARG1 (sApp (list 'p4t_sArg '(ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)) KS) (lv 3 3 'anl 'anr 'anr) (lv 3 3 'anl 'anl 'anl) (lv 3 3 'anl 'anl 'anr) (g 3 3)))) (let ((ARG2 (sApp (list 'p4t_sArg '(ir_pairIsSet ir_setIsSet ir_czIsSet) KS) (lv 4 4 'anl 'anr) (lv 4 3 'anl 'anl 'anl) (lv 4 4 'anl 'anl 'anl) (g 4 4)))) (let ((ARG3 (sApp (list 'p4t_sArg 'ir_czIsSet KS) (lv 5 5 'anl 'anr) (lv 5 3 'anl 'anl 'anl) (lv 5 5 'anl 'anl 'anl) (g 5 5)))) (letrec ((L3 (lambda (D) (sApp 'p4t_l3 (lv D 3 'anl 'anr 'anl) (lv D 4 'anl 'anl 'anr) (lv D 5 'anl 'anl 'anr))))) (letrec ((QEQ (lambda (D) (list 'sylc 'ir_eqtr (list 'Lsyl '(bi1i ir_pairOp) (lv D 6 'anl 'anl 'anr)) (list 'sylc 'ir_pairEq '(La1i mEqId) (L3 D)))))) (letrec ((UPD (lambda (D) (lv D 2 'anl 'anl)))) (let ((EG (sApp 'bkS_beffGs (FE 6) (QEQ 6) (g 6 6) (g 6 7) (g 6 8)))) (let ((ER (list 'Lmpd '(La1i ax_6) (list '!! 'eximd 'u2 (list 'exp (list 'mpbird (sApp 'bkS_beffR (FE 7) (QEQ 7)) (list 'mpbird '(Lsyl bkS_btuCongD anr) (UPD 7)))))))) (let ((KEFF (sApp 'p4t_sKEff (lv 6 6 'anl 'anr) (lv 6 3 'anl 'anl 'anl) (lv 6 6 'anl 'anl 'anl) EG ER))) (letrec ((X7 (lambda xs (mm1-apply-spread lv 7 7 xs)))) (let ((UD (list 'sylc 'bkS_bupdFun (list 'mpbid (sApp 'bkS_beffR (FE 7) (QEQ 7)) (X7 'anl 'anl)) (UPD 7)))) (let ((ST (list 'mpbid (list 'Lsyl 'sem_stCw UD) (list 'mpbid (list 'Lsyl 'sem_stCq (sApp 'bkS_demptyEq (X7 'anl 'anr 'anl 'anr) (g 7 2))) (list 'mpbid (list 'Lsyl 'sem_stCp (sApp 'bkS_demptyEq (X7 'anl 'anr 'anl 'anl) (g 7 1))) (X7 'anl 'anr 'anr)))))) (let ((D2S2 (sApp 'bkS_sstFun ST (lv 7 2 'anl 'anr)))) (letrec ((R (lambda (p) (list 'Lsyl 'p4t_rStep p)))) (letrec ((RSR (lambda (D) (list 'sylc 'ir_reachTrans (list 'sylc 'ir_reachTrans (list 'sylc 'ir_reachTrans (R (lv D 3 'anr)) (R (lv D 4 'anr))) (R (lv D 5 'anr))) (R (lv D 6 'anr)))))) (let ((REACH (list 'mpbid (list 'Lsyl 'reachCongR D2S2) (list 'sylc 'ir_reachTrans (RSR 7) (R (X7 'anr)))))) (let ((CREQ (list 'sylc 'ir_eqtr (lv 6 6 'anl 'anl 'anl) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (FE 6) '(La1i mEqId))))))) (let ((BODYR (list 'iand (p4t-and (list 'iand (lv 6 3 'anl 'anl 'anl) CREQ) (QEQ 6) (lv 6 6 'anl 'anr)) (RSR 6)))) (let ((READY (list 'Lmpd ENTER (list '!! 'eximd 'p (sElim '(ce me de) (list 'Lmpd ARG1 (sElim '(ca ma da) (list 'Lmpd ARG2 (sElim '(cb mb db) (list 'Lmpd ARG3 (list '!! 'eximd 'cr (list '!! 'eximd 'q (list '!! 'eximd 'sr (list 'exp BODYR)))))))))))))) (let ((FIN (list 'iand (lv 7 2) (list 'iand REACH (list 'Lsyl READY (p4t-p 'anl 'anl 'anl 'anl 'anl)))))) (refine (sExps 10 (list '!! 'bkS_duse 'f '(ir_pairIsSet ir_n1IsSet ir_setIsSet) (list 'exp (list 'Lmpd SRC (list '!! 'eximd 'd (list '!! 'eximd 's2 (list 'exp (list 'Lmpd ENTER (sElim '(y0 ce me de) (list 'Lmpd ARG1 (sElim '(ca ma da) (list 'Lmpd ARG2 (sElim '(cb mb db) (list 'Lmpd ARG3 (sElim '(cc mc dc) (list 'Lmpd KEFF (sElim '(u2 z2 n2 d2) FIN)))))))))))))))))))))))))))))))))))))))))))))))
		# The argument walk of a table `set` alone: it reaches the state where the effect applies to its collected arguments
		(theorem F p4t_rArgs3 ((bound p cr q sr set) (V P class) (e x y y3 a b c k t g w s z n set))
			#"zEmpty z -> ir_look g x a -> ir_look g y b -> ir_look g y3 c -> t = ir_eff (ir_eSet e) (ir_l3 x y y3) k -> ir_state z t g w n s -> E. p E. cr E. q E. sr ((((yT1 p /\ cr = ir_pair cz (ir_kEff (ir_eSet e) k)) /\ q = ir_pair c (ir_l3 b a w)) /\ ir_state p cr g w q sr) /\ yReach (ir_int V P) s sr)"
			(mm1-proof
				(let* ((KS '(ir_pairIsSet ir_n1IsSet (ir_pairIsSet ir_setIsSet ir_setIsSet))))
					(letrec
						((g
								(lambda (D h . xs) (mm1-apply-variadic p4t-p (sCat (p4t-ls D) (sCat (if (= h 1) (p4t-ls 5) (sCat (p4t-ls (- 6 h)) '(anr))) xs))))))
						(letrec ((lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs))))
							(let
								((tf (list 'sylc 'bkS_deqR (g 1 5) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (lv 1 1) '(La1i mEqId))))))
								(let ((ENTER (sApp '(p4t_sEnterE (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)))) (g 1 6) (g 1 1) tf))) (let ((ARG1 (sApp (list 'p4t_sArg '(ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)) KS) (lv 2 2 'anl 'anr 'anr) (lv 2 2 'anl 'anl 'anl) (lv 2 2 'anl 'anl 'anr) (g 2 2)))) (let ((ARG2 (sApp (list 'p4t_sArg '(ir_pairIsSet ir_setIsSet ir_czIsSet) KS) (lv 3 3 'anl 'anr) (lv 3 2 'anl 'anl 'anl) (lv 3 3 'anl 'anl 'anl) (g 3 3)))) (let ((ARG3 (sApp (list 'p4t_sArg 'ir_czIsSet KS) (lv 4 4 'anl 'anr) (lv 4 2 'anl 'anl 'anl) (lv 4 4 'anl 'anl 'anl) (g 4 4)))) (let ((L3 (sApp 'p4t_l3 (lv 5 2 'anl 'anr 'anl) (lv 5 3 'anl 'anl 'anr) (lv 5 4 'anl 'anl 'anr)))) (let ((QEQ (list 'sylc 'ir_eqtr (list 'Lsyl '(bi1i ir_pairOp) (lv 5 5 'anl 'anl 'anr)) (list 'sylc 'ir_pairEq '(La1i mEqId) L3)))) (letrec ((R (lambda (p) (list 'Lsyl 'p4t_rStep p)))) (let ((RSR (list 'sylc 'ir_reachTrans (list 'sylc 'ir_reachTrans (list 'sylc 'ir_reachTrans (R (lv 5 2 'anr)) (R (lv 5 3 'anr))) (R (lv 5 4 'anr))) (R (lv 5 5 'anr))))) (let ((CREQ (list 'sylc 'ir_eqtr (lv 5 5 'anl 'anl 'anl) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (lv 5 1) '(La1i mEqId))))))) (let ((BODY (list 'iand (p4t-and (list 'iand (lv 5 2 'anl 'anl 'anl) CREQ) QEQ (lv 5 5 'anl 'anr)) RSR))) (refine (sExps 6 (list '!! 'bkS_duse 'f '(ir_pairIsSet ir_n1IsSet ir_setIsSet) (list 'exp (list 'Lmpd ENTER (list '!! 'eximd 'p (sElim '(ce me de) (list 'Lmpd ARG1 (sElim '(ca ma da) (list 'Lmpd ARG2 (sElim '(cb mb db) (list 'Lmpd ARG3 (list '!! 'eximd 'cr (list '!! 'eximd 'q (list '!! 'eximd 'sr (list 'exp BODY))))))))))))))))))))))))))))))))
		# `p4t_range` applies to a table `set` with the index its source actually collects (the second argument)
		(theorem F p4t_setIdx ((L D class) (c0 set) (bound c s z t g w n x y y3 a b cv e k set))
			#"p4t_range L D c0 -> yReach (bk_mach L) c0 c -> p4t_ready (bk_prog L) c s -> zEmpty z -> ir_look g x a -> ir_look g y b -> ir_look g y3 cv -> t = ir_eff (ir_eSet e) (ir_l3 x y y3) k -> ir_state z t g w n s -> word_below (bk_ncell (p4_old D)) b"
			(mm1-proof
				(let*
					((H (lambda (i) (list 'Lsyl (sH 9 i) 'anl)))
						(R (lambda xs (mm1-apply-variadic p4t-p 'anr xs))))
					(let ((ARGS (sApp 'p4t_rArgs3 (sH 9 4) (sH 9 5) (sH 9 6) (sH 9 7) (sH 9 8) (sH 9 9))))
						(let ((ready (sApp 'p4t_readyStep (H 3) (R 'anr))))
							(let
								((idx (sIexs '(p cr g w q k e a) (list 'iand (list 'iand (R 'anl 'anr) (R 'anl 'anl 'anl 'anl)) (list 'orrd (list 'iand (R 'anl 'anl 'anl 'anr) (list 'Lsyl '(!! iex cv) (R 'anl 'anl 'anr))))))))
								(refine (sExps 9 (list 'Lmpd ARGS (sElim '(p cr q sr) (list 'Lmpd idx (list 'Lmpd ready (list 'Lmpd (H 2) (list 'Lsyl '(!! eal b) (list 'Lsyl '(!! eal sr) (list 'Lsyl '(!! eal c) (H 1)))))))))))))))))
		# The source semantics of `get` in the form `p4t_rOp2` takes: the result is the cell `u`
		(theorem F p4t_hsG ((bound f m x set) (P class) (e a b u c w set))
			#"(wW word_V c64 b /\ (table_cell w a b u /\ ir_val word_V P e u)) /\ c =s u -> f = ir_fGet e -> m = ir_l3 b a w -> ir_opG word_V f m /\ (ir_opR word_V f m x /\ ir_gate word_V P f x <-> x =s c)"
			(mm1-proof
				(let* ((A (list 'Lsyl 'anl (sH 3 1))))
					(let
						((BH
								(sApp 'bkS_bhsG (list 'iand (list 'iand (list 'Lsyl 'anl A) (list 'Lsyl 'anrl A)) (list 'Lsyl 'anrr A)) (sH 3 2) (sH 3 3))))
						(with-dummies (aux1)
							(sExps 3
								(list 'iand (list 'Lsyl 'anl BH) (list 'bitrd (list 'Lsyl 'anr BH) (list 'Lsyl 'eqeq2 (list 'Lsyl 'eqcom (list 'Lsyl 'anr (sH 3 1))))))))))))
		(define (p4t-stepGet)
			(define h
				(lambda (D i)
					(if (= D 0) (sH 15 i) (list 'Lsyl (sH 15 i) (mm1-apply-variadic p4t-p (p4t-ls D))))))
			(define lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs)))
			(define (src D) (list 'Lsyl 'anl (h D 1)))
			(define (GA D) (sApp 'p4cP2_getA (src D) (h D 2) (h D 3) (h D 4) (h D 8) (h D 9) (h D 10)))
			(define (FX D . xs) (mm1-apply-spread lv D 1 xs))
			(define (FY D . xs) (mm1-apply-spread lv D 2 xs)) (define (lookX D) (FX D 'anl))
			(define (lookY D) (FY D 'anl)) (define (wbvi D) (list 'Lsyl 'p4cS_fvalW64 (FY D 'anr 'anl)))
			(define (wWvi D) (list 'Lsyl '(bi2i word_W64) (wbvi D)))
			(define (nvi D) (list 'Lsyl 'anl (list 'Lsyl 'bkP3_w64W (wbvi D))))
			(define (HS D . xs) (mm1-apply-spread lv D 3 xs))
			(define (nd0 D)
				(list 'mEqTrd (h D 8)
					(list 'sylc 'ir_pairEq '(La1i mEqId)
						(list 'sylc 'ir_pairEq (h D 9) (list 'sylc 'ir_pairEq (h D 10) '(La1i mEqId))))))
			(define (nd D) (list 'mEqTrd (HS D 'anr 'anl) (nd0 D)))
			(define (RANGE D)
				(sApp 'p4t_getIdx (h D 14) (h D 13) (h D 12) (HS D 'anl 'anl) (lookX D) (lookY D) (nd D)
					(HS D 'anr 'anr))) (define (ltvi D) (list 'Lsyl 'anr (RANGE D)))
			(define (RR D . xs) (mm1-apply-spread lv D 4 xs))
			(define (CU D . xs) (mm1-apply-spread lv D 5 xs))
			(define (VAL D)
				(sApp 'p4cS_fgetVal (src D) (list 'Lsyl 'anl (list 'Lsyl 'anrr (h D 7))) (RR D 'anl) (RR D 'anr 'anl)
					(RR D 'anr 'anr) (ltvi D) (CU D 'anl)))
			(define ROP
				(sApp '(p4t_rOp2 (ir_pairIsSet ir_n7IsSet ir_setIsSet) (La1i ax_6) p4t_hsG) (HS 5 'anl 'anl)
					(HS 5 'anl 'anr) (lookX 5) (lookY 5) (wWvi 5)
					(list 'iand (CU 5 'anl) (list 'Lsyl 'anr (VAL 5))) (nd 5) (HS 5 'anr 'anr)))
			(define (RB D . xs) (mm1-apply-spread lv D 6 xs))
			(define (rdY D) (list 'mpbid '(bkM_rdD sem_ceqidd sem_ceqidd (La1i p4cS_encW64)) (FY D 'anr 'anr)))
			(define (TIX D) (sApp 'p4cS_ftix (src D) (RR D 'anl) (RR D 'anr 'anl)))
			(define (ADDR D)
				(list 'mEqTrd
					(list 'Lsyl 'bkM_wrapCong
						(list 'Lsyl 'Taddeq1
							(list 'mEqTrd '(La1i p4cK_encT) (list 'Lsyl 'p4cLc_k_ta_2 (TIX D)))))
					(sApp 'p4cP2_cellAddr (h D 1) (RR D 'anl) (nvi D) (ltvi D))))
			(define (cellRd D)
				(list 'mpbid (list 'bkM_rdD 'sem_ceqidd (list 'opsSym (ADDR D)) 'sem_ceqidd) (CU D 'anr)))
			(define (SEG D)
				(sApp 'p4t_segGet (h D 1) (h D 2) (h D 3) (h D 4) (h D 8) (h D 9) (h D 10) (h D 6) (h D 5)
					(rdY D) (FX D 'anr 'anr) (ltvi D) (cellRd D)))
			(define (WRc D) (list 'mpbird (list 'Lsyl 'p4t_cWr3 (lv D 7)) (list 'Lsyl 'anl (SEG D))))
			(define ZOP (list 'mpbid (list 'Lsyl 'opCongA (RB 7 'anl 'anl 'anl)) (RB 7 'anl 'anl 'anr)))
			(define (c5 p) (list 'Lsyl p (sH 5 1)))
			(define STEP
				(list '!! 'iald 'z7
					(list '!! 'iald 'n7
						(list '!! 'iald 't7
							(sExps 5
								(sApp 'bkS_srcGet (sH 5 2) (sH 5 3) (c5 (lookX 7)) (c5 (lookY 7)) (c5 (wWvi 7)) (c5 (CU 7 'anl)) (c5 (list 'Lsyl 'anr (VAL 7))) (list 'mEqTrd (sH 5 4) (c5 (nd0 7))) (sH 5 5)))))))
			(define e8 '(opsSym (Lsyl (bi2i mSetEq) anl)))
			(define RES
				(sApp 'p4cS_fresI (h 7 8)
					(sOr 7 7
						(list '!! 'put 'e8
							(list 'exp
								(list 'iand (list 'mEqTrd (list 'Lsyl (h 7 9) 'anr) (list 'sylc 'ir_pairEq '(La1i mEqId) e8)) e8))))))
			(define Y8
				(list 'Lsyl '(!! iex e) (list 'iand RES (list 'iand (list 'Lsyl 'anl (VAL 7)) (WRc 7)))))
			(define NEXT
				(sApp 'p4t_advX (h 7 1) (h 7 3) (h 7 4) (h 7 7) (h 7 8) (list 'Lsyl 'anl (GA 7)) STEP ZOP Y8))
			(define (H3 . xs) (mm1-apply-spread lv 9 9 xs))
			(define t3k (list 'mEqTrd (H3 'anr 'anl) (sApp 'p4t_fnextOpS (h 9 3) (h 9 4) (h 9 8))))
			(define st3
				(list 'mpbid (list 'Lsyl 'sem_stCq (sApp 'bkS_demptyEq (H3 'anl 'anr) (HS 9 'anl 'anr)))
					(list 'mpbid (list 'Lsyl 'sem_stCb (list 'Lsyl '(bi1i mSetEq) t3k))
						(list 'mpbid
							(list 'Lsyl 'sem_stCp (sApp 'bkS_demptyEq (H3 'anl 'anl) (HS 9 'anl 'anl)))
							(H3 'anr 'anr))))) (define s3s2 (sApp 'bkS_sstFun st3 (RB 9 'anl 'anr 'anl)))
			(define here2 (list 'Lsyl (list 'mpbid (list 'Lsyl 'p4cSc_hereCs s3s2) (lv 9 8)) 'anl))
			(define NX
				(sApp 'p4c_idxNext (src 10) (h 10 2) (h 10 3) (h 10 4)
					(list 'orld (list 'Lsyl 'bkS_isOpI (h 10 8)))))
			(define eqK
				(list 'mEqTrd
					(list 'Lsyl 'p4cLc_k_idx_4
						(list 'opsSym (sApp 'p4t_getSize (h 10 8) (h 10 9) (h 10 10)))) (list 'Lsyl 'anl NX)))
			(define seenN
				(list 'mpbird (sApp 'p4t_seenCongSM (lv 10 10) (lv 10 7))
					(list 'mpbid (list 'Lsyl 'p4t_seenCongP (list 'Lsyl 'bkL_addrCong eqK))
						(list 'Lsyl 'anr (SEG 10)))))
			(define (ENC D)
				(sApp 'wrW_ltAddR '(La1i bkS_enNat) '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat)))
					(list 'Lsyl 'anl (GA D))))
			(define (CA D) (sApp 'p4cK_caLt (h D 1) '(La1i bkS_enNat) (ENC D)))
			(define mem2
				(sApp 'p4c_wrMem (h 10 6) (WRc 10) (list 'Lsyl 'anl (CA 10))
					'(La1i (ax_mp bkS_enNat p4cP2_caNlt))))
			(define NODE
				(sApp 'p4t_mkNode (h 10 1) (h 10 2) (list 'Lsyl 'anl (list 'Lsyl 'anr NX))
					(list 'Lsyl 'anr (list 'Lsyl 'anr NX)) seenN mem2 here2
					(sApp 'p4t_readyStep (h 10 12) (RB 10 'anr 'anl))))
			(define OUT2 (list 'mpbid (list 'Lsyl '(!! eal o) (RB 10 'anl 'anr 'anr)) (h 10 11)))
			(define IH (list 'mpbid (list 'Lsyl 'p4t_qCong eqK) (h 10 15)))
			(define GOAL
				(list 'Lmpd OUT2
					(list 'Lmpd NODE
						(list 'Lmpd (h 10 13)
							(list 'Lsyl '(!! eal o) (list 'Lsyl '(!! eal s2) (list 'Lsyl '(!! eal c) IH)))))))
			(define (ns n)
				(if (= n 0) '(La1i (bkLc_natSet pZeroNat)) (list 'La1i (list 'bkLc_natSet (bkM-nat n)))))
			(define (natS p) (list 'Lsyl 'bkLc_natSet p))
			(define (rdN p) (list 'Lsyl 'anl (list 'Lsyl 'bk_rdWord p)))
			(define R1 (sApp 'a64f_bankSet '(La1i ir_setIsSet) (ns 1) (natS (nvi 9))))
			(define R2
				(sApp 'a64f_bankSet
					(sApp 'a64f_bankSet R1 '(La1i (xi_natSet tu10)) '(La1i (xi_natSet pZeroNat))) (ns 1)
					'(La1i (xi_natSet pZeroNat))))
			(define R7
				(sApp 'a64f_bankSet
					(sApp 'a64f_bankSet (sApp 'a64f_bankSet R2 (ns 1) (natS (nvi 9))) (ns 2)
						(natS (rdN (FX 9 'anr 'anr)))) (ns 0) (natS (rdN (cellRd 9)))))
			(sExps 15
				(list 'Lmpd (sApp 'p4c_hereArg (h 0 7) (list 'Lsyl 'anrl (GA 0)))
					(sElim '(vt)
						(list 'Lmpd (sApp 'p4c_hereArg (h 1 7) (list 'Lsyl 'anrr (GA 1)))
							(sElim '(vi)
								(list 'Lmpd (list 'Lsyl 'p4t_hereState (h 2 7)) (sElim '(z n t) (list 'Lmpd (sApp 'p4cS_fgetH (h 3 7) (list 'Lsyl 'anrl (GA 3)) (lookX 3)) (sElim '(r9) (list 'Lmpd (sApp 'p4cP2_cellRd (src 4) (list 'Lsyl 'anrr (h 4 7)) (RR 4 'anl) (RR 4 'anr 'anl) (RR 4 'anr 'anr) (ltvi 4)) (sElim '(u) (list 'Lmpd ROP (sElim '(c9 g2 s2) (list 'Lmpd (list 'Lsyl 'bytes_materialize (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (SEG 6)))))) (sElim '(m2) (list 'Lmpd NEXT (sElim '(s3) (list 'Lmpd (list 'Lsyl 'p4t_hereState (lv 8 8)) (sElim '(z3 n3 t3) (list '!! 'opsUse 'b3 R7 GOAL)))))))))))))))))))))
		# Template `get`: the node step. `p4t_range` at the node's own lookups bounds the index, so the native bounds check
		# takes the in-range arm, and the cell read natively is the source's cell
		(theorem F p4t_stepGet
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s b m f a k e x y c o set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_op f a k -> f = ir_fGet e -> a = ir_l2 x y -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_range L D c0 -> p4t_q L D c0 Y p r tr (p4c_idx L j M T (Tb1 u4)) -> p4t_goal L D c0 Y p r tr o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21) (p4t-stepGet)))
		(define (p4t-stepSet)
			(define h
				(lambda (D i)
					(if (= D 0) (sH 15 i) (list 'Lsyl (sH 15 i) (mm1-apply-variadic p4t-p (p4t-ls D))))))
			(define lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs)))
			(define (src D) (list 'Lsyl 'anl (h D 1)))
			(define (nd0 D)
				(list 'mEqTrd (h D 8)
					(list 'sylc 'ir_pairEq '(La1i mEqId)
						(list 'sylc 'ir_pairEq (h D 9) (list 'sylc 'ir_pairEq (h D 10) '(La1i mEqId))))))
			(define (SA D) (sApp 'p4cS_fsetA (src D) (h D 2) (h D 3) (h D 4) (nd0 D)))
			(define (enLe D) (sApp 'p4cS_fenTab (src D) (h D 2) (h D 3) (h D 4) (list 'Lsyl 'anl (SA D))))
			(define (FX D . xs) (mm1-apply-spread lv D 1 xs))
			(define (FY D . xs) (mm1-apply-spread lv D 2 xs))
			(define (FZ D . xs) (mm1-apply-spread lv D 3 xs)) (define (lookX D) (FX D 'anl))
			(define (lookY D) (FY D 'anl)) (define (lookZ D) (FZ D 'anl))
			(define (wbvi D) (list 'Lsyl 'p4cS_fvalW64 (FY D 'anr 'anl)))
			(define (wWvi D) (list 'Lsyl '(bi2i word_W64) (wbvi D)))
			(define (nvi D) (list 'Lsyl 'anl (list 'Lsyl 'bkP3_w64W (wbvi D))))
			(define (ivz D) (list 'Lsyl 'p4cS_fvalIr (FZ D 'anr 'anl)))
			(define (HS D . xs) (mm1-apply-spread lv D 4 xs))
			(define (nd D) (list 'mEqTrd (HS D 'anr 'anl) (nd0 D)))
			(define (RANGE D)
				(sApp 'p4t_setIdx (h D 14) (h D 13) (h D 12) (HS D 'anl 'anl) (lookX D) (lookY D) (lookZ D)
					(nd D) (HS D 'anr 'anr))) (define (ltvi D) (list 'Lsyl 'anr (RANGE D)))
			(define (RR D . xs) (mm1-apply-spread lv D 5 xs))
			(define (CELL D)
				(sApp 'p4cS_fsetCell (src D) (list 'Lsyl 'anl (list 'Lsyl 'anrr (h D 7))) (RR D 'anl) (RR D 'anr 'anl)
					(RR D 'anr 'anr) (ltvi D)))
			(define RSET
				(sApp 'p4t_rSet (HS 5 'anl 'anl) (HS 5 'anl 'anr) (lookX 5) (lookY 5) (lookZ 5) (wWvi 5)
					(ivz 5) (CELL 5) (nd 5) (HS 5 'anr 'anr)))
			(define (RB D . xs) (mm1-apply-spread lv D 6 xs))
			(define (rdY D) (list 'mpbid '(bkM_rdD sem_ceqidd sem_ceqidd (La1i p4cS_encW64)) (FY D 'anr 'anr)))
			(define (TIX D) (sApp 'p4cS_ftix (src D) (RR D 'anl) (RR D 'anr 'anl)))
			(define (ADDR D)
				(list 'mEqTrd
					(list 'Lsyl 'bkM_wrapCong
						(list 'Lsyl 'Taddeq1
							(list 'mEqTrd '(La1i p4cK_encT) (list 'Lsyl 'p4cLc_k_ta_2 (TIX D)))))
					(sApp 'p4cP2_cellAddr (h D 1) (RR D 'anl) (nvi D) (ltvi D))))
			(define (nRNI D)
				(list 'sylc 'pAddNat
					(list 'sylc 'pMulNat (list 'Lsyl 'indNatCv (RR D 'anl 'anl)) '(La1i pTheNat)) (nvi D)))
			(define (natC D) (list 'sylc 'pAddNat '(La1i tu40) (nRNI D)))
			(define (ltC D)
				(sApp 'wrW_ltAddL (nRNI D) '(La1i tu40)
					(sApp 'bkS_fcellLt '(La1i pTheNat) (RR D 'anl 'anl) (RR D 'anl 'anr) (nvi D) (ltvi D))))
			(define (SEG D)
				(sApp 'p4t_segSet (h D 1) (h D 2) (h D 3) (h D 4) (h D 8) (h D 9) (h D 10) (h D 6) (h D 5)
					(rdY D) (FX D 'anr 'anr) (ltvi D) (FZ D 'anr 'anr) (ADDR D) (natC D) (ltC D)))
			(define (SG D . xs) (mm1-apply-spread lv D 7 xs))
			(define (WRc D) (list 'mpbird (list 'Lsyl 'p4t_cWr3 (lv D 8)) (SG D 'anl)))
			(define NEXT
				(sApp 'p4cS_fsetB (h 8 1) (h 8 2) (h 8 3) (h 8 4) (h 8 7) (nd0 8) (lookX 8) (lookY 8) (lookZ 8)
					(ltvi 8) (WRc 8) (RR 8 'anl) (RR 8 'anr 'anl) (RR 8 'anr 'anr) (ivz 8) (wWvi 8) (nvi 8)
					(RB 8 'anl 'anl 'anl) (CELL 8) (enLe 8)))
			(define CAC (sApp 'p4cK_caLt (h 9 1) (natC 9) (ltC 9)))
			(define mem2
				(sApp 'p4c_wrMem (h 9 6) (WRc 9) (list 'Lsyl 'anl CAC) (list 'Lsyl 'p4cP2_caNlt (natC 9))))
			(define ISEFF (list 'Lsyl '(!! iex f) (list 'Lsyl '(!! iex a) (list 'Lsyl '(!! iex k) (h 9 8)))))
			(define (ns n)
				(if (= n 0) '(La1i (bkLc_natSet pZeroNat)) (list 'La1i (list 'bkLc_natSet (bkM-nat n)))))
			(define (natS p) (list 'Lsyl 'bkLc_natSet p))
			(define (rdN p) (list 'Lsyl 'anl (list 'Lsyl 'bk_rdWord p)))
			(define R1 (sApp 'a64f_bankSet '(La1i ir_setIsSet) (ns 1) (natS (nvi 9))))
			(define R2
				(sApp 'a64f_bankSet
					(sApp 'a64f_bankSet R1 '(La1i (xi_natSet tu10)) '(La1i (xi_natSet pZeroNat))) (ns 1)
					'(La1i (xi_natSet pZeroNat))))
			(define R7
				(sApp 'a64f_bankSet
					(sApp 'a64f_bankSet (sApp 'a64f_bankSet R2 (ns 1) (natS (nvi 9))) (ns 2)
						(natS (rdN (FX 9 'anr 'anr)))) (ns 0) (natS (rdN (FZ 9 'anr 'anr)))))
			(define FIN
				(sApp 'p4t_finStep (h 9 1) (h 9 2) (h 9 3) (h 9 4) (list 'orrd ISEFF)
					(sApp 'p4t_setSize (h 9 8) (h 9 9) (h 9 10))
					(list 'mpbird (sApp 'p4t_seenCongSM '(La1i mEqId) (lv 9 8)) (SG 9 'anr)) R7 mem2 (lv 9 9)
					(HS 9 'anl 'anl) (HS 9 'anl 'anr) (RB 9 'anl 'anl 'anr)
					(sApp 'bkS_fnextEff (h 9 3) (h 9 4) (nd0 9)) (h 9 12) (RB 9 'anr 'anl) (RB 9 'anl 'anr)
					(h 9 11) (h 9 13) (h 9 15)))
			(sExps 15
				(list 'Lmpd (sApp 'p4c_hereArg (h 0 7) (list 'Lsyl 'anl (SA 0)))
					(sElim '(vt)
						(list 'Lmpd (sApp 'p4c_hereArg (h 1 7) (list 'Lsyl 'anrl (SA 1)))
							(sElim '(vi)
								(list 'Lmpd (sApp 'p4c_hereArg (h 2 7) (list 'Lsyl 'anrr (SA 2))) (sElim '(vz) (list 'Lmpd (list 'Lsyl 'p4t_hereState (h 3 7)) (sElim '(z0 n0 t0) (list 'Lmpd (sApp 'p4cS_fgetH (h 4 7) (list 'Lsyl 'anl (SA 4)) (lookX 4)) (sElim '(r9) (list 'Lmpd RSET (sElim '(d9 s2) (list 'Lmpd (SEG 6) (list 'exp (list 'Lmpd (list 'Lsyl 'bytes_materialize (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (SG 7 'anl))))) (sElim '(m2) (list 'Lmpd NEXT (sElim '(s3) FIN))))))))))))))))))))
		# Template `set`: the node step. `p4t_range` at the node's own lookups bounds the index; the native write lands in
		# the table cell, and the next node sees the source's updated world
		(theorem F p4t_stepSet
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s b m f a k e x y z c o set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_eff f a k -> f = ir_eSet e -> a = ir_l3 x y z -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_range L D c0 -> p4t_q L D c0 Y p r tr (p4c_idx L j M T (Tb1 u4)) -> p4t_goal L D c0 Y p r tr o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28) (p4t-stepSet)))))
