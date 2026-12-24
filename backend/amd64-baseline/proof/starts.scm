# At its start the process is ahead of the bottom at the start of block 0
(define-library (backend amd64-baseline proof starts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth fst snd num pS)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-ne bkM-add)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat)
		(prefix (only (logic word lia) F) logic/word/lia:)
		(prefix (only (backend amd64-baseline proof goconst) F) backend/amd64-baseline/proof/goconst:)
		(prefix (only (backend amd64-baseline proof file) F) backend/amd64-baseline/proof/file:)
		(prefix (only (backend amd64-baseline proof back) F) backend/amd64-baseline/proof/back:))
	(export F)
	(begin
		(define F (unit "backend/amd64-baseline/proof/starts"))
		(import-unit F backend/amd64-baseline/proof/goconst:F)
		(import-unit F backend/amd64-baseline/proof/file:F)
		(import-unit F backend/amd64-baseline/proof/back:F)
		(import-unit F logic/word/lia:F)
		(define same '(La1i mEqId))
		(define (s . xs) (string-concatenate xs))
		(define (tb n) (if (= n 0) "mz" (s (if (even? n) "(Tb0 " "(Tb1 ") (tb (quotient n 2)) ")")))
		(define entry 4194480)
		(define first (+ entry 10))
		(define step "(yb_step (sxd_prog B) L)")
		(define rel "(abl_rel (x_len V) V B L Ls)")

		# -- The 2 moves before block 0

		(define (load p c d) (s "a64_at W " p " mz " c " /\\ (cpu_four W " p " u1 /\\ cpu_d4 W " p " u1 = " d ")"))
		(theorem F abj_loadCg ((W P Q C E D class)) (s "P = Q /\\ C = E -> (" (load "P" "C" "D") " <-> " (load "Q" "E" "D") ")") '(:steps (by congr)))
		(theorem F abj_loadAt ((W P Q L C D class) (hl #"a64_low L") (hc #"C = pAdd x_movRax L"))
			(s "P = Q /\\ (" (load "P" "C" "D") ") -> (a64_low L /\\ a64_at W Q mz (pAdd x_movRax L)) /\\ (cpu_four W Q u1 /\\ cpu_d4 W Q u1 = D)")
			(let ((there '(mpbid (Lsyl abj_loadCg (iand anl (La1i hc))) anr))) `(iand (iand (La1i hl) (Lsyl anl ,there)) (Lsyl anr ,there))))
		(theorem F abj_proE ((W P class)) (s "abp_kPro W P -> (" (load "P" "cpu_xBB" "u10000000") ") /\\ (" (load "(pAdd P (Tb1 u2))" "cpu_xBC" "(pAdd u10000000 u10000)") ")") 'Lid)
		(theorem F abj_behind ((P class)) #"pNat P -> pNat (pAdd P (Tb1 u2)) /\ pAdd (pAdd P u1) u4 = pAdd P (Tb1 u2)"
			(proof (by lia)))
		(theorem F abj_atCodeI ((N W class) (p k set)) #"(xSet W /\ elf_image k N = W) /\ pNat p -> abl_atCode N W p k" 'Lid)
		(theorem F abj_movRax ((R S J V class) (hj #"~ x_rax = J")) #"x_movEffect R S J V /\ pNat (x_reg R x_rax) -> pNat (x_reg S x_rax)"
			'(mpbird (Lsyl bNatCong (Lsyl abl_movKeep (iand anl (La1i (iani pZeroNat hj))))) anr))
		(theorem F abj_goRegCg ((N X P R S K class)) #"R = S -> ((pNat (x_reg R x_rax) -> abl_go N X P R K) <-> (pNat (x_reg S x_rax) -> abl_go N X P S K))" '(:steps (by congr)))
		(theorem F abj_moves ((N X W class) (p q r k set) (bound e f u set))
			#"(((xSet W /\ elf_image k N = W) /\ (pNat p /\ q = pAdd p (Tb1 u2))) /\ abp_kPro W p) /\ (pNat (x_reg r x_rax) /\ A. u (pNat (x_reg u x_rax) -> abl_go N X (pAdd q (Tb1 u2)) u k)) -> abl_go N X p r k"
			(let* ((code (pth 'anl 'anl 'anl)) (p-nat (pth 'anl 'anl 'anr 'anl)) (q-is (pth 'anl 'anl 'anr 'anr)) (pro `(Lsyl abj_proE ,(pth 'anl 'anr)))
					(q-nat `(mpbird (Lsyl bNatCong ,q-is) (Lsyl anl (Lsyl abj_behind ,p-nat)))) (lift (λ (k p) `(Lsyl ,p ,(up k))))
					(low (λ (k) `(iani ,(bkM-nat k) ,(bkM-lt k 8)))) (add (λ (k) `(ax_mp ,(bkM-add 184 k) Teqcom)))
					(to (λ (eq p) `(mpbird (Lsyl abl_goEq (iand ,eq (iand ,same ,same))) ,p)))
					(rax `(Lsyl (abj_movRax ,(bkM-ne 0 4)) (iand anr (Lsyl (Lsyl (abj_movRax ,(bkM-ne 0 3)) (iand anr (Lsyl ,(pth 'anr 'anl) anl))) anl)))))
				`(!! abl_goEbx e (Lsyl abj_atCodeI (iand ,code ,p-nat)) (Lsyl (abj_loadAt ,(low 3) ,(add 3)) (iand ,same ,(fst pro))) ,same
					,(to (lift 1 (tr `(Lsyl anr (Lsyl abj_behind ,p-nat)) (sym q-is)))
						`(!! abl_goEsp f (Lsyl abj_atCodeI ,(lift 1 `(iand ,code ,q-nat))) (Lsyl (abj_loadAt ,(low 4) ,(add 4)) ,(lift 1 `(iand ,(sym q-is) ,(snd pro)))) ,same
							,(to (lift 2 `(Lsyl anr (Lsyl abj_behind ,q-nat)))
								`(Lmpd ,rax (Lsyl (!! get u (bi1d (Lsyl abj_goRegCg (bi2i mSetEq)))) ,(lift 2 (pth 'anr 'anr))))))))))

		# -- A block without parameters asks nothing of the registers

		(theorem F abj_wordsIs ((E R class) (bound y z set))
			#"abl_words E R <-> A. y A. z (sx_isNat y /\ bl_place E y = sx_pReg z -> (abl_home z /\ paLT (natv y) u1000) /\ x_word (x_reg R (natv z)))" 'biid)
		(theorem F abj_noPlace () #"sx_isList sxt_BTy sx_Nil -> sx_arg1 (bl_enter sx_Nil) = sx_noPlace"
			(let ((nil '(La1i sx_isList_Nil)) (set-of (λ (p) `(Lsyl sx_indSet ,p))))
				(tr `(Lsyl sxx_arg1Eq ,(mp* 'abl_paramsNil 'Lid (set-of `(La1i ,(sxb-isnat 1))) (set-of '(La1i bl_orderTy)) (set-of '(La1i sx_isPlaces_noPlace)) '(La1i sx_Nil_set)))
					'(La1i sx_arg1Node))))
		(theorem F abj_noWords ((R class) (bound y z set)) #"abl_words (sx_arg1 (bl_enter sx_Nil)) R"
			(let ((is (tr '(opsSym (Lsyl abl_pqaNo anl)) `(sylc bl_placeEq (opsSym (La1i (ax_mp sx_isList_Nil abj_noPlace))) ,same) 'anr)))
				`(mpbir (!! abj_wordsIs y z) (!! ax_gen y (!! ax_gen z
					(sylc absurd (La1i ,(sx-sym-ne 'pCell 'pReg)) ,(tr '(opsSym (La1i sx_headNode)) `(Lsyl sx_headEq ,is) '(La1i sx_headNode))))))))
		(theorem F abj_noAt ((Y T V class) (Q wff)) #"yb_at mz Y T V -> Q" '(Lsyl xNone (iand (La1i mEqId) Lid)))
		(theorem F abj_namesIs ((Ls S R K G class) (bound y t v n set))
			#"abl_names Ls S R K G <-> A. y A. t A. v (yb_at G y t v -> E. n (((sx_isNat n /\ natv n = y) /\ paLT y u1000) /\ (x_word v /\ abl_held (bl_place (sx_arg1 S) n) Ls R K n v)))" 'biid)
		(theorem F abj_noNames ((Ls S R K class) (bound y t v n set)) #"abl_names Ls S R K mz"
			'(mpbir (!! abj_namesIs y t v n) (!! ax_gen y (!! ax_gen t (!! ax_gen v abj_noAt)))))
		(theorem F abj_noWidths ((E class) (bound y t v n set)) #"abl_widths E mz"
			'(mpbir (!! abj_widthsIs y t v n) (iani (!! ax_gen y (!! ax_gen t (!! ax_gen v (!! ax_gen n (Lsyl abj_noAt anl)))))
				(mpbir (!! abj_typedIs y s t v) (!! ax_gen y (!! ax_gen s (Lsyl xNone (iand (La1i mEqId) Lid))))))))
		(theorem F abj_wordsCg ((R S T class)) #"S = T -> (abl_words (sx_arg1 (bl_enter S)) R <-> abl_words (sx_arg1 (bl_enter T)) R)" '(:steps (by congr)))

		# -- Block 0

		(define (code h j)
			(s "(abl_code V Ls sx_Nil (sx_arg2 " h ") (bl_enter (sx_arg1 " h ")) " j " mz /\\ abl_fits B (sx_arg2 " h ") (bl_enter (sx_arg1 " h ")) (ab_params (sx_arg1 " h ") (sx_B1 sx_Z)))"))
		(theorem F abj_firstAt ((V B L Ls class) (h set) (bound n u j z i w set))
			(s "abl_placedOk V B L Ls /\\ (pr mz h e. sxd_elems B /\\ pr mz " (tb first) " e. L) -> E. j ((pNat j /\\ x_addr j = " (tb first) ") /\\ " (code "h" "j") ")")
			(let* ((g (up 3)) (here (λ (p) `(mpbird (Lsyl abj_posCg ,(at 2 1)) (Lsyl ,p ,(up 2))))) (pos (pth 'anr 'anr 'anl 'anl))
					(is `(Lsyl (!! abj_isOne z) (iand ,(pth 'anr 'anl 'anr 'anl) (mpbird (Lsyl abj_inCg ,(pth 'anl 'anr)) (Lsyl ,(here (pth 'anr 'anr)) anl))))))
				`(!! opsUse i (La1i ,(num 0)) (!! opsUse w (La1i ,(num first))
					(Lmpd (Lmpd ,(here (pth 'anr 'anl)) (Lsyl (!! abj_blockAt n u j z) (Lsyl anl ,(up 2))))
						(!! opsElim n (!! opsElim u (!! eximd j (exp(iand (iand ,(fst pos) ,(tr (sym (snd pos)) (sym is) (pth 'anl 'anr))) ,(pth 'anr 'anr 'anr)))))))))))
		(theorem F abj_edge2 ((A B C D L class)) #"A = B /\ C = D -> (pr A C e. L <-> pr B D e. L)" '(:steps (by congr)))
		(theorem F abj_from1Cg ((S T class)) #"S = T -> sxd_from1 (sxd_ty S) = sxd_from1 (sxd_ty T)" '(:steps (by congr)))
		(theorem F abj_blockIs ((X class)) #"sxd_block X = pr (sxd_from1 (sxd_ty (sx_arg1 X))) (sxd_term (sx_arg2 X))" 'mEqId)
		(theorem F abj_firstProg ((B class) (h k set) (bound i w set))
			#"(sx_isList sxt_BBlock B /\ (pr mz h e. sxd_elems B /\ sx_arg1 h = sx_Nil)) /\ k = sxd_term (sx_arg2 h) -> pr mz (pr mz k) e. sxd_prog B"
			(let ((none (tr `(Lsyl abj_from1Cg ,(pth (up 3) 'anr 'anr)) '(La1i (Teqtr (ax_mp sxd_tyNil sxd_from1Eq) sxd_from1Z)))))
				`(!! opsUse i (La1i ,(num 0)) (!! opsUse w (La1i (xSetP ,(num 0) xSetS)) (mpbid (Lsyl abj_edge2 (iand ,(at 2 1) anr))
					,(mp* 'sxd_progAt (pth (up 3) 'anl) `(mpbird (Lsyl abj_posCg ,(at 2 1)) ,(pth (up 3) 'anr 'anl))
						(tr 'anr `(sylc xPairEq ,(sym none) ,(pth (up 2) 'anr)) (sym '(La1i abj_blockIs)))))))))

		# -- The process at its start

		(theorem F abj_regWordCg ((R J I class)) #"J = I -> (x_word (x_reg R J) <-> x_word (x_reg R I))" '(:steps (by congr)))
		(theorem F abj_stateRegs ((M P R class) (bound j set)) #"x_state M P R <-> (x_seq M /\ x_word P) /\ A. j (word_below (ms u10) j -> x_word (x_reg R j))" 'biid)
		(theorem F abj_startRax ((M P R class) (bound j set)) #"x_state M P R -> pNat (x_reg R x_rax)"
			(let ((below (mp* 'ordTrans '(La1i pZeroNat) `(La1i ,(bkM-lt 0 16)) `(La1i (ax_mp ,(bkM-nat 16) ordLtSuccSelf)))))
				`(Lsyl anl (!! opsUseNat j (La1i pZeroNat) (mpbid (Lsyl abj_regWordCg anrr)
					(Lmpd (iand (Lsyl anl anr) (mpbird (Lsyl word_ltCongL anrr) ,below)) (Lsyl (!! eal j) (Lsyl anr (Lsyl (bi1i (!! abj_stateRegs j)) anl)))))))))
		(theorem F abj_entryIs () (s "elf_entry = " (tb entry)) `(Teqtr (Taddeq2 (Teqtr (Taddeq2 ,(bkM-add 32 16)) ,(bkM-add 128 48))) ,(bkM-add 4194304 176)))
		(theorem F abj_proCg ((W P Q class)) #"P = Q -> (abp_kPro W P <-> abp_kPro W Q)" '(:steps (by congr)))
		(theorem F abj_memCg ((N K K2 M M2 class)) #"K = K2 /\ M = M2 -> (abp_mem N K M <-> abp_mem N K2 M2)" '(:steps (by congr)))
		(theorem F abj_imageCg ((N K K2 class)) #"K = K2 -> elf_image K N = elf_image K2 N" '(:steps (by congr)))
		(theorem F abj_procEq ((P Q R K K2 class)) #"P = Q /\ K = K2 -> elf_state P R K = elf_state Q R K2" '(:steps (by congr)))
		(theorem F abj_startM ((M N G J class)) #"M = N -> yb_state M G J = yb_state N G J" '(:steps (by congr)))
		(theorem F abj_startRun ((V B L Ls class) (a b h r j set) (bound k p q m q1 i1 r1 k1 c e f u y t v n set))
			(s "(((abl_bodiesOk V B L Ls /\\ sx_isBTerm (sx_arg2 h)) /\\ (((xSet V /\\ elf_file V) /\\ abp_kPro V elf_entry) /\\ sx_arg1 h = sx_Nil)) /\\ "
				"(((pNat j /\\ x_addr j = " (tb first) ") /\\ " (code "h" "j") ") /\\ (x_state V elf_entry r /\\ a = elf_state elf_entry r (elf_memory V)))) /\\ "
				"b = yb_state mz mz (sxd_term (sx_arg2 h)) -> abp_simAhead (elf_regStep (x_len V)) " step " " rel " a b")
			(let* ((g (up 4)) (k-is (at 4 1)) (p-is (at 4 2)) (q-is (at 4 3)) (m-is (at 4 4))
					(file (pth 'anl 'anl 'anr 'anl 'anl)) (none (pth 'anl 'anl 'anr 'anr)) (site (pth 'anl 'anr 'anl)) (from (pth 'anl 'anr 'anr))
					(fits `(Lsyl abj_fitsE ,(pth site 'anr 'anr))) (regs `(Lsyl anl (Lsyl anl (Lsyl (bi1i abl_regsParts) ,(pth fits 'anr 'anr)))))
					(own (λ (p) `(Lsyl ,p ,g))) (deep (λ (p) `(Lsyl ,p anl))) (body (λ (p) `(Lsyl ,p ,(up 2))))
					(p-entry (tr p-is '(La1i (ax_mp abj_entryIs Teqcom))))
					(q-next (tr q-is `(La1i (ax_mp ,(bkM-add entry 5) Teqcom)) (sym `(Lsyl Taddeq1 ,p-is))))
					(image (tr `(Lsyl abj_imageCg ,k-is) `(Lsyl elf_imageStart ,(own (pth file 'anr 'anl 'anl)))))
					(code `(iand ,(own (fst file)) ,image))
					(mem `(mpbird (Lsyl abj_memCg (iand ,k-is ,m-is)) (Lsyl abp_startMem ,(own (snd file)))))
					(end (tr `(Lsyl Taddeq1 ,q-is) `(La1i ,(bkM-add (+ entry 5) 5)) (sym (own (pth site 'anl 'anr)))))
					(at-body `(Lsyl abj_atBodyI (iand (iand (Lsyl sx_indSet ,(body (own regs))) (Lsyl sx_indSet ,(body (own (pth fits 'anl 'anr)))))
						(iand (iand (Lsyl abj_memI (iand (iand ,(body code) ,(body mem)) anr)) (iand ,(body (own (pth site 'anl 'anl))) ,(body (own (pth site 'anr 'anl)))))
							(iand (iand ,(body (own (pth site 'anr 'anr))) (La1i (!! abj_noWidths y t v n))) (iand (La1i (!! abj_noNames y t v n)) (mpbird (Lsyl abj_wordsCg ,(body (own none))) (La1i (!! abj_noWords y t))))))))))
				`(!! opsUse k (Lsyl abp_startSet ,(snd file)) (!! opsUse p (La1i ,(num entry)) (!! opsUse q (La1i ,(num (+ entry 5))) (!! opsUse m (La1i ,(num 0))
					(Lmpd (iand (iand ,(own (pth 'anl 'anl 'anl 'anl)) (iand ,(own (pth 'anl 'anl 'anl 'anr)) (La1i ,(num 0)))) ,(tr (own 'anr) (sym `(Lsyl abj_startM ,m-is))))
						(!! abj_viaBody q1 i1 r1 k1 (Lsyl (!! abj_goSure c) (iand
							(Lsyl (!! abj_moves e f u) (iand
								(iand (iand ,(deep code) (iand (mpbird (Lsyl bNatCong ,(deep p-is)) (La1i ,(bkM-nat entry))) ,(deep q-next))) (mpbird (Lsyl abj_proCg ,(deep p-entry)) ,(deep (own (pth 'anl 'anl 'anr 'anl 'anr)))))
								(iand (Lsyl (!! abj_startRax n) ,(deep (own (fst from)))) (!! iald u (exp (mpbird (Lsyl abl_goEq (iand ,(deep (deep end)) (iand ,same ,same)))
									(Lmpd ,at-body(Lsyl (!! abj_bodyGo i1 r1 k1) anlr))))))))
							,(deep (tr (own (snd from)) (sym `(Lsyl abj_procEq (iand ,p-entry ,k-is)))))))))))))))
		(theorem F abj_ybEq ((M G J T class)) #"J = T -> yb_state M G J = yb_state M G T" '(:steps (by congr)))
		(theorem F abj_firstTy((B class) (h set) (bound i set)) #"sx_isList sxt_BBlock B /\ pr mz h e. sxd_elems B -> sx_isBTerm (sx_arg2 h)"
			`(!! opsUse i (La1i ,(num 0)) (Lsyl anr (Lsyl abj_blockTy (iand (Lsyl anl anl) (mpbird (Lsyl abj_posCg anr) (Lsyl anr anl)))))))
		(theorem F pub abj_start ((V B L Ls class) (a h set) (bound b r j k set))
			(s "((abl_bodiesOk V B L Ls /\\ (sx_isList sxt_BBlock B /\\ abl_placedOk V B L Ls)) /\\ "
				"(((xSet V /\\ elf_file V) /\\ abp_kPro V elf_entry) /\\ ((pr mz h e. sxd_elems B /\\ sx_arg1 h = sx_Nil) /\\ pr mz " (tb first) " e. L))) /\\ "
				"a ec. elf_start V -> E. b (b ec. yb_start (sxd_prog B) /\\ abp_simAhead (elf_regStep (x_len V)) " step " " rel " a b)")
			(let* ((g (up 3)) (own (λ steps `(Lsyl ,(apply pth steps) ,g))) (blocks (own 'anl 'anl 'anr 'anl)) (block (own 'anl 'anr 'anr 'anl)) (term '(ax_mp sxd_trSet Lid)))
				`(Lmpd (Lsyl (bi1i (!! abp_topStartAt r)) anr) (!! opsElim r (exp
					(Lmpd (Lsyl (Lsyl (!! abj_firstAt n u j z i w) (iand ,(pth 'anl 'anr 'anr) (iand ,(pth 'anr 'anr 'anl 'anl) ,(pth 'anr 'anr 'anr)))) (Lsyl anl anl)) (!! opsElim j (exp
						(!! xPut b (xSetP ,(num 0) (xSetP ,(num 0) ,term)) (iand
							(Lsyl (bi2i (!! abp_topYbStartAt k)) (!! xPut k ,term (iand
								(Lsyl (!! abj_firstProg i w) (iand (Lsyl (iand ,blocks ,block) anl) anr))
								,(tr '(Lsyl anr anl) '(Lsyl abj_ybEq (opsSym anr))))))
							(Lsyl (!! abj_startRun k2 p q m q1 i1 r1 k1 c e f u y t v n) (iand (iand
								(iand (iand ,(own 'anl 'anl 'anl) (Lsyl (!! abj_firstTy i) (iand ,blocks (Lsyl anl ,block)))) (iand ,(own 'anl 'anr 'anl) (Lsyl anr ,block)))
								(iand ,(pth 'anl 'anr) (iand ,(pth 'anl 'anl 'anr 'anl 'anr) ,(pth 'anl 'anl 'anr 'anr)))) anr))))))))))))
))
