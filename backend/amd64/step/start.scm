(define-library (backend amd64 step start)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 step stepK) F) backend/amd64/step/stepK:)
		(prefix (only (backend amd64 step exec) F) backend/amd64/step/exec:)
		(prefix (only (backend amd64 step image) F) backend/amd64/step/image:)
		(prefix (only (backend amd64 step heap) F) backend/amd64/step/heap:)
		(prefix (only (backend amd64 block stepOp) F) backend/amd64/block/stepOp:)
		(prefix (only (backend amd64 block stepJA) F) backend/amd64/block/stepJA:)
		(only (model amd64 mem sem) bkM-add bkM-lt bkM-mul bkM-nat bkM-ne bkM-suc)
		(only (backend amd64 block exec) bkx-at bkx-v)
		(only (backend amd64 block sNode) bkA bkE bkS_nApp)
		(only (backend amd64 step inv) p4c-num p4c-paren p4c-st p4c-facts p4c-fact p4c-join)
		(only (backend amd64 step stepK) p4cK-sinj)
		(only (backend amd64 step table) p4cL-stE))
	(export F p4cT-slot p4cT-word)
	(begin
		(define F (unit "backend/amd64/step/start"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/step/stepK:F)
		(import-unit F backend/amd64/step/exec:F)
		(import-unit F backend/amd64/step/image:F)
		(import-unit F backend/amd64/step/heap:F)
		(import-unit F backend/amd64/block/stepOp:F)
		(import-unit F backend/amd64/block/stepJA:F)
		# The startup slots, helper prefix `p4cT_`
		(theorem F p4cT_okM ((L D class) (c0 tr p r m p2 r2 m2 t2 set) (bound t3 set))
			#"(x_mmapStep m p r p2 r2 m2 -> A. t3 (a64_cfg p2 r2 m2 tr t3 -> p4c_inv L D c0 tr t3)) -> a64_cfg p2 r2 m2 tr t2 /\ x_mmapStep m p r p2 r2 m2 -> p4c_inv L D c0 tr t2"
			'(exp @ Lmpd (Lsyl anl anr) @ Lsyl (!! get t3 @ bi1d @ imeqd bkK_cfgC p4cK_invC) @ Lmpd (Lsyl anr anr) anl))
		# A configuration with the image as memory, with neither `exit` nor write, whose instructions and `mmap` calls keep
		# the invariant
		(theorem F p4cT_nextM ((L D class) (c0 tr p r m t set) (bound t3 p2 r2 m2 b z d e set))
			#"a64_cfg p r m tr t -> A. b ~ x_exitStep m p r b -> ~ E. p2 E. r2 E. b E. z E. d E. e x_emitStep m p r p2 r2 b z d e -> A. p2 A. r2 A. m2 (p4_ins m p r p2 r2 m2 -> A. t3 (a64_cfg p2 r2 m2 tr t3 -> p4c_inv L D c0 tr t3)) -> A. p2 A. r2 A. m2 (x_mmapStep m p r p2 r2 m2 -> A. t3 (a64_cfg p2 r2 m2 tr t3 -> p4c_inv L D c0 tr t3)) -> m = p4c_image L D -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((cf (bkA 6 1)) (nx (bkA 6 2)) (ne (bkA 6 3)) (ok (bkA 6 4)) (mm (bkA 6 5)) (im (bkA 6 6))
						(each (λ (h th) `(exp (Lmpd anr (Lsyl (Lsyl (!! bkK_al2ex p2) (alimi (Lsyl (!! bkK_al2ex r2) (alimi (Lsyl (!! bkK_al2ex m2) (alimi ,th)))))) (anwll ,h)))))))
					(refine
						(bkE 6
							`(iand
								(!! iald t2 (exp (Lmpd (sylc p4c_stepCases (anwl ,cf) anr) (eord ,(each ok 'p4cK_okU) (eord (exp (sylc absurd (anwll ,ne) anr)) ,(each mm 'p4cT_okM))))))
								(iand (!! iald p3 (!! iald r3 (!! iald m3 (!! iald u (!! iald bit (exp (exp (sylc absurd (Lsyl (!! get b (bi1d (noteqd bkK_exitB))) (anwll ,nx)) (mpbird (bkS_Tsyl3 bkK_exitC (Lsyl anrl (Lsyl anr (sylc bk_cfgInj (anwll ,cf) anlr))) (Lsyl anl (sylc bk_cfgInj (anwll ,cf) anlr)) (Lsyl anl (Lsyl anr (sylc bk_cfgInj (anwll ,cf) anlr)))) anr))))))))) (sylc (!! p4cK_mmIm p3 r3 m3 u p2 r2 m2) ,cf ,im))))))))
		(theorem F p4cT_trapN ((M P N class)) #"x_trap M P N -> N = pAdd P u2"
			'(Lmpd Lid (eord (exp (Lsyl (absurd bkM_ne2a) (Lsyl anrl (Lsyl anr anr)))) (exp (Lsyl anrr (Lsyl anr anr))))))
		(theorem F p4cT_slotSys ((M P class)) #"bk_slot M P bk_eSys -> pNat P -> x_sysPrefix M P"
			(let ((at0 (bkx-at 'anl 0 (bkx-v 'bkMe_e2At0 15))) (at1 (bkx-at 'anl 1 (bkx-v 'bkMe_e2At1 5))) (z '(Dadd02 anr)))
				`(exp (iand (iand (mpbid (bkM_fetchD (La1i mEqId) ,z) (Lsyl anl ,at0)) (Lsyl anl ,at1))
					(iand (mEqTrd (Lsyl x_byteCong (opsSym ,z)) (Lsyl anr ,at0)) (opsSym (Lsyl anr ,at1)))))))
		(theorem F p4cT_sysAt ((M P class)) #"x_sysPrefix M P -> a64_at M P mz x_escape"
			(proof
				(fetched #"x_sysPrefix M P -> x_fetch M P" (Lsyl anl anl))
				(zero #"x_sysPrefix M P -> pAdd P mz = P" (Dadd02 (Lsyl ripNat (Lsyl anll fetched))))
				(octet #"x_sysPrefix M P -> x_byte M (pAdd P mz) = x_escape" (mEqTrd (Lsyl x_byteCong zero) (Lsyl anl anr)))
				(iand (mpbird (bkM_fetchD (La1i mEqId) zero) fetched) octet)))
		# `0F 05` is no byte instruction: `0F B6` at 0, else no `0F` at 0
		(theorem F p4cT_sysNew ((M P R N S M2 class)) #"x_sysPrefix M P -> ~ p4_new M P R N S M2"
			(let* ((call (λ (at) `(exp (sylc absurd (Lmpd (La1i ,(bkM-ne 182 5)) (Lsyl p4cX_noSysP ,at)) anl))))
					(esc (λ (b at) `(exp (sylc absurd (La1i ,(bkM-ne 15 b)) (bkM_atFun (Lsyl p4cT_sysAt anl) ,at)))))
					(rexW (esc 72 '(Lsyl anll (Lsyl anl (Lsyl anl anr))))))
				`(inotda (imp (eord ,(call '(Lsyl anlr (Lsyl anl (Lsyl anl anr))))
					(eord ,(esc 136 '(Lsyl anll (Lsyl anl anr)))
						(eord ,(call '(Lsyl anlr (Lsyl anl anr))) (eord ,rexW (eord ,rexW ,rexW)))))))))
		(theorem F p4cT_sysIns ((M P R N S M2 class)) #"x_sysPrefix M P -> ~ p4_ins M P R N S M2"
			'(Lsyl (bi2i notor) (iand (Lsyl bkM_tEsc p4cT_sysAt) p4cT_sysNew)))
		(theorem F p4cT_noExit ((M P R B class)) #"x_reg R x_rax = x_mmapNr -> ~ x_exitStep M P R B"
			`(inotda (sylc absurd (La1i ,(bkM-ne 9 60)) (mEqTrd (opsSym anl) (Lsyl anlr anr)))))
		(theorem F p4cT_noEmit ((M P R class) (bound p2 r2 b z d e set))
			#"x_reg R x_rax = x_mmapNr -> ~ E. p2 E. r2 E. b E. z E. d E. e x_emitStep M P R p2 r2 b z d e"
			`(!! nexd p2 @ !! nexd r2 @ !! nexd b @ !! nexd z @ !! nexd d @ !! nexd e @ inotda @ sylc absurd (La1i ,(bkM-ne 9 1))
				(mEqTrd (opsSym anl) (Lsyl bkM_emitRax anr))))
		(theorem F p4cT_keepO ((R S Z K class)) #"pNat K -> x_callEffect R S Z -> x_keep K -> x_reg S K = x_reg R K"
			(let* ((n '(noteqd (Teqeq1d anrr))) (keep `(mpbird (aneqd (aneqd ,n ,n) (aneqd ,n ,n)) (Lsyl ,(bkA 3 3) anl))))
				(bkE 3
					`(!! opsUseNat k ,(bkA 3 1)
						(mEqTrd (opsSym (Lsyl x_atCong anrr))
							(mEqTrd (Lmpd ,keep (Lsyl (!! eal k) (Lsyl anr (Lsyl ,(bkA 3 2) anl)))) (Lsyl x_atCong anrr)))))))
		(theorem F p4cT_callSt ((M N R S Z class) (bound i j set))
			#"x_seq M -> x_word N -> A. j (word_below (ms u10) j -> x_word (x_reg R j)) -> x_word Z -> x_callEffect R S Z -> x_state M N S"
			(letrec*
				((h (λ (k) (bkA 5 k))) (lift (λ (d t) (if (= d 0) t (lift (- d 1) (list 'anwl t)))))
					(ce (λ (d sel) `(Lsyl ,sel (Lsyl anl ,(lift d (h 5))))))
					(at (λ (d) (if (= d 0) 'anr (list 'Lsyl (at (- d 1)) 'anl))))
					(neg (λ (k) (at (- 4 k))))
					(kept `(mpbird (Lsyl bkK_wordC (Lmpd (iand (iand ,(neg 1) ,(neg 2)) (iand ,(neg 3) ,(neg 4))) (Lsyl (!! eal i) (Lsyl anr ,(lift 5 (h 5))))))
						(sylc bkK_regsAt ,(lift 5 (h 3)) ,(at 4))))
					(by (λ (d sel) `(exp (mpbird (Lsyl bkK_wordC (Lsyl x_atCong anr)) ,(ce d sel))))))
				(with-dummies (aux1 aux2 aux3 aux4) (bkE 5
					`(iand (iand ,(h 1) ,(h 2))
						(!! iald i (exp (casesd (exp (mpbird (Lsyl bkK_wordC (mEqTrd (Lsyl x_atCong anr) ,(ce 2 'anll))) ,(lift 2 (h 4))))
							(exp (casesd ,(by 3 'anlr) (exp (casesd ,(by 4 'anrl) (exp (casesd ,(by 5 'anrr) (exp ,kept)))))))))))))))
		(theorem F p4cT_regW ((M P R J class)) #"x_state M P R -> pNat J -> paLT J u10 -> x_word (x_reg R J)"
			(let* ((h (λ (k) (list 'anwl (bkA 3 k)))) (nj `(mpbird (Lsyl bNatCong anrr) ,(h 2)))
					(below `(iand (Lsyl anl anr)
						(bkS_Tsyl3 ordTrans ,nj (mpbird (Lsyl word_ltCongL anrr) ,(h 3)) (La1i (ax_mp ,(bkM-nat 16) ordLtSuccSelf))))))
				(bkE 3
					`(!! opsUseNat j ,(bkA 3 2)
						(mpbid (Lsyl bkK_wordC (Lsyl x_atCong anrr)) (Lmpd ,below (Lsyl (!! eal j) (Lsyl anr ,(h 1)))))))))
		(theorem F p4cT_outR ((L D class) (r s m set)) #"x_reg s x_rax = x_reg r x_rax -> p4c_sOut L D r m -> p4c_sOut L D s m"
			'(exp @ mpbird (imeqd (Teqeq1d anl) biidd) anr))
		(theorem F p4cT_leLt ((A B C class)) #"pNat A -> paLT B C -> word_le A B -> paLT A C"
			(let ((lt '(mpbird (Lsyl word_ltCongL (Lsyl anr anr)) (Lsyl anlr anl))))
				`(exp @ exp @ !! opsUse k anr @ Lmpd (sylc bkL_addLe (Lsyl anll anl) (Lsyl indNatCv (Lsyl anl anr))) @ eord
					(exp @ bkS_Tsyl3 ordTrans (anwl @ Lsyl anll anl) anr (anwl ,lt)) (exp @ mpbird (Lsyl word_ltCongL anr) (anwl ,lt)))))
		(theorem F p4cT_extLt ((L D class)) #"p4c_ok L D -> paLT (p4_extent (p4c_total L) D) u80000000"
			(let* ((ne '(Lsyl p4_extentNat (Lsyl anl p4cI_layout))) (nb `(La1i ,(bkM-nat 4194304)))
					(lt `(mpbird (Lsyl word_ltCongL (Daddcom ,ne ,nb)) anrl)))
				`(Lmpd (sylc bkL_addLe ,ne ,nb)
					(eord (exp (bkS_Tsyl3 ordTrans (anwl ,ne) anr (anwl ,lt))) (exp (mpbird (Lsyl word_ltCongL anr) (anwl ,lt)))))))
		# The mappings' address is a word: past the end of the file by less than a page
		(theorem F p4cT_maW ((L D class)) #"p4c_ok L D -> x_word (p4_ma (p4c_total L) D)"
			(let* ((parts '(Lsyl anl p4cI_layout)) (nf `(Lsyl p4_fileNat ,parts)) (ne `(Lsyl p4_extentNat ,parts))
					(le `(Lmpd (sylc word_compare ,ne ,nf) (eord (exp anr) (exp (sylc absurd (anwl (Lsyl p4_fileLe ,parts)) anr)))))
					(f31 (bkS_nApp 'p4cT_leLt (list nf 'p4cT_extLt le))) (spec `(Lsyl x_pageUpSpec ,nf))
					(npu `(Lsyl anll ,spec)) (n4 `(La1i ,(bkM-nat 4096))) (nb `(La1i ,(bkM-nat 4194304)))
					(pu `(bkS_Tsyl3 ordTrans ,npu (Lsyl anrr ,spec) (bkS_Tsyl3 bkP4_ltAddR ,nf ,n4 ,f31)))
					(ma `(mpbird (Lsyl word_ltCongL (Daddcom ,nb ,npu)) (bkS_Tsyl3 bkP4_ltAddR ,npu ,nb ,pu)))
					(sum `(Teqtr (ax_mp ,(bkM-add 2147483648 4096) Taddeq1) ,(bkM-add 2147487744 4194304)))
					(top `(mpbird (La1i (ax_mp ,sum word_ltCongL)) (La1i ,(bkM-lt 2151682048 18446744073709551616))))
					(nma `(sylc pAddNat ,nb ,npu)))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6) `(iand ,nma (bkS_Tsyl3 ordTrans ,nma ,ma ,top)))))
		# `G -> paLT n (p4c_total L)` for a startup slot `n`
		(define (p4cT-stLt n) `(La1i (ax_mp ,(bkM-lt n (length p4c-st)) (ax_mp ,(bkM-nat n) p4cL_stTotal))))
		# A slot in a startup phase or a node phase is a slot of the table
		(theorem F p4cT_paLt ((L D class) (c0 set) (K class) (r m set))
			#"p4c_pa L D c0 K r m -> p4c_ok L D -> paLT K (p4c_total L)"
			(let* ((lt p4cT-stLt)
					(leaf (λ (n) `(exp (mpbird (Lsyl word_ltCongL ,(if (null? (list-ref p4c-facts n)) 'anl '(Lsyl anl anl))) ,(lt n)))))
					(ls (map leaf (iota 0 1 (length p4c-facts))))
					(rng '(Lsyl anlr anl))
					(il (bkS_nApp 'p4c_idxLt (list '(Lsyl anl anr) `(Lsyl anll ,rng) `(Lsyl anlr ,rng) `(Lsyl anrl ,rng) `(Lsyl anrr ,rng)))))
				`(eori ,(fold (λ (acc x) (list 'eori acc x)) (car ls) (cdr ls))
					(!! eex j (!! eex M (!! eex T (!! eex q (exp (mpbird (Lsyl word_ltCongL (Lsyl anll anl)) (Lsyl anr ,il))))))))))
		# A `syscall` slot `k` with rax 9: an `mmap` call reaching the NOP padding, with the next slot's phase
		(theorem F p4cT_sysE ((L D class) (c0 tr p r m t k set) (bound p2 r2 m2 set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> pNat k -> paLT k (p4c_total L) -> x_at (p4c_E L D) k = bk_eSys -> p4c_mem L D m -> x_reg r x_rax = x_mmapNr -> m = p4c_image L D -> A. p2 A. r2 A. m2 (x_mmapStep m p r p2 r2 m2 -> x_seq m2 /\ (p4c_mem L D m2 /\ p4c_pa L D c0 (ms k) r2 m2)) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (λ (n) (bkA 10 n))) (V (λ (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl)))))
						(sl (bkS_nApp 'p4c_slotAt (list (h 1) (h 8) (h 5) (h 6))))
						(slot `(mpbid (bitrd (Lsyl bkK_k_bk_slot_1 (opsSym ,(h 4))) (Lsyl bkK_k_bk_slot_2 ,(h 7))) (Lsyl anl ,sl)))
						(np `(mpbird (Lsyl bNatCong ,(h 4)) (Lsyl bk_addrNat ,(h 5))))
						(sys `(sylc p4cT_slotSys ,slot ,np))
						(mms '(Lsyl anr anl)) (c2 `(Lmpd ,mms (Lsyl anr (Lsyl anl anl))))
						(eff `(Lsyl anl ,mms))
						(p2 `(mEqTrd (Lsyl p4cT_trapN (Lsyl anll ,eff)) (Lsyl Taddeq1 ,(V (h 4)))))
						(rip (bkS_nApp 'p4cK_ripLt (list (V (h 1)) (V (h 5)) (V (h 6)) '(La1i tu2) `(La1i ,(bkM-lt 2 10)))))
						(w `(mpbird (Lsyl bkK_wordC ,p2) (sylc bkK_31w (Lsyl anl ,rip) (Lsyl anr ,rip))))
						(st (bkS_nApp 'p4cT_callSt (list `(Lsyl anl ,c2) w `(Lsyl anr ,(V (h 3))) `(Lsyl anrr ,eff) `(Lsyl anrl ,eff))))
						(nops `(mpbird (sylc bkK_nopC ,(V (h 7)) (La1i mEqId)) (La1i (!! ax_gen i bk_padE2))))
						(pos (bkS_nApp 'p4cK_posPadA (list `(iand (Lsyl bkS_Tfin ,(V (h 5))) ,(V (h 6))) '(La1i tu2) `(La1i ,(bkM-lt 2 10)) p2 `(Lsyl anr ,(V sl)) nops `(Lsyl anrr ,c2))))
						(inv (bkS_nApp 'p4cK_invI (list 'anr st `(Lsyl anrl ,c2) pos)))
						(all (λ (t) `(!! iald p2 (!! iald r2 (!! iald m2 ,t)))))
						(mp3 '(al2imi (al2imi (al2imi (exp (Lmpd anr anl)))))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5)
						(bkE 10
							`(exp
								,(bkS_nApp 'p4cT_nextM
									(list `(anwl ,(h 2)) `(!! iald b (Lsyl p4cT_noExit (anwl ,(h 9)))) `(Lsyl p4cT_noEmit (anwl ,(h 9)))
										`(anwl ,(all `(exp (sylc absurd (Lsyl p4cT_sysIns (anwl ,sys)) anr))))
										`(sylc ,mp3 (anwl ,(all `(exp (exp (!! iald t3 (exp ,inv)))))) anr) `(anwl ,(h 10))))))))))
		# `SUB RCX, RAX` at slot `k`, reaching the NOP padding with the next slot's phase
		(theorem F p4cT_subE ((L D class) (c0 tr p r m t k set) (bound r2 set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> pNat k -> paLT k (p4c_total L) -> x_at (p4c_E L D) k = bk_eSub x_rax x_rcx -> p4c_mem L D m -> A. r2 (a64_arith r r2 x_rcx (x_reg r2 x_rcx) /\ (x_word (x_reg r2 x_rcx) /\ a64_wrap (pAdd (x_reg r x_rax) (x_reg r2 x_rcx)) = a64_wrap (x_reg r x_rcx)) -> p4c_pa L D c0 (ms k) r2 m) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (λ (n) (bkA 8 n))) (nk (h 5)) (lk (h 6)) (K (λ (x) (list 'Lsyl x '(Lsyl anl (Lsyl anl anl)))))
						(cr '(Lsyl anr (Lsyl anl anl))) (slot '(Lsyl anr anl)) (ins 'anr)
						(np `(mpbird (Lsyl bNatCong ,(h 4)) (Lsyl bk_addrNat ,nk)))
						(ex (bkS_nApp 'p4c_exSub (list slot '(La1i pZeroNat) `(La1i ,(bkM-lt 0 16)) '(La1i tu1) `(La1i ,(bkM-lt 1 16)) (K np) ins)))
						(p2 `(mEqTrd (Lsyl anll ,ex) (Lsyl Taddeq1 ,(K (h 4))))) (mm `(opsSym (Lsyl anlr ,ex)))
						(rip (bkS_nApp 'p4cK_ripLt (list (h 1) nk lk `(La1i ,(bkM-nat 3)) `(La1i ,(bkM-lt 3 10)))))
						(w `(mpbird (Lsyl bkK_wordC ,p2) (sylc bkK_31w (Lsyl anl ,(K rip)) (Lsyl anr ,(K rip)))))
						(st `(mpbid (Lsyl bkK_k_x_state_0 ,mm)
							,(bkS_nApp 'bkK_stArith (list `(Lsyl anll ,(K (h 3))) w `(Lsyl anr ,(K (h 3))) `(Lsyl anrl (Lsyl anr ,ex)) `(Lsyl anl (Lsyl anr ,ex))))))
						(ph `(mpbid (Lsyl p4cK_paM ,mm) (Lmpd (Lsyl anr ,ex) ,cr)))
						(sl (bkS_nApp 'p4c_slotAt (list (h 1) (h 8) nk lk)))
						(nops `(mpbird (sylc bkK_nopC ,(h 7) (La1i mEqId)) (La1i (!! ax_gen i bk_padE3))))
						(pos (bkS_nApp 'p4cK_posPadA (list (K `(iand (Lsyl bkS_Tfin ,nk) ,lk)) `(La1i ,(bkM-nat 3)) `(La1i ,(bkM-lt 3 10)) p2 (K `(Lsyl anr ,sl)) (K nops) ph)))
						(t1 `(!! alimd r2 (exp (!! iald p2 (!! iald m2 (exp (exp (iand (iand ,st (mpbid (Lsyl p4cK_mM ,mm) ,(K (h 8)))) ,pos)))))))))
					(with-dummies (aux1 aux2)
						(bkE 8
							`(exp ,(bkS_nApp 'p4cK_stepE (list `(anwl ,(h 1)) `(anwl ,(h 2)) `(anwl ,(h 4)) `(anwl ,nk) `(anwl ,lk) `(anwl ,(h 7)) `(anwl ,(h 8)) '(La1i bk_nsSub) `(Lsyl alcom (Lmpd anr (anwl ,t1)))))))))))
		# `JRCXZ +18` taken: at the slot 2 ahead
		(theorem F p4cT_jzZ ((L D class) (c0 p r m k p2 r2 m2 set))
			#"p4c_ok L D -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> pNat k -> r2 = r -> m2 = m -> p2 = pAdd (pAdd p u2) (Tb0 (Tb1 u4)) -> p4c_pa L D c0 (pAdd k u2) r m -> (x_state m2 p2 r2 /\ p4c_mem L D m2) /\ p4cK_pos L D c0 p2 r2 m2"
			(mm1-proof
				(let* ((h (λ (n) (bkA 9 n))) (na `(Lsyl bk_addrNat ,(h 5))) (n2 `(sylc pAddNat ,(h 5) (La1i tu2))) (mm `(opsSym ,(h 7)))
						(rip (bkS_nApp 'p4cK_ripLt (list (h 1) n2 (bkS_nApp 'p4cT_paLt (list (h 9) (h 1))) '(La1i pZeroNat) `(La1i ,(bkM-lt 0 10)))))
						(p2 `(mEqTrd ,(h 8) (mEqTrd (Lsyl Taddeq1 (Lsyl Taddeq1 ,(h 4))) (mEqTrd (Daddass ,na (La1i tu2) (La1i ,(bkM-nat 18))) (mEqTrd (La1i (ax_mp (Teqtr ,(bkM-add 2 18) (Teqcom ,(bkM-mul 10 2))) Taddeq2)) (sylc bk_addrPlus ,(h 5) (La1i tu2)))))))
						(w `(mpbird (Lsyl bkK_wordC (mEqTrd ,p2 (opsSym (Dadd02 (Lsyl bk_addrNat ,n2))))) (sylc bkK_31w (Lsyl anl ,rip) (Lsyl anr ,rip)))))
					(with-dummies (aux1 aux2)
						(bkE 9
							`(iand (iand (mpbid (Lsyl bkK_k_x_state_0 ,mm) ,(bkS_nApp 'bkK_stSame (list `(Lsyl anll ,(h 2)) w `(Lsyl anr ,(h 2)) (h 6)))) (mpbid (Lsyl p4cK_mM ,mm) ,(h 3)))
								(!! opsUseNat k2 ,n2 ,(bkS_nApp 'p4cK_posSlotA (list `(mEqTrd (anwl ,p2) (Lsyl bkLc_k_bk_addr_0 (opsSym anrr))) `(mpbid (Lsyl p4cK_paC (opsSym anrr)) (anwl (mpbid (Lsyl p4cK_paM ,mm) (mpbid (Lsyl p4cK_paR (opsSym ,(h 6))) ,(h 9))))))))))))))
		# Not taken: in the padding before the next slot
		(theorem F p4cT_jzN ((L D class) (c0 p r m k p2 r2 m2 set) (bound i set))
			#"p4c_ok L D -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> word_below (p4c_total L) k -> bytes_seq (x_at (p4c_E L D) k) bk_ten -> A. i (pNat i -> ~ paLT i u2 -> paLT i bk_ten -> x_at (x_at (p4c_E L D) k) i = bk_nopB) -> r2 = r -> m2 = m -> p2 = pAdd p u2 -> p4c_pa L D c0 (ms k) r m -> (x_state m2 p2 r2 /\ p4c_mem L D m2) /\ p4cK_pos L D c0 p2 r2 m2"
			(mm1-proof
				(let* ((h (λ (n) (bkA 11 n))) (nk `(Lsyl indNatCv (Lsyl anl ,(h 5)))) (mm `(opsSym ,(h 9)))
						(rip (bkS_nApp 'p4cK_ripLt (list (h 1) nk `(Lsyl anr ,(h 5)) '(La1i tu2) `(La1i ,(bkM-lt 2 10)))))
						(p2 `(mEqTrd ,(h 10) (Lsyl Taddeq1 ,(h 4))))
						(w `(mpbird (Lsyl bkK_wordC ,p2) (sylc bkK_31w (Lsyl anl ,rip) (Lsyl anr ,rip)))))
					(with-dummies (aux1 aux2)
						(bkE 11
							`(iand (iand (mpbid (Lsyl bkK_k_x_state_0 ,mm) ,(bkS_nApp 'bkK_stSame (list `(Lsyl anll ,(h 2)) w `(Lsyl anr ,(h 2)) (h 8)))) (mpbid (Lsyl p4cK_mM ,mm) ,(h 3)))
								,(bkS_nApp 'p4cK_posPadA (list (h 5) '(La1i tu2) `(La1i ,(bkM-lt 2 10)) p2 (h 6) (h 7) `(mpbid (Lsyl p4cK_paM ,mm) (mpbid (Lsyl p4cK_paR (opsSym ,(h 8))) ,(h 11)))))))))))
		# The check `JRCXZ +18`: to the slot 2 ahead when rcx is 0, else into the padding before the next slot
		(theorem F p4cT_jzE ((L D class) (c0 tr p r m t k set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p = bk_addr k -> pNat k -> paLT k (p4c_total L) -> x_at (p4c_E L D) k = bk_eJrcxz (Tb0 (Tb1 u4)) -> p4c_mem L D m -> (x_reg r x_rcx = mz -> p4c_pa L D c0 (pAdd k u2) r m) -> (~ x_reg r x_rcx = mz -> p4c_pa L D c0 (ms k) r m) -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (λ (n) (bkA 10 n))) (nk (h 5)) (lk (h 6)) (na `(Lsyl bk_addrNat ,nk))
						(sl (bkS_nApp 'p4c_slotAt (list (h 1) (h 8) nk lk))) (np `(mpbird (Lsyl bNatCong ,(h 4)) ,na))
						(rl (bkS_nApp 'p4cK_ripLt (list (h 1) nk lk '(La1i pZeroNat) `(La1i ,(bkM-lt 0 10)))))
						(pl `(mpbird (Lsyl word_ltCongL (mEqTrd ,(h 4) (opsSym (Dadd02 ,na)))) (Lsyl anr ,rl)))
						(K (λ (x) (list 'Lsyl x '(Lsyl anl anl)))) (Z (λ (x) (list 'Lsyl x 'anl)))
						(ex (bkS_nApp 'p4c_exJrcxz (list '(Lsyl anr anl) `(La1i ,(bkM-nat 18)) `(La1i ,(bkM-lt 18 128)) (K np) (K pl) 'anr)))
						(sr `(Lsyl anll ,ex)) (mm `(Lsyl anlr ,ex))
						(cz `(exp ,(bkS_nApp 'p4cT_jzZ (list (Z (K (h 1))) (Z (K (h 3))) (Z (K (h 8))) (Z (K (h 4))) (Z (K nk)) (Z sr) (Z mm) '(Lsyl anr anr) `(Lmpd (Lsyl anl anr) ,(Z (K (h 9))))))))
						(nops `(mpbird (sylc bkK_nopC ,(h 7) (La1i mEqId)) (La1i (!! ax_gen i bk_padE2))))
						(cn `(exp ,(bkS_nApp 'p4cT_jzN (list (Z (K (h 1))) (Z (K (h 3))) (Z (K (h 8))) (Z (K (h 4))) (Z (K `(iand (Lsyl bkS_Tfin ,nk) ,lk))) (Z (K `(Lsyl anr ,sl))) (Z (K nops)) (Z sr) (Z mm) '(Lsyl anr anr) `(Lmpd (Lsyl anl anr) ,(Z (K (h 10)))))))))
					(refine
						(bkE 10
							(bkS_nApp 'p4cK_stepE (list (h 1) (h 2) (h 4) nk lk (h 7) (h 8) '(La1i bk_nsJrcxz)
								`(!! iald p2 (!! iald r2 (!! iald m2 (exp (exp (Lmpd (Lsyl anr ,ex) (eord ,cz ,cn))))))))))))))
		(theorem F p4cT_ud2No ((M P R class) (bound p2 r2 b z d e set))
			#"a64_at M P u1 x_ud2b -> ~ E. p2 E. r2 E. b E. z E. d E. e x_emitStep M P R p2 r2 b z d e"
			`(Lsyl anr (sylc (! p4cX_noExit M P R x_ud2b mz p2 r2 b z d e) Lid (La1i ,(bkM-ne 11 5)))))
		# A `ud2` slot: no step, no `exit`
		(theorem F p4cT_ud2E ((L D class) (c0 tr p r m t k set))
			#"p4c_ok L D -> a64_cfg p r m tr t -> p = bk_addr k -> pNat k -> paLT k (p4c_total L) -> x_at (p4c_E L D) k = p4_eUd2 -> p4c_mem L D m -> p4c_next L D c0 tr t"
			(mm1-proof
				(let* ((h (λ (n) (bkA 7 n))) (sl (bkS_nApp 'p4c_slotAt (list (h 1) (h 7) (h 4) (h 5))))
						(slot `(mpbid (bitrd (Lsyl bkK_k_bk_slot_1 (opsSym ,(h 3))) (Lsyl bkK_k_bk_slot_2 ,(h 6))) (Lsyl anl ,sl)))
						(at1 (bkx-at slot 1 (bkx-v 'bkMe_e2At1 11)))
						(ud `(iand ,(bkx-at slot 0 (bkx-v 'bkMe_e2At0 15)) ,at1))
						(nx `(sylc p4cX_noExit ,at1 (La1i ,(bkM-ne 11 5)))))
					(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10)
						(bkE 7
							(bkS_nApp 'p4cK_next
								(list (h 2) `(!! iald b (Lsyl anl ,nx)) `(Lsyl p4cT_ud2No ,at1) `(Lsyl p4c_noMmap (Lsyl x_ud2Sys ,ud))
									`(!! iald p2 (!! iald r2 (!! iald m2 (exp (sylc absurd (Lsyl x_ud2Ins (anwl ,ud)) anr))))))))))))
		(define (p4cT-slot k) (string->symbol (string-append "p4cT_s" (number->string k))))
		(define (p4cT-index x l) (let loop ((l l) (i 0)) (if (eq? (car l) x) i (loop (cdr l) (+ i 1)))))
		# The proof of fact `f` from the proof `h` of the facts `fs`
		(define (p4cT-get fs f h)
			(let* ((n (length fs)) (i (p4cT-index f fs))
					(t (let loop ((d (if (= i 0) (- n 1) (- n 1 i))) (t h)) (if (= d 0) t (loop (- d 1) (list 'Lsyl 'anl t))))))
				(if (= i 0) t (list 'Lsyl 'anr t))))
		(define (p4cT-and ts) (fold (λ (acc t) (list 'iand acc t)) (car ts) (cdr ts)))
		(define (p4cT-reg f)
			(case f
				((rax9) "x_rax") ((rdi) "x_rdi") ((rsiR rsiX) "x_rsi") ((rdx0 rdxW) "x_rdx") ((r10R r10C) "x_r10") ((r9) "x_r9")
				((rcx) "x_rcx") (else #f)))
		(define (p4cT-num g)
			(cdr (assoc g '(("x_rax" . 0) ("x_rcx" . 1) ("x_rdx" . 2) ("x_rsi" . 6) ("x_rdi" . 7) ("x_r9" . 9) ("x_r10" . 10) ("x_r11" . 11)))))
		(define (p4cT-keep n) `(iani (iani ,(bkM-ne n 0) ,(bkM-ne n 1)) (iani ,(bkM-ne n 11) ,(bkM-ne n 16))))
		# Slot `j`'s phase from the proofs `ts` of its facts, as `p4c_pa` at `K` with `K = j` by `e`
		(define (p4cT-pa j e ts)
			`(mpbird (Lsyl p4cK_paC ,e)
				(Lsyl orl ,(p4cK-sinj j (if (null? ts) '(La1i mEqId) `(iand (La1i mEqId) ,(p4cT-and ts)))))))
		# The next slot's phase, `ke` proving `k` is slot `n`
		(define (p4cT-suc n ke ts) (p4cT-pa (+ n 1) `(mEqTrd (Lsyl Tsuceq ,ke) (La1i ,(bkM-suc n))) ts))
		(define (p4cT-word x h1)
			(let ((small (λ (n) `(La1i (ax_mp ,(bkM-lt n 2147483648) (ax_mp ,(bkM-nat n) bkK_31w)))))
					(sum (λ (l) (let loop ((l l))
						(if (null? (cddr l)) (bkM-add (car l) (cadr l))
							`(Teqtr (ax_mp ,(loop (cdr l)) Taddeq2) ,(bkM-add (car l) (apply + (cdr l)))))))))
				(cond
					((assoc x '(("mz" . 0) ("x_mmapNr" . 9) ("x_protRW" . 3))) => (λ (p) (small (cdr p))))
					((assoc x '(("x_mapReserve" 1048576 16384 32 2) ("x_mapCommit" 32 16 2)))
						=> (λ (p) `(mpbird (La1i (ax_mp ,(sum (cdr p)) bkK_wordC)) ,(small (apply + (cdr p))))))
					((equal? x "p4_rend (p4c_total L) D") `(Lsyl (Lsyl anl anrr) ,h1))
					((equal? x "p4_extent (p4c_total L) D") `(Lsyl (sylc bkK_31w (Lsyl p4_extentNat (Lsyl anl p4cI_layout)) p4cT_extLt) ,h1))
					((equal? x "p4_ma (p4c_total L) D") `(Lsyl p4cT_maW ,h1))
					(else (error "p4cT-word: no word proof for" x)))))
		# Bound variables left open: a `mov` by a kept register's index unless only `out` follows; an `mmap` by the state's, a commit also by the growth's
		(define (p4cT-aux k)
			(let ((nx (if (< (+ k 1) (length p4c-facts)) (list-ref p4c-facts (+ k 1)) '())))
				(take '(aux1 aux2)
					(case (car (list-ref p4c-st k))
						((mov) (if (equal? nx '(out)) 0 1)) ((sys) (if (memq 'rdx0 (list-ref p4c-facts k)) 1 2)) (else 0)))))
		(define (p4cT-proof k)
			(let* ((s (list-ref p4c-st k)) (fs (list-ref p4c-facts k)) (nx (if (< (+ k 1) (length p4c-facts)) (list-ref p4c-facts (+ k 1)) '()))
					(n (+ 6 (if (= k 19) 1 0) (if (null? fs) 0 1))) (h (λ (i) (bkA n i))) (fh (h n))
					(get (λ (f t) (p4cT-get fs f t)))
					(ke (λ (d) (let loop ((d d) (t (h 6))) (if (= d 0) t (loop (- d 1) (list 'anwl t))))))
					(suc (λ (d ts) (p4cT-suc k (ke d) ts)))
					(nk `(mpbird (Lsyl bNatCong ,(h 6)) (La1i ,(bkM-nat k))))
					(lk `(mpbird (Lsyl word_ltCongL ,(h 6)) ,(p4cT-stLt k)))
					(ek `(mEqTrd (Lsyl x_atCong ,(h 6)) (La1i ,(p4cL-stE k))))
					(base (list (h 1) (h 2) (h 3) (h 5) nk lk ek (h 4))))
				(with-dummies ,(p4cT-aux k) (bkE n
					(case (car s)
						((mov)
							(let* ((g (cadr s)) (gn (p4cT-num g)) (up (λ (t) (list 'anwl t)))
									(o (λ (j) (bkS_nApp 'bkK_movO (list `(La1i ,(bkM-nat j)) 'anr `(La1i ,(bkM-ne j gn))))))
									(fact (λ (f)
										(cond
											((equal? (p4cT-reg f) g) '(Lsyl anl anr))
											((eq? f 'I) (get 'I (up fh)))
											((eq? f 'out) `(sylc p4cT_outR ,(o 0) ,(get 'out (up fh))))
											(else `(mEqTrd ,(o (p4cT-num (p4cT-reg f))) ,(get f (up fh))))))))
								(bkS_nApp 'p4cK_movIE
									(append base (list `(La1i ,(bkM-nat gn)) `(La1i ,(bkM-lt gn 16)) (p4cT-word (caddr s) (h 1))
										`(!! iald r2 (exp ,(suc 1 (map fact nx)))))))))
						((sys)
							(let* ((u2 (λ (t) `(Lsyl ,t (Lsyl anl anl)))) (u3 (λ (t) `(Lsyl ,t (Lsyl anl (Lsyl anl anl)))))
									(ce '(Lsyl anrl (Lsyl anl (Lsyl anr anl)))) (rdx '(Lsyl anlr (Lsyl anl anr)))
									(seq (λ (u e) `(mpbird (Lsyl bkK_k_x_seq_0 ,e) (Lsyl anll ,(u (h 3))))))
									(mem (λ (u e) `(mpbird (Lsyl p4cK_mM ,e) ,(u (h 4)))))
									(no (λ (a b f) `(sylc absurd (La1i ,(bkM-ne a b)) (mEqTrd (opsSym ,(u2 (get f fh))) ,rdx))))
									(cases
										(if (memq 'rdx0 fs)
											(let* ((e '(Lsyl anr anr)) (o (λ (j) (bkS_nApp 'p4cT_keepO (list `(La1i ,(bkM-nat j)) ce `(La1i ,(p4cT-keep j)))))))
												`(eord
													(exp (iand ,(seq u2 e) (iand ,(mem u2 e)
														,(suc 2 (list `(mEqTrd ,e ,(u2 (get 'I fh))) `(mEqTrd ,(o 7) ,(u2 (get 'rdi fh))) `(mEqTrd ,(o 9) ,(u2 (get 'r9 fh))))))))
													(exp ,(no 0 3 'rdx0))))
											(let* ((gr `(mpbid (p4cX_grownD ,(u3 (get 'I fh)) ,(u3 (get 'rsiX fh))) (Lsyl anr anr)))
													(e '(Lsyl anl anr))
													(fail `(exp (sylc absurd (Lsyl anr (Lsyl anr anl)) (mEqTrd anr (opsSym (anwl ,(u3 (get 'rdi fh)))))))))
												`(eord (exp ,(no 3 0 'rdxW))
													(exp (Lmpd (Lsyl anr anr)
														(eord
															(exp (iand (Lsyl anll ,gr) (iand (sylc p4c_grownMem ,(u3 (h 1)) ,gr) ,(suc 3 (list `(exp (anwl ,gr)))))))
															(exp (iand ,(seq u3 e) (iand ,(mem u3 e) ,(suc 3 (list fail)))))))))))))
								(bkS_nApp 'p4cT_sysE
									(append base (list (get 'rax9 fh) (get 'I fh) `(!! iald p2 (!! iald r2 (!! iald m2 (exp (Lmpd (Lsyl anr anr) ,cases))))))))))
						((sub)
							(let* ((ar '(Lsyl anl anr)) (up (λ (t) (list 'anwl t)))
									(o (λ (j) `(mEqTrd ,(bkS_nApp 'bkP3_arO (list `(La1i ,(bkM-nat j)) ar `(La1i ,(bkM-ne j 1)) `(La1i ,(bkM-ne j 16)))) ,(up (get (if (= j 7) 'rdi 'r9) fh)))))
									(ts
										(if (memq 'rdi nx) (list (up (get 'I fh)) (o 7) (o 9))
											(let* ((u2 (λ (t) `(Lsyl ,t (Lsyl anl anl)))) (sf '(Lsyl anr anl))
													(wr (bkS_nApp 'p4cT_regW (list (u2 (h 3)) '(La1i pZeroNat) `(La1i ,(bkM-lt 0 16)))))
													(id (λ (x) `(sylc bkM_wrapId (Lsyl anl ,x) (Lsyl anr ,x))))
													(ma `(mEqTrd (opsSym ,(id wr))
														(mEqTrd (Lsyl bkM_wrapCong (opsSym (mEqTrd (Taddeq2d anr) (Dadd02 (Lsyl anl ,wr)))))
															(mEqTrd (Lsyl anrr ,sf) (mEqTrd (Lsyl bkM_wrapCong ,(u2 (get 'rcx fh))) ,(id `(Lsyl p4cT_maW ,(u2 (h 1))))))))))
												(list `(exp (Lmpd ,ma ,(u2 (get 'out fh)))))))))
								(bkS_nApp 'p4cT_subE (append base (list `(!! iald r2 (exp ,(suc 1 ts))))))))
						((jrcxz)
							(let* ((e2 `(mEqTrd (Lsyl Taddeq1 ,(ke 1)) (La1i ,(bkM-add k 2))))
									(taken
										(if (= k 19)
											`(mpbird (Lsyl p4cK_paC ,e2) (Lsyl orr (Lmpd (Lmpd anr (anwl ,fh)) (anwl ,(h 7)))))
											(p4cT-pa (+ k 2) e2 (list `(anwl ,fh))))))
								(bkS_nApp 'p4cT_jzE (append base (list `(exp ,taken) `(exp ,(suc 1 '())))))))
						(else (bkS_nApp 'p4cT_ud2E (list (h 1) (h 2) (h 5) nk lk ek (h 4)))))))))
		# Each startup slot `k` from its facts, generated from the slot table; `k` is a variable, its numeral a hypothesis
		(define (p4cT-stmt k)
			(let ((fs (list-ref p4c-facts k)))
				(string-append "p4c_ok L D -> a64_cfg p r m tr t -> x_state m p r -> p4c_mem L D m -> p = bk_addr k -> k = " (p4c-paren (p4c-num k)) " -> "
					(if (= k 19) "(x_grown (p4c_image L D) (p4_extent (p4c_total L) D) m -> p4c_ph L D c0 p4_k0 r m) -> " "")
					(if (null? fs) "" (string-append (p4c-paren (p4c-join " /\\ " (map p4c-fact fs))) " -> "))
					"p4c_next L D c0 tr t")))
		(theorem F p4cT_s0 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 0) (p4cT-proof 0))
		(theorem F p4cT_s1 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 1) (p4cT-proof 1))
		(theorem F p4cT_s2 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 2) (p4cT-proof 2))
		(theorem F p4cT_s3 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 3) (p4cT-proof 3))
		(theorem F p4cT_s4 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 4) (p4cT-proof 4))
		(theorem F p4cT_s5 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 5) (p4cT-proof 5))
		(theorem F p4cT_s6 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 6) (p4cT-proof 6))
		(theorem F p4cT_s7 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 7) (p4cT-proof 7))
		(theorem F p4cT_s8 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 8) (p4cT-proof 8))
		(theorem F p4cT_s9 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 9) (p4cT-proof 9))
		(theorem F p4cT_s10 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 10) (p4cT-proof 10))
		(theorem F p4cT_s11 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 11) (p4cT-proof 11))
		(theorem F p4cT_s12 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 12) (p4cT-proof 12))
		(theorem F p4cT_s13 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 13) (p4cT-proof 13))
		(theorem F p4cT_s14 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 14) (p4cT-proof 14))
		(theorem F p4cT_s15 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 15) (p4cT-proof 15))
		(theorem F p4cT_s16 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 16) (p4cT-proof 16))
		(theorem F p4cT_s17 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 17) (p4cT-proof 17))
		(theorem F p4cT_s18 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 18) (p4cT-proof 18))
		(theorem F p4cT_s19 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 19) (p4cT-proof 19))
		(theorem F p4cT_s20 ((L D class) (c0 tr p r m t k set)) (p4cT-stmt 20) (p4cT-proof 20))))
