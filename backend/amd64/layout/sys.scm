(define-library (backend amd64 layout sys)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 layout isa) F) backend/amd64/layout/isa:)
		(only (model amd64 mem sem) bkM-ne bkM-nat bkM-suc bkM-lt))
	(export F)
	(begin
		(define F (unit "backend/amd64/layout/sys"))
		(import-unit F backend/amd64/layout/isa:F)
		# Linux syscalls beyond R2.1.1's `write` and `exit`, and the instruction a failed startup stops on. amd64 syscall
		# ABI: number in rax, arguments in rdi, rsi, rdx, r10, r8, r9, result in rax, rcx and r11 clobbered
		(def F x_r9 () class #"Tb1 u4")
		(def F x_r10 () class #"Tb0 (Tb1 (Tb0 u1))")
		(def F x_mmapNr () class #"Tb1 u4")
		# `PROT_READ | PROT_WRITE`
		(def F x_protRW () class #"Tb1 u1")
		# `MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_FIXED_NOREPLACE`
		(def F x_mapReserve () class #"pAdd u100000 (pAdd u4000 (pAdd u20 u2))")
		# `MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED`
		(def F x_mapCommit () class #"pAdd u20 (pAdd u10 u2)")
		# The least multiple of the page size 4096 not below `X`
		(def F x_pageUp ((X class) (dummy y q set)) class
			#"pThe (pAb y (E. q (pNat q /\ y = pMul u1000 q) /\ (~ paLT y X /\ paLT y (pAdd X u1000))))")
		(theorem F x_puCong ((X A B class) (bound q set))
			#"A = B -> (E. q (pNat q /\ A = pMul u1000 q) /\ (~ paLT A X /\ paLT A (pAdd X u1000)) <-> E. q (pNat q /\ B = pMul u1000 q) /\ (~ paLT B X /\ paLT B (pAdd X u1000)))"
			'(aneqd (!! exeqd q (aneq2d Teqeq1)) (aneqd (noteqd word_ltCongL) word_ltCongL)))
		(theorem F x_puAt ((X class) (y set) (bound r q set))
			#"finiteNat y -> (pEl y (pAb r (E. q (pNat q /\ r = pMul u1000 q) /\ (~ paLT r X /\ paLT r (pAdd X u1000)))) <-> E. q (pNat q /\ y = pMul u1000 q) /\ (~ paLT y X /\ paLT y (pAdd X u1000)))"
			'(syl5bb (bitr bElCv (!! mBeta r @ aneqd bFin (Lsyl (!! x_puCong q) (bi2i mSetEq)))) bian1))
		# With `J + 1 = 4096`, `Y` in `[X, X + 4096)` is `X + J` less a remainder below 4096
		(theorem F x_puGap
			((G wff) (X J Y class) (bound d e a set) (nx #"G -> pNat X") (nj #"G -> pNat J") (kj #"G -> ms J = u1000")
				(ny #"G -> pNat Y") (ge #"G -> ~ paLT Y X") (lt #"G -> paLT Y (pAdd X u1000)"))
			#"G -> E. d (finiteNat d /\ (paLT d u1000 /\ pAdd Y d = pAdd X J))"
			(let* ((g '(Lsyl anl anll)) (nX `(Lsyl nx ,g)) (nJ `(Lsyl nj ,g)) (kJ `(Lsyl kj ,g)) (nY `(Lsyl ny ,g))
					(nd '(Lsyl indNatCv (Lsyl anl (Lsyl anr anll)))) (ne '(Lsyl indNatCv (Lsyl anl anr)))
					(eq `(mpbid (sylc pPeano2 (sylc pAddNat ,nY ,nd) (sylc pAddNat ,nX ,nJ))
						(mEqTrd (opsSym (DaddS1 ,nY ,nd))
							(mEqTrd (Lsyl anr (Lsyl anr anll)) (mEqTrd (Taddeq2d (opsSym ,kJ)) (DaddS2 ,nX ,nJ))))))
					(ed `(wrLe_cancelD (sylc pAddNat ,ne ,nd) ,nJ ,nX
						(mEqTrd (opsSym (Daddass ,nX ,ne ,nd)) (mEqTrd (Lsyl Taddeq1 (Lsyl anr anr)) ,eq))))
					(de `(mEqTrd (Daddcom ,nd ,ne) ,ed))
					(le `(mpbid (oreqd (Lsyl ordLtCongR ,de) (Lsyl Teqeq2 ,de)) (sylc bkL_addLe ,nd ,ne)))
					(lt4 `(mpbid (Lsyl ordLtCongR ,kJ) (mpbird (sylc xi_ltSucc ,nd ,nJ) ,le))))
				`(!! opsUse a lt @ Lmpd (Lsyl (sylc word_compare ny nx) anl) @ eord
					(exp @ !! opsUse e anr @ Lsyl
						(!! put d @ exp @ mpbird
							(Lsyl (aneqd bFin (Lsyl (aneqd word_ltCongL (Lsyl Teqeq1 Taddeq2)) (bi2i mSetEq))) anl) anr)
						(iand (Lsyl anl (Lsyl anr anll)) (iand ,lt4 ,eq)))
					(exp @ sylc absurd (Lsyl ge anll) anr))))
		(theorem F x_puRemQ
			((G wff) (X J Y Q class) (bound r a b set) (nx #"G -> pNat X") (nj #"G -> pNat J") (kj #"G -> ms J = u1000")
				(ny #"G -> pNat Y") (nq #"G -> pNat Q") (yq #"G -> Y = pMul u1000 Q") (ge #"G -> ~ paLT Y X")
				(lt #"G -> paLT Y (pAdd X u1000)"))
			#"G -> E. r (finiteNat r /\ (paRem (pAdd X J) u1000 r /\ pAdd Y r = pAdd X J))"
			(let* ((er '(Lsyl anrr (Lsyl anr anl)))
					(quo `(!! opsUseNat b (Lsyl nq anl) @ Lsyl (!! iex b) @ iand (Lsyl anl anr)
						(mEqTrd (Lsyl Taddeq1 (mEqTrd (Lsyl Tmuleq1 (Lsyl anr anr))
							(mEqTrd (Dmulcom (Lsyl nq anll) (La1i tu1000)) (opsSym (Lsyl yq anll))))) ,er))))
				`(Lmpd (!! x_puGap r a b nx nj kj ny ge lt)
					(!! eximd r @ exp @ iand (Lsyl anl anr) (iand (iand (Lsyl anrl anr) ,quo) (Lsyl anrr anr))))))
		(theorem F x_puRem ((X J Y class) (bound r q set))
			#"((pNat X /\ pNat J) /\ (ms J = u1000 /\ pNat Y)) /\ (E. q (pNat q /\ Y = pMul u1000 q) /\ (~ paLT Y X /\ paLT Y (pAdd X u1000))) -> E. r (finiteNat r /\ (paRem (pAdd X J) u1000 r /\ pAdd Y r = pAdd X J))"
			'(Lmpd (iand anl (Lsyl anr anr))
				(Lsyl (!! eex q @ Lcom12 @ exp @ !! x_puRemQ r aux1 aux2 (Lsyl anll anll) (Lsyl anlr anll) (Lsyl anrl anll)
					(Lsyl anrr anll) (Lsyl anl anr) (Lsyl anr anr) (Lsyl anl anlr) (Lsyl anr anlr)) (Lsyl anl anr))))
		(theorem F x_puUniq
			((X J Y Z class) (bound q r s set) (nj #"pNat J") (kj #"ms J = u1000"))
			#"((pNat X /\ pNat Y) /\ pNat Z) /\ ((E. q (pNat q /\ Y = pMul u1000 q) /\ (~ paLT Y X /\ paLT Y (pAdd X u1000))) /\ (E. q (pNat q /\ Z = pMul u1000 q) /\ (~ paLT Z X /\ paLT Z (pAdd X u1000)))) -> Y = Z"
			(let* ((nY '(Lsyl (Lsyl anr anll) anll)) (nZ '(Lsyl (Lsyl anr anl) anll))
					(nr '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl)))) (ns '(Lsyl indNatCv (Lsyl anl anr)))
					(rs `(word_uniqueD (La1i tu1000) ,nr ,ns (Lsyl anrl (Lsyl anr anl)) (Lsyl anrl anr))))
				`(!! opsUse r (Lsyl (!! x_puRem r q)
						(iand (iand (iand (Lsyl anl anll) (La1i nj)) (iand (La1i kj) (Lsyl anr anll))) anrl)) @ !! opsUse s
					(Lsyl (!! x_puRem s q)
						(iand (iand (iand (Lsyl anl (Lsyl anll anl)) (La1i nj)) (iand (La1i kj) (Lsyl anr anll))) (Lsyl anrr anl))) @
					wrLe_cancelD ,nY ,nZ ,nr
						(mEqTrd (Daddcom ,nr ,nY) (mEqTrd (Lsyl anrr (Lsyl anr anl))
							(mEqTrd (opsSym (mEqTrd (Taddeq2d ,rs) (Lsyl anrr anr))) (Daddcom ,nZ ,nr)))))))
		(theorem F x_puEq ((X R class) (bound q set))
			#"pNat X /\ (pNat R /\ (E. q (pNat q /\ R = pMul u1000 q) /\ (~ paLT R X /\ paLT R (pAdd X u1000)))) -> x_pageUp X = R"
			`(sylc (!! pTheid x) anrl @ !! iald y @ exp @ bitrd (Lsyl (!! x_puAt r q) anr) @ bitrd
				(ibid
					(exp @ Lsyl (!! x_puUniq q aux1 aux2 ,(bkM-nat 4095) ,(bkM-suc 4095))
						(iand (iand (iand (Lsyl anl anll) (Lsyl bNatCv anlr)) (Lsyl anrl anll)) (iand anr (Lsyl anrr anll))))
					(exp @ mpbird (Lsyl (!! x_puCong q) anr) (Lsyl anrr anll)))
				(bicomd (Lsyl bSingleAt anr))))
		(theorem F x_puNotLt
			((G wff) (X J R S class) (bound d set) (nx #"G -> pNat X") (nj #"G -> pNat J") (kj #"G -> ms J = u1000")
				(nr #"G -> pNat R") (ns #"G -> pNat S") (lt #"G -> paLT S u1000") (e #"G -> pAdd R S = pAdd X J"))
			#"G -> ~ paLT R X"
			(let* ((nR '(Lsyl nr anll)) (nS '(Lsyl ns anll)) (nJ '(Lsyl nj anll)) (nd '(Lsyl indNatCv (Lsyl anl anr)))
					(ch `(mEqTrd (Lsyl e anll) (mEqTrd (Lsyl Taddeq1 (opsSym (Lsyl anr anr)))
						(mEqTrd (Lsyl Taddeq1 (DaddS1 ,nR ,nd)) (mEqTrd (DaddS1 (sylc pAddNat ,nR ,nd) ,nJ)
							(mEqTrd (Tsuceqd (Daddass ,nR ,nd ,nJ)) (opsSym (DaddS2 ,nR (sylc pAddNat ,nd ,nJ)))))))))
					(sq `(wrLe_cancelD ,nS (Lsyl pSuccNat (sylc pAddNat ,nd ,nJ)) ,nR ,ch)))
				`(inotda @ !! opsUse d anr @ word_noUp ,nS ,nd (Lsyl lt anll)
					(mEqTrd (Daddcom (La1i tu1000) ,nd)
						(mEqTrd (Taddeq2d (opsSym (Lsyl kj anll))) (mEqTrd (DaddS2 ,nd ,nJ) (opsSym ,sq)))))))
		(theorem F x_puMul ((A class) (bound q a set)) #"pNat A -> E. q (pNat q /\ pMul u1000 A = pMul u1000 q)"
			'(!! opsUseNat a Lid @ Lsyl
				(!! put q @ exp @ mpbird (Lsyl (Lsyl (aneqd bNatCong (Lsyl Teqeq2 Tmuleq2)) (bi2i mSetEq)) anl) anr)
				(iand (Lsyl indNatCv (Lsyl anl anr)) (Tmuleq2d (opsSym (Lsyl anr anr))))))
		(theorem F pub x_pageUpSpec ((X class) (bound q set))
			#"pNat X -> (pNat (x_pageUp X) /\ E. q (pNat q /\ x_pageUp X = pMul u1000 q)) /\ (~ paLT (x_pageUp X) X /\ paLT (x_pageUp X) (pAdd X u1000))"
			(let* ((nJ `(La1i ,(bkM-nat 4095))) (kJ `(La1i ,(bkM-suc 4095))) (nK '(La1i tu1000))
					(nr '(Lsyl indNatCv (Lsyl anl (Lsyl anr anl)))) (nk '(Lsyl indNatCv (Lsyl anl anr)))
					(nR `(sylc pMulNat ,nK ,nk))
					(er `(mEqTrd (Lsyl Taddeq1 (Dmulcom ,nK ,nk)) (Lsyl anr anr)))
					(tlt `(mpbid (Lsyl ordLtCongR (mEqTrd (opsSym (DaddS2 anll ,nJ)) (Taddeq2d ,kJ)))
						(Lsyl ordLtSuccSelf (sylc pAddNat anll ,nJ))))
					(le `(mpbid (oreqd (Lsyl ordLtCongR ,er) (Lsyl Teqeq2 ,er)) (sylc bkL_addLe ,nR ,nr)))
					(pr `(iand ,nR (iand (Lsyl (!! x_puMul q aux4) ,nk)
						(iand (!! x_puNotLt aux3 anll ,nJ ,kJ ,nR ,nr (Lsyl anl (Lsyl anrr anl)) ,er)
							(bkS_Tsyl3 bkL_leLt ,nR ,le ,tlt)))))
					(eq `(Lsyl x_puEq (iand anll ,pr))))
				`(!! opsUse aux1
					(Lmpd (sylc pAddNat Lid ,nJ) (La1i (ax_mp ,(bkM-lt 0 4096) (ax_mp tu1000 (!! word_remTotal aux1)))))
					@ !! opsUse aux2 (Lsyl anr (Lsyl anr anr)) @ Lsyl (iand (iand anl anrl) anrr)
					(mpbird (aneqd (Lsyl bNatCong ,eq) (Lsyl (!! x_puCong q) ,eq)) ,pr))))
		# The `mmap` arguments of bank `R` ask for anonymous pages at the first page boundary from the end of memory `M`,
		# with protection `T` and flags `X`. The length is rsi; the descriptor r8 is ignored for `MAP_ANONYMOUS`, the offset
		# r9 is 0
		(def F x_mmapAsk ((M R T X class)) wff
			#"(x_reg R x_rdi = x_addr (x_pageUp (x_len M)) /\ x_reg R x_rdx = T) /\ (x_reg R x_r10 = X /\ x_reg R x_r9 = mz)")
		# `M2` is `M` followed by zero octets up to the end of the `L` octets asked for, rounded up to a page. The octets from
		# the end of `M` to the page boundary are zero too, as memory is the file or ends at a page: stores keep its length,
		# only this changes it, and the end of the file is the end of its mapping (mmap(2): "the remaining bytes in the
		# partial page at the end of the mapping are zeroed")
		(def F x_grown ((M L M2 class) (dummy i set)) wff
			#"(x_seq M2 /\ x_len M2 = pAdd (x_pageUp (x_len M)) (x_pageUp L)) /\ A. i (pNat i -> (paLT i (x_len M) -> x_at M2 i = x_at M i) /\ (~ paLT i (x_len M) -> x_at M2 i = mz))")
		# A reservation: `PROT_NONE` pages past memory `M`, so `M2` is `M`; they are not readable or writable, and rax is any
		# word: the address asked for, `-errno`, or elsewhere when the kernel (before 4.17) treats `MAP_FIXED_NOREPLACE` as a
		# hint
		(def F x_reserveOut ((M R M2 class)) wff #"x_mmapAsk M R mz x_mapReserve /\ M2 = M")
		# A commit: fresh zero pages past memory `M`, replacing whatever was mapped there, as `MAP_FIXED` does. On success rax
		# is the address asked for and memory grows by zero octets; else memory is unchanged and rax is `-errno`
		(def F x_commitOut ((M R S M2 class)) wff
			#"x_mmapAsk M R x_protRW x_mapCommit /\ ((x_reg S x_rax = x_reg R x_rdi /\ x_grown M (x_reg R x_rsi) M2) \/ (M2 = M /\ ~ x_reg S x_rax = x_reg R x_rdi))")
		# mmap(2), syscall 9, at rip `P` with memory `M` and bank `R`; next rip `N`, bank `S`, memory `M2`: a reservation or a
		# commit. Asked in any other way it has no step
		(def F x_mmapStep ((M P R N S M2 class)) wff
			#"((x_trap M P N /\ x_reg R x_rax = x_mmapNr) /\ (x_callEffect R S (x_reg S x_rax) /\ x_word (x_reg S x_rax))) /\ (x_reserveOut M R M2 \/ x_commitOut M R S M2)")
		(def F x_ud2b () class #"Tb1 (Tb1 (Tb0 u1))")
		# SDM vol. 2B UD2, `0F 0B`: raises #UD, which Linux delivers as SIGILL. No step leaves it
		(def F x_ud2 ((M P class)) wff #"a64_at M P mz x_escape /\ a64_at M P u1 x_ud2b")
		# `0F 0B` is no byte instruction: `0F B6` at 0, else no `0F` at 0
		(theorem F x_ud2New ((M P R N S M2 class)) #"x_ud2 M P -> ~ p4_new M P R N S M2"
			(let* ((two (λ (at) `(exp (sylc absurd (La1i ,(bkM-ne 11 182)) (bkM_atFun (Lsyl anr anl) ,at)))))
					(esc (λ (b at) `(exp (sylc absurd (La1i ,(bkM-ne 15 b)) (bkM_atFun (Lsyl anl anl) ,at)))))
					(rexW (esc 72 '(Lsyl anll (Lsyl anl (Lsyl anl anr))))))
				`(inotda (imp (eord ,(two '(Lsyl anlr (Lsyl anl (Lsyl anl anr))))
					(eord ,(esc 136 '(Lsyl anll (Lsyl anl anr)))
						(eord ,(two '(Lsyl anlr (Lsyl anl anr))) (eord ,rexW (eord ,rexW ,rexW)))))))))
		(theorem F pub x_ud2Ins ((M P R N S M2 class)) #"x_ud2 M P -> ~ p4_ins M P R N S M2"
			'(Lsyl (bi2i notor) (iand (Lsyl bkM_tEsc anl) x_ud2New)))
		(theorem F pub x_ud2Sys ((M P class)) #"x_ud2 M P -> ~ x_sysPrefix M P"
			`(inotda (sylc absurd (La1i ,(bkM-ne 5 11)) (mEqTrd (Lsyl anrr anr) (Lsyl anr (Lsyl anr anl))))))))
