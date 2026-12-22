# The runs of the block ends that move arguments, jump and jumpInd: by induction over the moves
(define-library (backend amd64-bootstrap proof moves)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-add bkM-lt bkM-ne bkM-mul)
		(prefix (only (backend amd64-bootstrap proof top) F) backend/amd64-bootstrap/proof/top:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/moves"))
		(import-unit F backend/amd64-bootstrap/proof/top:F)
		(define (n k) `(La1i ,(bkM-nat k)))
		# a context is G /\ P1 /\ ... /\ Pd: `(at d i)` proves Pi, `(up d)` G
		(define (up k) (if (= k 1) 'anl (list 'Lsyl (up (- k 1)) 'anl)))
		(define (at d i) (if (= d i) 'anr (list 'Lsyl 'anr (up (- d i)))))
		(define (pth . steps) (fold (λ (acc st) (list 'Lsyl st acc)) (car steps) (cdr steps)))
		(define (exps k body) (if (= k 0) body (list 'exp (exps (- k 1) body))))
		# P in a context K conjuncts deeper
		(define (sh k p) (if (= k 0) p `(Lsyl ,(sh (- k 1) p) anl)))
		# pNat X -> paRem X word_mod64 (a64_wrap X), from NAT proving it in the context
		(define (wrap-rem nat)
			`(Lsyl (Lmpd (ax_mp word_m64Positive (ax_mp word_mod64Nat word_remTotal))
				(!! opsElim r (exp (mpbird (Lsyl word_remCongR (Lsyl bkM_wrapEq (iand (Lsyl indNatCv anrl) anrr))) anrr)))) ,nat))

		# CTX -> E. VS M -> Q from CORE at CTX /\ M; a var `(keep v)` stays, Q then E. v of it
		(define (elim vars core)
			(foldr (λ (v c) (if (pair? v) `(!! eximd ,(cadr v) ,c) `(Lcom12 (!! eex ,v (Lcom12 ,c))))) `(exp ,core) vars))
		(define (uses path vars core) `(Lmpd ,path ,(elim vars core)))

		(def F abp_mvKeep ((E W K M class) (dummy i o p set)) wff
			#"elf_image M E = W /\ ((mem_raw_readable M u10000000 u10000 /\ A. i A. o A. p (bytes_at M i o -> bytes_at M i p -> o = p)) /\ A. i A. o ((paLT i u10000000 \/ ~ paLT i (pAdd u10000000 u10000)) -> (bytes_at M i o <-> bytes_at K i o)))")
		(def F local abp_mvRegs ((R S class) (dummy i set)) wff #"A. i (~ i = cpu_rsp -> x_reg S i = x_reg R i)")

		(theorem F abp_mvMovC ((R S J T T2 class)) #"T = T2 -> (x_movEffect R S J T <-> x_movEffect R S J T2)" (proof (by congr)))
		(theorem F abp_mvStC ((K A A2 L X K2 class))
			#"A = A2 -> (mem_raw_storeRel K A L X K2 <-> mem_raw_storeRel K A2 L X K2)" (proof (by congr)))
		(theorem F abp_mvLdC ((K A A2 L X class)) #"A = A2 -> (mem_raw_loadRel K A L X <-> mem_raw_loadRel K A2 L X)" (proof (by congr)))
		(theorem F abp_mvSxC ((A A2 H D class)) #"A = A2 -> (cpu_sx A H D <-> cpu_sx A2 H D)" (proof (by congr)))
		(theorem F abp_mvD4C ((W P I J class)) #"I = J -> cpu_d4 W P I = cpu_d4 W P J" (proof (by congr)))

		(theorem F abp_mvRip ((Q J class))
			#"pNat Q -> pNat J -> pAdd (pAdd Q (pMul (Tb0 (Tb1 u1)) J)) (pAdd (pAdd u1 u1) u4) = pAdd Q (pMul (Tb0 (Tb1 u1)) (ms J))"
			`(exp @ mEqTrd (Taddeq2d (La1i ,(bkM-add 2 4))) @ mEqTrd (Daddass anl (sylc pMulNat ,(n 6) anr) ,(n 6))
				(Taddeq2d @ opsSym @ DmulS2 ,(n 6) anr)))
		# The registers but rsp stay those of `R`
		(theorem F abp_mvRegsT ((R S S2 T class) (bound i set))
			#"abp_mvRegs R S -> x_movEffect S S2 cpu_rsp T -> abp_mvRegs R S2 /\ x_reg S2 cpu_rsp = T"
			(with-dummies (j) '(exp @ iand
				(!! iald i @ exp @ mEqTrd (Lmpd anr @ Lsyl (!! eal i) @ Lsyl anr @ Lsyl anr anl) (Lmpd anr @ Lsyl (!! eal i) @ Lsyl anl anl))
				(Lsyl anl anr))))
		(theorem F abp_mvRegC ((S J K class)) #"J = K -> x_reg S J = x_reg S K" (proof (by congr)))
		(theorem F abp_mvRbx ((R S class) (bound i set))
			#"abp_mvRegs R S -> x_reg R cpu_rbx = u10000000 -> x_reg S cpu_rbx = u10000000"
			`(exp @ !! opsUseNat i (La1i ,(bkM-nat 3)) @ mEqTrd (opsSym @ Lsyl abp_mvRegC anrr) @
				mEqTrd (Lmpd (mpbird (noteqd @ Lsyl Teqeq1 anrr) (La1i ,(bkM-ne 3 4))) @ Lsyl (!! eal i) anll) @ mEqTrd (Lsyl abp_mvRegC anrr) anlr))
		# rsp - 8 by the wrap of PUSH, rsp being 8 or more
		(theorem F abp_mvWrap8 ((T0 H class) (bound r set))
			#"x_word T0 -> pNat H -> paLT (pAdd H u8) word_mod64 -> a64_wrap (pAdd T0 u8) = pAdd H u8 -> T0 = H"
			(let* ((xw (up 3)) (nH (at 3 1)) (lt (at 3 2)) (eq (at 3 3)) (nH8 `(sylc pAddNat ,nH ,(n 8))))
				`(exp @ exp @ exp @ word_subUniqueD (La1i word_mod64Nat) ,nH8 (Lsyl anl ,xw) ,nH ,(n 8) (Lsyl anr ,xw)
					(abp_leLt ,nH ,(n 8) (La1i mEqId) ,lt)
					(mpbid (Lsyl word_remCongR ,eq) ,(wrap-rem `(sylc pAddNat (Lsyl anl ,xw) ,(n 8))))
					(Lmpd ,lt (sylc word_remSmall (La1i word_mod64Nat) ,nH8)))))
		# PUSH [cell Y] at rsp H + 8: rsp to H, the word loaded from the cell, if it is one, stored at H
		(theorem F abp_mvPushI ((W P R K N S K2 Y H class) (bound a x d t r set))
			#"cpu_ins W P R K N S K2 -> abp_kPush W P Y -> x_reg R cpu_rbx = u10000000 -> (pNat H /\ (x_reg R cpu_rsp = pAdd H u8 /\ paLT (pAdd H u8) word_mod64)) -> E. x ((N = pAdd P (pAdd (pAdd u1 u1) u4) /\ x_movEffect R S cpu_rsp H) /\ (mem_raw_storeRel K H u8 x K2 /\ ((pNat Y /\ paLT Y u1000) -> mem_raw_loadRel K (abp_cell Y) u8 x)))"
			(let* ((ins (up 3)) (kp (at 3 1)) (rbx (at 3 2)) (rh (at 3 3))
					(m (sh 1 'anr)) (pt 'anr)
					(rh5 (sh 2 rh))
					(tH `(Lmpd (mEqTrd ,(pth pt 'anl 'anr) ,(pth rh5 'anr 'anl))
						(Lmpd ,(pth rh5 'anr 'anr) (Lmpd ,(pth rh5 'anl) (Lsyl (!! abp_mvWrap8 r) ,(pth pt 'anl 'anl))))))
					(m6 (sh 1 m)) (g 'anr)
					(d4 `(mEqTrd (Lsyl abp_mvD4C (La1i ,(bkM-add 1 1))) ,(pth (sh 3 kp) 'anr 'anr)))
					(sx `(mpbid (Lsyl abp_mvSxC ,d4) ,(pth m6 'anl 'anl 'anr)))
					(cell `(Lmpd ,sx (Lmpd ,(pth g 'anr) (Lsyl abp_cellAt ,(pth g 'anl)))))
					(a-is `(mEqTrd ,(pth m6 'anl 'anr 'anl) (mEqTrd (Lsyl bkM_wrapCong (Lsyl Taddeq1 ,(sh 3 rbx))) ,cell)))
					(core `(iand (iand ,(pth m 'anl 'anr 'anr) (mpbid (Lsyl abp_mvMovC ,tH) ,(pth pt 'anr 'anr)))
						(iand (mpbid (Lsyl abp_mvStC ,tH) ,(pth pt 'anr 'anl))
							(exp (mpbid (Lsyl abp_mvLdC ,a-is) ,(pth m6 'anr 'anl)))))))
				(exps 3 (uses `(sylc (!! abp_pushCell a x d) (Lsyl anl ,kp) ,ins) '(a (keep x) d)
					(uses (pth 'anr 'anr 'anr) '(t) core)))))
		(theorem F abp_mvStVC ((K A L X X2 K2 class))
			#"X = X2 -> (mem_raw_storeRel K A L X K2 <-> mem_raw_storeRel K A L X2 K2)" (proof (by congr)))
		# POP [cell Q0]: the word at rsp to the cell, rsp 8 up
		(theorem F abp_mvPopI ((W P R K N S K2 Q0 class) (bound a x t d set))
			#"cpu_ins W P R K N S K2 -> abp_kPop W P Q0 -> x_reg R cpu_rbx = u10000000 -> (pNat Q0 /\ paLT Q0 u1000) -> (pNat (x_reg R cpu_rsp) /\ paLT (pAdd (x_reg R cpu_rsp) u8) word_mod64) -> E. x ((N = pAdd P (pAdd (pAdd u1 u1) u4) /\ x_movEffect R S cpu_rsp (pAdd (x_reg R cpu_rsp) u8)) /\ (mem_raw_loadRel K (x_reg R cpu_rsp) u8 x /\ mem_raw_storeRel K (abp_cell Q0) u8 x K2))"
			(let* ((ins (up 4)) (kp (at 4 1)) (rbx (at 4 2)) (gq (sh 1 (at 4 3))) (rs (sh 1 (at 4 4)))
					(pop (pth 'anr 'anr 'anl 'anl))
					(t-is `(mEqTrd ,(pth pop 'anr) (sylc bkM_wrapId (sylc pAddNat ,(pth rs 'anl) ,(n 8)) ,(pth rs 'anr))))
					(d4 `(mEqTrd (Lsyl abp_mvD4C (La1i ,(bkM-add 1 1))) ,(pth (sh 1 kp) 'anr 'anr)))
					(sx `(mpbid (Lsyl abp_mvSxC ,d4) ,(pth 'anr 'anl 'anl 'anr)))
					(cell `(Lmpd ,sx (Lmpd ,(pth gq 'anr) (Lsyl abp_cellAt ,(pth gq 'anl)))))
					(a-is `(mEqTrd ,(pth 'anr 'anl 'anr 'anl) (mEqTrd (Lsyl bkM_wrapCong (Lsyl Taddeq1 ,(sh 1 rbx))) ,cell))))
				(exps 4 (uses `(sylc (!! abp_popCell a x t d) (Lsyl anl ,kp) ,ins) '(a (keep x) t d)
					`(iand (iand ,(pth 'anr 'anl 'anr 'anr) (mpbid (Lsyl abp_mvMovC ,t-is) ,(pth 'anr 'anr 'anl 'anr)))
						(iand ,(pth pop 'anl) (mpbid (Lsyl abp_mvStC ,a-is) ,(pth 'anr 'anr 'anr))))))))
		# PUSH imm32 of B below the sign bit, at rsp H + 8
		(theorem F abp_mvPush32I ((W P R K N S K2 B H class) (bound x t r set))
			#"cpu_ins W P R K N S K2 -> abp_kPush32 W P B -> paLT B u80000000 -> (pNat H /\ (x_reg R cpu_rsp = pAdd H u8 /\ paLT (pAdd H u8) word_mod64)) -> (N = pAdd (pAdd P u1) u4 /\ x_movEffect R S cpu_rsp H) /\ mem_raw_storeRel K H u8 B K2"
			(let* ((ins (up 3)) (kp (at 3 1)) (lt (at 3 2)) (rh (at 3 3)) (m (sh 1 'anr)) (pt 'anr) (rh5 (sh 2 rh))
					(xB `(Lmpd (mpbid (Lsyl abp_mvSxC ,(pth (sh 2 kp) 'anr 'anr)) ,(pth m 'anl 'anl 'anr)) (Lsyl abp_sxPos ,(sh 2 lt))))
					(tH `(Lmpd (mEqTrd ,(pth pt 'anl 'anr) ,(pth rh5 'anr 'anl))
						(Lmpd ,(pth rh5 'anr 'anr) (Lmpd ,(pth rh5 'anl) (Lsyl (!! abp_mvWrap8 r) ,(pth pt 'anl 'anl)))))))
				(exps 3 (uses `(sylc (!! abp_push32 x) (Lsyl anl ,kp) ,ins) '(x)
					(uses (pth 'anr 'anr) '(t)
						`(iand (iand ,(pth m 'anl 'anr) (mpbid (Lsyl abp_mvMovC ,tH) ,(pth pt 'anr 'anr)))
							(mpbid (Lsyl abp_mvStVC ,xB) (mpbid (Lsyl abp_mvStC ,tH) ,(pth pt 'anr 'anl)))))))))
		# RET: to the word at rsp, rsp 8 up
		(theorem F abp_mvRetI ((W P R K N S K2 class) (bound x t set))
			#"cpu_ins W P R K N S K2 -> abp_kRet W P -> (pNat (x_reg R cpu_rsp) /\ paLT (pAdd (x_reg R cpu_rsp) u8) word_mod64) -> E. x ((N = x /\ K2 = K) /\ (mem_raw_loadRel K (x_reg R cpu_rsp) u8 x /\ x_movEffect R S cpu_rsp (pAdd (x_reg R cpu_rsp) u8)))"
			(let* ((rs (sh 1 (at 2 2)))
					(t-is `(mEqTrd ,(pth 'anr 'anl 'anr) (sylc bkM_wrapId (sylc pAddNat ,(pth rs 'anl) ,(n 8)) ,(pth rs 'anr)))))
				(exps 2 (uses `(sylc (!! abp_ret x t) ,(at 2 1) ,(up 2)) '((keep x) t)
					`(iand ,(pth 'anr 'anr 'anl) (iand ,(pth 'anr 'anl 'anl) (mpbid (Lsyl abp_mvMovC ,t-is) ,(pth 'anr 'anr 'anr))))))))
		(theorem F abp_mvLtS ((A B class)) #"pNat A -> pNat B -> paLT A (ms B) -> paLT A B \/ A = B"
			'(exp @ exp @ Lmpd (sylc ordSuccBound anll anr) @ eord
				(exp @ orrd @ mpbid (sylc pPeano2 an3l anllr) anr) (exp @ orld @ ordSuccDown an3l anllr anr)))
		(theorem F abp_mvLeLt ((A B C class)) #"pNat A -> (A = B \/ paLT A B) -> paLT B C -> paLT A C"
			'(exp @ exp @ Lmpd (Lsyl anr anl) @ eord (exp @ mpbird (Lsyl word_ltCongL anr) (Lsyl anr anl))
				(exp @ Lmpd (Lsyl anr anl) @ Lmpd anr @ Lsyl ordTrans (Lsyl anl @ Lsyl anl anl))))
		(theorem F abp_mvLtLe ((A B C class)) #"pNat A -> paLT A B -> (B = C \/ paLT B C) -> paLT A C"
			'(exp @ exp @ Lmpd anr @ eord (exp @ mpbid (Lsyl ordLtCongR anr) (Lsyl anr @ Lsyl anl anl))
				(exp @ Lmpd anr @ Lmpd (Lsyl anr @ Lsyl anl anl) @ Lsyl ordTrans (Lsyl anl @ Lsyl anl anl))))
		# A window of 8 octets within the second segment holds no address outside it
		(theorem F abp_mvOut ((T0 class) (i set) (bound j set))
			#"pNat T0 -> (u10000000 = T0 \/ paLT u10000000 T0) -> (pAdd T0 u8 = pAdd u10000000 u10000 \/ paLT (pAdd T0 u8) (pAdd u10000000 u10000)) -> (paLT i u10000000 \/ ~ paLT i (pAdd u10000000 u10000)) -> ~ seq_win T0 u8 i"
			(let* ((nT (sh 2 (up 3))) (lo (sh 2 (at 3 1))) (hi (sh 2 (at 3 2))) (w (sh 1 'anr))
					(nj `(Lsyl indNatCv ,(pth w 'anl 'anl))) (eq (pth w 'anr)) (n0 (n #x10000000))
					(le `(bytes_gapCases ,nT ,nj ,eq))
					(t-lt `(Lmpd anr (Lmpd ,le (Lsyl abp_mvLeLt ,nT))))
					(k1 `(sylc absurd (Lsyl ordIrrefl ,n0) (Lmpd ,t-lt (Lmpd ,lo (Lsyl abp_mvLeLt ,n0)))))
					(nI `(mpbid (Lsyl bNatCong ,eq) (sylc pAddNat ,nT ,nj)))
					(i-lt `(mpbid (Lsyl word_ltCongL ,eq) (bytes_shiftLt ,nT ,nj ,(pth w 'anl 'anr))))
					(k2 `(sylc absurd anr (Lmpd ,hi (Lmpd ,i-lt (Lsyl abp_mvLtLe ,nI))))))
				(exps 3 `(!! nexd j @ inotda @ Lmpd ,(sh 1 (at 3 3)) @ eord (exp ,k1) (exp ,k2)))))
		# A store there keeps `abp_mvKeep`
		(theorem F abp_mvKeepSt ((E W K M M2 T0 X class) (bound i o p j set))
			#"abp_mvKeep E W K M -> elf_image M2 E = W -> pNat T0 -> (u10000000 = T0 \/ paLT u10000000 T0) -> (pAdd T0 u8 = pAdd u10000000 u10000 \/ paLT (pAdd T0 u8) (pAdd u10000000 u10000)) -> mem_raw_storeRel M T0 u8 X M2 -> abp_mvKeep E W K M2"
			(let* ((kp (up 5)) (nT (at 5 2)) (lo (at 5 3)) (hi (at 5 4)) (st (at 5 5))
					(win `(Lmpd anr (Lmpd ,(sh 1 hi) (Lmpd ,(sh 1 lo) (Lsyl (!! abp_mvOut j) ,(sh 1 nT))))))
					(old `(Lmpd anr (Lsyl (!! eal o) (Lsyl (!! eal i) ,(pth (sh 1 kp) 'anr 'anr))))))
				(with-dummies (a b c d) (exps 5 `(iand ,(at 5 1)
					(iand (iand (Lmpd ,(pth kp 'anr 'anl 'anl) (Lmpd ,st (Lsyl abp_readKeep ,nT)))
							(Lmpd ,st (Lmpd ,(pth kp 'anr 'anl 'anr) (Lsyl (!! abp_funKeep i o p) ,nT))))
						(!! iald i @ !! iald o @ exp @ bitrd (Lmpd ,(sh 1 st) (Lsyl abp_atKeep ,win)) ,old)))))))
		# A load through 2 windows of the same octets
		(theorem F abp_mvLoadT ((M A K B L V class))
			#"bytes_slice M A L = bytes_slice K B L -> mem_raw_loadRel K B L V -> mem_raw_loadRel M A L V"
			'(exp @ iand (iand (Lsyl anl @ Lsyl anl anr) (mpbird (Lsyl xSeqC anl) (Lsyl anr @ Lsyl anl anr)))
				(iand (Lsyl anl @ Lsyl anr anr) (mEqTrd anl (Lsyl anr @ Lsyl anr anr)))))))
