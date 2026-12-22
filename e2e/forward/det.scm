# Copied from R3.4b/a64det.scm for the byte backend; this is the source
(define-library (e2e forward det)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (core word-norm) wn-cancel64)
		(prefix (only (e2e forward path) F) e2e/forward/path:)
		(only (backend amd64 layout isaDecode) p4-project)
		(only (model amd64 mem sem) bkM-ks bkM-lt bkM-mul bkM-nat bkM-ne bkM-suc))
	(export F)
	(begin
		(define F (unit "e2e/forward/det"))
		# The byte machine is deterministic up to RFLAGS, which no instruction reads: from 2 states that differ in flags
		# only, runs of one length end in such states, as long as the first run has no event
		(import-unit F e2e/forward/path:F)

		# --Memory: 1 write has 1 result

		(theorem F nl_lt8
			((G Q wff) (D class) (n #"G -> pNat D") (l #"G -> paLT D u8") (c0 #"G -> D = mz -> Q")
				(c1 #"G -> D = u1 -> Q") (c2 #"G -> D = u2 -> Q") (c3 #"G -> D = Tb1 u1 -> Q") (c4 #"G -> D = u4 -> Q")
				(c5 #"G -> D = Tb1 u2 -> Q") (c6 #"G -> D = Tb0 (Tb1 u1) -> Q") (c7 #"G -> D = Tb1 (Tb1 u1) -> Q"))
			#"G -> Q"
			(let loop ((k 8) (l 'l) (cs '(c7 c6 c5 c4 c3 c2 c1 c0)) (up (λ (x) x)))
				(if (= k 0)
					`(sylc absurd (Lsyl ordZeroLeast ,(up 'n)) ,l)
					`(Lmpd
						(Lmpd (mpbird (La1i (ordLtCongR ,(bkM-suc (- k 1)))) ,l)
							(sylc bkS_LltSucc ,(up 'n) (La1i ,(bkM-nat (- k 1)))))
						(eord ,(up (car cs)) (exp ,(loop (- k 1) 'anr (cdr cs) (λ (x) (list 'anwl (up x))))))))))
		(theorem F nl_digit
			((G wff) (B H C J class) (hb #"G -> x_bound B word_mod8") (hc #"G -> x_bound C word_mod8") (nh #"G -> pNat H")
				(nj #"G -> pNat J") (e #"G -> x_digit B H = x_digit C J"))
			#"G -> H = J /\ B = C"
			(proof
				(turned #"G -> pAdd (pMul word_mod8 H) B = pAdd (pMul word_mod8 J) C"
					(mEqTrd (Daddcom (x_radixNat nh) (Lsyl anl hb)) (mEqTrd e (Daddcom (Lsyl anl hc) (x_radixNat nj)))))
				(bkM_digit (La1i word_mod8Nat) nh nj (Lsyl anl hb) (Lsyl anl hc) (word_posFromBound (Lsyl anl hb) (Lsyl anr hb))
					(Lsyl anr hb) (Lsyl anr hc) turned)))
		# Two memories with the same quadword at `A` have the same octets there
		(theorem F nl_rdCell ((M K A X D class))
			#"a64_rd M A X /\ a64_rd K A X /\ (pNat D /\ paLT D u8) -> x_codeAt M A D = x_codeAt K A D"
			(let*
				((M '(Lsyl anl anll)) (K '(Lsyl anl anlr))
					(bound (λ (side k) `(Lsyl x_fetchBound (Lsyl ,(caddr (list-ref bkM-ks k)) ,side))))
					(tail
						(λ (side k)
							(let loop ((k k))
								(if (= k 7) `(Lsyl anl ,(bound side 7)) `(wrLe_digitNat (Lsyl anl ,(bound side k)) ,(loop (+ k 1)))))))
					(split (λ (k e) `(nl_digit ,(bound M k) ,(bound K k) ,(tail M (+ k 1)) ,(tail K (+ k 1)) ,e)))
					(rest
						(λ (k)
							(let loop ((i 0) (e '(mEqTrd (opsSym (Lsyl anr anll)) (Lsyl anr anlr))))
								(if (= i k) e (loop (+ i 1) `(Lsyl anl ,(split i e)))))))
					(at
						(λ (k)
							(let ((e (if (= k 7) (rest 7) `(Lsyl anr ,(split k (rest k))))))
								`(exp (mEqTrd (Lsyl x_byteCong (Lsyl Taddeq2 anr)) (mEqTrd (anwl ,e) (opsSym (Lsyl x_byteCong (Lsyl Taddeq2 anr))))))))))
				`(nl_lt8 anrl anrr ,@(map at (iota 0 1 8)))))
		(theorem F nl_offset ((M A K class)) #"x_rx M A -> pNat K -> x_offset (pAdd A K) = pAdd (x_offset A) K"
			(proof
				(moved #"x_rx M A /\ pNat K -> pAdd A K = x_addr (pAdd (x_offset A) K)"
					(mEqTrd (Lsyl Taddeq1 (opsSym (Lsyl anl anl))) (Daddass (La1i tu400000) (La1i pTheNat) anr)))
				(exp (mEqTrd (Lsyl x_offsetCong moved) (Lsyl x_offsetAddr (sylc pAddNat (La1i pTheNat) anr))))))
		(theorem F nl_rdRx ((M A X class)) #"a64_rd M A X -> pNat A -> x_rx M A"
			'(exp @ mpbid (Lsyl x_rxCong (Dadd02 anr)) @ Lsyl anll @ Lsyl anll @ Lsyl anl @ Lsyl anl @ Lsyl anl anl))
		(theorem F nl_cell ((G wff) (M A X K class) (r #"G -> a64_rd M A X") (a #"G -> pNat A") (k #"G -> pNat K"))
			#"G -> x_codeAt M A K = x_at M (pAdd (x_offset A) K)"
			'(Lsyl x_atCong (sylc nl_offset (sylc nl_rdRx r a) k)))
		# An index is one of the 8 cells or outside
		(theorem F nl_cellOr ((O class) (i set) (bound k set))
			#"pNat O -> pNat i -> ~ (paLT i O \/ ~ paLT i (pAdd O u8)) -> E. k (pAdd O k = i /\ (pNat k /\ paLT k u8))"
			(proof
				(above #"pNat O /\ pNat i /\ ~ (paLT i O \/ ~ paLT i (pAdd O u8)) -> word_le O i"
					(bkM_nlt anlr anll (Lsyl (con3 orl) anr)))
				(below #"pNat O /\ pNat i /\ ~ (paLT i O \/ ~ paLT i (pAdd O u8)) -> paLT i (pAdd O u8)"
					(Lsyl (bi2i notnot) (Lsyl (con3 orr) anr)))
				(far #"pNat O /\ pNat i /\ paLT i (pAdd O u8) /\ (finiteNat k /\ pAdd O k = i) /\ word_le u8 k -> paLT k u8"
					(!! opsUse l anr
						(word_noUp (anwll anllr) (Lsyl indNatCv anrl) (anwll anlr)
							(mEqTrd (Daddass (anwll an3l) (La1i tu8) (Lsyl indNatCv anrl))
								(mEqTrd (Lsyl Taddeq2 anrr) (anwll anrr))))))
				(near #"pNat O /\ pNat i /\ paLT i (pAdd O u8) /\ (finiteNat k /\ pAdd O k = i) -> paLT k u8"
					(Lmpd (sylc word_compare (Lsyl indNatCv anrl) (La1i tu8)) (eord (exp far) idd)))
				(exp @ exp @ Lmpd above @ !! eximd k @ exp @ iand anrr @ iand (Lsyl indNatCv anrl)
					(Lsyl near (iand (anwl (iand anl below)) anr)))))
		(theorem F nl_wrOut ((M A X M2 class) (bound i set))
			#"a64_wr M A X M2 -> pNat i -> (paLT i (x_offset A) \/ ~ paLT i (pAdd (x_offset A) u8)) -> x_at M2 i = x_at M i"
			'(Lsyl eal anr))
		(theorem F nl_wrAt ((M A X M2 M3 class) (bound i k set))
			#"a64_wr M A X M2 /\ a64_wr M A X M3 /\ pNat A -> pNat i -> x_at M2 i = x_at M3 i"
			(proof
				(cells #"a64_wr M A X M2 /\ a64_wr M A X M3 /\ pNat A /\ (pNat k /\ paLT k u8) -> x_codeAt M2 A k = x_codeAt M3 A k"
					(Lsyl nl_rdCell (iand (iand (Lsyl bkM_wrRd an3l) (Lsyl bkM_wrRd anllr)) anr)))
				(inside #"a64_wr M A X M2 /\ a64_wr M A X M3 /\ pNat A /\ (pAdd (x_offset A) k = i /\ (pNat k /\ paLT k u8)) -> x_at M2 i = x_at M3 i"
					(mEqTrd (Lsyl x_atCong (opsSym anrl)) @
						mEqTrd (opsSym (nl_cell (Lsyl bkM_wrRd an3l) anlr (Lsyl anrl anr))) @
						mEqTrd (Lsyl cells (iand anl (Lsyl anr anr))) @
						mEqTrd (nl_cell (Lsyl bkM_wrRd anllr) anlr (Lsyl anrl anr)) (Lsyl x_atCong anrl)))
				(exp @ casesd
					(exp (mEqTrd (Lmpd anr (Lmpd anlr (Lsyl nl_wrOut (Lsyl anll anll))))
						(opsSym (Lmpd anr (Lmpd anlr (Lsyl nl_wrOut (Lsyl anlr anll)))))))
					(exp (!! opsUse k (Lmpd anr (Lmpd anlr (La1i (ax_mp pTheNat nl_cellOr)))) (Lsyl inside (iand (Lsyl anll anl) anr)))))))
		(theorem F nl_atSub ((M K N class) (i b set))
			#"bytes_seq M N /\ bytes_seq K N /\ (pNat i -> x_at M i = x_at K i) -> bytes_at M i b -> bytes_at K i b"
			(proof
				(below #"bytes_seq M N /\ bytes_seq K N /\ (pNat i -> x_at M i = x_at K i) /\ bytes_at M i b -> word_below N i"
					(sylc xSqBound an3l anr))
				(same #"bytes_seq M N /\ bytes_seq K N /\ (pNat i -> x_at M i = x_at K i) /\ bytes_at M i b /\ bytes_at K i c -> c = b"
					(mEqTrd (opsSym (sylc x_atRead (anwl anllr) anr))
						(mEqTrd (opsSym (Lmpd (word_belowNat (anwl below)) (anwl anlr))) (sylc x_atRead (anwl an3l) anlr))))
				(exp (!! opsUse c (Lmpd below (Lsyl xSqTotal anllr)) (mpbid (Lsyl edgeR (Lsyl (bi1i mSetEq) same)) anr)))))
		(theorem F nl_everyAt ((M K class) (j set) (bound i set))
			#"A. i (pNat i -> x_at M i = x_at K i) -> pNat j -> x_at M j = x_at K j"
			'(!! get i @ bi1d @ imeqd (Lsyl bNatCong (bi2i mSetEq)) (Teqeqd (Lsyl x_atCong (bi2i mSetEq)) (Lsyl x_atCong (bi2i mSetEq)))))
		(theorem F nl_seqExt ((M K N class) (bound i set))
			#"bytes_seq M N /\ bytes_seq K N -> A. i (pNat i -> x_at M i = x_at K i) -> M = K"
			'(exp @ Lmpd
				(!! iald aux1 @ !! iald aux2 @ ibid (Lsyl nl_atSub (iand anl (Lsyl nl_everyAt anr)))
					(Lsyl nl_atSub (iand (iand (Lsyl anr anl) (Lsyl anl anl)) (exp (opsSym (Lmpd anr (anwl (Lsyl nl_everyAt anr))))))))
				(sylc bytes_ext (Lsyl anl anl) (Lsyl anr anl))))
		(theorem F nl_wrFun ((M A X M2 M3 class)) #"a64_wr M A X M2 /\ a64_wr M A X M3 /\ pNat A -> M2 = M3"
			'(sylc nl_seqExt
				(iand (Lsyl (mpbid (Lsyl xSqCong anr) anl) (Lsyl bkM_wrSeq anll))
					(Lsyl (mpbid (Lsyl xSqCong anr) anl) (Lsyl bkM_wrSeq anlr)))
				(!! iald aux1 (!! nl_wrAt _ aux2))))

		# --Words: the equations of SUB, JRCXZ and SHR have 1 solution

		(theorem F nl_wrapRem ((X class)) #"pNat X -> paRem X word_mod64 (a64_wrap X)"
			'(Lmpd (ax_mp word_m64Positive (ax_mp word_mod64Nat word_remTotal)) @ !! opsElim aux1 @ exp @ mpbird
				(Lsyl word_remCongR (Lsyl bkM_wrapEq (iand (Lsyl indNatCv anrl) anrr))) anrr))
		(theorem F nl_wrapNat ((X class)) #"pNat (a64_wrap X)" (with-dummies (aux1) 'pTheNat))
		(theorem F nl_wrapInj
			((G wff) (B S T class) (nb #"G -> pNat B") (ws #"G -> x_word S") (wt #"G -> x_word T")
				(e #"G -> a64_wrap (pAdd B S) = a64_wrap (pAdd B T)"))
			#"G -> S = T"
			(wn-cancel64 'nb 'ws 'wt 'e 'nl_wrapRem '(La1i nl_wrapNat)))
		(theorem F nl_rel8Fun ((P B N K class)) #"a64_rel8 P B N /\ a64_rel8 P B K -> N = K"
			(proof
				(short #"a64_rel8 P B N /\ a64_rel8 P B K /\ paLT B u80 -> N = K"
					(mEqTrd (Lmpd (Lsyl anr anll) (eord (exp anrr) (exp (sylc absurd anrl anlr))))
						(opsSym (Lmpd (Lsyl anr anlr) (eord (exp anrr) (exp (sylc absurd anrl anlr)))))))
				(wraps #"a64_rel8 P B N /\ a64_rel8 P B K /\ ~ paLT B u80 -> a64_wrap (pAdd N u100) = a64_wrap (pAdd K u100)"
					(mEqTrd (Lmpd (Lsyl anr anll) (eord (exp (sylc absurd anlr anrl)) (exp anrr)))
						(opsSym (Lmpd (Lsyl anr anlr) (eord (exp (sylc absurd anlr anrl)) (exp anrr))))))
				(turn #"x_word N -> a64_wrap (pAdd u100 N) = a64_wrap (pAdd N u100)"
					(Lsyl bkM_wrapCong (Daddcom (La1i tu100) anl)))
				(turnK #"x_word K -> a64_wrap (pAdd u100 K) = a64_wrap (pAdd K u100)"
					(Lsyl bkM_wrapCong (Daddcom (La1i tu100) anl)))
				(wN #"a64_rel8 P B N /\ a64_rel8 P B K /\ ~ paLT B u80 -> x_word N" (Lsyl anl anll))
				(wK #"a64_rel8 P B N /\ a64_rel8 P B K /\ ~ paLT B u80 -> x_word K" (Lsyl anl anlr))
				(casesd (exp short)
					(exp (nl_wrapInj (La1i tu100) wN wK
						(mEqTrd (Lsyl turn wN) (mEqTrd wraps (opsSym (Lsyl turnK wK)))))))))
		(theorem F nl_divFun
			((G wff) (K q t r u class) (nk #"G -> pNat K") (nq #"G -> pNat q") (nt #"G -> pNat t /\ paLT t K")
				(nr #"G -> pNat r") (nu #"G -> pNat u /\ paLT u K") (e #"G -> pAdd (pMul q K) t = pAdd (pMul r K) u"))
			#"G -> q = r"
			(proof
				(turned #"G -> pAdd (pMul K q) t = pAdd (pMul K r) u"
					(mEqTrd (Lsyl Taddeq1 (Dmulcom nk nq)) (mEqTrd e (Lsyl Taddeq1 (Dmulcom nr nk)))))
				(Lsyl anl (bkM_digit nk nq nr (Lsyl anl nt) (Lsyl anl nu) (word_posFromBound (Lsyl anl nt) (Lsyl anr nt))
					(Lsyl anr nt) (Lsyl anr nu) turned))))
		(theorem F nl_divWord
			((G wff) (X K q t class) (nk #"G -> pNat K") (nq #"G -> pNat q") (nt #"G -> pNat t /\ paLT t K")
				(e #"G -> X = pAdd (pMul q K) t") (w #"G -> x_word X"))
			#"G -> x_word q"
			(proof
				(part #"G /\ (finiteNat k /\ pAdd (ms mz) k = K) -> X = pAdd q (pAdd (pMul q k) t)"
					(mEqTrd (anwl e) @ mEqTrd
						(Lsyl Taddeq1 (mEqTrd (Tmuleq2d (mEqTrd (opsSym anrr) (Dadd11 (Lsyl indNatCv anrl))))
							(mEqTrd (DmulS2 (anwl nq) (Lsyl indNatCv anrl))
								(Daddcom (sylc pMulNat (anwl nq) (Lsyl indNatCv anrl)) (anwl nq)))))
						(Daddass (anwl nq) (sylc pMulNat (anwl nq) (Lsyl indNatCv anrl)) (anwl (Lsyl anl nt)))))
				(past #"G /\ (finiteNat k /\ pAdd (ms mz) k = K) /\ (finiteNat l /\ pAdd word_mod64 l = q) -> paLT q word_mod64"
					(word_noUp (anwll (Lsyl anl w))
						(sylc pAddNat (Lsyl indNatCv anrl) (sylc pAddNat (sylc pMulNat (anwll nq) (anwl (Lsyl indNatCv anrl))) (anwll (Lsyl anl nt))))
						(anwll (Lsyl anr w))
						(mEqTrd (opsSym (Daddass (La1i word_mod64Nat) (Lsyl indNatCv anrl)
								(sylc pAddNat (sylc pMulNat (anwll nq) (anwl (Lsyl indNatCv anrl))) (anwll (Lsyl anl nt)))))
							(mEqTrd (Lsyl Taddeq1 anrr) (opsSym (anwl part))))))
				(iand nq (!! opsUse k (word_posFromBound (Lsyl anl nt) (Lsyl anr nt))
					(Lmpd (sylc word_compare (anwl nq) (La1i word_mod64Nat)) (eord (!! opsElim l (exp past)) idd))))))

		# --Banks

		(def F local nl_words ((R class) (dummy j set)) wff #"A. j (word_below (ms u10) j -> x_word (x_reg R j))")
		(def F local nl_same ((R T class) (dummy j set)) wff #"A. j (~ j = x_flags -> x_reg R j = x_reg T j)")
		# The same bank but for RFLAGS
		(def F local nl_eq ((R T class)) wff #"nl_same R T /\ (nl_words R /\ nl_words T)")
		(def F local nl_gp ((J class)) wff #"pNat J /\ paLT J u10")
		(theorem F nl_gpFlags ((J class)) #"nl_gp J -> ~ J = x_flags"
			'(mtand (La1i (ordIrrefl tu10)) (mpbid (Lsyl word_ltCongL anr) (Lsyl anr anl))))
		(theorem F nl_wordLt ((R J class)) #"nl_words R /\ (pNat J /\ paLT J (ms u10)) -> x_word (x_reg R J)"
			'(!! opsUseNat j anrl @ mpbid (Lsyl bkK_wordC (Lsyl x_atCong anrr)) @ Lmpd
				(iand anrl (mpbird (Lsyl word_ltCongL anrr) (Lsyl anrr anl))) (Lsyl eal anll)))
		(theorem F nl_wordGp ((R J class)) #"nl_words R /\ nl_gp J -> x_word (x_reg R J)"
			'(Lsyl nl_wordLt @ iand anl @ iand anrl @ Lmpd (La1i (ax_mp tu10 ordLtSuccSelf)) @ Lmpd anrr @ Lsyl ordTrans
				anrl))
		(theorem F nl_wordFlags ((R class)) #"nl_words R -> x_word (x_reg R x_flags)"
			'(Lsyl nl_wordLt (iand Lid (La1i (iani tu10 (ax_mp tu10 ordLtSuccSelf))))))
		(theorem F nl_sameGp ((R T J class)) #"nl_eq R T /\ nl_gp J -> x_reg R J = x_reg T J"
			'(!! opsUseNat j anrl @ mpbid (Teqeqd (Lsyl x_atCong anrr) (Lsyl x_atCong anrr)) @ Lmpd
				(mpbird (noteqd (Lsyl Teqeq1 anrr)) (Lsyl nl_gpFlags anlr)) (Lsyl eal (Lsyl anl anll))))
		(theorem F nl_gpGpr ((H L class)) #"a64_bit H /\ a64_low L -> nl_gp (a64_gpr H L)"
			(let ((nH '(Lsyl anl (bkM_bit anl))) (lH '(Lsyl anr (bkM_bit anl))))
				`(iand (sylc pAddNat (sylc pMulNat (La1i tu8) ,nH) anrl)
					(mpbid (La1i (ordLtCongR ,(bkM-mul 8 2))) @ Lmpd ,lH @ Lmpd ,nH @ Lmpd anrr @ Lmpd anrl (La1i (ax_mp tu8 bkM_dig))))))
		(theorem F nl_gpLow ((L class)) #"a64_low L -> nl_gp L"
			`(iand anl @ Lmpd (La1i ,(bkM-lt 8 16)) @ Lmpd anr @ Lsyl ordTrans anl))
		(theorem F nl_gpRax () #"nl_gp x_rax" `(iani pZeroNat ,(bkM-lt 0 16)))
		(theorem F nl_gpRcx () #"nl_gp x_rcx" `(iani tu1 ,(bkM-lt 1 16)))
		(theorem F nl_gpRdx () #"nl_gp x_rdx" `(iani tu2 ,(bkM-lt 2 16)))
		(theorem F nl_eqCong ((R T S U class)) #"nl_eq R T /\ (S = R /\ U = T) -> nl_eq S U"
			'(mpbid (aneqd (!! aleqd aux1 @ imeq2d (Teqeqd (bkM_regD (opsSym anrl)) (bkM_regD (opsSym anrr))))
				(aneqd (!! aleqd aux2 @ imeq2d (Lsyl bkK_wordC (bkM_regD (opsSym anrl))))
					(!! aleqd aux3 @ imeq2d (Lsyl bkK_wordC (bkM_regD (opsSym anrr)))))) anl))
		(theorem F nl_effHit ((R S J V class)) #"x_movEffect R S J V -> x_reg S J = V" (with-dummies (aux1) 'anl))
		(theorem F nl_effAt ((R S J V class) (bound j set)) #"x_movEffect R S J V -> ~ j = J -> x_reg S j = x_reg R j"
			'(Lsyl eal anr))
		# A MOV writes as an ADD does, with the flags kept
		(theorem F nl_effArith ((R S J V class)) #"x_movEffect R S J V /\ nl_words R /\ nl_gp J -> a64_arith R S J V"
			(proof
				(flags #"x_movEffect R S J V /\ nl_words R /\ nl_gp J /\ (finiteNat j /\ j = x_flags) -> x_reg S x_flags = x_reg R x_flags"
					(mpbid (Teqeqd (Lsyl x_atCong anrr) (Lsyl x_atCong anrr))
						(Lmpd (mpbird (noteqd (Lsyl Teqeq1 anrr)) (anwl (Lsyl (con3 Teqcom) (Lsyl nl_gpFlags anr))))
							(Lsyl nl_effAt an3l))))
				(kept #"x_movEffect R S J V /\ nl_words R /\ nl_gp J -> x_reg S x_flags = x_reg R x_flags"
					(!! opsUseNat j (La1i tu10) flags))
				(iand (iand (Lsyl nl_effHit anll) (mpbird (Lsyl bkK_wordC kept) (Lsyl nl_wordFlags anlr)))
					(!! iald j (Lsyl (syl6 ax_1 nl_effAt) anll)))))
		(theorem F nl_arithWords ((R S J V class)) #"a64_arith R S J V /\ (x_word V /\ nl_words R) -> nl_words S"
			(with-dummies (aux1 aux2)
				'(!! iald j @ exp @ casesd
					(exp (mpbird (Lsyl bkK_wordC (mEqTrd (Lsyl x_atCong anr) (Lsyl anll an3l))) (anwll anrl)))
					(exp @ casesd (exp (mpbird (Lsyl bkK_wordC (Lsyl x_atCong anr)) (Lsyl anlr (anwll anll))))
						(exp (mpbird (Lsyl bkK_wordC (Lmpd anr (Lmpd anlr (Lsyl eal (Lsyl anr (anwll anll))))))
							(Lmpd (anwl anlr) (Lsyl eal (Lsyl anrr (anwll anl))))))))))
		(theorem F nl_arithSame ((R S T U J V class)) #"a64_arith R S J V /\ a64_arith T U J V /\ nl_same R T -> nl_same S U"
			(with-dummies (aux1 aux2)
				'(!! iald j @ exp @ casesd
					(exp (mEqTrd (Lsyl x_atCong anr) (mEqTrd (Lsyl anll (anwll anll))
						(opsSym (mEqTrd (Lsyl x_atCong anr) (Lsyl anll (anwll anlr)))))))
					(exp (mEqTrd (Lmpd anlr (Lmpd anr (Lsyl eal (Lsyl anr (anwll anll)))))
						(mEqTrd (Lmpd anlr (Lsyl eal (anwll anr)))
							(opsSym (Lmpd anlr (Lmpd anr (Lsyl eal (Lsyl anr (anwll anlr))))))))))))

		# --Determinism: 1 instruction from 2 states that are the same but for RFLAGS

		(def F local nl_out ((N K M L S U class)) wff #"(N = K /\ M = L) /\ nl_eq S U")
		(theorem F nl_outArith
			((G wff) (P M R T N K M2 M3 S U J V W class) (n1 #"G -> N = P") (n2 #"G -> K = P /\ M3 = M") (m #"G -> M2 = M")
				(e1 #"G -> a64_arith R S J V") (e2 #"G -> a64_arith T U J W") (v #"G -> V = W") (w #"G -> x_word V")
				(q #"G -> nl_eq R T"))
			#"G -> nl_out N K M2 M3 S U"
			(proof
				(e3 #"G -> a64_arith T U J V" (mpbird (bkM_arithD (La1i mEqId) (La1i mEqId) (La1i mEqId) v) e2))
				(next #"G -> N = K /\ M2 = M3"
					(iand (mEqTrd n1 (opsSym (Lsyl anl n2))) (mEqTrd m (opsSym (Lsyl anr n2)))))
				(iand next (iand (Lsyl nl_arithSame (iand (iand e1 e3) (Lsyl anl q)))
					(iand (Lsyl nl_arithWords (iand e1 (iand w (Lsyl anrl q)))) (Lsyl nl_arithWords (iand e3 (iand w (Lsyl anrr q)))))))))
		(theorem F nl_outEff
			((G wff) (P M R T N K M2 M3 S U J V W class) (n1 #"G -> N = P") (n2 #"G -> K = P /\ M3 = M") (m #"G -> M2 = M")
				(e1 #"G -> x_movEffect R S J V") (e2 #"G -> x_movEffect T U J W") (g #"G -> nl_gp J") (v #"G -> V = W")
				(w #"G -> x_word V") (q #"G -> nl_eq R T"))
			#"G -> nl_out N K M2 M3 S U"
			'(nl_outArith n1 n2 m (Lsyl nl_effArith (iand (iand e1 (Lsyl anrl q)) g))
				(Lsyl nl_effArith (iand (iand e2 (Lsyl anrr q)) g)) v w q))
		(theorem F nl_outSame
			((G wff) (R T N K M2 M3 S U class) (n #"G -> N = K /\ M2 = M3") (s #"G -> S = R") (u #"G -> U = T")
				(q #"G -> nl_eq R T"))
			#"G -> nl_out N K M2 M3 S U"
			'(iand n (Lsyl nl_eqCong (iand q (iand s u)))))
		# The proof OUT of kind -> nl_eq R T -> (M2 = M ->) a64_ins M P T K U M3 -> nl_out, in the context of the kind's
		# fields, with the kind's variables vs; n hypotheses in all
		(define (nl-open vs n out)
			(let loop ((vs vs))
				(if (null? vs)
					(let up ((n n) (out out)) (if (= n 1) out (up (- n 1) (list 'exp out))))
					(list '!! 'eex (car vs) (loop (cdr vs))))))
		(define (nl-app f . hs) (fold (λ (t h) (list 'Lmpd h t)) (list 'Lsyl f (car hs)) (cdr hs)))
		(define (nl-l . ps) (fold (λ (t p) (list 'Lsyl p t)) (car ps) (cdr ps)))
		(theorem F nl_immWord ((M P class)) #"x_fetchImm M P -> x_word (x_imm M P)"
			(let ((b (λ (k) `(Lsyl x_fetchBound ,(caddr (list-ref bkM-ks k))))))
				(let loop ((k 0) (cut '(tu100000000000000 tu1000000000000 tu10000000000 tu100000000 tu1000000 tu10000 tu100)))
					(if (null? cut) (b k) `(x_prepend ,(car cut) ,(b k) ,(loop (+ k 1) (cdr cut)))))))
		(theorem F nl_pow2Nat ((K class)) #"pNat (a64_pow2 K)" (with-dummies (aux1 aux2 aux3) 'pTheNat))
		(theorem F nl_d32Nat ((M P O L class)) #"a64_absOp M P O L -> pNat (a64_d32 M P)"
			(let ((b (λ (p) `(Lsyl anl (Lsyl x_fetchBound (Lsyl ,p (Lsyl anl anr)))))))
				`(wrLe_digitNat ,(b '(Lsyl anl anll)) (wrLe_digitNat ,(b '(Lsyl anr anll)) (wrLe_digitNat ,(b 'anlr) ,(b 'anr))))))
		(theorem F nl_idxSame ((R T class)) #"nl_eq R T -> a64_idx R = a64_idx T"
			'(Lsyl bkM_wrapCong
				(Taddeqd (Lsyl nl_sameGp (iand Lid (La1i nl_gpRdx))) (Tmuleq2d (Lsyl nl_sameGp (iand Lid (La1i nl_gpRcx)))))))
		# The kinds with 2 registers: WITH gets the proofs of the next rip, the second instruction by T, the first effect, and
		# the numbers of the source and destination registers
		(define (nl-rr t with)
			(let*
				((k 'an3l) (src (nl-l k 'anl 'anl)) (dst (nl-l k 'anl 'anr)) (c (nl-l k 'anr))
					(i2 (nl-app t (nl-l src 'anl) (nl-l src 'anr) (nl-l dst 'anl) (nl-l dst 'anr) (nl-l c 'anl 'anl) (nl-l c 'anl 'anr)
						(nl-l c 'anr 'anl) 'anr)))
				(refine
					(nl-open '(a b c d) 4
						(with (nl-l c 'anr 'anr 'anl) i2 (nl-l c 'anr 'anr 'anr) `(Lsyl nl_gpGpr ,src) `(Lsyl nl_gpGpr ,dst))))))
		(theorem F nl_detMovI ((M P R S T U N K M2 M3 class))
			#"a64_movI M P R N S -> nl_eq R T -> M2 = M -> a64_ins M P T K U M3 -> nl_out N K M2 M3 S U"
			(let*
				((k 'an3l) (b (nl-l k 'anl)) (c (nl-l k 'anr 'anr))
					(i2 (nl-app 'bkM_tMovI (nl-l b 'anl) (nl-l b 'anr) (nl-l k 'anr 'anl 'anl) (nl-l k 'anr 'anl 'anr) 'anr)))
				(refine
					(nl-open '(h l) 4
						`(nl_outEff ,(nl-l c 'anr 'anl) (Lsyl anl ,i2) anlr ,(nl-l c 'anr 'anr) (Lsyl anr ,i2) (Lsyl nl_gpGpr ,b)
							(La1i mEqId) (Lsyl nl_immWord ,(nl-l c 'anl)) anllr)))))
		(theorem F nl_detMovR ((M P R S T U N K M2 M3 class))
			#"a64_movR M P R N S -> nl_eq R T -> M2 = M -> a64_ins M P T K U M3 -> nl_out N K M2 M3 S U"
			(nl-rr 'bkM_tMovR
				(λ (n1 i2 e1 src dst)
					`(nl_outEff ,n1 (Lsyl anl ,i2) anlr ,e1 (Lsyl anr ,i2) ,dst (Lsyl nl_sameGp (iand anllr ,src))
						(Lsyl nl_wordGp (iand (Lsyl anrl anllr) ,src)) anllr))))
		(theorem F nl_detAdd ((M P R S T U N K M2 M3 class))
			#"a64_add M P R N S -> nl_eq R T -> M2 = M -> a64_ins M P T K U M3 -> nl_out N K M2 M3 S U"
			(nl-rr 'bkM_tAdd
				(λ (n1 i2 e1 src dst)
					`(nl_outArith ,n1 (Lsyl anl ,i2) anlr ,e1 (Lsyl anr ,i2)
						(Lsyl bkM_wrapCong (Taddeqd (Lsyl nl_sameGp (iand anllr ,dst)) (Lsyl nl_sameGp (iand anllr ,src))))
						(Lsyl bkP3_wrapW
							(sylc pAddNat (Lsyl anl (Lsyl nl_wordGp (iand (Lsyl anrl anllr) ,dst)))
								(Lsyl anl (Lsyl nl_wordGp (iand (Lsyl anrl anllr) ,src)))))
						anllr))))
		(theorem F nl_detSub ((M P R S T U N K M2 M3 class))
			#"a64_sub M P R N S -> nl_eq R T -> M2 = M -> a64_ins M P T K U M3 -> nl_out N K M2 M3 S U"
			(nl-rr 'bkM_tSub
				(λ (n1 i2 e1 src dst)
					`(nl_outArith ,n1 (Lsyl anl ,i2) anlr (Lsyl anl ,e1) (Lsyl anl (Lsyl anr ,i2))
						(nl_wrapInj (Lsyl anl (Lsyl nl_wordGp (iand (Lsyl anrl anllr) ,src))) (Lsyl anrl ,e1) (Lsyl anrl (Lsyl anr ,i2))
							(mEqTrd (Lsyl anrr ,e1)
								(mEqTrd (Lsyl bkM_wrapCong (Lsyl nl_sameGp (iand anllr ,dst)))
									(mEqTrd (opsSym (Lsyl anrr (Lsyl anr ,i2)))
										(Lsyl bkM_wrapCong (Lsyl Taddeq1 (opsSym (Lsyl nl_sameGp (iand anllr ,src)))))))))
						(Lsyl anrl ,e1) anllr))))
		(theorem F nl_detJrcxz ((M P R S T U N K M2 M3 class))
			#"a64_jrcxz M P R N S -> nl_eq R T -> M2 = M -> a64_ins M P T K U M3 -> nl_out N K M2 M3 S U"
			(let*
				((i2 (nl-app 'bkM_tJrcxz (nl-l 'an3l 'anl 'anl) 'anr)) (c (nl-l 'an3l 'anr 'anr))
					(rcx '(Lsyl nl_sameGp (iand anllr (La1i nl_gpRcx))))
					(zero `(mEqTrd (opsSym (anwl ,rcx)) (Lsyl anl anr)))
					(some `(mpbid (noteqd (Teqeq1d (anwl ,rcx))) (Lsyl anl anr))))
				`(exp @ exp @ exp @ nl_outSame
					(iand
						(Lmpd ,c
							(eord
								(exp @ Lmpd (anwl (Lsyl anr ,i2)) @ eord (exp (Lsyl nl_rel8Fun (iand (Lsyl anrr anl) anrr)))
									(exp (sylc absurd anrl (anwl ,zero))))
								(exp @ Lmpd (anwl (Lsyl anr ,i2)) @ eord (exp (sylc absurd (anwl ,some) anrl))
									(exp (mEqTrd (Lsyl anrr anl) (opsSym anrr))))))
						(mEqTrd anlr (opsSym (Lsyl anlr ,i2))))
					,(nl-l 'an3l 'anr 'anl) (Lsyl anll ,i2) anllr)))
		(theorem F nl_detJmp ((M P R S T U N K M2 M3 class))
			#"a64_jmpRcx M P R N S -> nl_eq R T -> M2 = M -> a64_ins M P T K U M3 -> nl_out N K M2 M3 S U"
			(let ((i2 (nl-app 'bkM_tJmp (nl-l 'an3l 'anl 'anl) (nl-l 'an3l 'anl 'anr) 'anr)))
				`(exp @ exp @ exp @ nl_outSame
					(iand (mEqTrd ,(nl-l 'an3l 'anr 'anr) (mEqTrd (Lsyl nl_sameGp (iand anllr (La1i nl_gpRcx))) (opsSym (Lsyl anr ,i2))))
						(mEqTrd anlr (opsSym (Lsyl anlr ,i2))))
					,(nl-l 'an3l 'anr 'anl) (Lsyl anll ,i2) anllr)))
		(theorem F nl_detNop ((M P R S T U N K M2 M3 class))
			#"a64_nop M P R N S -> nl_eq R T -> M2 = M -> a64_ins M P T K U M3 -> nl_out N K M2 M3 S U"
			(let ((i2 (nl-app 'bkM_tNop (nl-l 'an3l 'anl) 'anr)))
				`(exp @ exp @ exp @ nl_outSame
					(iand (mEqTrd ,(nl-l 'an3l 'anr 'anr) (opsSym (Lsyl anll ,i2))) (mEqTrd anlr (opsSym (Lsyl anr ,i2))))
					,(nl-l 'an3l 'anr 'anl) (Lsyl anlr ,i2) anllr)))
		(theorem F nl_detLd ((M P R S T U N K M2 M3 class))
			#"a64_ld M P R N S -> nl_eq R T -> M2 = M -> a64_ins M P T K U M3 -> nl_out N K M2 M3 S U"
			(let*
				((l (nl-l 'an3l 'anl 'anl)) (a (nl-l 'an3l 'anl 'anr 'anl)) (c (nl-l 'an3l 'anr))
					(i2 (nl-app 'bkM_tLd l (nl-l a 'anll) (nl-l a 'anlr) (nl-l a 'anrl) (nl-l a 'anrr) 'anr)))
				(with-dummies (aux1 aux2)
					(nl-open '(l x) 4
						`(opsUse (Lsyl anr ,i2)
							(nl_outEff (anwl ,(nl-l c 'anl 'anl)) (anwl (Lsyl anl ,i2)) (anwl anlr) (anwl ,(nl-l c 'anr)) anrr
								(anwl (Lsyl nl_gpLow ,l)) (sylc bkM_rdFun (anwl ,(nl-l c 'anl 'anr)) anrl)
								(anwl (Lsyl bkM_rdWord ,(nl-l c 'anl 'anr))) (anwl anllr)))))))
		(theorem F nl_detLdx ((M P R S T U N K M2 M3 class))
			#"a64_ldx M P R N S -> nl_eq R T -> M2 = M -> a64_ins M P T K U M3 -> nl_out N K M2 M3 S U"
			(let*
				((a (nl-l 'an3l 'anl)) (c 'anr) (ins 'anlr) (up (λ (x) (list 'anwl x)))
					(i2 (nl-app 'bkM_tLdx (nl-l a 'anll) (nl-l a 'anlr) (nl-l a 'anrl) (nl-l a 'anrr) 'anr)))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11)
					`(exp @ exp @ exp @ opsUse ,(nl-l 'an3l 'anr) @ opsUse (anwl (Lsyl anr ,i2)) @
						nl_outEff (Lsyl anll anlr) ,(up (up `(Lsyl anl ,i2))) ,(up (up 'anlr)) (Lsyl anr anlr) anrr (La1i nl_gpRax)
						(sylc bkM_rdFun
							(mpbid (bkM_rdD (La1i mEqId) (Lsyl nl_idxSame ,(up (up 'anllr))) (La1i mEqId)) (Lsyl anlr anlr)) anrl)
						(Lsyl bkM_rdWord (Lsyl anlr anlr)) ,(up (up 'anllr))))))
		(theorem F nl_detShr ((M P R S T U N K M2 M3 class))
			#"a64_shr M P R N S -> nl_eq R T -> M2 = M -> a64_ins M P T K U M3 -> nl_out N K M2 M3 S U"
			(let*
				((a (nl-l 'an3l 'anl)) (up (λ (x) `(anwll ,x)))
					(i2 (nl-app 'bkM_tShr (nl-l a 'anl 'anl) (nl-l a 'anl 'anr) (nl-l a 'anr 'anl) 'anr))
					(one (λ (p) `(Lsyl ,p anlr))) (two (λ (p) `(Lsyl ,p anr)))
					(rcx (up '(Lsyl nl_sameGp (iand anllr (La1i nl_gpRcx))))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20)
					`(exp @ exp @ exp @ Lmpd ,(nl-l 'an3l 'anr 'anr) @ opsElim @ opsElim @ exp @ Lmpd (anwl (Lsyl anr ,i2)) @ opsElim @
						opsElim @ exp @
						nl_outArith ,(up (nl-l 'an3l 'anr 'anl)) ,(up `(Lsyl anl ,i2)) ,(up 'anlr) ,(one 'anrr) ,(two 'anrr)
						(nl_divFun (La1i nl_pow2Nat) ,(one 'anll) ,(one 'anlr) ,(two 'anll) ,(two 'anlr)
							(mEqTrd (opsSym ,(one 'anrl)) (mEqTrd ,rcx ,(two 'anrl))))
						(nl_divWord (La1i nl_pow2Nat) ,(one 'anll) ,(one 'anlr) ,(one 'anrl)
							,(up '(Lsyl nl_wordGp (iand (Lsyl anrl anllr) (La1i nl_gpRcx)))))
						,(up 'anllr)))))
		(theorem F nl_detSt ((M P R S T U N K M2 M3 class))
			#"a64_st M P R N S M2 -> nl_eq R T -> a64_ins M P T K U M3 -> nl_out N K M2 M3 S U"
			(let*
				((l (nl-l 'anll 'anl 'anl)) (a (nl-l 'anll 'anl 'anr 'anl)) (c (nl-l 'anll 'anr))
					(i2 (nl-app 'bkM_tSt l (nl-l a 'anll) (nl-l a 'anlr) (nl-l a 'anrl) (nl-l a 'anrr) 'anr)))
				(refine
					(nl-open '(l) 3
						`(nl_outSame
							(iand (mEqTrd ,(nl-l c 'anl 'anl) (opsSym (Lsyl anll ,i2)))
								(Lsyl nl_wrFun
									(iand
										(iand ,(nl-l c 'anr)
											(mpbird (bkM_wrXD (Lsyl nl_sameGp (iand anlr (Lsyl nl_gpLow ,l)))) (Lsyl anr ,i2)))
										(Lsyl nl_d32Nat ,(nl-l 'anll 'anl 'anr)))))
							,(nl-l c 'anl 'anr) (Lsyl anlr ,i2) anlr)))))
		(theorem F nl_detStx ((M P R S T U N K M2 M3 class))
			#"a64_stx M P R N S M2 -> nl_eq R T -> a64_ins M P T K U M3 -> nl_out N K M2 M3 S U"
			(let*
				((a (nl-l 'anll 'anl)) (c (nl-l 'anll 'anr))
					(i2 (nl-app 'bkM_tStx (nl-l a 'anll) (nl-l a 'anlr) (nl-l a 'anrl) (nl-l a 'anrr) 'anr)))
				`(exp @ exp @ nl_outSame
					(iand (mEqTrd ,(nl-l c 'anl 'anl) (opsSym (Lsyl anll ,i2)))
						(Lsyl nl_wrFun
							(iand
								(iand ,(nl-l c 'anr)
									(mpbird
										(bkM_wrD (La1i mEqId) (Lsyl nl_idxSame anlr) (Lsyl nl_sameGp (iand anlr (La1i nl_gpRax))))
										(Lsyl anr ,i2)))
								(La1i nl_wrapNat))))
					,(nl-l c 'anl 'anr) (Lsyl anlr ,i2) anlr)))
		(theorem F nl_aInsDet ((M P R S T U N K M2 M3 class))
			#"nl_eq R T /\ a64_ins M P R N S M2 /\ a64_ins M P T K U M3 -> nl_out N K M2 M3 S U"
			(let ((k (λ (x) (list 'Lcom12 x))))
				`(imp @ imp @ bkM_insE ,@(map k '(nl_detMovI nl_detMovR nl_detAdd nl_detSub nl_detJrcxz nl_detJmp nl_detNop
					nl_detLd nl_detLdx nl_detShr nl_detSt nl_detStx)))))
		# The byte instructions: an opcode fixes the effect
		(theorem F nl_decLoad8 ((M P R N S W class)) #"p4_opLoad8 M P -> p4_ins M P R N S W -> p4_fxLoad8 M P R N S W"
			(p4-project 0))
		(theorem F nl_decStore8 ((M P R N S W class)) #"p4_opStore8 M P -> p4_ins M P R N S W -> p4_fxStore8 M P R N S W"
			(p4-project 1))
		(theorem F nl_decZx8 ((M P R N S W class)) #"p4_opZx8 M P -> p4_ins M P R N S W -> p4_fxZx8 M P R N S W"
			(p4-project 2))
		(theorem F nl_decShl32 ((M P R N S W class)) #"p4_opShl32 M P -> p4_ins M P R N S W -> p4_fxShl32 M P R N S W"
			(p4-project 3))
		(theorem F nl_decLoad64 ((M P R N S W class)) #"p4_opLoad64 M P -> p4_ins M P R N S W -> p4_fxLoad64 M P R N S W"
			(p4-project 4))
		(theorem F nl_decStore64 ((M P R N S W class)) #"p4_opStore64 M P -> p4_ins M P R N S W -> p4_fxStore64 M P R N S W"
			(p4-project 5))
		(theorem F nl_p4Idx ((R T class)) #"nl_eq R T -> p4_idx R = p4_idx T"
			'(Lsyl bkM_wrapCong
				(Taddeqd (Lsyl nl_sameGp (iand Lid (La1i nl_gpRdx))) (Lsyl nl_sameGp (iand Lid (La1i nl_gpRcx))))))
		(theorem F nl_p4Al ((R T class)) #"nl_eq R T -> p4_al R = p4_al T"
			'(Lsyl wrCode_loCong (Lsyl nl_sameGp (iand Lid (La1i nl_gpRax)))))
		(theorem F nl_raxNat ((R class)) #"nl_words R -> pNat (x_reg R x_rax)"
			'(Lsyl anl (Lsyl nl_wordGp (iand Lid (La1i nl_gpRax)))))
		(theorem F nl_rcxNat ((R class)) #"nl_words R -> pNat (x_reg R x_rcx)"
			'(Lsyl anl (Lsyl nl_wordGp (iand Lid (La1i nl_gpRcx)))))
		(theorem F nl_wr8Seq ((M A V W class)) #"p4_wr8 M A V W -> bytes_seq W (x_len W) /\ x_len W = x_len M"
			(with-dummies (aux1) '(Lsyl anl anl)))
		(theorem F nl_wr8Rx ((M A V W class)) #"p4_wr8 M A V W -> pNat A -> x_addr (x_offset A) = A"
			(with-dummies (aux1) '(exp (Lsyl anl (mpbid (Lsyl x_rxCong (Dadd02 anr)) (Lsyl anll (Lsyl anl (Lsyl anr (Lsyl anl anl)))))))))
		(theorem F nl_wr8Fun ((M A V W1 W2 class)) #"p4_wr8 M A V W1 /\ p4_wr8 M A V W2 /\ pNat A -> W1 = W2"
			(proof
				(rx #"p4_wr8 M A V W1 /\ p4_wr8 M A V W2 /\ pNat A -> x_addr (x_offset A) = A"
					(Lmpd anr (Lsyl nl_wr8Rx anll)))
				(w1 #"p4_wr8 M A V W1 /\ p4_wr8 M A V W2 /\ pNat A -> p4_wr8 M (x_addr (x_offset A)) V W1"
					(mpbird (Lsyl p4_wr8Addr rx) anll))
				(w2 #"p4_wr8 M A V W1 /\ p4_wr8 M A V W2 /\ pNat A -> p4_wr8 M (x_addr (x_offset A)) V W2"
					(mpbird (Lsyl p4_wr8Addr rx) anlr))
				(hit #"p4_wr8 M A V W1 /\ p4_wr8 M A V W2 /\ pNat A /\ pNat i /\ i = x_offset A -> x_at W1 i = x_at W2 i"
					(mEqTrd (Lsyl x_atCong anr)
						(mEqTrd (sylc p4cM_wr8At (anwll w1) (La1i pTheNat))
							(opsSym (mEqTrd (Lsyl x_atCong anr) (sylc p4cM_wr8At (anwll w2) (La1i pTheNat)))))))
				(miss #"p4_wr8 M A V W1 /\ p4_wr8 M A V W2 /\ pNat A /\ pNat i /\ ~ i = x_offset A -> x_at W1 i = x_at W2 i"
					(mEqTrd (Lmpd anr (Lmpd anlr (Lmpd (La1i pTheNat) (Lsyl p4cM_wr8Out (anwll w1)))))
						(opsSym (Lmpd anr (Lmpd anlr (Lmpd (La1i pTheNat) (Lsyl p4cM_wr8Out (anwll w2))))))))
				(at #"p4_wr8 M A V W1 /\ p4_wr8 M A V W2 /\ pNat A /\ pNat i -> x_at W1 i = x_at W2 i"
					(casesd (exp hit) (exp miss)))
				(seq1 #"p4_wr8 M A V W1 /\ p4_wr8 M A V W2 /\ pNat A -> bytes_seq W1 (x_len W1)"
					(Lsyl anl (Lsyl nl_wr8Seq anll)))
				(seq2 #"p4_wr8 M A V W1 /\ p4_wr8 M A V W2 /\ pNat A -> bytes_seq W2 (x_len W1)"
					(mpbid (Lsyl xSqCong (mEqTrd (Lsyl anr (Lsyl nl_wr8Seq anlr)) (opsSym (Lsyl anr (Lsyl nl_wr8Seq anll)))))
						(Lsyl anl (Lsyl nl_wr8Seq anlr))))
				(sylc nl_seqExt (iand seq1 seq2) (!! iald i (exp at)))))
		(theorem F nl_detLoad8 ((M P R S T U N K M2 M3 class))
			#"nl_eq R T /\ p4_fxLoad8 M P R N S M2 /\ p4_fxLoad8 M P T K U M3 -> nl_out N K M2 M3 S U"
			'(nl_outEff (Lsyl anll anlr) (Lsyl anl anr) (Lsyl anlr anlr) (Lsyl anrr anlr) (Lsyl anrr anr) (La1i nl_gpRax)
				(bkM_codeD (La1i mEqId) (Lsyl nl_p4Idx anll))
				(sylc p4cB_octW (Lsyl anl (Lsyl x_fetchBound (Lsyl anrl anlr))) (Lsyl anr (Lsyl x_fetchBound (Lsyl anrl anlr))))
				anll))
		(theorem F nl_detZx8 ((M P R S T U N K M2 M3 class))
			#"nl_eq R T /\ p4_fxZx8 M P R N S M2 /\ p4_fxZx8 M P T K U M3 -> nl_out N K M2 M3 S U"
			'(nl_outEff (Lsyl anll anlr) (Lsyl anl anr) (Lsyl anlr anlr) (Lsyl anr anlr) (Lsyl anr anr) (La1i nl_gpRax)
				(Lsyl nl_p4Al anll) (Lsyl (imp p4cB_octW) (Lsyl p4_alByte (Lsyl nl_raxNat (Lsyl anrl anll)))) anll))
		(theorem F nl_detShl32 ((M P R S T U N K M2 M3 class))
			#"nl_eq R T /\ p4_fxShl32 M P R N S M2 /\ p4_fxShl32 M P T K U M3 -> nl_out N K M2 M3 S U"
			'(nl_outArith (Lsyl anll anlr) (Lsyl anl anr) (Lsyl anlr anlr) (Lsyl anr anlr) (Lsyl anr anr)
				(Lsyl bkM_wrapCong (Lsyl Tmuleq1 (Lsyl nl_sameGp (iand anll (La1i nl_gpRcx)))))
				(Lsyl bkP3_wrapW (sylc pMulNat (Lsyl nl_rcxNat (Lsyl anrl anll)) (La1i tu100000000))) anll))
		(theorem F nl_detStore8 ((M P R S T U N K M2 M3 class))
			#"nl_eq R T /\ p4_fxStore8 M P R N S M2 /\ p4_fxStore8 M P T K U M3 -> nl_out N K M2 M3 S U"
			'(nl_outSame
				(iand (mEqTrd (Lsyl anll anlr) (opsSym (Lsyl anll anr)))
					(Lsyl nl_wr8Fun
						(iand
							(iand (Lsyl anr anlr)
								(mpbird (p4cX_wr8D (La1i mEqId) (Lsyl nl_p4Idx anll) (Lsyl nl_p4Al anll)) (Lsyl anr anr)))
							(La1i nl_wrapNat))))
				(Lsyl anlr anlr) (Lsyl anlr anr) anll))
		(theorem F nl_detLoad64 ((M P R S T U N K M2 M3 class))
			#"nl_eq R T /\ p4_fxLoad64 M P R N S M2 /\ p4_fxLoad64 M P T K U M3 -> nl_out N K M2 M3 S U"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				'(opsUse (Lsyl anr anlr) @ opsUse (anwl (Lsyl anr anr)) @
					nl_outEff (anwll (Lsyl anll anlr)) (anwll (Lsyl anl anr)) (anwll (Lsyl anlr anlr)) (Lsyl anr anlr) anrr (La1i nl_gpRax)
						(sylc bkM_rdFun (mpbid (bkM_rdD (La1i mEqId) (anwll (Lsyl nl_p4Idx anll)) (La1i mEqId)) (Lsyl anl anlr)) anrl)
						(Lsyl bkM_rdWord (Lsyl anl anlr)) (anwll anll))))
		(theorem F nl_detStore64 ((M P R S T U N K M2 M3 class))
			#"nl_eq R T /\ p4_fxStore64 M P R N S M2 /\ p4_fxStore64 M P T K U M3 -> nl_out N K M2 M3 S U"
			'(nl_outSame
				(iand (mEqTrd (Lsyl anll anlr) (opsSym (Lsyl anll anr)))
					(Lsyl nl_wrFun
						(iand
							(iand (Lsyl anr anlr)
								(mpbird (bkM_wrD (La1i mEqId) (Lsyl nl_p4Idx anll) (Lsyl nl_sameGp (iand anll (La1i nl_gpRax)))) (Lsyl anr anr)))
							(La1i nl_wrapNat))))
				(Lsyl anlr anlr) (Lsyl anlr anr) anll))
		# The memory, rip and bank of a step are functions of the state before it, RFLAGS aside
		(theorem F nl_insDet ((M P R S T U N K M2 M3 class))
			#"nl_eq R T /\ p4_ins M P R N S M2 /\ p4_ins M P T K U M3 -> nl_out N K M2 M3 S U"
			(let ((new (λ (det dec)
						`(exp (Lsyl ,det (iand (iand (Lsyl anll anl) (Lsyl anr anr)) (Lmpd (Lsyl anr anl) (Lsyl ,dec (Lsyl anl anr)))))))))
				`(Lmpd anlr
					(eord (exp (Lsyl nl_aInsDet (iand (iand (Lsyl anll anl) anr) (mpbid (Lsyl p4_legacyOnly anr) (Lsyl anr anl)))))
						(eord ,(new 'nl_detLoad8 'nl_decLoad8)
							(eord ,(new 'nl_detStore8 'nl_decStore8)
								(eord ,(new 'nl_detZx8 'nl_decZx8)
									(eord ,(new 'nl_detShl32 'nl_decShl32)
										(eord ,(new 'nl_detLoad64 'nl_decLoad64) ,(new 'nl_detStore64 'nl_decStore64))))))))))

		# --Progress: where 1 state has an instruction, the other has it too

		(theorem F nl_putSet ((t set) (J V class)) #"pNat J /\ pNat V -> ir_isSet (x_put t J V)"
			'(Lmpd (Lsyl xi_natSet anr) @ Lmpd (Lsyl xi_natSet anl) @ La1i (ax_mp ir_setIsSet a64f_bankSet)))
		(theorem F nl_newEff ((t set) (J V class) (bound u set)) #"nl_gp J /\ pNat V -> E. u x_movEffect t u J V"
			'(Lmpd (Lsyl nl_putSet (iand anll anr)) @ !! eximd u @ exp @ mpbird
				(bkM_effD (La1i mEqId) anr (La1i mEqId) (La1i mEqId)) (sylc x_putMove (Lsyl anll anl) anlr)))
		(theorem F nl_newArith ((t set) (J V class) (bound u set))
			#"nl_words t /\ (nl_gp J /\ pNat V) -> E. u a64_arith t u J V"
			'(Lmpd (Lsyl nl_newEff anr) @ !! eximd u @ exp @ Lsyl nl_effArith @ iand (iand anr anll) (Lsyl anrl anl)))
		# The right spine of a conjunction of n parts, proved by H, with its last part proved by NEW
		(define (nl-last n h new) (if (= n 1) new `(iand (Lsyl anl ,h) ,(nl-last (- n 1) `(Lsyl anr ,h) new))))
		(define (nl-ins vs) (λ (pf) (fold (λ (pf v) (list 'Lsyl (list '!! 'iex v) pf)) pf (reverse vs))))
		# kind -> nl_eq R t -> E. u kind, from NEW, a new bank, and LAST, the kind's last part for it
		(define (nl-go vs n new last)
			(nl-open vs 2
				`(Lmpd ,new (!! eximd u (exp ,((nl-ins vs) (nl-last n '(Lsyl anl anl) last)))))))
		(theorem F nl_goMovI ((M P R N S class) (t set) (bound u set)) #"a64_movI M P R N S -> nl_eq R t -> E. u a64_movI M P t N u"
			(nl-go '(h l) 5 `(Lsyl nl_newEff (iand (Lsyl nl_gpGpr ,(nl-l 'anl 'anl)) (Lsyl anl (Lsyl nl_immWord ,(nl-l 'anl 'anr 'anr 'anl))))) 'anr))
		(define (nl-goRr new last)
			(let ((src '(Lsyl nl_gpGpr (Lsyl anl (Lsyl anl anl)))) (dst '(Lsyl nl_gpGpr (Lsyl anr (Lsyl anl anl)))))
				(nl-go '(a b c d) 5 (new src dst) (last src dst))))
		(define (nl-tw g) `(Lsyl anl (Lsyl nl_wordGp (iand (Lsyl anrr anr) ,g))))
		(theorem F nl_goMovR ((M P R N S class) (t set) (bound u set)) #"a64_movR M P R N S -> nl_eq R t -> E. u a64_movR M P t N u"
			(nl-goRr (λ (src dst) `(Lsyl nl_newEff (iand ,dst ,(nl-tw src)))) (λ (src dst) 'anr)))
		(theorem F nl_goAdd ((M P R N S class) (t set) (bound u set)) #"a64_add M P R N S -> nl_eq R t -> E. u a64_add M P t N u"
			(nl-goRr (λ (src dst) `(Lsyl nl_newArith (iand (Lsyl anrr anr) (iand ,dst (La1i nl_wrapNat))))) (λ (src dst) 'anr)))
		(theorem F nl_goSub ((M P R N S class) (t set) (bound u set)) #"a64_sub M P R N S -> nl_eq R t -> E. u a64_sub M P t N u"
			(let ((old (nl-l 'anl 'anr 'anr 'anr 'anr)) (hit '(Lsyl anll anr)))
				(with-dummies (aux1 aux2 aux3)
					(nl-goRr
						(λ (src dst) `(Lsyl nl_newArith (iand (Lsyl anrr anr) (iand ,dst (Lsyl anl (Lsyl anrl ,old))))))
						(λ (src dst)
							`(iand (mpbird (bkM_arithD (La1i mEqId) (La1i mEqId) (La1i mEqId) ,hit) anr)
								(iand (mpbird (Lsyl bkK_wordC ,hit) (anwl (Lsyl anrl ,old)))
									(mEqTrd (Lsyl bkM_wrapCong (Taddeqd (opsSym (anwl (Lsyl nl_sameGp (iand anr ,src)))) ,hit))
										(mEqTrd (anwl (Lsyl anrr ,old)) (Lsyl bkM_wrapCong (anwl (Lsyl nl_sameGp (iand anr ,dst)))))))))))))
		# The kinds that keep the bank
		(define (nl-keep n)
			`(exp @ Lsyl (!! put u (exp (iand (Lsyl anl (Lsyl anl anr)) (iand (Lsyl (bi2i mSetEq) anl) (Lsyl anr anr))))) (iand anl ,n)))
		(theorem F nl_goJrcxz ((M P R N S class) (t set) (bound u set)) #"a64_jrcxz M P R N S -> nl_eq R t -> E. u a64_jrcxz M P t N u"
			(nl-keep
				'(mpbid (oreqd (aneq1d (Teqeq1d (Lsyl nl_sameGp (iand anr (La1i nl_gpRcx)))))
						(aneq1d (noteqd (Teqeq1d (Lsyl nl_sameGp (iand anr (La1i nl_gpRcx)))))))
					(Lsyl anr (Lsyl anr anl)))))
		(theorem F nl_goJmp ((M P R N S class) (t set) (bound u set)) #"a64_jmpRcx M P R N S -> nl_eq R t -> E. u a64_jmpRcx M P t N u"
			(nl-keep '(mEqTrd (Lsyl anr (Lsyl anr anl)) (Lsyl nl_sameGp (iand anr (La1i nl_gpRcx))))))
		(theorem F nl_goNop ((M P R N S class) (t set) (bound u set)) #"a64_nop M P R N S -> nl_eq R t -> E. u a64_nop M P t N u"
			(nl-keep '(Lsyl anr (Lsyl anr anl))))
		(theorem F nl_goLd ((M P R N S class) (t set) (bound u set)) #"a64_ld M P R N S -> nl_eq R t -> E. u a64_ld M P t N u"
			(nl-go '(l x) 3
				`(Lsyl nl_newEff (iand (Lsyl nl_gpLow ,(nl-l 'anl 'anl 'anl)) (Lsyl anl (Lsyl bkM_rdWord ,(nl-l 'anl 'anr 'anl 'anr))))) 'anr))
		(theorem F nl_goLdx ((M P R N S class) (t set) (bound u set)) #"a64_ldx M P R N S -> nl_eq R t -> E. u a64_ldx M P t N u"
			(with-dummies (aux1 aux2)
				`(exp @ Lmpd (Lsyl anr anl) @ opsElim @ exp @
					Lmpd (Lsyl nl_newEff (iand (La1i nl_gpRax) (Lsyl anl (Lsyl bkM_rdWord (Lsyl anlr anr))))) @ !! eximd u @ exp @
					iand (anwll anll) @ Lsyl iex @ iand
					(iand (Lsyl anll anlr)
						(mpbid (bkM_rdD (La1i mEqId) (Lsyl nl_idxSame (anwll anr)) (La1i mEqId)) (Lsyl anlr anlr))) anr)))
		(theorem F nl_goShr ((M P R N S class) (t set) (bound u set)) #"a64_shr M P R N S -> nl_eq R t -> E. u a64_shr M P t N u"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				`(exp @ Lmpd (Lsyl anrr anl) @ opsElim @ opsElim @ exp @
					Lmpd (Lsyl nl_newArith (iand (Lsyl anrr anlr) (iand (La1i nl_gpRcx) (Lsyl anll anr)))) @ !! eximd u @ exp @
					iand (anwll anll) @ iand (anwll (Lsyl anrl anl)) @ Lsyl iex @ Lsyl iex @ iand (Lsyl anl anlr) @ iand
					(mEqTrd (opsSym (Lsyl nl_sameGp (iand (anwll anr) (La1i nl_gpRcx)))) (Lsyl anrl anlr)) anr)))
		(define (nl-store address value)
			`(iand (Lsyl anl (Lsyl anl anr))
				(iand (iand (Lsyl anll (Lsyl anr (Lsyl anl anr))) (Lsyl (bi2i mSetEq) anl))
					(mpbid (bkM_wrD (La1i mEqId) ,address ,value) (Lsyl anr (Lsyl anr (Lsyl anl anr)))))))
		(theorem F nl_goSt ((M P R N S M2 class) (t set) (bound u set))
			#"a64_st M P R N S M2 -> nl_eq R t -> E. u a64_st M P t N u M2"
			(nl-open '(l) 2
				`(Lsyl (!! put u (exp (Lsyl (!! iex l)
							,(nl-store '(La1i mEqId) '(Lsyl nl_sameGp (iand (Lsyl anr anr) (Lsyl nl_gpLow (Lsyl anll (Lsyl anl anr)))))))))
					Lid)))
		(theorem F nl_goStx ((M P R N S M2 class) (t set) (bound u set))
			#"a64_stx M P R N S M2 -> nl_eq R t -> E. u a64_stx M P t N u M2"
			`(exp (!! put u (exp ,(nl-store '(Lsyl nl_idxSame (Lsyl anr anr)) '(Lsyl nl_sameGp (iand (Lsyl anr anr) (La1i nl_gpRax))))))))
		(theorem F nl_aInsGo ((M P R N S M2 class) (t set) (bound u set))
			#"nl_eq R t /\ a64_ins M P R N S M2 -> E. u a64_ins M P t N u M2"
			(let*
				((in (λ (path pf) (fold (λ (pf side) (list side pf)) pf path)))
					(a (λ (go . path)
							`(exp @ exp @ Lmpd (Lmpd anll (Lsyl ,go anlr)) @ !! eximd u @ exp ,(list 'orld (list 'iand 'anlr (in path 'anr))))))
					(b (λ (go . path)
							`(exp @ exp @ Lmpd (Lmpd anll (Lsyl ,go anlr)) @ !! eximd u @ exp
								,(list 'orrd (list 'orld (list 'iand 'anlr (in path 'anr)))))))
					(c (λ (go side) `(exp @ Lmpd (Lmpd anl (Lsyl ,go anr)) @ !! eximd u @ exp (orrd (orrd (,side anr)))))))
				`(imp @ bkM_insE
					,(a 'nl_goMovI 'orld 'orld) ,(a 'nl_goMovR 'orrd 'orld) ,(a 'nl_goAdd 'orld 'orld 'orrd) ,(a 'nl_goSub 'orrd 'orld 'orrd)
					,(a 'nl_goJrcxz 'orld 'orrd 'orrd) ,(a 'nl_goJmp 'orld 'orrd 'orrd 'orrd) ,(a 'nl_goNop 'orrd 'orrd 'orrd 'orrd)
					,(b 'nl_goLd 'orld 'orld) ,(b 'nl_goLdx 'orrd 'orld) ,(b 'nl_goShr 'orrd) ,(c 'nl_goSt 'orld) ,(c 'nl_goStx 'orrd))))
		(theorem F nl_goLoad8 ((M P R N S M2 class) (t set) (bound u set))
			#"nl_eq R t /\ (p4_opLoad8 M P /\ p4_fxLoad8 M P R N S M2) -> E. u p4_ins M P t N u M2"
			(proof
				(fetch #"nl_eq R t /\ (p4_opLoad8 M P /\ p4_fxLoad8 M P R N S M2) -> x_fetchAt M (p4_idx t) mz"
					(mpbid (bkM_fetchAtD (La1i mEqId) (Lsyl nl_p4Idx anl)) (Lsyl anrl anrr)))
				(Lmpd (Lsyl nl_newEff (iand (La1i nl_gpRax) (Lsyl anl (Lsyl x_fetchBound fetch))))
					(!! eximd u (exp (orrd (orld (iand (Lsyl anrl anl) (iand (Lsyl anl (Lsyl anrr anl)) (iand (Lsyl fetch anl) anr))))))))))
		(theorem F nl_goStore8 ((M P R N S M2 class) (t set) (bound u set))
			#"nl_eq R t /\ (p4_opStore8 M P /\ p4_fxStore8 M P R N S M2) -> E. u p4_ins M P t N u M2"
			'(!! put u (exp (orrd (orrd (orld (iand (Lsyl anrl anr)
				(iand (iand (Lsyl anll (Lsyl anrr anr)) (Lsyl (bi2i mSetEq) anl))
					(mpbid (p4cX_wr8D (La1i mEqId) (Lsyl nl_p4Idx (Lsyl anl anr)) (Lsyl nl_p4Al (Lsyl anl anr)))
						(Lsyl anr (Lsyl anrr anr)))))))))))
		(theorem F nl_goZx8 ((M P R N S M2 class) (t set) (bound u set))
			#"nl_eq R t /\ (p4_opZx8 M P /\ p4_fxZx8 M P R N S M2) -> E. u p4_ins M P t N u M2"
			'(Lmpd (Lsyl nl_newEff (iand (La1i nl_gpRax) (Lsyl anl (Lsyl p4_alByte (Lsyl nl_raxNat (Lsyl anrr anl))))))
				(!! eximd u (exp (orrd (orrd (orrd (orld (iand (Lsyl anrl anl) (iand (Lsyl anl (Lsyl anrr anl)) anr))))))))))
		(theorem F nl_goShl32 ((M P R N S M2 class) (t set) (bound u set))
			#"nl_eq R t /\ (p4_opShl32 M P /\ p4_fxShl32 M P R N S M2) -> E. u p4_ins M P t N u M2"
			(proof
				(new #"nl_eq R t /\ (p4_opShl32 M P /\ p4_fxShl32 M P R N S M2) -> E. u a64_arith t u x_rcx (p4_shl32 t)"
					(Lsyl nl_newArith (iand (Lsyl anrr anl) (La1i (iani nl_gpRcx nl_wrapNat)))))
				(Lmpd new (!! eximd u (exp (orrd (orrd (orrd (orrd (orld (iand (Lsyl anrl anl) (iand (Lsyl anl (Lsyl anrr anl)) anr))))))))))))
		(theorem F nl_goLoad64 ((M P R N S M2 class) (t set) (bound u set))
			#"nl_eq R t /\ (p4_opLoad64 M P /\ p4_fxLoad64 M P R N S M2) -> E. u p4_ins M P t N u M2"
			(with-dummies (aux1 aux2)
				'(opsUse (Lsyl anr anrr)
					(Lmpd (Lsyl nl_newEff (iand (La1i nl_gpRax) (Lsyl anl (Lsyl bkM_rdWord anrl))))
						(!! eximd u (exp (orrd (orrd (orrd (orrd (orrd (orld
							(iand (Lsyl anrl anll) (iand (Lsyl anl (Lsyl anrr anll))
								(Lsyl iex (iand
									(mpbid (bkM_rdD (La1i mEqId) (Lsyl nl_p4Idx (Lsyl anl anll)) (La1i mEqId)) (Lsyl anrl anl)) anr))))))))))))))))
		(theorem F nl_goStore64 ((M P R N S M2 class) (t set) (bound u set))
			#"nl_eq R t /\ (p4_opStore64 M P /\ p4_fxStore64 M P R N S M2) -> E. u p4_ins M P t N u M2"
			'(!! put u (exp (orrd (orrd (orrd (orrd (orrd (orrd (iand (Lsyl anrl anr)
				(iand (iand (Lsyl anll (Lsyl anrr anr)) (Lsyl (bi2i mSetEq) anl))
					(mpbid (bkM_wrD (La1i mEqId) (Lsyl nl_p4Idx (Lsyl anl anr)) (Lsyl nl_sameGp (iand (Lsyl anl anr) (La1i nl_gpRax))))
						(Lsyl anr (Lsyl anrr anr))))))))))))))
		(theorem F nl_insGo ((M P R N S M2 class) (t set) (bound u set))
			#"nl_eq R t /\ p4_ins M P R N S M2 -> E. u p4_ins M P t N u M2"
			(let ((new (λ (go) `(exp (Lsyl ,go (iand (Lsyl anl anl) anr))))))
				`(Lmpd anr
					(eord (exp (Lsyl (!! eximi u p4f_old) (Lsyl nl_aInsGo (iand (Lsyl anl anl) anr))))
						(eord ,(new 'nl_goLoad8) (eord ,(new 'nl_goStore8) (eord ,(new 'nl_goZx8)
							(eord ,(new 'nl_goShl32) (eord ,(new 'nl_goLoad64) ,(new 'nl_goStore64))))))))))

		# --Runs in lockstep

		(theorem F nl_emSys ((M P R class) (tr w set)) #"p4cX_em M P R tr w -> x_sysPrefix M P"
			'(eori (!! eex aux1 @ !! eex aux2 @ !! eex aux3 @ !! eex aux4 @ !! eex aux5 @ !! eex aux6 @ Lsyl p4cX_trapSys bkM_emitTrap)
				(!! eex aux1 @ !! eex aux2 @ !! eex aux3 @ Lsyl p4cX_trapSys (Lsyl anll (Lsyl anl anr)))))
		(theorem F nl_headed ((M P R N S class) (t t2 set) (bound b z d e set))
			#"E. b E. z E. d E. e (x_emitStep M P R N S b z d e /\ zOp e t2 t) -> ~ zEmpty t"
			'(eex @ eex @ eex @ eex @ Lsyl opNonEmpty anr))
		# No `mmap` call from rip `P`
		(def F local nl_noMm ((M P R class) (dummy p2 r2 m2 set)) wff #"~ E. p2 E. r2 E. m2 x_mmapStep M P R p2 r2 m2")
		# With no event left to emit and no `mmap` call, a step is silent
		(theorem F nl_quietAt ((p r m tr t t2 p1 r1 m1 t1 t3 set) (bound p2 r2 m2 b z d e set))
			#"a64_cfg p r m tr t /\ (zEmpty tr /\ nl_noMm m p r) /\ ((a64_cfg p1 r1 m1 t1 t /\ a64_cfg p2 r2 m2 t3 t2) /\ ((t3 = t1 /\ p4_ins m1 p1 r1 p2 r2 m2) \/ ((m2 = m1 /\ E. b E. z E. d E. e (x_emitStep m1 p1 r1 p2 r2 b z d e /\ zOp e t3 t1)) \/ (t3 = t1 /\ x_mmapStep m1 p1 r1 p2 r2 m2)))) -> p4cX_out m p r tr t2"
			(proof
				(same #"a64_cfg p r m tr t /\ (zEmpty tr /\ nl_noMm m p r) /\ ((a64_cfg p1 r1 m1 t1 t /\ a64_cfg p2 r2 m2 t3 t2) /\ ((t3 = t1 /\ p4_ins m1 p1 r1 p2 r2 m2) \/ ((m2 = m1 /\ E. b E. z E. d E. e (x_emitStep m1 p1 r1 p2 r2 b z d e /\ zOp e t3 t1)) \/ (t3 = t1 /\ x_mmapStep m1 p1 r1 p2 r2 m2)))) -> p = p1 /\ (r = r1 /\ (m = m1 /\ tr = t1))"
					(sylc bkM_cfgInj anll (Lsyl anl anrl)))
				(silent #"(p = p1 /\ (r = r1 /\ (m = m1 /\ tr = t1))) /\ a64_cfg p2 r2 m2 t3 t2 /\ (t3 = t1 /\ p4_ins m1 p1 r1 p2 r2 m2) -> p4cX_out m p r tr t2"
					(Lsyl (!! iex p2) @ Lsyl (!! iex r2) @ Lsyl (!! iex m2) @ iand
						(mpbid (Lsyl bkM_cfgT (Lsyl (bi1i mSetEq) (mEqTrd anrl (opsSym (Lsyl anr (Lsyl anr (Lsyl anr anll))))))) anlr)
						(mpbird (p4cX_insD (Lsyl anl (Lsyl anr (Lsyl anr anll))) (Lsyl anl anll) (Lsyl anl (Lsyl anr anll))) anrr)))
				(event #"(p = p1 /\ (r = r1 /\ (m = m1 /\ tr = t1))) /\ zEmpty tr /\ (m2 = m1 /\ E. b E. z E. d E. e (x_emitStep m1 p1 r1 p2 r2 b z d e /\ zOp e t3 t1)) -> p4cX_out m p r tr t2"
					(sylc absurd (Lsyl nl_headed anrr)
						(mpbid (Lsyl emptyCong (Lsyl (bi1i mSetEq) (Lsyl anr (Lsyl anr (Lsyl anr anll))))) anlr)))
				(call #"(p = p1 /\ (r = r1 /\ (m = m1 /\ tr = t1))) /\ nl_noMm m p r /\ (t3 = t1 /\ x_mmapStep m1 p1 r1 p2 r2 m2) -> p4cX_out m p r tr t2"
					(sylc absurd anlr (Lsyl (!! iex p2) @ Lsyl (!! iex r2) @ Lsyl (!! iex m2) @
						mpbird (p4cX_mmD (Lsyl anl (Lsyl anr (Lsyl anr anll))) (Lsyl anl anll) (Lsyl anl (Lsyl anr anll))) (Lsyl anr anr))))
				(Lmpd (Lsyl anr anr)
					(eord (exp (Lsyl silent (iand (anwl (iand same (Lsyl anr anrl))) anr)))
						(eord (exp (Lsyl event (iand (anwl (iand same (Lsyl anl anlr))) anr)))
							(exp (Lsyl call (iand (anwl (iand same (Lsyl anr anlr))) anr))))))))
		(theorem F nl_quiet ((p r m tr t t2 set))
			#"a64_cfg p r m tr t /\ (zEmpty tr /\ nl_noMm m p r) /\ iterEdge t t2 p4c_step -> p4cX_out m p r tr t2"
			'(Lmpd (Lsyl (bi1i (!! p4cX_stepAt aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux1 aux2 aux3 aux4)) anr) @ opsElim @ opsElim @ opsElim @ opsElim @ opsElim @ opsElim @ opsElim @
				opsElim @ exp @ Lsyl nl_quietAt (iand anll anr)))
		# Where 1 bank has an instruction, no bank has an event
		(theorem F nl_follow ((p r t m q s k tr v v2 set))
			#"p4_ins m p r q s k /\ a64_cfg p t m tr v /\ iterEdge v v2 p4c_step -> p4cX_out m p t tr v2"
			'(Lmpd (sylc p4cX_steps anlr anr) (eord idd (exp (sylc absurd (Lsyl (con3 nl_emSys) (Lsyl (Lcon2 p4cT_sysIns) (anwl anll))) anr)))))
		# Configurations at 1 rip and memory, with the traces `te` and `tr` left, and banks that differ in RFLAGS only
		(def F local nl_cfgs ((te tr u v set) (dummy p m r t set)) wff
			#"E. p E. m E. r E. t ((a64_cfg p r m te u /\ a64_cfg p t m tr v) /\ nl_eq r t)")
		(theorem F nl_cfgsD ((te tr u v a b set)) #"u =s a /\ v =s b -> (nl_cfgs te tr u v <-> nl_cfgs te tr a b)"
			'(!! exeqd aux2 @ !! exeqd aux4 @ !! exeqd aux1 @ !! exeqd aux3 @ aneq1d (aneqd (Lsyl bkM_cfgC anl) (Lsyl bkM_cfgC anr))))
		(theorem F nl_cfgD ((p r m p2 r2 m2 t c set))
			#"p = p2 /\ (r = r2 /\ m = m2) -> (a64_cfg p r m t c <-> a64_cfg p2 r2 m2 t c)"
			'(!! exeqd aux1 @ !! exeqd aux2 @ aneqd (Lsyl opCongA (Lsyl (bi1i mSetEq) anrr))
				(aneqd (Lsyl opCongA (Lsyl (bi1i mSetEq) anrl)) (Lsyl opCongA (Lsyl (bi1i mSetEq) anl)))))
		(theorem F nl_join ((te tr p m r t q2 k2 u v set) (bound q k s s2 set))
			#"nl_eq r t /\ (a64_cfg q s k te u /\ p4_ins m p r q s k) /\ (a64_cfg q2 s2 k2 tr v /\ p4_ins m p t q2 s2 k2) -> nl_cfgs te tr u v"
			(proof
				(one #"nl_eq r t /\ (a64_cfg q s k te u /\ p4_ins m p r q s k) /\ (a64_cfg q2 s2 k2 tr v /\ p4_ins m p t q2 s2 k2) -> nl_out q q2 k k2 s s2"
					(Lsyl nl_insDet (iand (iand anll (Lsyl anr anlr)) anrr)))
				(moved #"nl_eq r t /\ (a64_cfg q s k te u /\ p4_ins m p r q s k) /\ (a64_cfg q2 s2 k2 tr v /\ p4_ins m p t q2 s2 k2) -> a64_cfg q s2 k tr v"
					(mpbird (Lsyl nl_cfgD (iand (Lsyl anll one) (iand (La1i mEqId) (Lsyl anlr one)))) anrl))
				(Lsyl (!! iex q) @ Lsyl (!! iex k) @ Lsyl (!! iex s) @ Lsyl (!! iex s2) @ iand (iand (Lsyl anl anlr) moved) (Lsyl anr one))))
		# A state with no `mmap` call
		(def F local nl_calm ((te u set) (dummy q s k set)) wff
			#"E. q E. s E. k (a64_cfg q s k te u /\ nl_noMm k q s)")
		(theorem F nl_calmAt ((te u p r m set))
			#"nl_calm te u -> a64_cfg p r m te u -> nl_noMm m p r"
			(let ((same '(sylc bkM_cfgInj anll anr)))
				`(!! eex aux1 @ !! eex aux2 @ !! eex aux3 @ exp @ mpbid
					(Lsyl (noteqd @ !! exeqd aux4 @ !! exeqd aux5 @ !! exeqd aux6 @ p4cX_mmD (Lsyl anl anrr) anl anrl) ,same)
					(Lsyl anr anl))))
		(theorem F nl_stepAt ((te tr p m r t u v u2 v2 set))
			#"(zEmpty te /\ nl_noMm m p r) /\ ((a64_cfg p r m te u /\ a64_cfg p t m tr v) /\ nl_eq r t) /\ (iterEdge u u2 p4c_step /\ iterEdge v v2 p4c_step) -> nl_cfgs te tr u2 v2"
			'(Lmpd (Lsyl nl_quiet (iand (iand (Lsyl anll anlr) anll) anrl)) @ !! opsElim aux1 @ !! opsElim aux2 @ !! opsElim aux3 @ exp @
				Lmpd (Lsyl nl_follow (iand (iand anrr (anwl (Lsyl anlr anlr))) (anwl anrr))) @ !! opsElim aux4 @ !! opsElim aux5 @ !! opsElim aux6 @ exp @
				Lsyl nl_join (iand (iand (anwll (Lsyl anr anlr)) anlr) anr)))
		(theorem F nl_stepLock ((te tr u v u2 v2 set))
			#"(zEmpty te /\ nl_calm te u) /\ (iterEdge u u2 p4c_step /\ iterEdge v v2 p4c_step) -> nl_cfgs te tr u v -> nl_cfgs te tr u2 v2"
			'(!! opsElim aux1 @ !! opsElim aux2 @ !! opsElim aux3 @ !! opsElim aux4 @ exp @ Lsyl nl_stepAt @ iand
				(iand (iand (Lsyl anl anll) (sylc nl_calmAt (Lsyl anr anll) (Lsyl anll anr))) anr) anlr))
		(theorem F nl_goAt ((tr r s v set) (bound p m t q k s2 c x set))
			#"a64_cfg p t m tr v /\ nl_eq r t /\ p4_ins m p r q s k -> E. c iterEdge v c p4c_step"
			(proof
				(left #"a64_cfg p t m tr v /\ nl_eq r t /\ p4_ins m p r q s k /\ x = tr -> a64_cfg p t m x v"
					(mpbird (Lsyl bkM_cfgT (Lsyl (bi1i mSetEq) anr)) an3l))
				(next #"a64_cfg p t m tr v /\ nl_eq r t /\ p4_ins m p r q s k /\ x = tr /\ p4_ins m p t q s2 k -> E. c iterEdge v c p4c_step"
					(Lmpd (La1i bkM_cfgExists) (!! eximd c @ exp @ Lmpd anlr @ Lmpd anr @ Lsyl p4f_edge (anwll left))))
				(!! opsUse x (La1i ir_setIsSet) @ !! opsUse s2 (Lsyl nl_insGo (iand anllr anlr)) next)))
		(theorem F nl_goLock ((te tr u v u2 set) (bound c set))
			#"(zEmpty te /\ nl_calm te u) /\ iterEdge u u2 p4c_step -> nl_cfgs te tr u v -> E. c iterEdge v c p4c_step"
			'(opsElim @ opsElim @ opsElim @ opsElim @ exp @
				Lmpd (Lsyl nl_quiet (iand (iand (Lsyl anll anr) (iand (Lsyl anl anll) (sylc nl_calmAt (Lsyl anr anll) (Lsyl anll anr)))) anlr)) @ opsElim @ opsElim @ opsElim @ exp @
				Lsyl (! nl_goAt _ aux3 aux6 _ aux1 aux2 aux4 aux5 aux7 aux8 _ aux9) (iand (anwl (iand (Lsyl anlr anr) (Lsyl anr anr))) anrr)))

		(theorem F nl_zeroAt ((j set)) #"j = mz -> zEmpty j"
			'(!! opsUse e (La1i emptySet) (mpbid (Lsyl emptyCong (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl mZeroBridge anr) (opsSym anl)))) anr)))
		(theorem F nl_succAt ((i j y set)) #"j = ms y /\ i = y -> zSucc i j"
			'(!! opsUse k (La1i successorExists)
				(mpbid (Lsyl succEqR (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl mSuccBridge anr) (mEqTrd (anwl (Lsyl Tsuceq anr)) (opsSym anll))))) anr)))
		# Runs of one length from such configurations end in such, when the first has no event
		(def F local nl_tie ((a b te tr set) (J class) (dummy j v w set)) wff
			#"A. j A. v A. w (j = J -> foldVal a p4c_step j v -> foldVal b p4c_step j w -> nl_cfgs te tr v w)")
		(theorem F nl_tieCong ((a b te tr set) (J K class)) #"J = K -> (nl_tie a b te tr J <-> nl_tie a b te tr K)"
			'(!! aleqd aux1 @ !! aleqd aux2 @ !! aleqd aux3 @ imeq1d Teqeq2))
		(theorem F nl_tieAt ((a b te tr y set) (bound j v w set))
			#"nl_tie a b te tr y -> j = y -> foldVal a p4c_step j v -> foldVal b p4c_step j w -> nl_cfgs te tr v w"
			'(Lsyl eal (Lsyl eal eal)))
		(theorem F nl_tie0 ((a b te tr set)) #"nl_cfgs te tr a b -> nl_tie a b te tr mz"
			'(!! iald aux1 @ !! iald aux2 @ !! iald aux3 @ exp @ exp @ exp @ mpbird
				(Lsyl nl_cfgsD
					(iand (mpbid (Lsyl foldZeroEq (Lsyl nl_zeroAt anllr)) anlr) (mpbid (Lsyl foldZeroEq (Lsyl nl_zeroAt anllr)) anr)))
				an3l))
		(theorem F nl_foldLast ((z i j y w set) (R class) (bound v set))
			#"j = ms y /\ i = y -> foldVal z R j w -> E. v (foldVal z R i v /\ iterEdge v w R)"
			'(Lsyl xi_foldSuccE nl_succAt))
		# Every state that `a` reaches has no `mmap` call
		(def F local nl_calms ((te a set) (dummy j v set)) wff #"A. j A. v (foldVal a p4c_step j v -> nl_calm te v)")
		(theorem F nl_calmsAt ((te a i set) (bound v set)) #"nl_calms te a -> foldVal a p4c_step i v -> nl_calm te v"
			'(exp @ !! opsUse aux1 (La1i ir_setIsSet) @ Lmpd (mpbird (Lsyl foldL (Lsyl (bi1i mSetEq) anr)) (Lsyl anr anl)) @
				Lsyl (Lsyl eal eal) (Lsyl anl anl)))
		(theorem F nl_tieS ((a b te tr y set))
			#"zEmpty te /\ nl_calms te a -> nl_tie a b te tr y -> nl_tie a b te tr (ms y)"
			(proof
				(before #"nl_tie a b te tr y /\ i = y /\ (foldVal a p4c_step i v1 /\ foldVal b p4c_step i w1) -> nl_cfgs te tr v1 w1"
					(Lmpd anrr @ Lmpd anrl @ Lmpd anlr @ Lsyl nl_tieAt anll))
				(after #"(zEmpty te /\ nl_calms te a) /\ (nl_tie a b te tr y /\ i = y) /\ ((foldVal a p4c_step i v1 /\ iterEdge v1 v p4c_step) /\ (foldVal b p4c_step i w1 /\ iterEdge w1 w p4c_step)) -> nl_cfgs te tr v w"
					(Lmpd (Lsyl before (iand anlr (iand (Lsyl anl anrl) (Lsyl anl anrr))))
						(Lsyl nl_stepLock (iand (iand (Lsyl anl anll) (sylc nl_calmsAt (Lsyl anr anll) (Lsyl anl anrl))) (iand (Lsyl anr anrl) (Lsyl anr anrr))))))
				(index #"(zEmpty te /\ nl_calms te a) /\ (nl_tie a b te tr y /\ i = y) /\ j = ms y -> j = ms y /\ i = y" (iand anr (Lsyl anr anlr)))
				(point #"(zEmpty te /\ nl_calms te a) /\ (nl_tie a b te tr y /\ i = y) /\ j = ms y -> foldVal a p4c_step j v -> foldVal b p4c_step j w -> nl_cfgs te tr v w"
					(exp @ exp @ Lmpd (Lmpd anlr (anwll (Lsyl nl_foldLast index))) @ !! opsElim v1 @ exp @
						Lmpd (Lmpd anlr (anwl (anwll (Lsyl nl_foldLast index)))) @ !! opsElim w1 @ exp @
						Lsyl after (iand (anwll (anwll anl)) (iand anlr anr))))
				(exp @ !! iald j @ !! iald v @ !! iald w @ exp @ !! opsUse i (La1i ir_setIsSet) @ Lsyl point @ iand
					(iand an3l (iand anllr anr)) anlr)))
		(theorem F nl_lock ((a b te tr n set)) #"(zEmpty te /\ nl_calms te a) /\ nl_cfgs te tr a b -> pNat n -> nl_tie a b te tr n"
			'(!! interpIndD aux1 aux2 nl_tieCong nl_tieCong nl_tieCong nl_tieCong (Lsyl nl_tie0 anr) (Lsyl nl_tieS anll)))
		# A run of `N` steps goes through step `n` before
		(def F local nl_cuts ((z n set) (R N class) (dummy j w v u set)) wff
			#"A. j A. w (j = N -> foldVal z R j w -> paLT n j -> E. v E. u (foldVal z R n v /\ iterEdge v u R))")
		(theorem F nl_cutsCong ((z n set) (R N K class)) #"N = K -> (nl_cuts z n R N <-> nl_cuts z n R K)"
			(with-dummies (aux1 aux2 aux3 aux4) '(aleqd @ aleqd @ imeq1d Teqeq2)))
		(theorem F nl_cutsAt ((z n y set) (R class) (bound j w v u set))
			#"nl_cuts z n R y -> j = y -> foldVal z R j w -> paLT n j -> E. v E. u (foldVal z R n v /\ iterEdge v u R)"
			'(Lsyl eal eal))
		(theorem F nl_cuts0 ((z n set) (R class)) #"pNat n -> nl_cuts z n R mz"
			(with-dummies (aux1 aux2 aux3 aux4) '(iald @ iald @ exp @ exp @ exp @ sylc absurd (anwll (anwl (Lsyl ordZeroLeast Lid))) (mpbid (Lsyl ordLtCongR anllr) anr))))
		(theorem F nl_someEdge ((P wff) (v w set) (R class) (bound u set)) #"P /\ iterEdge v w R -> E. u (P /\ iterEdge v u R)"
			'(!! put u (exp (iand (Lsyl anl anr) (mpbird (Lsyl (!! exeqd aux1 (aneq1d opCongB)) anl) (Lsyl anr anr))))))
		(theorem F nl_cutsS ((z n y set) (R class))
			#"pNat n /\ pNat y -> nl_cuts z n R y -> nl_cuts z n R (ms y)"
			(proof
				(split #"pNat n /\ pNat y /\ (j = ms y /\ paLT n j) -> n = y \/ paLT n y"
					(Lmpd (mpbid (Lsyl ordLtCongR anrl) anrr) (sylc bkS_LltSucc anll anlr)))
				(last #"i = y /\ n = y /\ (foldVal z R i v /\ iterEdge v w R) -> E. u (foldVal z R n v /\ iterEdge v u R)"
					(Lsyl nl_someEdge
						(iand (mpbird (Lsyl foldL (Lsyl (bi1i mSetEq) (mEqTrd anlr (opsSym anll)))) anrl) anrr)))
				(sooner #"nl_cuts z n R y /\ (i = y /\ paLT n y) /\ foldVal z R i v1 -> E. v E. u (foldVal z R n v /\ iterEdge v u R)"
					(Lmpd (mpbird (Lsyl ordLtCongR (Lsyl anl anlr)) (Lsyl anr anlr)) @ Lmpd anr @ Lmpd (Lsyl anl anlr) @
						Lsyl nl_cutsAt anll))
				(point #"pNat n /\ pNat y /\ nl_cuts z n R y /\ (j = ms y /\ i = y) /\ (foldVal z R j w /\ paLT n j) -> E. v E. u (foldVal z R n v /\ iterEdge v u R)"
					(Lmpd (Lsyl split (iand an3l (iand (Lsyl anl anlr) anrr))) @ eord
						(exp @ Lmpd (anwl (Lmpd anrl (Lsyl nl_foldLast anlr))) @ !! eximd v @ exp @
							Lsyl last (iand (iand (anwll (Lsyl anr anlr)) anlr) anr))
						(exp @ Lmpd (anwl (Lmpd anrl (Lsyl nl_foldLast anlr))) @ !! opsElim v1 @ exp @
							Lsyl sooner (iand (iand (anwll anllr) (iand (anwll (Lsyl anr anlr)) anlr)) (Lsyl anl anr)))))
				(exp @ !! iald j @ !! iald w @ exp @ exp @ exp @ !! opsUse i (La1i ir_setIsSet) @ Lsyl point @ iand
					(iand (anwl (anwll anl)) (iand (anwll anlr) anr)) (iand anllr anlr))))
		(theorem F nl_cut ((z n N set) (R class)) #"pNat n -> pNat N -> nl_cuts z n R N"
			'(!! interpIndD aux1 aux2 nl_cutsCong nl_cutsCong nl_cutsCong nl_cutsCong nl_cuts0 nl_cutsS))
		(theorem F nl_foldCopy ((z i n x v set) (R class)) #"i = n /\ x =s v /\ foldVal z R n v -> foldVal z R i x"
			'(mpbird (Lsyl foldR anlr) (mpbird (Lsyl foldL (Lsyl (bi1i mSetEq) anll)) anr)))
		(theorem F nl_lockGet ((a b te tr n v w set))
			#"(zEmpty te /\ nl_calms te a) /\ nl_cfgs te tr a b -> foldVal a p4c_step n v -> foldVal b p4c_step n w -> nl_cfgs te tr v w"
			(proof
				(tie #"(zEmpty te /\ nl_calms te a) /\ nl_cfgs te tr a b /\ foldVal a p4c_step n v -> nl_tie a b te tr n"
					(Lmpd (Lsyl (Lsyl indNatCv xi_foldFin) anr) (Lsyl nl_lock anl)))
				(ends #"nl_tie a b te tr n /\ i = n /\ (foldVal a p4c_step i x /\ foldVal b p4c_step i y) -> nl_cfgs te tr x y"
					(Lmpd anrr @ Lmpd anrl @ Lmpd anlr @ Lsyl nl_tieAt anll))
				(point #"(zEmpty te /\ nl_calms te a) /\ nl_cfgs te tr a b /\ (foldVal a p4c_step n v /\ foldVal b p4c_step n w) /\ (i = n /\ (x =s v /\ y =s w)) -> nl_cfgs te tr v w"
					(mpbid (Lsyl nl_cfgsD anrr) @ Lsyl ends @ iand (iand (Lsyl tie (iand anll (Lsyl anl anlr))) anrl) @ iand
						(Lsyl nl_foldCopy (iand (iand anrl (Lsyl anl anrr)) (Lsyl anl anlr)))
						(Lsyl nl_foldCopy (iand (iand anrl (Lsyl anr anrr)) (Lsyl anr anlr)))))
				(exp @ exp @ !! opsUse i (La1i ir_setIsSet) @ !! opsUse x (La1i xi_cp) @ !! opsUse y (La1i xi_cp) @ Lsyl point @
					iand (anwl (anwll (iand anll (iand anlr anr)))) (iand anllr (iand anlr anr)))))
		(theorem F nl_cutGet ((z n N w set) (R class) (bound v u set))
			#"pNat n -> foldVal z R N w -> paLT n N -> E. v E. u (foldVal z R n v /\ iterEdge v u R)"
			'(exp @ exp @ !! opsUse i (La1i ir_setIsSet) @ !! opsUse x (La1i xi_cp) @
				Lmpd (mpbird (Lsyl ordLtCongR anlr) anllr) @
				Lmpd (Lsyl nl_foldCopy (iand (iand anlr anr) (anwl anllr))) @
				Lmpd anlr @ Lsyl nl_cutsAt (anwll (Lsyl (imp nl_cut) (iand anll (Lsyl (Lsyl indNatCv xi_foldFin) anlr))))))
		# A run of `k + D` steps goes through step `k`
		(def F local nl_parts ((z k set) (R D class) (dummy d j w a set)) wff
			#"A. d A. j A. w (d = D -> j = pAdd k d -> foldVal z R j w -> E. a (foldVal z R k a /\ foldVal a R d w))")
		(theorem F nl_partsCong ((z k set) (R D E class)) #"D = E -> (nl_parts z k R D <-> nl_parts z k R E)"
			(with-dummies (aux1 aux2 aux3 aux4) '(aleqd @ aleqd @ aleqd @ imeq1d Teqeq2)))
		(theorem F nl_partsAt ((z k y set) (R class) (bound d j w a set))
			#"nl_parts z k R y -> d = y -> j = pAdd k d -> foldVal z R j w -> E. a (foldVal z R k a /\ foldVal a R d w)"
			'(Lsyl eal (Lsyl eal eal)))
		(theorem F nl_parts0 ((z k set) (R class)) #"pNat k -> nl_parts z k R mz"
			'(!! iald d @ !! iald j @ !! iald w @ exp @ exp @ exp @ !! put a @ exp @ iand
				(Lsyl nl_foldCopy (iand (iand (opsSym (Lsyl (mEqTrd anlr (mEqTrd (Lsyl Taddeq2 anllr) (Lsyl pAdd0 an3l))) anr)) anl)
					(Lsyl anr anr)))
				(mpbird (Lsyl foldZeroEq (Lsyl nl_zeroAt (Lsyl anllr anr))) (Lsyl eqcom anl))))
		(theorem F nl_partsS ((z k y set) (R class))
			#"pNat k /\ pNat y -> nl_parts z k R y -> nl_parts z k R (ms y)"
			(proof
				(pred #"(pNat k /\ pNat y) /\ (i = pAdd k y /\ (d = ms y /\ j = pAdd k d)) -> j = ms i /\ i = i"
					(iand
						(mEqTrd (Lsyl anr anrr)
							(mEqTrd (Lsyl Taddeq2 (Lsyl anl anrr)) (mEqTrd (sylc pAddS anll anlr) (Lsyl Tsuceq (opsSym anrl)))))
						(La1i mEqId)))
				(back #"(pNat k /\ pNat y) /\ (i = pAdd k y /\ (d = ms y /\ j = pAdd k d)) /\ foldVal z R j w -> E. v (foldVal z R i v /\ iterEdge v w R)"
					(Lmpd anr (Lsyl nl_foldLast (Lsyl pred anl))))
				(sub #"nl_parts z k R y /\ (d2 = y /\ i = pAdd k y) /\ foldVal z R i v -> E. a (foldVal z R k a /\ foldVal a R d2 v)"
					(Lmpd anr @ Lmpd (mEqTrd (Lsyl anr anlr) (Lsyl Taddeq2 (opsSym (Lsyl anl anlr)))) @ Lmpd (Lsyl anl anlr) @
						Lsyl nl_partsAt anll))
				(next #"(d = ms y /\ d2 = y) /\ ((foldVal z R k a /\ foldVal a R d2 v) /\ iterEdge v w R) -> foldVal z R k a /\ foldVal a R d w"
					(iand (Lsyl anll anr) (Lmpd (Lsyl anr anr) @ Lmpd (Lsyl nl_succAt anl) @ Lsyl xi_foldSuccR (Lsyl anlr anr))))
				(exp @ !! iald d @ !! iald j @ !! iald w @ exp @ exp @ exp @
					!! opsUseNat i (sylc pAddNat (Lsyl anl an4l) (Lsyl anr an4l)) @
					Lmpd (Lsyl back (iand (iand (Lsyl an4l anl) (iand (Lsyl anr anr) (iand (Lsyl anllr anl) (Lsyl anlr anl))))
						(Lsyl anr anl))) @
					!! opsElim v @ exp @ !! opsUse d2 (La1i ir_setIsSet) @
					Lmpd (Lsyl sub (iand (iand (Lsyl anr (Lsyl an3l (Lsyl anl anll))) (iand anr (Lsyl anrr anll))) (Lsyl anrl anl))) @
					!! eximd a @ exp @ Lsyl next (iand (iand (Lsyl anllr an4l) (Lsyl anr anl)) (iand anr (Lsyl anrr anll))))))
		(theorem F nl_partsAll ((z k set) (R D class)) #"pNat k -> pNat D -> nl_parts z k R D"
			'(!! interpIndD aux1 aux2 nl_partsCong nl_partsCong nl_partsCong nl_partsCong nl_parts0 nl_partsS))
		(def F local nl_gapD ((k j set) (dummy d set)) wff #"E. d (finiteNat d /\ j = pAdd k d)")
		(theorem F nl_gap ((k j set)) #"pNat k -> pNat j -> ~ paLT j k -> nl_gapD k j"
			'(exp @ exp @ Lmpd (sylc xi_tri anll anlr) @ eord
				(eord
					(exp @ !! opsUseNat d (La1i pZeroNat) @ Lsyl (!! iex d) @ iand (Lsyl anl anr)
						(mEqTrd (Lsyl anr anl)
							(mEqTrd (opsSym (Lsyl pAdd0 (Lsyl anll (Lsyl anl anl)))) (Lsyl Taddeq2 (opsSym (Lsyl anr anr))))))
					(Lsyl absurd anr))
				(exp @ Lmpd anr @ !! opsElim e @ exp @ !! opsUseNat d (Lsyl pSuccNat (Lsyl indNatCv anrl)) @ Lsyl (!! iex d) @
					iand (Lsyl anl anr)
						(mEqTrd (opsSym (Lsyl anrr anl))
							(mEqTrd (DaddSass (Lsyl anll an3l) (Lsyl indNatCv (Lsyl anrl anl))) (Lsyl Taddeq2 (opsSym (Lsyl anr anr))))))))
		(def F local nl_splitD ((z k j w set) (R class) (dummy a d set)) wff
			#"E. a E. d (finiteNat d /\ (j = pAdd k d /\ (foldVal z R k a /\ foldVal a R d w)))")
		(theorem F nl_split ((z k set) (R class) (bound j w set))
			#"pNat k -> foldVal z R j w -> ~ paLT j k -> nl_splitD z k j w R"
			'(exp @ exp @ Lmpd (Lmpd anr (sylc nl_gap anll (Lsyl (Lsyl indNatCv xi_foldFin) anlr))) @ !! opsElim e @ exp @
				!! opsUse d (La1i ir_setIsSet) @
				Lmpd (Lmpd (Lsyl anr an3l) @ Lmpd (mEqTrd (Lsyl anrr anl) (Lsyl Taddeq2 (opsSym anr))) @ Lmpd anr @
					Lsyl nl_partsAt (sylc nl_partsAll (Lsyl anl an3l) (Lsyl indNatCv (Lsyl anrl anl)))) @
				!! eximd a @ exp @ Lsyl (!! iex e) @ iand (Lsyl anrl (Lsyl anl anl))
					(iand (Lsyl anrr (Lsyl anl anl)) (iand anrl (mpbid (Lsyl foldL (Lsyl (bi1i mSetEq) (Lsyl anr anl))) anrr)))))
		(theorem F nl_lenCong ((M K class)) #"M = K -> x_len M = x_len K" (proof (by cong)))
		# An instruction keeps the length of memory
		(theorem F nl_insLen ((M P R N S W class)) #"p4_ins M P R N S W -> x_len W = x_len M"
			(let ((same '(Lsyl nl_lenCong anl)) (kept '(Lsyl nl_lenCong (Lsyl anlr anr))))
				(with-dummies (aux2)
					`(eori
						(eori ,same (eori ,same (eori (!! eex aux1 @ Lsyl anr @ Lsyl bk_wrSeq anrr) (Lsyl anr (Lsyl bk_wrSeq anrr)))))
						(eori ,kept (eori (Lsyl anr (Lsyl nl_wr8Seq anrr)) (eori ,kept (eori ,kept (eori ,kept (Lsyl anr (Lsyl bk_wrSeq anrr)))))))))))

		(theorem F nl_gpRdi () #"nl_gp x_rdi" `(iani ,(bkM-nat 7) ,(bkM-lt 7 16)))
		(theorem F nl_regTo ((R T S J class)) #"nl_eq R T /\ S = R /\ nl_gp J -> x_reg T J = x_reg S J"
			'(opsSym (mEqTrd (bkM_regD anlr) (Lsyl nl_sameGp (iand anll anr)))))
		(theorem F nl_exitSame ((M P R T S B class)) #"nl_eq R T /\ S = R /\ x_exitStep M P S B -> x_exitStep M P T B"
			'(iand (iand (Lsyl anll anr) (mEqTrd (Lsyl nl_regTo (iand anl (La1i nl_gpRax))) (Lsyl anlr anr)))
				(iand (mEqTrd (Lsyl nl_regTo (iand anl (La1i nl_gpRdi))) (Lsyl anrl anr)) (Lsyl anrr anr))))
		(def F local nl_exits ((tr v bit set) (dummy q s k set)) wff #"E. q E. s E. k (a64_cfg q s k tr v /\ x_exitStep k q s bit)")
		(theorem F nl_exitAt ((te tr u v p m r s bit set) (bound q t k set))
			#"a64_cfg q s k te u /\ x_exitStep k q s bit /\ ((a64_cfg p r m te u /\ a64_cfg p t m tr v) /\ nl_eq r t) -> nl_exits tr v bit"
			(proof
				(same #"a64_cfg q s k te u /\ x_exitStep k q s bit /\ ((a64_cfg p r m te u /\ a64_cfg p t m tr v) /\ nl_eq r t) -> q = p /\ (s = r /\ (k = m /\ te = te))"
					(sylc bkM_cfgInj anll (Lsyl anl anrl)))
				(moved #"a64_cfg q s k te u /\ x_exitStep k q s bit /\ ((a64_cfg p r m te u /\ a64_cfg p t m tr v) /\ nl_eq r t) -> a64_cfg q t k tr v"
					(mpbird (Lsyl nl_cfgD (iand (Lsyl anl same) (iand (La1i mEqId) (Lsyl anl (Lsyl anrr same))))) (Lsyl anr anrl)))
				(exits #"a64_cfg q s k te u /\ x_exitStep k q s bit /\ ((a64_cfg p r m te u /\ a64_cfg p t m tr v) /\ nl_eq r t) -> x_exitStep k q t bit"
					(Lsyl nl_exitSame (iand (iand anrr (Lsyl anrl same)) anlr)))
				(Lsyl (!! iex q) @ Lsyl (!! iex t) @ Lsyl (!! iex k) @ iand moved exits)))
		(theorem F nl_exitLock ((te tr u v bit set))
			#"nl_exits te u bit /\ nl_cfgs te tr u v -> nl_exits tr v bit"
			'(Lmpd anr @ !! opsElim aux1 @ !! opsElim aux2 @ !! opsElim aux3 @ !! opsElim aux4 @ exp @ Lmpd (anwl anl) @ !! opsElim aux5 @ !! opsElim aux6 @ !! opsElim aux7 @ exp @
				Lsyl nl_exitAt (iand anr anlr)))
		(theorem F nl_eqSelf ((R S T class)) #"nl_words R /\ (S = R /\ T = R) -> nl_eq S T"
			'(Lsyl nl_eqCong (iand (iand (La1i (!! ax_gen aux1 (a1i mEqId))) (Lsyl (iand Lid Lid) anl)) anr)))
		(theorem F nl_cfgsSelf ((p r m te tr a b set)) #"nl_words r /\ (a64_cfg p r m te a /\ a64_cfg p r m tr b) -> nl_cfgs te tr a b"
			'(!! opsUse q (La1i ir_setIsSet) @ !! opsUse k (La1i ir_setIsSet) @ !! opsUse s (La1i ir_setIsSet) @
				!! opsUse t (La1i ir_setIsSet) @ Lsyl (!! iex q) @ Lsyl (!! iex k) @ Lsyl (!! iex s) @ Lsyl (!! iex t) @ iand
				(iand (mpbird (Lsyl nl_cfgD (iand an3lr (iand anlr anllr))) (Lsyl anl (Lsyl anr an4l)))
					(mpbird (Lsyl nl_cfgD (iand an3lr (iand anr anllr))) (Lsyl anr (Lsyl anr an4l))))
				(Lsyl nl_eqSelf (iand (Lsyl anl an4l) (iand anlr anr)))))
		# The `exit` call has no successor: `0F` is no silent instruction, and a write needs rax = 1
		(theorem F nl_exitNr () #"~ x_exitNr = u1" (bkM-ne 60 1))
		(theorem F nl_exitEmit ((M P R N S B Z D class) (e set))
			#"x_reg R x_rax = x_exitNr -> ~ x_emitStep M P R N S B Z D e"
			'(Lsyl (con3 bkM_emitRax) (mpbird (noteqd (Teqeq1d Lid)) (La1i nl_exitNr))))
		(theorem F nl_exitOut ((M P R class) (bit tr w set))
			#"x_exitStep M P R bit -> ~ p4cX_out M P R tr w"
			'(!! nexd aux1 @ !! nexd aux2 @ !! nexd aux3 @ Lsyl (con3 anr) (Lsyl p4cT_sysIns anll)))
		(theorem F nl_exitEm ((M P R class) (bit tr w set))
			#"x_exitStep M P R bit -> ~ p4cX_em M P R tr w"
			'(Lsyl (bi2i notor) (iand (!! nexd aux1 @ !! nexd aux2 @ !! nexd aux3 @ !! nexd aux4 @ !! nexd aux5 @ !! nexd aux6 @ Lsyl nl_exitEmit (Lsyl anr anl))
				(Lsyl (con3 (!! p4c_mmEx aux1 aux2 aux3)) (Lsyl (!! p4c_exitNoMm aux1 aux2 aux3) (Lsyl anr anl))))))
		(theorem F nl_stuck ((q s m t w w2 bit set)) #"a64_cfg q s m t w /\ x_exitStep m q s bit -> ~ iterEdge w w2 p4c_step"
			(proof
				(neither #"x_exitStep m q s bit -> ~ (p4cX_out m q s t w2 \/ p4cX_em m q s t w2)"
					(Lsyl (bi2i notor) (iand nl_exitOut nl_exitEm)))
				(mtand (Lsyl neither anr) (sylc p4cX_steps anll anr))))
		(theorem F nl_exitStuck ((te u w bit set)) #"nl_exits te u bit -> ~ iterEdge u w p4c_step"
			'(!! eex aux1 @ !! eex aux2 @ !! eex aux3 nl_stuck))
		(def F local nl_at ((tr w set) (dummy q s k set)) wff #"E. q E. s E. k a64_cfg q s k tr w")
		(theorem F nl_cfgsAt ((te tr u v set)) #"nl_cfgs te tr u v -> nl_at tr v"
			'(!! eex q @ !! eex k @ !! eex aux1 @ !! eex s @ Lsyl (!! iex q) @ Lsyl (!! iex s) @ Lsyl (!! iex k) @ Lsyl anr anl))))
