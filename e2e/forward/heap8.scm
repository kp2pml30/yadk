# Source facts of the heap loads: undefined behaviour owes nothing, an applied access is inside the heap
(define-library (e2e forward heap8)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (e2e forward guard) F) guard:)
		(only (model yair irData) ir_numSet)
		(only (model amd64 mem sem) bkM-add bkM-lt bkM-nat)
		(only (backend amd64 step auto) apart)
		(only (backend amd64 block sSrc) bks-an)
		(only (backend amd64 block dcell) sApp sElim sExps sH sUp))
	(export F)
	(begin
		(define F (unit "e2e/forward/heap8"))
		(import-unit F guard:F)
		(define hF8 `(ir_pairIsSet ,(ir_numSet 6) ir_czIsSet))
		(define hF64 `(ir_pairIsSet ,(ir_numSet 15) ir_czIsSet))
		(theorem F p4t_goalU ((L D class) (c0 set) (Y class) (p r tr o set) (bound d z bit set))
			#"yU o -> p4t_goal L D c0 Y p r tr o"
			(let* ((U4 '(Lsyl anl (Lsyl anl (Lsyl anl anl))))
					(BC4 '(Lsyl anr (Lsyl anl (Lsyl anl anl))))
					(A12 `(exp (sylc absurd (Lsyl p4t_xNotU (Lsyl anr anr)) ,U4)))
					(BELOW
						`(Lmpd ,BC4
							(eord (exp (Lsyl bkS_sczBelow (mEqTrd anr (La1i bkS_LmzCz))))
								(exp (Lsyl bkS_sc1Below (mEqTrd anr (La1i p4t_u1c1)))))))
					(A3
						`(exp
							(Lmpd (Lsyl p4t_bitNum ,BELOW)
								(eord (exp (sylc absurd (Lsyl anll (Lsyl anr anl)) anr)) (exp (sylc absurd (Lsyl anlr (Lsyl anr anl)) anr)))))))
				`(iand (!! iald d (exp (sylc absurd (Lsyl (!! eex z (Lsyl opNonEmpty anr)) anr) anl)))
					(!! iald bit (exp (exp (exp (Lmpd (Lsyl anr anl) (eord (eord ,A12 ,A12) ,A3)))))))))
		(define load-cong
			'(aneqd
				(!! exeqd k (aneq2d (!! exeqd m (aneq2d (aneqd wWCong (!! aleqd i (imeq2d (!! exeqd q (!! exeqd bb (aneq2d p4cB_byteCong))))))))))
				wWCong))
		(theorem F p4t_ldRC ((V class) (w a b x x2 set) (bound k m i q bb set))
			#"x =s x2 -> ((E. k (wNum V c64 c1 k /\ state_loadV V c64 c8 w a b k x) /\ wW V c8 x) <-> (E. k (wNum V c64 c1 k /\ state_loadV V c64 c8 w a b k x2) /\ wW V c8 x2))"
			load-cong)
		(theorem F p4t_ldRC64 ((V class) (w a b x x2 set) (bound k m i q bb set))
			#"x =s x2 -> ((E. k (wNum V c64 c8 k /\ state_loadV V c64 c64 w a b k x) /\ wW V c64 x) <-> (E. k (wNum V c64 c8 k /\ state_loadV V c64 c64 w a b k x2) /\ wW V c64 x2))"
			load-cong)
		# A load node whose octets do not exist: every outcome is undefined behaviour
		(define (load-none hF sem gate cong)
			(let* ((L3
						`(Lmpd (Lsyl anr anl)
							(Lmpd (Lsyl anr ,(bks-an 2)) (Lmpd (Lsyl anr ,(bks-an 3)) (Lsyl bkS_dl3 (Lsyl anr ,(bks-an 4)))))))
					(SEM `(sylc ,sem anr ,L3))
					(hg `(exp (Lsyl anl ,SEM)))
					(hr `(exp (aneqd (Lsyl anr ,SEM) (Lsyl ,gate anr))))
					(H1 '(Lsyl anl (Lsyl anl (Lsyl anl anl))))
					(HN `(exp (exp (exp (exp (sylc absurd (Lsyl (!! get x9 (exp (mpbid (Lsyl (noteqd ,cong) anl) anr))) (Lsyl anl (Lsyl anl ,H1))) (Lsyl anr (Lsyl anl ,H1))))))))
					(HL1 `(Lsyl bkS_slkEq (Lsyl anl (Lsyl anr ,(bks-an 2)))))
					(HL2 `(Lsyl bkS_slkEq (Lsyl anr (Lsyl anr ,(bks-an 3)))))
					(hK1 `(ir_pairIsSet ir_czIsSet (ir_pairIsSet ,hF ir_setIsSet))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5)
					`(!! bkS_drCode y1 cc1 m0 n1 d1 ,hF (ir_pairIsSet ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet)) ir_setIsSet
						(!! bkS_drArg xa ca m2 da ia ir_setIsSet (ir_pairIsSet ir_setIsSet ir_czIsSet) ,hK1 ,HL1
							(!! bkS_drArg xb cb m db ib ir_setIsSet ir_czIsSet ,hK1 ,HL2
								(!! bkS_drKop x z2 h2 n2 d2 f bb ,hF ir_setIsSet ,hg ,hr (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anl anl)))) ,HN)))))))
		(define (load-out none)
			(with-dummies (aux1 aux2)
				(sExps 5
					`(Lmpd (mpbid ,(sApp none (sH 5 1) (sH 5 2) (sH 5 3) (sH 5 4)) ,(sH 5 5))
						(eord (exp (Lsyl (!! eex x anr) (Lsyl anr anr))) (exp (Lsyl anr anr)))))))
		(theorem F p4t_ld8R
			((bound x x9 f m k set) (V P class) (xi yi a b k0 t g w s z n o set))
			#"A. x9 ~ (E. k (wNum V c64 c1 k /\ state_loadV V c64 c8 w a b k x9) /\ wW V c8 x9) /\ (ir_look g xi a /\ ir_look g yi b) -> zEmpty z -> t = ir_op ir_fLoad8 (ir_l2 xi yi) k0 -> ir_state z t g w n s -> (ir_out V P s o <-> yRes o (E. k (wNum V c64 c1 k /\ state_readable V c64 w a b k)) x (E. k (wNum V c64 c1 k /\ state_loadV V c64 c8 w a b k x) /\ wW V c8 x) (yU o))"
			(load-none hF8 'ir_semLoad8 'ir_gateLoad8 'p4t_ldRC))
		(theorem F p4t_ld8U
			((bound x x9 k set) (V P class) (xi yi a b k0 t g w s z n o set))
			#"A. x9 ~ (E. k (wNum V c64 c1 k /\ state_loadV V c64 c8 w a b k x9) /\ wW V c8 x9) /\ (ir_look g xi a /\ ir_look g yi b) -> zEmpty z -> t = ir_op ir_fLoad8 (ir_l2 xi yi) k0 -> ir_state z t g w n s -> ir_out V P s o -> yU o"
			(load-out 'p4t_ld8R))
		(theorem F p4t_ld64R
			((bound x x9 f m k set) (V P class) (xi yi a b k0 t g w s z n o set))
			#"A. x9 ~ (E. k (wNum V c64 c8 k /\ state_loadV V c64 c64 w a b k x9) /\ wW V c64 x9) /\ (ir_look g xi a /\ ir_look g yi b) -> zEmpty z -> t = ir_op ir_fLoad64 (ir_l2 xi yi) k0 -> ir_state z t g w n s -> (ir_out V P s o <-> yRes o (E. k (wNum V c64 c8 k /\ state_readable V c64 w a b k)) x (E. k (wNum V c64 c8 k /\ state_loadV V c64 c64 w a b k x) /\ wW V c64 x) (yU o))"
			(load-none hF64 'ir_semLoad64 'ir_gateLoad64 'p4t_ldRC64))
		(theorem F p4t_ld64U
			((bound x x9 k set) (V P class) (xi yi a b k0 t g w s z n o set))
			#"A. x9 ~ (E. k (wNum V c64 c8 k /\ state_loadV V c64 c64 w a b k x9) /\ wW V c64 x9) /\ (ir_look g xi a /\ ir_look g yi b) -> zEmpty z -> t = ir_op ir_fLoad64 (ir_l2 xi yi) k0 -> ir_state z t g w n s -> ir_out V P s o -> yU o"
			(load-out 'p4t_ld64R))
		# An octet loaded from `heap0` is at an address below its length
		(theorem F p4t_ldIn ((Z class) (w a x set) (bound b k h m m2 z q b2 set))
			#"fe_heap Z w -> a = fe_hM -> wNum word_V c64 c1 k -> state_loadV word_V c64 c8 w a b k x -> word_below Z b"
			(let* ((lv (lambda (k) (sUp (- 4 k) 'anr)))
					(H (lv 1))
					(hfm `(Lsyl anl (Lsyl anl (Lsyl anl ,H))))
					(mem `(Lsyl anr (Lsyl anl (Lsyl anl ,H))))
					(hels `(Lsyl anr (Lsyl anl ,H)))
					(hEq `(Lsyl (bi1i mSetEq) (sylc ir_eqtr ,hfm (Lsyl ir_eqcom ,(sUp 4 (sH 4 2))))))
					(mem2h `(mpbird (Lsyl state_memCongH ,hEq) (Lsyl anl ,(lv 2))))
					(mm `(sylc store_memUnique ,mem2h ,mem))
					(qe `(Lmpd (Lsyl anll anr) (sylc (eal (eal (eal (eal word_lawOff0)))) ,(sUp 4 (sH 4 3)) (Lsyl anr (Lsyl anr anl)))))
					(octm `(mpbid (Lsyl octetCongH ,mm) (Lsyl anlr anr)))
					(inZ `(Lsyl anl ,(sApp 'fem_elsOct hels octm))))
				(with-dummies ()
					(sExps 4
						`(Lmpd ,(sH 4 1)
							,(sElim '(h m)
								`(Lmpd ,(sUp 1 (sH 4 4))
									,(sElim '(m2)
										`(Lmpd (Lsyl fem_zero ,(sUp 2 (sH 4 3)))
											,(sElim '(z)
												`(Lmpd (Lmpd (Lsyl anr anr) (Lsyl (!! eal z) (Lsyl anr (Lsyl anr (Lsyl anr anl)))))
													,(sElim '(q b2) `(mpbid (Lsyl bkS_sbelowCong ,qe) ,inZ)))))))))))))
		(theorem F p4t_ldBnd ((Z class) (w a set) (bound b x9 k9 set))
			#"E. x9 (E. k9 (wNum word_V c64 c1 k9 /\ state_loadV word_V c64 c8 w a b k9 x9) /\ wW word_V c8 x9) -> fe_heap Z w -> a = fe_hM -> word_below Z b"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6)
				`(!! eex x9 (Lsyl (!! eex k9 (exp (exp ,(sApp 'p4t_ldIn '(Lsyl anr anl) 'anr '(Lsyl anl (Lsyl anl anl)) '(Lsyl anr (Lsyl anl anl)))))) anl))))
		# Memory `a` of world `w` has an octet at each of the `k` addresses from `b` on, modulo `2^64`
		(def F local p4t_octsM ((m b k set) (dummy b2 i q set)) wff
			#"A. i (wLt word_V c64 i k -> E. q E. b2 (wAdd word_V c64 b i q /\ yOctet m q b2))")
		(def F local p4t_octs ((w a b k set) (dummy m set)) wff #"E. m (state_mem w a m /\ p4t_octsM m b k)")
		(theorem F p4t_octsLd ((bound b2 i m q set) (w a b k x set)) #"state_loadV word_V c64 c64 w a b k x -> p4t_octs w a b k"
			'(!! eximi m (iand anl (Lsyl (!! alimi i (exp (Lsyl (!! eximi q (!! eximi b2 anl)) (Lmpd anr anl)))) (Lsyl anr anr)))))
		(theorem F p4t_octsRd ((bound b2 i m q set) (w a b k set))
			#"word_below word_mod64 b -> state_readable word_V c64 w a b k -> p4t_octs w a b k"
			(sExps 2
				`(Lmpd ,(sH 2 2)
					(!! eximd m
						(exp
							(iand (Lsyl anl anr)
								(!! iald i
									(exp
										(Lmpd ,(sApp 'word_addTotal '(La1i word_mod64Nat) '(La1i word_m64Positive) (sUp 2 (sH 2 1)) '(Lsyl word_ltBound64 anr))
											(!! eximd q
												(exp
													(Lmpd
														(Lmpd
															(iand (sylibr word_W64 (Lsyl anlr anr))
																(Lsyl iex (iand (sylibr word_Sub64 anr) (Lsyl anr anl))))
															(Lsyl (!! eal q) ,(sUp 2 '(Lsyl anr anr))))
														(!! eximd b2 (exp (iand (sylibr word_Add64 (Lsyl anr anl)) (Lsyl anl anr))))))))))))))))
		(theorem F p4t_octsAt ((Z I class) (w a b k set) (bound h m m1 i q b2 set))
			#"p4t_octs w a b k -> fe_heap Z w -> a = fe_hM -> wNum word_V c64 c8 k -> word_below word_mod64 b -> pNat I -> paLT I u8 -> ws_w64 (pAdd b I) -> paLT (pAdd b I) Z"
			(let* ((H (lambda (d k) (sUp d (sH 8 k)))) (lv (lambda (d j) (sUp (- d j) 'anr)))
					(HM (lambda (d) (lv d 3)))
					(hfm `(Lsyl anl (Lsyl anl (Lsyl anl ,(HM 4))))) (mem `(Lsyl anr (Lsyl anl (Lsyl anl ,(HM 4))))) (hels `(Lsyl anr (Lsyl anl ,(HM 4))))
					(hEq `(Lsyl (bi1i mSetEq) (sylc ir_eqtr ,hfm (Lsyl ir_eqcom ,(H 4 3)))))
					(mm `(sylc store_memUnique (mpbird (Lsyl state_memCongH ,hEq) (Lsyl anl ,(lv 4 2))) ,mem))
					(k8 `(mEqTrd (Lsyl word_numValue64 ,(H 3 4)) (La1i p4Q_c8)))
					(i= (lambda (d) `(Lsyl anr ,(lv d 1))))
					(ni `(Lsyl anl ,(lv 3 1)))
					(i8 `(mpbird (Lsyl word_ltCongL ,(i= 3)) ,(H 3 7)))
					(LT `(sylibr word_Lt64
							(iand (iand (iand ,ni ,(sApp 'ordTrans `(Lsyl indNatCv ,ni) i8 '(La1i p4Q_lt8))) (Lsyl word_numBound64 ,(H 3 4)))
								(mpbird (Lsyl ordLtCongR ,k8) ,i8))))
					(ib `(mpbird (Lsyl fer_belowEq ,(i= 4)) (iand ,(H 4 6) ,(sApp 'ordTrans (H 4 6) (H 4 7) '(La1i p4Q_lt8)))))
					(QE `(mpbid
							(fer_addD (La1i mEqId) ,(i= 4) (mpbid (Lsyl fer_belowEq (La1i mEqId)) ,(H 4 5)) (mpbid (Lsyl fer_belowEq ,(i= 4)) ,ib) (La1i mEqId) ,(H 4 8))
							(mpbid (La1i word_Add64) (Lsyl anl anr)))))
				(with-dummies ()
					(sExps 8
						`(!! opsUseNat i ,(H 0 6)
							(Lmpd ,(H 1 1)
								,(sElim '(m1)
									`(Lmpd ,(H 2 2)
										,(sElim '(h m)
											`(Lmpd (Lmpd ,LT (Lsyl (!! eal i) (Lsyl anr ,(lv 3 2))))
												,(sElim '(q b2)
													`(mpbid (Lsyl word_ltCongL ,QE)
														(Lsyl anr (Lsyl anl ,(sApp 'fem_elsOct hels `(mpbid (Lsyl octetCongH ,mm) (Lsyl anr anr)))))))))))))))))
		# 8 octets from `b` on in a heap of length `Z`, short of the end of the address space
		(theorem F p4t_octsIn ((Z class) (w a b k set) (bound s set))
			#"p4t_octs w a b k -> fe_heap Z w -> a = fe_hM -> wNum word_V c64 c8 k -> x_word Z /\ paLT Z bk_half64 -> word_below word_mod64 b -> word_below (p4_lim64 Z) b"
			(let* ((H (lambda (d k) (sUp d (sH 6 k))))
					(nb (lambda (d) `(Lsyl indNatCv (Lsyl anl ,(H d 6))))) (n7 `(La1i ,(bkM-nat 7))) (nz '(La1i pZeroNat)) (n1 '(La1i tu1))
					(at (lambda (n lt w) (sApp 'p4t_octsAt (H 0 1) (H 0 2) (H 0 3) (H 0 4) (H 0 6) n lt w)))
					(b0 (lambda (d) `(Dadd02 ,(nb d))))
					(LT0 `(mpbid (Lsyl word_ltCongL ,(b0 0))
							,(at nz `(La1i ,(bkM-lt 0 8)) `(mpbird (aneqd (Lsyl bNatCong ,(b0 0)) (Lsyl word_ltCongL ,(b0 0))) (iand ,(nb 0) (Lsyl anr ,(H 0 6)))))))
					(nb7 (lambda (d) `(sylc pAddNat ,(nb d) ,n7)))
					(LT7 (at n7 `(La1i ,(bkM-lt 7 8))
							`(iand ,(nb7 0)
								,(sApp 'ordTrans (nb7 0) (sApp 'bkP4_ltAddR (nb 0) n7 (sApp 'ordTrans (nb 0) LT0 `(Lsyl anr ,(H 0 5))))
									`(La1i (mpbir (word_ltCongL ,(bkM-add 9223372036854775808 7)) ,(bkM-lt 9223372036854775815 18446744073709551616)))))))
					(ns '(Lsyl indNatCv (Lsyl anl anr))) (n1s `(sylc pAddNat ,n1 ,ns))
					(EQ `(mEqTrd
							(opsSym
								(mEqTrd (Lsyl Taddeq1 (Daddcom ,ns ,(nb7 1)))
									(mEqTrd (Daddass ,(nb7 1) ,ns ,n1)
										(mEqTrd (Lsyl Taddeq2 (Daddcom ,ns ,n1))
											(mEqTrd (Lsyl Taddeq1 (Daddcom ,(nb 1) ,n7)) (Daddass ,n7 ,(nb 1) ,n1s))))))
							(Lsyl anl (Lsyl anr anr))))
					(LIM (sApp 'p4_lim64Sub `(sylc pAddNat ,(nb 1) ,n1s) EQ))
					(LTB `(mpbid (Lsyl word_ltCongL ,(b0 1))
							,(sApp 'wrW_ltAddL nz (nb 1) (sApp 'wrW_ltAddR nz ns `(La1i ,(bkM-lt 0 1)))))))
				(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12)
					(sExps 6
						`(Lmpd ,(sApp 'bkS_fslot `(Lsyl anl (Lsyl anl ,(H 0 5))) (nb7 0) LT7)
							,(sElim '(s) `(iand (Lsyl anl ,(H 1 6)) (mpbird (Lsyl ordLtCongR ,LIM) ,LTB))))))))
		(define loads-ne (apart '(ir_fLoad8) '(ir_fLoad64)))
		(theorem F p4t_ldK8 ((F class) (A B wff)) #"F = ir_fLoad8 -> (F = ir_fLoad8 /\ A \/ F = ir_fLoad64 /\ B <-> A)"
			`(ibid (eord (exp anrr) (exp (p4c_clash ,loads-ne anl anrl))) (exp (orld (iand anl anr)))))
		(theorem F p4t_ldK64 ((F class) (A B wff)) #"F = ir_fLoad64 -> (F = ir_fLoad8 /\ A \/ F = ir_fLoad64 /\ B <-> B)"
			`(ibid (eord (exp (p4c_clash ,loads-ne anrl anl)) (exp anrr)) (exp (orrd (iand anl anr)))))
		(theorem F p4t_ldLim8 ((f set) (Z class)) #"f = ir_fLoad8 -> p4c_lim f Z = Z" '(Lsyl wr_iteF (Lsyl p4c_wide8 orl)))
		(theorem F p4t_ldLim64 ((f set) (Z class)) #"f = ir_fLoad64 -> p4c_lim f Z = p4_lim64 Z" '(Lsyl wr_iteT orl))
		# `x` is a result of the load `f` at address `b` of memory `a` in world `w`
		(def F local p4t_ldRes ((f w a b x set) (dummy k set)) wff
			#"f = ir_fLoad8 /\ (E. k (wNum word_V c64 c1 k /\ state_loadV word_V c64 c8 w a b k x) /\ wW word_V c8 x) \/ f = ir_fLoad64 /\ (E. k (wNum word_V c64 c8 k /\ state_loadV word_V c64 c64 w a b k x) /\ wW word_V c64 x)")
		(theorem F p4t_ldU ((P class) (f xi yi a b k0 t g w s z n o set) (bound x9 set))
			#"p4c_load f -> A. x9 ~ p4t_ldRes f w a b x9 /\ (ir_look g xi a /\ ir_look g yi b) -> zEmpty z -> t = ir_op f (ir_l2 xi yi) k0 -> ir_state z t g w n s -> ir_out word_V P s o -> yU o"
			(let* ((h (lambda (k) (sUp 1 (sH 6 k)))) (id '(La1i mEqId))
					(one (lambda (out at)
							`(exp
								,(sApp out `(iand (mpbid (Lsyl (!! aleqd x9 (noteqd ,at)) anr) (Lsyl anl ,(h 2))) (Lsyl anr ,(h 2))) (h 3)
									`(mEqTrd ,(h 4) (sylc ir_pairEq ,id (sylc ir_pairEq anr ,id))) (h 5) (h 6))))))
				(with-dummies (aux1 aux2 aux3 aux4)
					(sExps 6 `(Lmpd ,(sH 6 1) (eord ,(one 'p4t_ld8U 'p4t_ldK8) ,(one 'p4t_ld64U 'p4t_ldK64)))))))
		(theorem F p4t_ldIn64 ((Z class) (w a b set) (bound x9 k9 set))
			#"E. x9 (E. k9 (wNum word_V c64 c8 k9 /\ state_loadV word_V c64 c64 w a b k9 x9) /\ wW word_V c64 x9) -> fe_heap Z w -> a = fe_hM -> x_word Z /\ paLT Z bk_half64 -> word_below word_mod64 b -> word_below (p4_lim64 Z) b"
			(with-dummies (aux1 aux2 aux3 aux4 aux5)
				`(!! eex x9
					(Lsyl
						(!! eex k9
							,(sExps 5
								(sApp 'p4t_octsIn `(Lsyl p4t_octsLd (Lsyl anr ,(sH 5 1))) (sH 5 2) (sH 5 3) `(Lsyl anl ,(sH 5 1)) (sH 5 4) (sH 5 5)))) anl))))
		(theorem F p4t_ldFits ((Z class) (f w a set) (bound b x9 set))
			#"p4c_load f -> E. x9 p4t_ldRes f w a b x9 -> fe_heap Z w -> a = fe_hM -> x_word Z /\ paLT Z bk_half64 -> word_below word_mod64 b -> word_below (p4c_lim f Z) b"
			(let* ((h (lambda (k) (sUp 1 (sH 6 k))))
					(one (lambda (lim at in . hs)
							`(exp (mpbird (aneq2d (Lsyl ordLtCongR (Lsyl ,lim anr)))
								,(apply sApp (append (list in `(mpbid (Lsyl (!! exeqd x9 ,at) anr) ,(h 2)) (h 3) (h 4)) hs)))))))
				(with-dummies (aux1 aux2)
					(sExps 6 `(Lmpd ,(sH 6 1) (eord ,(one 'p4t_ldLim8 'p4t_ldK8 'p4t_ldBnd) ,(one 'p4t_ldLim64 'p4t_ldK64 'p4t_ldIn64 (h 5) (h 6))))))))
		(theorem F p4t_advWd ((L D class) (c0 J M T g w s m f a k m2 g2 set) (bound c y0 s2 set))
			#"p4c_ok L D -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> paLT (bk_en L J M T) bk_fs -> bkS_fstepX L (bk_node L J M T) g w s k c -> p4cS_fwTy f y0 /\ ir_val word_V (bk_prog L) y0 c -> a64_wr m (p4c_ca L (bk_en L J M T)) c m2 -> zOp c g g2 -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(let* ((h (lambda (k) (sH 10 k))) (v `(sylc p4cS_valWd (Lsyl anr ,(h 8)) (Lsyl (orim anr anr) (Lsyl anl ,(h 8))))))
				(with-dummies ()
					(sExps 10
						(sApp 'p4t_advX (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 10)
							`(Lsyl (!! iex y0)
								(iand (sylc (!! p4cS_fresN h1) ,(h 5) (Lsyl (orim Lid orl) (Lsyl anl ,(h 8))))
									(iand (Lsyl anl ,v) (mpbird (Lsyl bkS_fwrCongX (Lsyl anr ,v)) ,(h 9))))))))))
		# Past a load with the result `c`, to the source environment `g2`
		(theorem F p4t_advLd ((L D class) (c0 J M T g w s m f a k x y i vm va m2 g2 set) (bound c y0 s2 set))
			#"p4c_ok L D -> word_below (bk_nb L) J -> word_below (ms (bk_n L J)) M -> word_below (bk_gl L J M) T -> p4c_here L D c0 J M T g w s m -> bk_node L J M T = ir_op f a k -> p4c_load f -> a = ir_l2 x y -> p4c_direct L D J M T x i -> ir_look g x vm -> ir_look g y va -> fer_op word_V (bk_prog L) f (ir_l3 va fe_hM w) c /\ p4cS_uVal (bk_prog L) f c -> a64_wr m (p4c_ca L (bk_en L J M T)) c m2 -> zOp c g g2 -> E. s2 p4c_here L D c0 J (bk_fwM M T) (bk_fwT T) g2 w s2 m2"
			(let* ((h (lambda (n k) (sUp n (sH 14 k)))) (id '(La1i mEqId))
					(base (lambda (p) `(Lsyl ,p ,(sH 5 1))))
					(nd `(mEqTrd ,(h 1 6) (sylc ir_pairEq ,id (sylc ir_pairEq ,id (sylc ir_pairEq ,(h 1 8) ,id)))))
					(ok (sApp 'p4cS_fokN `(Lsyl anl ,(h 1 1)) (h 1 2) (h 1 3) (h 1 4) (h 1 6) `(Lsyl orr (Lsyl orr ,(h 1 7)))))
					(op
						`(mpbid (Lsyl fem_opCongQ (sylc ir_pairEq ,id (sylc ir_pairEq (opsSym ,(sApp 'p4cS_dirVal `(Lsyl anl ,(h 1 1)) (h 1 5) (h 1 9) (h 1 10))) ,id)))
							(Lsyl anl ,(h 1 12))))
					(STEP
						`(!! iald z9 (!! iald n9 (!! iald t9
							,(sExps 5
								(sApp '(p4cB_node2 ir_setIsSet) (base op) (sH 5 2) (sH 5 3) (base (h 1 10)) (base (h 1 11)) `(mEqTrd ,(sH 5 4) ,(base nd)) (sH 5 5))))))))
				(with-dummies (aux1 aux2 aux3 aux4)
					(sExps 14
						`(Lmpd (Lsyl anr ,(h 0 12))
							,(sElim '(y0) (sApp 'p4t_advWd (h 1 1) (h 1 3) (h 1 4) (h 1 5) (h 1 6) `(Lsyl anl ,ok) STEP 'anr (h 1 13) (h 1 14))))))))))
