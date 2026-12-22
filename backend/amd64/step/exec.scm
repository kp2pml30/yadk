(define-library (backend amd64 step exec)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 step inv) F) backend/amd64/step/inv:)
		(prefix (only (backend amd64 layout isaRun) F) backend/amd64/layout/isaRun:)
		(prefix (only (backend amd64 block table) F) backend/amd64/block/table:)
		(prefix (only (backend amd64 block encM) F) backend/amd64/block/encM:)
		(prefix (only (backend amd64 block exec) F) backend/amd64/block/exec:)
		(only (model amd64 mem sem) bkM-add bkM-exp bkM-lt bkM-nat bkM-ne bkM-pj)
		(only (backend amd64 block xsLib) xs-range)
		(only (backend amd64 block sNode) bkS_nApp)
		(only (backend amd64 block exec) bkx-at bkx-v bkx-nop bkx-ns))
	(export F)
	(begin
		(define F (unit "backend/amd64/step/exec"))
		(import-unit F backend/amd64/step/inv:F)
		(import-unit F backend/amd64/layout/isaRun:F)
		(import-unit F backend/amd64/block/table:F)
		(import-unit F backend/amd64/block/encM:F)
		(import-unit F backend/amd64/block/exec:F)
		# The byte instructions at equal memory, address and bank
		(theorem F p4cX_movD ((G wff) (R T S J V W class) (hr #"G -> R = T") (hv #"G -> V = W"))
			#"G -> (x_movEffect R S J V <-> x_movEffect T S J W)"
			'(bkM_effD hr (La1i mEqId) (La1i mEqId) hv))
		(theorem F p4cX_wr8D
			((G wff) (M K A B V W N class) (hm #"G -> M = K") (ha #"G -> A = B") (hv #"G -> V = W"))
			#"G -> (p4_wr8 M A V N <-> p4_wr8 K B W N)"
				(let ((off '(Lsyl x_offsetCong ha)))
					`(aneqd (aneqd (aneq2d (Lsyl Teqeq2 (bkM_lenD hm)))
							(bitrd (bkM_atD (La1i mEqId) ha) (aneq2d (Lsyl Teqeq2 hv))))
						(!! aleqd i
							(imeq2d (imeqd (oreqd (Lsyl ordLtCongR ,off) (noteqd (Lsyl ordLtCongR (Lsyl Taddeq1 ,off))))
								(Lsyl Teqeq2 (bkM_regD hm))))))))
		(theorem F p4cX_insD
			((G wff) (M K P Q R T N S W class) (hm #"G -> M = K") (hp #"G -> P = Q") (hr #"G -> R = T"))
			#"G -> (p4_ins M P R N S W <-> p4_ins K Q T N S W)"
			(let*
				((at '(bkM_atD hm hp)) (op3 `(aneqd (aneqd ,at ,at) ,at)) (op4 `(aneqd ,op3 ,at))
					(nx '(Lsyl Teqeq2 (Lsyl Taddeq1 hp))) (m2 '(Lsyl Teqeq2 hm))
					(wrap (lambda (e) `(Lsyl bkM_wrapCong ,e))) (al '(Lsyl wrCode_loCong (bkM_regD hr)))
					(idx (wrap '(Taddeqd (bkM_regD hr) (bkM_regD hr)))))
				`(oreqd (bkM_insD hm hp hr)
					(oreqd
						(aneqd ,op4
							(aneqd (aneqd ,nx ,m2) (aneqd (bkM_fetchAtD hm ,idx) (p4cX_movD hr (bkM_codeD hm ,idx)))))
						(oreqd (aneqd ,op3 (aneqd (aneqd ,nx (Lsyl Teqeq2 hr)) (p4cX_wr8D hm ,idx ,al)))
							(oreqd (aneqd ,op3 (aneqd (aneqd ,nx ,m2) (p4cX_movD hr ,al)))
								(oreqd
									(aneqd ,op4
										(aneqd (aneqd ,nx ,m2)
											(bkM_arithD hr (La1i mEqId) (La1i mEqId) ,(wrap '(Lsyl Tmuleq1 (bkM_regD hr))))))
									(oreqd
										(aneqd ,op4
											(aneqd (aneqd ,nx ,m2)
												(!! exeqd aux1 (aneqd (bkM_rdD hm ,idx (La1i mEqId)) (p4cX_movD hr (La1i mEqId))))))
										(aneqd ,op4 (aneqd (aneqd ,nx (Lsyl Teqeq2 hr)) (bkM_wrD hm ,idx (bkM_regD hr))))))))))))
		(def F local p4cX_out ((M P R class) (tr w set) (dummy m2 p2 r2 set)) wff
			#"E. p2 E. r2 E. m2 (a64_cfg p2 r2 m2 tr w /\ p4_ins M P R p2 r2 m2)")
		(def F local p4cX_mm ((M P R class) (tr w set) (dummy m2 p2 r2 set)) wff
			#"E. p2 E. r2 E. m2 (a64_cfg p2 r2 m2 tr w /\ x_mmapStep M P R p2 r2 m2)")
		# A write or an `mmap` call
		(def F local p4cX_wr ((M P R class) (dummy b d e p2 r2 z set)) wff
			#"E. p2 E. r2 E. b E. z E. d E. e x_emitStep M P R p2 r2 b z d e")
		(def F local p4cX_em ((M P R class) (tr w set)) wff #"p4cX_wr M P R \/ p4cX_mm M P R tr w")
		(theorem F p4cX_puD ((G wff) (X Y class) (h #"G -> X = Y")) #"G -> x_pageUp X = x_pageUp Y"
			'(Lsyl bkM_the @ !! mAbsCond y @ aneq2d @ aneqd (!! exeqd q biidd) @ aneqd (noteqd (Lsyl ordLtCongR h)) (Lsyl ordLtCongR (Lsyl Taddeq1 h))))
		(theorem F p4cX_grownD ((G wff) (M K L N W class) (hm #"G -> M = K") (hl #"G -> L = N"))
			#"G -> (x_grown M L W <-> x_grown K N W)"
			(let ((len '(bkM_lenD hm)))
				`(aneqd (aneq2d (Lsyl Teqeq2 (Taddeqd (p4cX_puD ,len) (p4cX_puD hl))))
					(!! aleqd i @ imeq2d @ aneqd (imeqd (Lsyl ordLtCongR ,len) (Lsyl Teqeq2 (bkM_regD hm)))
						(imeqd (noteqd (Lsyl ordLtCongR ,len)) biidd)))))
		(theorem F p4cX_mmD
			((G wff) (M K P Q R T N S W class) (hm #"G -> M = K") (hp #"G -> P = Q") (hr #"G -> R = T"))
			#"G -> (x_mmapStep M P R N S W <-> x_mmapStep K Q T N S W)"
			(let* ((rr '(bkM_regD hr))
					(ask `(aneqd (aneqd (Teqeqd ,rr (Taddeq2d (p4cX_puD (bkM_lenD hm)))) (Teqeq1d ,rr)) (aneqd (Teqeq1d ,rr) (Teqeq1d ,rr)))))
				`(aneqd
					(aneqd (aneqd (bkM_decD hm hp) (Teqeq1d ,rr)) (aneq1d (aneq2d (!! aleqd j (imeq2d (Lsyl Teqeq2 ,rr))))))
					(oreqd (aneqd ,ask (Lsyl Teqeq2 hm))
						(aneqd ,ask (oreqd (aneqd (Lsyl Teqeq2 ,rr) (p4cX_grownD hm ,rr)) (aneqd (Lsyl Teqeq2 hm) (noteqd (Lsyl Teqeq2 ,rr)))))))))
		(theorem F p4cX_stepAt ((u w set) (bound p r m t p2 r2 m2 t2 b z d e set))
			#"iterEdge u w p4c_step <-> E. p E. r E. m E. t E. p2 E. r2 E. m2 E. t2 ((a64_cfg p r m t u /\ a64_cfg p2 r2 m2 t2 w) /\ ((t2 = t /\ p4_ins m p r p2 r2 m2) \/ ((m2 = m /\ E. b E. z E. d E. e (x_emitStep m p r p2 r2 b z d e /\ zOp e t2 t)) \/ (t2 = t /\ x_mmapStep m p r p2 r2 m2))))"
				'(!! relationAt aux1 aux2 @ exp @ !! exeqd p @ !! exeqd r @ !! exeqd m @ !! exeqd t @ !! exeqd p2 @
					!! exeqd r2 @ !! exeqd m2 @ !! exeqd t2 @ aneq1d @ aneqd (Lsyl bkM_cfgC anl) (Lsyl bkM_cfgC anr)))
		(theorem F p4cX_steps ((p r m tr t t2 set))
			#"a64_cfg p r m tr t -> iterEdge t t2 p4c_step -> p4cX_out m p r tr t2 \/ p4cX_em m p r tr t2"
			(mm1-proof
				(let* ((inj '(sylc bkM_cfgInj anll (Lsyl anl anr))) (L (lambda (x) `(Lsyl ,x anl))))
					(let*
						((pa `(Lsyl anl ,inj)) (ra `(Lsyl anrl ,inj)) (ma `(Lsyl anl (Lsyl anrr ,inj)))
							(ta `(Lsyl anr (Lsyl anrr ,inj))))
						(let*
							((sil `(exp (orld (Lsyl (!! iex a5) (Lsyl (!! iex a6) (Lsyl (!! iex a7) (iand (mpbid (Lsyl bkM_cfgT (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anl anr) (opsSym ,(L ta))))) (Lsyl (Lsyl anr anr) anl)) (mpbid (p4cX_insD (opsSym ,(L ma)) (opsSym ,(L pa)) (opsSym ,(L ra))) (Lsyl anr anr)))))))))
								(emi `(exp (orrd (orld (Lsyl (!! iex a5) (Lsyl (!! iex a6) (Lmpd (Lsyl anr anr) (anwl (!! eximd b1 (!! eximd z1 (!! eximd d1 (!! eximd e1 (exp (mpbid (bkM_emitD (opsSym ,(L ma)) (opsSym ,(L pa)) (opsSym ,(L ra))) (Lsyl anl anr)))))))))))))))
								(mmi `(exp (orrd (orrd (Lsyl (!! iex a5) (Lsyl (!! iex a6) (Lsyl (!! iex a7) (iand (mpbid (Lsyl bkM_cfgT (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anl anr) (opsSym ,(L ta))))) (Lsyl (Lsyl anr anr) anl)) (mpbid (p4cX_mmD (opsSym ,(L ma)) (opsSym ,(L pa)) (opsSym ,(L ra))) (Lsyl anr anr)))))))))))
							(refine
								`(exp (Lmpd (Lsyl (bi1i (!! p4cX_stepAt a1 a2 a3 a4 a5 a6 a7 a8 b1 z1 d1 e1)) anr) (Lcom12 (!! eex a1 (!! eex a2 (!! eex a3 (!! eex a4 (!! eex a5 (!! eex a6 (!! eex a7 (!! eex a8 (Lcom12 (exp (Lmpd (Lsyl anr anr) (Lsyl (eord ,sil (eord ,emi ,mmi)) (iand anl (Lsyl anl anr)))))))))))))))))))))))
		# A step is a silent instruction with the trace kept, a write, or an `mmap` call
		(theorem F p4c_stepCases ((p r m tr t t2 set) (bound p2 r2 m2 b z d e set))
			#"a64_cfg p r m tr t -> iterEdge t t2 p4c_step -> E. p2 E. r2 E. m2 (a64_cfg p2 r2 m2 tr t2 /\ p4_ins m p r p2 r2 m2) \/ (E. p2 E. r2 E. b E. z E. d E. e x_emitStep m p r p2 r2 b z d e \/ E. p2 E. r2 E. m2 (a64_cfg p2 r2 m2 tr t2 /\ x_mmapStep m p r p2 r2 m2))"
			'p4cX_steps)
		(theorem F p4c_mmEx ((M P R class) (tr w set) (bound p2 r2 m2 set))
			#"E. p2 E. r2 E. m2 (a64_cfg p2 r2 m2 tr w /\ x_mmapStep M P R p2 r2 m2) -> E. p2 E. r2 E. m2 x_mmapStep M P R p2 r2 m2"
			'(ax_mp tru @ !! eximd p2 @ !! eximd r2 @ !! eximd m2 @ La1i anr))
		(theorem F p4cX_trapSys ((M P N class)) #"x_trap M P N -> x_sysPrefix M P"
			'(Lmpd Lid (eord (exp (Lsyl (absurd bkM_ne2a) (Lsyl anrl (Lsyl anr anr)))) (exp (Lsyl anl anr)))))
		# Only a `syscall` calls `mmap`
		(theorem F p4c_noMmap ((M P R class) (bound p2 r2 m2 set))
			#"~ x_sysPrefix M P -> ~ E. p2 E. r2 E. m2 x_mmapStep M P R p2 r2 m2"
			'(nexd @ nexd @ nexd @ con3 @ Lsyl p4cX_trapSys @ Lsyl anll anl))
		(theorem F p4c_noMmP ((M P Q R class) (bound p2 r2 m2 set))
			#"P = Q -> ~ E. p2 E. r2 E. m2 x_mmapStep M Q R p2 r2 m2 -> ~ E. p2 E. r2 E. m2 x_mmapStep M P R p2 r2 m2"
			'(exp @ mpbird (Lsyl (noteqd @ !! exeqd p2 @ !! exeqd r2 @ !! exeqd m2 @ p4cX_mmD (La1i mEqId) Lid (La1i mEqId)) anl) anr))
		(theorem F p4c_noMmAt ((M P R B class) (bound p2 r2 m2 set))
			#"a64_at M P mz B -> ~ B = x_escape -> ~ E. p2 E. r2 E. m2 x_mmapStep M P R p2 r2 m2"
			'(exp @ Lsyl p4c_noMmap @ sylc bkM_noSysP anl anr))
		(theorem F p4c_noMmSlot ((m P E r class) (bound p2 r2 m2 set))
			#"bk_slot m P E -> pNat P -> ~ x_at E mz = x_escape -> ~ E. p2 E. r2 E. m2 x_mmapStep m P r p2 r2 m2"
			`(exp @ exp @ sylc p4c_noMmAt (Lmpd (La1i ,(bkM-lt 0 10)) (Lmpd (La1i pZeroNat) (Lsyl bkM_slotAt anll))) anr))
		(theorem F p4c_noMmNop ((m P E J r class) (bound p2 r2 m2 set))
			#"bk_slot m P E -> pNat P -> pNat J -> paLT J bk_ten -> x_at E J = bk_nopB -> ~ E. p2 E. r2 E. m2 x_mmapStep m (pAdd P J) r p2 r2 m2"
			(bkM-exp 5 (list 'Lmpd (list 'La1i (bkM-ne 144 15)) (list 'Lsyl 'p4c_noMmAt (bkx-nop 5)))))
		(theorem F p4c_exitNoMm ((M P R class) (bound p2 r2 m2 set))
			#"x_reg R x_rax = x_exitNr -> ~ E. p2 E. r2 E. m2 x_mmapStep M P R p2 r2 m2"
			(list 'nexd (list 'nexd (list 'nexd
				(list 'Lsyl '(con3 (Lsyl anlr anl)) (list 'mpbird '(noteqd (Teqeq1d Lid)) (list 'La1i (bkM-ne 60 9))))))))
		(theorem F p4c_noMm0 ((M R class) (bound p2 r2 m2 set)) #"~ E. p2 E. r2 E. m2 x_mmapStep M mz R p2 r2 m2"
			'(ax_mp tru @ Lsyl p4c_noMmap @ inotda @ Lsyl bkM_rx0 @ Lsyl anll @ Lsyl anll anr))
		# Nothing executes at address 0
		(theorem F p4cX_fetchAt ((M P K B class)) #"a64_at M P K B -> x_rx M (pAdd P K)"
			'(Lsyl anll anl))
		(theorem F p4c_deadNo ((m r N S m2 bit class) (bound n s b z d e set))
			#"~ p4_ins m mz r N S m2 /\ (~ x_exitStep m mz r bit /\ ~ E. n E. s E. b E. z E. d E. e x_emitStep m mz r n s b z d e)"
			(let ((at0 (lambda (n) `(exp (Lsyl bkM_rx00 (Lsyl p4cX_fetchAt (Lsyl ,(bkM-pj 1 n) (Lsyl anl anr))))))))
				`(iani (ax_mp tru (inotda (imp (eord (exp (sylc absurd (La1i (ax_mp (! bk_deadNo m r N S m2 bit n s b z d e) anl)) anr))
						(eord ,(at0 4) (eord ,(at0 3) (eord ,(at0 3) (eord ,(at0 4) (eord ,(at0 4) ,(at0 4))))))))))
					(ax_mp (! bk_deadNo m r N S m2 bit n s b z d e) anr))))
		# Octets other than those of the instructions of `p4_new`: only the instructions of R3.2.3. For each row the position
		# of an octet, what the slot has there and why it differs
		(define (old-by . rows)
			(let ((br (lambda (len row)
						`(exp (sylc absurd (Lsyl ,(caddr row) anl)
							(bkM_atFun (Lsyl ,(cadr row) anl) (Lsyl ,(bkM-pj (+ (car row) 1) len) (Lsyl anl anr))))))))
				`(Lsyl bior2 (inotda (imp
					,(let loop ((lens '(4 3 3 4 4 4)) (rows rows))
						(if (null? (cdr rows)) (br (car lens) (car rows))
							`(eord ,(br (car lens) (car rows)) ,(loop (cdr lens) (cdr rows))))))))))
		(define (old-one k bad) (apply old-by (map (lambda (b) (list k 'h b)) bad)))
		(theorem F p4cX_old0
			((G wff) (M P R N S W B class) (h #"G -> a64_at M P mz B") (a #"G -> ~ B = x_escape")
				(b #"G -> ~ B = p4_b88") (c #"G -> ~ B = x_rexW"))
			#"G -> (p4_ins M P R N S W <-> a64_ins M P R N S W)"
			(old-one 0 '(a b a c c c)))
		(theorem F p4cX_old1
			((G wff) (M P R N S W B class) (h #"G -> a64_at M P u1 B") (a #"G -> ~ B = p4_b6")
				(b #"G -> ~ B = u4") (c #"G -> ~ B = p4_bc1") (d #"G -> ~ B = bk_oLd") (e #"G -> ~ B = bk_oSt"))
			#"G -> (p4_ins M P R N S W <-> a64_ins M P R N S W)"
			(old-one 1 '(a b a c d e)))
		(theorem F p4cX_old2
			((G wff) (M P R N S W B class) (h #"G -> a64_at M P u2 B") (a #"G -> ~ B = u4")
				(b #"G -> ~ B = bk_ten") (c #"G -> ~ B = p4_bc0") (d #"G -> ~ B = p4_be1"))
			#"G -> (p4_ins M P R N S W <-> a64_ins M P R N S W)"
			(old-one 2 '(a b c d a a)))
		# A quadword move: `48` first, its fourth octet tells it
		(theorem F p4cX_old03
			((G wff) (M P R N S W B C class) (h #"G -> a64_at M P mz B") (a #"G -> ~ B = x_escape")
				(b #"G -> ~ B = p4_b88") (k #"G -> a64_at M P (Tb1 u1) C") (c #"G -> ~ C = u20") (d #"G -> ~ C = bk_ten"))
			#"G -> (p4_ins M P R N S W <-> a64_ins M P R N S W)"
			(old-by '(0 h a) '(0 h b) '(0 h a) '(3 k c) '(3 k d) '(3 k d)))
		(theorem F p4cX_old12
			((G wff) (M P R N S W B C class) (h #"G -> a64_at M P u1 B") (a #"G -> ~ B = p4_b6")
				(b #"G -> ~ B = u4") (c #"G -> ~ B = p4_bc1") (k #"G -> a64_at M P u2 C") (d #"G -> ~ C = u4"))
			#"G -> (p4_ins M P R N S W <-> a64_ins M P R N S W)"
			(old-by '(1 h a) '(1 h b) '(1 h a) '(1 h c) '(2 k d) '(2 k d)))
		# The silent instruction of each slot encoding: hypotheses `1 .. n - 1` and the instruction, as in R3.2.3
		(define (old n legacy th)
			(bkM-exp n (bkS_nApp legacy
				(append (map (lambda (i) (bkM-pj i n)) (xs-range 1 n)) (list `(mpbid ,th ,(bkM-pj n n)))))))
		(define (old-ne b xs) (map (lambda (x) `(La1i ,(bkM-ne b x))) xs))
		(define (old-at k at b n)
			(append (list (list-ref '(p4cX_old0 p4cX_old1 p4cX_old2) k) (bkx-at (bkM-pj 1 n) k (bkx-v at b)))
				(old-ne b (list-ref '((15 136 72) (182 4 193 139 137) (4 10 192 225)) k))))
		(define (old-at03 at0 at3 b n)
			(append (list 'p4cX_old03 (bkx-at (bkM-pj 1 n) 0 (bkx-v at0 72))) (old-ne 72 '(15 136))
				(list (bkx-at (bkM-pj 1 n) 3 (bkx-v at3 b))) (old-ne b '(32 10))))
		(theorem F p4c_exMovI ((m P G X r N S m2 class))
			#"bk_slot m P (bk_eMovI G X) -> pNat G -> paLT G u10 -> x_word X -> pNat P -> p4_ins m P r N S m2 -> (N = pAdd P bk_ten /\ m2 = m) /\ x_movEffect r S G X"
			(let ((lo `(Lsyl anr (Lsyl anlr (sylc bkMe_hiLo ,(bkM-pj 2 6) ,(bkM-pj 3 6))))) (n184 `(La1i ,(bkM-nat 184))))
				(old 6 'bk_exMovI
					`(p4cX_old1
						,(bkx-at (bkM-pj 1 6) 1 (list 'La1i (list 'ax_mp (list 'ax_mp 'bkMe_loNat (list 'ax_mp (bkM-nat 184) 'pAddNat)) 'bkMe_movIAt1)))
						(bkM_belowNe ,(bkM-nat 182) ,(bkM-lt 182 184) (La1i bkMe_loNat))
						(bkM_belowNe tu4 ,(bkM-lt 4 184) (La1i bkMe_loNat))
						(sylc bkL_ltNe (La1i ,(bkM-nat 193))
							(bkS_Tsyl3 ordTrans (sylc pAddNat ,n184 (La1i bkMe_loNat))
								(mpbid (La1i (ordLtCongR ,(bkM-add 184 8))) (bkM_addLtD ,n184 (La1i bkMe_loNat) ,lo))
								(La1i ,(bkM-lt 192 193))))
						(bkM_belowNe ,(bkM-nat 139) ,(bkM-lt 139 184) (La1i bkMe_loNat))
						(bkM_belowNe ,(bkM-nat 137) ,(bkM-lt 137 184) (La1i bkMe_loNat))))))
		(theorem F p4c_exMovR ((m P G H r N S m2 class))
			#"bk_slot m P (bk_eMovR G H) -> pNat G -> paLT G u10 -> pNat H -> paLT H u10 -> pNat P -> p4_ins m P r N S m2 -> (N = pAdd P (Tb1 u1) /\ m2 = m) /\ x_movEffect r S H (x_reg r G)"
			(old 7 'bk_exMovR
				`(p4cX_old12 ,(bkx-at (bkM-pj 1 7) 1 (bkx-v 'bkMe_e3At1 137)) ,@(old-ne 137 '(182 4 193))
					,(bkx-at (bkM-pj 1 7) 2 '(La1i (ax_mp (ax_mp bkMe_loNat (ax_mp bkMe_loNat bkMe_modrmNat)) bkMe_e3At2)))
					(bkM_belowNe tu4 ,(bkM-lt 4 192) (La1i (pAddNat (pMulNat tu8 bkMe_loNat) bkMe_loNat))))))
		(theorem F p4c_exAdd ((m P G H r N S m2 class))
			#"bk_slot m P (bk_eAdd G H) -> pNat G -> paLT G u10 -> pNat H -> paLT H u10 -> pNat P -> p4_ins m P r N S m2 -> (N = pAdd P (Tb1 u1) /\ m2 = m) /\ a64_arith r S H (a64_wrap (pAdd (x_reg r H) (x_reg r G)))"
			(old 7 'bk_exAdd (old-at 1 'bkMe_e3At1 1 7)))
		(theorem F p4c_exSub ((m P G H r N S m2 class))
			#"bk_slot m P (bk_eSub G H) -> pNat G -> paLT G u10 -> pNat H -> paLT H u10 -> pNat P -> p4_ins m P r N S m2 -> (N = pAdd P (Tb1 u1) /\ m2 = m) /\ (a64_arith r S H (x_reg S H) /\ (x_word (x_reg S H) /\ a64_wrap (pAdd (x_reg r G) (x_reg S H)) = a64_wrap (x_reg r H)))"
			(old 7 'bk_exSub (old-at 1 'bkMe_e3At1 41 7)))
		(theorem F p4c_exJrcxz ((m P B r N S m2 class))
			#"bk_slot m P (bk_eJrcxz B) -> pNat B -> paLT B u80 -> pNat P -> paLT P u80000000 -> p4_ins m P r N S m2 -> (S = r /\ m2 = m) /\ (x_reg r x_rcx = mz /\ N = pAdd (pAdd P u2) B \/ ~ x_reg r x_rcx = mz /\ N = pAdd P u2)"
			(old 6 'bk_exJrcxz (old-at 0 'bkMe_e2At0 227 6)))
		(theorem F p4c_exJmp ((m P r N S m2 class))
			#"bk_slot m P bk_eJmp -> pNat P -> p4_ins m P r N S m2 -> (S = r /\ m2 = m) /\ N = x_reg r x_rcx"
			(old 3 'bk_exJmp (old-at 0 'bkMe_e2At0 255 3)))
		(theorem F p4c_exLd ((m P G A r N S m2 class) (bound x set))
			#"bk_slot m P (bk_eLd G A) -> a64_low G -> pNat A -> paLT A u80000000 -> pNat P -> p4_ins m P r N S m2 -> (N = pAdd P u8 /\ m2 = m) /\ E. x (a64_rd m A x /\ x_movEffect r S G x)"
			(old 6 'bk_exLd (old-at03 'bkMe_absAt0 'bkMe_absAt3 37 6)))
		(theorem F p4c_exSt ((m P G A r N S m2 class))
			#"bk_slot m P (bk_eSt G A) -> a64_low G -> pNat A -> paLT A u80000000 -> pNat P -> p4_ins m P r N S m2 -> (N = pAdd P u8 /\ S = r) /\ a64_wr m A (x_reg r G) m2"
			(old 6 'bk_exSt (old-at03 'bkMe_absAt0 'bkMe_absAt3 37 6)))
		(theorem F p4c_exLdx ((m P r N S m2 class) (bound x set))
			#"bk_slot m P bk_eLdx -> pNat P -> p4_ins m P r N S m2 -> (N = pAdd P u4 /\ m2 = m) /\ E. x (a64_rd m (a64_idx r) x /\ x_movEffect r S x_rax x)"
			(old 3 'bk_exLdx (old-at03 'bkMe_e4At0 'bkMe_e4At3 202 3)))
		(theorem F p4c_exStx ((m P r N S m2 class))
			#"bk_slot m P bk_eStx -> pNat P -> p4_ins m P r N S m2 -> (N = pAdd P u4 /\ S = r) /\ a64_wr m (a64_idx r) (x_reg r x_rax) m2"
			(old 3 'bk_exStx (old-at03 'bkMe_e4At0 'bkMe_e4At3 202 3)))
		(theorem F p4c_exShr ((m P K r N S m2 class) (bound q t set))
			#"bk_slot m P (bk_eShr K) -> pNat K -> paLT K u40 -> pNat P -> p4_ins m P r N S m2 -> (N = pAdd P u4 /\ m2 = m) /\ E. q E. t ((pNat q /\ (pNat t /\ paLT t (a64_pow2 K))) /\ (x_reg r x_rcx = pAdd (pMul q (a64_pow2 K)) t /\ a64_arith r S x_rcx q))"
			(old 5 'bk_exShr (old-at 2 'bkMe_e4At2 233 5)))
		(theorem F p4c_exSys ((m P r N S m2 class) (bound n s b z d e set))
			#"bk_slot m P bk_eSys -> pNat P -> x_reg r x_rax = x_exitNr -> ~ p4_ins m P r N S m2 /\ ~ E. n E. s E. b E. z E. d E. e x_emitStep m P r n s b z d e"
			(let ((sys (bkS_nApp '(! bk_exSys m P r N S m2 n s b z d e) (list (bkM-pj 1 3) (bkM-pj 2 3) (bkM-pj 3 3)))))
				(bkM-exp 3 `(iand (mpbird (noteqd ,(old-at 1 'bkMe_e2At1 5 3)) (Lsyl anl ,sys)) (Lsyl anr ,sys)))))
		(theorem F p4c_exNop ((m P E J r N S m2 class))
			#"bk_slot m P E -> pNat P -> pNat J -> paLT J bk_ten -> x_at E J = bk_nopB -> p4_ins m (pAdd P J) r N S m2 -> (N = pAdd (pAdd P J) u1 /\ S = r) /\ m2 = m"
			(old 6 'bk_exNop (append (list 'p4cX_old0 (bkx-nop 6)) (old-ne 144 '(15 136 72)))))
		# A second octet other than `05`: no `exit`, no write
		(theorem F p4cX_noSysP ((M P B class)) #"a64_at M P u1 B -> ~ B = x_syscall -> ~ x_sysPrefix M P"
			'(exp (mtand anr (mEqTrd (opsSym (Lsyl anr anll)) (opsSym (Lsyl anr (Lsyl anr anr)))))))
		(theorem F p4cX_noExit ((M P R B bit class) (bound n s b z d e set))
			#"a64_at M P u1 B -> ~ B = x_syscall -> ~ x_exitStep M P R bit /\ ~ E. n E. s E. b E. z E. d E. e x_emitStep M P R n s b z d e"
			'(exp @ iand (Lsyl (con3 anll) (sylc p4cX_noSysP anl anr))
				(!! nexd n @ !! nexd s @ !! nexd b @ !! nexd z @ !! nexd d @ !! nexd e @ Lsyl (con3 bkM_emitTrap)
					(mtand (sylc p4cX_noSysP anl anr) @ Lmpd anr @ eord
						(exp @ Lsyl (absurd bkM_ne2a) (Lsyl anrl (Lsyl anr anr))) (exp @ Lsyl anl anr)))))
		(define (no-sys at)
			`(sylc p4cX_noExit ,(bkx-at 'Lid 1 (bkx-v at 182)) (La1i ,(bkM-ne 182 5))))
		(theorem F p4c_nsLoad8 ((m P r bit class) (bound n s b z d e set))
			#"bk_slot m P p4_eLoad8 -> ~ x_exitStep m P r bit /\ ~ E. n E. s E. b E. z E. d E. e x_emitStep m P r n s b z d e"
			(no-sys 'bkMe_e4At1))
		(theorem F p4c_nsZx8 ((m P r bit class) (bound n s b z d e set))
			#"bk_slot m P p4_eZx8 -> ~ x_exitStep m P r bit /\ ~ E. n E. s E. b E. z E. d E. e x_emitStep m P r n s b z d e"
			(no-sys 'bkMe_e3At1))
		(define (no-mm at)
			`(Lsyl p4c_noMmap (sylc p4cX_noSysP ,(bkx-at 'Lid 1 (bkx-v at 182)) (La1i ,(bkM-ne 182 5)))))
		(theorem F p4c_nmLoad8 ((m P r class) (bound p2 r2 m2 set))
			#"bk_slot m P p4_eLoad8 -> ~ E. p2 E. r2 E. m2 x_mmapStep m P r p2 r2 m2"
			(no-mm 'bkMe_e4At1))
		(theorem F p4c_nmZx8 ((m P r class) (bound p2 r2 m2 set))
			#"bk_slot m P p4_eZx8 -> ~ E. p2 E. r2 E. m2 x_mmapStep m P r p2 r2 m2"
			(no-mm 'bkMe_e3At1))
		(theorem F p4c_nsStore8 () #"~ x_at p4_eStore8 mz = x_escape"
			(bkx-ns 'bkMe_e3At0 (bkM-nat 136) (bkM-ne 136 15)))
		(theorem F p4c_nsShl32 () #"~ x_at p4_eShl32 mz = x_escape"
			(bkx-ns 'bkMe_e4At0 (bkM-nat 72) (bkM-ne 72 15)))
		(theorem F p4c_nsLoad64 () #"~ x_at p4_eLoad64 mz = x_escape"
			(bkx-ns 'bkMe_e4At0 (bkM-nat 72) (bkM-ne 72 15)))
		(theorem F p4c_nsStore64 () #"~ x_at p4_eStore64 mz = x_escape"
			(bkx-ns 'bkMe_e4At0 (bkM-nat 72) (bkM-ne 72 15)))
		(theorem F p4c_exLoad64 ((m P r N S m2 class)) #"bk_slot m P p4_eLoad64 -> p4_ins m P r N S m2 -> p4_fxLoad64 m P r N S m2"
			'(Lsyl bi1 p4_decLoad64))
		(theorem F p4c_exStore64 ((m P r N S m2 class)) #"bk_slot m P p4_eStore64 -> p4_ins m P r N S m2 -> p4_fxStore64 m P r N S m2"
			'(Lsyl bi1 p4_decStore64))
		# The byte instructions
		(theorem F p4c_exLoad8 ((m P r N S m2 class)) #"bk_slot m P p4_eLoad8 -> p4_ins m P r N S m2 -> p4_fxLoad8 m P r N S m2"
			'(Lsyl bi1 p4_decLoad8))
		(theorem F p4c_exStore8 ((m P r N S m2 class)) #"bk_slot m P p4_eStore8 -> p4_ins m P r N S m2 -> p4_fxStore8 m P r N S m2"
			'(Lsyl bi1 p4_decStore8))
		(theorem F p4c_exZx8 ((m P r N S m2 class)) #"bk_slot m P p4_eZx8 -> p4_ins m P r N S m2 -> p4_fxZx8 m P r N S m2"
			'(Lsyl bi1 p4_decZx8))
		(theorem F p4c_exShl32 ((m P r N S m2 class)) #"bk_slot m P p4_eShl32 -> p4_ins m P r N S m2 -> p4_fxShl32 m P r N S m2"
			'(Lsyl bi1 p4_decShl32))
		(theorem F p4c_wrMem ((L D class) (m m2 set) (A X class))
			#"p4c_mem L D m -> a64_wr m A X m2 -> pNat A -> ~ paLT A (p4c_ca L mz) -> p4c_mem L D m2"
			(mm1-proof
				(let*
					((g (lambda (i) (bkM-pj i 4))) (nK (list 'La1i (bkM-nat 4194304)))
						(nY (list 'sylc 'pAddNat (list 'La1i (bkM-nat 120)) '(La1i (ax_mp tu1 wr_offNat))))
						(nT (list 'La1i (list 'ax_mp (bkM-nat 10) 'bkMe_mulNat)))
						(nZ '(sylc pMulNat (La1i tu8) (La1i pZeroNat))))
					(let*
						((ws `(Lsyl bkM_wrSeq ,(g 2))) (nc `(sylc pAddNat (sylc pAddNat ,nY ,nT) ,nZ))
							(eca
								`(mEqTrd (Lsyl Taddeq1 (Daddass ,nK ,nY ,nT)) (Daddass ,nK (sylc pAddNat ,nY ,nT) ,nZ)))
							(eA
								`(mEqTrd (Lsyl Taddeq2 (Lsyl x_offsetCong (opsSym (Dadd02 ,(g 3))))) (mEqTrd (Lsyl anl (Lsyl anll (Lsyl anll (Lsyl anl (Lsyl anl (Lsyl anl (Lsyl anlr ,(g 2)))))))) (Dadd02 ,(g 3))))))
						(let*
							((offc `(mEqTrd (Lsyl x_offsetCong ,eca) (Lsyl x_offsetAddr ,nc)))
								(nca `(mpbird (Lsyl bNatCong ,eca) (sylc pAddNat ,nK ,nc)))
								(nf '(Lsyl indNatCv anrl)) (no '(La1i pTheNat)))
							(let*
								((leA `(!! opsUse f (bkM_nlt ,(g 3) ,nca ,(g 4)) (word_leI ,nf (Lmpd (mEqTrd (opsSym (Daddass ,nK (anwl ,nc) ,nf)) (mEqTrd (Lsyl Taddeq1 (opsSym (anwl ,eca))) (mEqTrd anrr (opsSym (anwl ,eA))))) (Lmpd ,nK (sylc word_cancel (sylc pAddNat (anwl ,nc) ,nf) ,no)))))) (L (lambda (x) `(Lsyl ,x anll))))
								(with-dummies (aux1 aux2) (bkM-exp 4 `(iand (iand (Lsyl anl ,ws) (mpbird (noteqd (Lsyl word_ltCongL (Lsyl anr ,ws))) (Lsyl anr (Lsyl anl ,(g 1))))) (!! iald i (exp (exp (mEqTrd (Lmpd (orld (bkM_ltLe (Lsyl anr anl) (mpbid (Lsyl ordLtCongR ,(L offc)) anr) ,(L leA))) (Lmpd (Lsyl anr anl) (Lsyl (!! eal i) (Lsyl anr ,(L (g 2)))))) (Lmpd anr (Lmpd (Lsyl anr anl) (Lsyl (!! eal i) (Lsyl anr ,(L (g 1)))))))))))))))))))))
