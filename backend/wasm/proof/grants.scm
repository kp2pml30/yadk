# The step from the memory.grow of an mmap
(define-library (backend wasm proof grants)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (model wasm wasm32 example hi_program) hi-lt)
		(only (backend object proof tac) at up pth pS named)
		(only (bootstrap sx lib context) tr mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-num)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof grows) F) backend/wasm/proof/grows:)
		(prefix (only (backend wasm proof grown) F) backend/wasm/proof/grown:)
		(prefix (only (backend wasm proof ends) F) backend/wasm/proof/ends:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/grants"))
		(import-unit F backend/wasm/proof/grows:F)
		(import-unit F backend/wasm/proof/grown:F)
		(import-unit F backend/wasm/proof/ends:F)
		(define (s . xs) (string-concatenate xs))
		(define (old p) `(Lsyl ,p anl))
		(define (elims names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define twelve "(Tb0 (Tb0 (Tb1 u1)))")

		# -- Numbers of pages

		(define pages #"((pNat P /\ pNat Q) /\ L = pMul P u10000)")
		(theorem F bwd_pagesSum ((L P Q class)) (s pages " -> pAdd L (pMul Q u10000) = pMul (pAdd P Q) u10000") (proof (by lia :cert ((0 1)))))
		(theorem F bwd_pagesBits ((A class)) #"pNat A /\ ~ paLT u10000 A -> paLT A u100000000" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_pagesFit ((L P Q class)) (s pages #" /\ ~ paLT u10000 (pAdd P Q) -> ~ paLT u100000000 (pAdd L (pMul Q u10000))") (proof (by lia :cert ((1 65536) (0 1)))))
		(theorem F bwd_mapFits ((L N C class)) #"((pNat L /\ pNat N) /\ pNat C) /\ (~ paLT N C /\ ~ paLT u100000000 (pAdd L N)) -> ~ paLT u800000000000 (pAdd L C)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F bwd_pageNotLast ((P Q class)) #"((pNat P /\ pNat Q) /\ ~ paLT u10000 (pAdd P Q)) /\ ms P = u100000000 -> paLT P P" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F bwd_lenLow64 ((L class)) (s #"pNat L /\ ~ paLT u100000000 L -> paLT L (" (sxb-num (expt 2 64)) ")") (proof (by lia :cert ((0 1)))))
		(theorem F bwd_pagesBy ((B P K class)) #"yb_bits u20 P /\ K = pMul P u10000 -> (w32_len B = K -> w32_memPages B P)" '(exp (iand (Lsyl anl anl) (mEqTrd anr (Lsyl anr anl)))))
		(theorem F bwd_pagesSet ((B P Q class)) "P = Q -> (w32_memPages B P <-> w32_memPages B Q)" (proof (by congr)))
		(theorem F pub bwd_pagesMore ((B P Q class) (bound p set))
			(s #"(bytes_seq B (w32_len B) /\ w32_memPages B P) /\ (pNat Q /\ ~ paLT u10000 (pAdd P Q)) -> E. p w32_memPages (w32_cat B (seq_rep mz (pMul Q u10000))) p")
			(lets ((nP (pth 'anl 'anr 'anl 'anr 'anl)) (nQ (pth 'anr 'anl)) (sum `(sylc pAddNat ,nP ,nQ)) (len (pth 'anl 'anr 'anr)))
				(named `(!! bwd_putD p (Lsyl ws_natSet ,sum) (mpbird (Lsyl bwd_pagesSet anr) ,(old `(Lmpd
					(Lsyl ws_lenOf (Lsyl bwd_octetsVec (Lsyl bwd_grownSeq (iand ,(pth 'anl 'anl) (sylc pMulNat ,nQ (La1i ,(lia-nat 65536)))))))
					(Lsyl bwd_pagesBy (iand ,(mp* 'w32ex_bits32 sum `(Lsyl bwd_pagesBits (iand ,sum ,(pth 'anr 'anr))))
						(Lsyl bwd_pagesSum (iand (iand ,nP ,nQ) ,len)))))))))))

		# -- The module at the memory.grow

		(define line "(bwd_line (sx_Cons sx_wExtend (sx_Cons (sx_wSet X) sx_Nil)))")
		(define labels "(seq_cons (w32_label (w32_sig mz mz) mz (bwd_code (bw_address X (bw_body J))) mz) r)")
		(define store "(w32_store k (bwd_table F) mz)")
		(define (operand x) (s "(seq_cons (w32_val u20 " x ") mz)"))
		(define half '(La1i (orl mEqId)))
		(define nil '(La1i bwd_vecNil))
		(define stands (s "(bwd_on a w32_memoryGrow " line " " store " " (operand "q") " l " labels #" w32_afterRequest /\ bwd_machine (bwd_module M F) k (bwd_table F) mz) /\ "
			"(w32_vec " (operand "q") #" /\ (w32_numAt " (operand "q") #" mz u20 q /\ seq_drop " (operand "q") " u1 = mz))"))
		(theorem F bwd_growStands ((M P F X J class) (a m k l r q set) (bound x set))
			(s #"((bwd_ofImage M P F /\ (bwd_mem k m /\ yb_bits u20 q)) /\ ((sx_isNat X /\ sx_isBTerm J) /\ bwd_labels r)) /\ a = bwd_growing F k (bw_body J) l r X q -> " stands)
			(lets ((small (pth 'anl 'anl 'anl 'bwd_imageSmall)) (q (pth 'anl 'anl 'anr 'anr)) (nX (pth 'anl 'anr 'anl 'anl)) (octets `(Lsyl bwd_memOctets ,(pth 'anl 'anl 'anr 'anl)))
					(k-ty `(Lsyl bw_bodyTy ,(pth 'anl 'anr 'anl 'anr))) (push `(Lsyl bwd_pushVec (iand ,nil (iand ,half ,q))))
					(label-set `(Lsyl bwd_labelSet (Lsyl ws_seqSet (Lsyl bwd_codeVec (sylc bw_addressTy ,nX ,k-ty))))) (line-vec `(mpbid (Lsyl bwd_vecEq (Lsyl bwd_backIs ,nX)) (Lsyl bwd_codeVec (Lsyl bwd_backTy ,nX)))))
				`(iand (iand
						(iand (mEqTrd anr (Lsyl bwd_runAt (iand ,same (opsSym (Lsyl (!! bwv_oneOf x) (Lsyl bwd_valSet ,q))))))
							(iand
								(iand (iand (La1i ,(pS (set-of 'u1) (set-of '(ms u2)) Z)) ,line-vec) (iand (Lsyl bwd_storeSet (iand (La1i ,V) (iand (Lsyl bwd_smallTable ,small) (La1i ,Z)))) (Lsyl ws_seqSet ,push)))
								(iand (iand (La1i ,V) (Lsyl ws_seqSet (Lsyl bwv_consVec (iand ,label-set (Lsyl bwd_labelsAre ,(pth 'anl 'anr 'anr)))))) (La1i ,(pS (set-of 'u2) Z)))))
						(Lsyl bwd_moduleMachine (iand ,small ,octets)))
					(iand ,push (iand (Lsyl bwd_numTop (iand ,nil (iand ,half ,q))) (La1i (ax_mp bwd_vecNil w32ex_dropCons)))))))

		# -- What the bottom does then

		(define step-goal (λ (e) (s "E. d (pr b (pr " e #" d) e. bwd_bottom P /\ abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F) z d)")))
		(define ctx (s #"((bwd_wordLet M P F X O J h g l r /\ bwd_bodyOk M P F J) /\ (b = yb_state m g (yb_let (natv X) (sxd_op O) (sxd_term J)) /\ "
			#"(sxd_op O = linux_amd64_mmap n /\ yb_at g n (yb_bv u40) c))) /\ ((bwd_mem k m /\ (yb_bits u20 q /\ ~ paLT (pMul q u10000) c)) /\ pNat c)"))
		(define mem (pth 'anl 'anr 'anl 'anl))
		(define nQ (pth 'anl 'anr 'anl 'anr 'anl 'anr 'anl))
		(define enough (pth 'anl 'anr 'anl 'anr 'anr))
		(define nC (pth 'anl 'anr 'anr))
		(theorem F bwd_failsEnds ((M P F X O J class) (a b m g k l r h n c q f z set) (bound d set))
			(s "(" ctx #") /\ ((yb_bits u20 f /\ ms f = u100000000) /\ z = bwd_said F k J l X f r) -> " (step-goal "mz"))
			(let ((none (- (expt 2 64) 12)) (v-is '(mEqTr bwd_twelveMore (Teqcom bwd_wholeNum))))
				`(Lsyl (!! bwd_growEnds d ,V) (iand ,(pth 'anl 'anl) (iand
					(iand (iand ,mem (La1i ,V)) (iand ,(pth 'anr 'anl 'anl) (La1i bwd_noneBits)))
					(iand (iand (Lsyl absurdr ,(pth 'anr 'anl 'anr)) (La1i (ax_1 ,v-is))) (iand (La1i (ax_mp (iani ,(lia-nat none) ,v-is) bwd_mmapNone)) ,(pth 'anr 'anr))))))))
		(theorem F bwd_shiftBy ((P A B class)) "A = B -> pMul P A = pMul P B" (proof (by congr)))
		(theorem F bwd_remLeft ((A B M S class)) "A = B -> (paRem A M S <-> paRem B M S)" (proof (by congr)))
		(define zeros "(w32_cat k (seq_rep mz (pMul q u10000)))")
		(theorem F bwd_growsEnds ((M P F X O J class) (a b m g k l r h n c q p z set) (bound d j o y set))
			(s "(" ctx #") /\ ((w32_memPages k p /\ ~ paLT u10000 (pAdd p q)) /\ z = bwd_said F " zeros " J l X p r) -> " (step-goal "mz"))
			(lets ((pages (pth 'anr 'anl 'anl)) (low (pth 'anr 'anl 'anr)) (p-bits (pth pages 'anl)) (nP (pth p-bits 'anr 'anl)) (len (pth pages 'anr)) (octets `(Lsyl bwd_memOctets ,mem))
					(nL `(Lsyl seq_nat (Lsyl bwd_octetsVec ,octets))) (nN `(sylc pMulNat ,nQ (La1i ,(lia-nat 65536)))) (sums `(iand (iand ,nP ,nQ) ,len))
					(fits `(Lsyl bwd_pagesFit (iand ,sums ,low))) (high `(Lsyl bwd_memHigh ,mem))
					(in-word `(mpbird (La1i (ordLtCongR bwd_pow64)) (Lsyl bwd_lenLow64 (iand ,nL ,high))))
					(is-address `(mEqTrd (La1i (ax_mp bwd_pow16 bwd_shiftBy)) (opsSym ,len))))
				`(Lsyl (!! bwd_growEnds d ,V) (iand ,(pth 'anl 'anl) (iand
					(iand
						(iand (Lsyl (!! bwd_memGrow y) (iand (iand (iand ,mem (iand ,nN ,nC)) (iand ,enough ,fits)) (Lsyl (!! bwd_pagesMore y) (iand (iand ,octets ,pages) (iand ,nQ ,low)))))
							,(mp* `(!! abp_writeSet j o ,V) nL '(La1i (!! obl_repFin j o))))
						(iand ,p-bits (iand (La1i (iani (iani ,(lia-nat 64) ,(hi-lt 0 64)) (ordIrrefl ,(lia-nat 64)))) (iand ,nL ,in-word))))
					(iand
						(iand (a1d (mpbird (Lsyl bwd_remLeft ,is-address) ,(mp* 'word_remSmall '(La1i word_powNat) nL in-word)))
							(exp (sylc absurd (Lsyl ordIrrefl ,(old nP)) (Lsyl bwd_pageNotLast (iand ,(old `(iand (iand ,nP ,nQ) ,low)) anr)))))
						(iand (Lsyl bwd_mmapHere (iand (iand ,mem ,nC) (Lsyl bwd_mapFits (iand (iand (iand ,nL ,nN) ,nC) (iand ,enough ,fits))))) ,(pth 'anr 'anr))))))))
		(define (run-of c w) (s "w32_run (w32_store " c " (bwd_table F) mz) " line " " w " l " labels " w32_afterRequest"))
		(theorem F bwd_saidAt ((F X J B C V W class) (l r set)) (s #"C = B /\ W = V -> " (run-of "C" "W") " = " (run-of "B" "V")) (proof (by congr)))
		(theorem F bwd_growBottom ((M P F X O J C W class) (a b m g k l r h n c q z set) (bound d set))
			(s "(" ctx #") /\ (z = " (run-of "C" "W") #" /\ bwd_grew k q C W) -> " (step-goal "mz"))
			(lets ((said (λ (parts) `(mEqTrd ,(pth 'anl 'anl 'anr) (Lsyl bwd_saidAt ,parts)))))
				(named `(Lsyl ,(ex '(p1) `(Lsyl
						,(alts
							(ex '(f1) `(Lsyl (!! bwd_failsEnds d) (iand ,(pth 'anl 'anl 'anl) (iand ,(pth 'anr 'anl) ,(said (pth 'anr 'anr))))))
							`(Lsyl (!! bwd_growsEnds d j1 o1 y1) (iand ,(pth 'anl 'anl 'anl) (iand (iand ,(pth 'anl 'anr) ,(pth 'anr 'anl)) ,(said (pth 'anr 'anr))))))
						(iand (iand anl ,(pth 'anr 'anl)) ,(pth 'anr 'anr))))
					(iand (iand anl ,(pth 'anr 'anl)) ,(pth 'anr 'anr))))))

		# -- The step

		(define at-let "bwd_atLet P b m g O X J k l r")
		(define at-grow (s "(" at-let #" /\ ((sxd_op O = linux_amd64_mmap n /\ (yb_at g n (yb_bv u40) c /\ paLT c u100000000)) /\ "
			#"((yb_bits u20 q /\ ~ paLT (pMul q u10000) c) /\ a = bwd_growing F k (bw_body J) l r X q)))"))
		(define let-fits #"(sx_isList sxt_Bind h /\ (bw_fits (sx_bLet X O J) (list_len P) h = sx_True /\ bwd_widths h g))")
		(define ours #"(bwd_ofImage M P F /\ bwd_bodiesOk M P F)")
		(theorem F bwd_okBodyC ((M P F J class) (j set)) #"j = J -> ((sx_isBTerm j -> bwd_bodyOk M P F j) <-> (sx_isBTerm J -> bwd_bodyOk M P F J))" (proof (by congr)))
		(theorem F bwd_bodiesAt ((M P F J class) (bound j set)) "bwd_bodiesOk M P F -> sx_isBTerm J -> bwd_bodyOk M P F J"
			(named '(exp (Lmpd anr (sylc (!! bwv_spec j bwd_okBodyC) (Lsyl sx_indSet anr) anl)))))
		(theorem F bwd_growCtx ((M P F X O J class) (a b m g k l r h n c q set)) (s "(" ours #" /\ " at-grow #") /\ " let-fits " -> " ctx)
			(lets ((at-let (pth 'anl 'anr 'anl)) (let-ty (pth at-let 'anl 'anr 'anl)) (types `(Lsyl bwd_letTyped ,let-ty)) (world (pth at-let 'anr 'anl)) (op (pth 'anl 'anr 'anr 'anl))
					(is-b (tr (pth at-let 'anl 'anl) `(Lsyl abj_restCg (sxn_syl3 sxd_termLet ,(pth types 'anl) ,(pth types 'anr 'anl) ,(pth types 'anr 'anr)))))
					(num `(Lsyl bwd_localAt (iand (iand ,(pth world 'anr) (iand (La1i ,V) (iand (La1i ,(pS Z '(xSetN bwd_nat40))) (La1i ,V)))) ,(pth op 'anr 'anl)))))
				(named `(iand
					(iand (iand (Lsyl bwd_wordLetOf (iand (iand ,(pth 'anl 'anl 'anl) (orld ,(pth op 'anl))) (iand (iand ,let-ty anr) (iand ,(pth world 'anr) (iand ,(pth at-let 'anr 'anr) (La1i ,V))))))
							(sylc bwd_bodiesAt ,(pth 'anl 'anl 'anr) ,(pth types 'anr 'anr)))
						(iand ,is-b (iand ,(pth op 'anl) ,(pth op 'anr 'anl))))
					(iand (iand ,(pth world 'anl) ,(pth 'anl 'anr 'anr 'anr 'anl)) ,(pth num 'anl 'anr 'anr 'anl))))))
		(theorem F bwd_memPages ((B M class) (bound p set)) "bwd_mem B M -> E. p w32_memPages B p" (named '(Lsyl anl anr)))
		(theorem F bwd_eventC ((P M F class) (b e z set) (bound d set)) (s "e = mz -> (" (step-goal "e") " <-> " (step-goal "mz") ")") (proof (by congr)))
		(theorem F bwd_growStep ((M P F X O J class) (a b m g k l r n c q set) (bound h e z d C1 W1 set)) (s ours #" /\ " at-grow " -> bwd_stepOk M P F a b")
			(lets ((fits (pth 'anr 'anl 'anl 'anr)) (full `(iand anl anr)) (g (up 1)) (grow (pth 'anl 'anr)) (at-let (pth grow 'anl)) (types (pth at-let 'anl 'anr 'anl 'bwd_letTyped))
					(stands `(Lsyl (!! bwd_growStands x1) (iand (iand (iand ,(pth 'anl 'anl 'anl) (iand ,(pth at-let 'anr 'anl 'anl) ,(pth grow 'anr 'anr 'anl 'anl)))
						(iand (iand ,(pth types 'anl) ,(pth types 'anr 'anr)) ,(pth at-let 'anr 'anr))) ,(pth grow 'anr 'anr 'anr))))
					(on (pth stands 'anl 'anl)) (last '(La1i (iani bwd_lastBits bwd_lastMore))))
				(named `(Lmpd ,(pth fits 'anr) (!! opsElim h (exp (iand
					(Lsyl (bwd_notStuck ,Z) (iand
						(Lsyl bwd_runSet (iand (iand (iand ,(on-store on) ,(on-code on)) (iand (Lsyl ws_seqSet (Lsyl bwd_pushVec (iand ,nil (iand ,half (La1i bwd_lastBits))))) ,(on-locals on))) (iand ,(on-labels on) ,(on-calls on))))
						(Lsyl (!! bwd_growSays p1) (iand (iand ,(pth stands 'anl) (iand ,(pth stands 'anr) (Lsyl (!! bwd_memPages p1) ,(pth at-let 'anr 'anl 'anl)))) ,last))))
					(!! iald e (!! iald z (exp (orld (orrd (Lmpd (Lsyl (!! bwd_growSteps C1 W1) (iand ,(old stands) (Lsyl bwd_stepsE anr)))
						(impd (exp ,(elims '(C1 W1) `(exp (mpbird (Lsyl (!! bwd_eventC d) anlr)
							(Lsyl (!! bwd_growBottom d) (iand (Lsyl bwd_growCtx ,(up 3)) (iand ,(pth 'anr 'anr) ,(pth 'anr 'anl))))))))))))))))))))))
		(theorem F pub bwd_fromGrow ((M P F class) (a b set)) #"bwd_ofImage M P F /\ bwd_bodiesOk M P F -> bwd_atGrow P F a b -> bwd_stepOk M P F a b"
			(named `(exp (Lsyl ,(ex '(m g o x j k l r n c q) '(!! bwd_growStep h e z d C1 W1)) Lid))))
	))
