# The steps of a state that waits for the host, and those of the call of proc_exit
(define-library (backend wasm proof replies)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (backend object proof tac) up at pth pS ne dis named)
		(only (model wasm wasm32 example hi_program) hi-name hi-exitName)
		(only (model wasm wasm32 example body) w32ex-nset)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof boots) F) backend/wasm/proof/boots:)
		(prefix (only (backend wasm proof nums) F) backend/wasm/proof/nums:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/replies"))
		(import-unit F backend/wasm/proof/boots:F)
		(import-unit F backend/wasm/proof/nums:F)
		(define N1 (set-of 'u1))
		(define N2 (set-of 'u2))
		(define N3 (set-of '(Tb1 u1)))

		# -- The host's answer, and what it does with the state

		(def F local bwd_acts((M H I P W A O K D G R E T class) (dummy c x z set)) wff
			(string-append #"E. c E. x ((bytes_seq c (w32_len K) /\ w32_hostReply H (w32_hostInput I (w32_sig P W) A K O) c E x) /\ ("
				#"(w32_hostIO E /\ (E. z (x = w32_hostContinue z /\ T = w32_pending I (w32_sig P W) A z (w32_store c D G) R) \/ "
				#"E. z (x = w32_hostReturn z /\ w32_typed z W /\ w32_resume M (w32_store c D G) R z T))) \/ "
				#"E. z (x = w32_hostExit z /\ yb_bits u40 z /\ E = linux_amd64_exitEvent z /\ T = mz) \/ "
				#"(x = w32_hostTrap /\ w32_trap E T) \/ (x = w32_hostAbort /\ E = mz /\ T = mz)))"))
		(theorem F bwd_actsC ((M H I P W A O K D G R E T J Q V B U L C X Y class))
			#"((I = J /\ (P = Q /\ W = V)) /\ (A = B /\ O = U)) /\ ((K = L /\ (D = C /\ G = X)) /\ R = Y) -> (bwd_acts M H I P W A O K D G R E T <-> bwd_acts M H J Q V B U L C X Y E T)"
			(proof (by congr)))
		(define waits "(w32_pending I (w32_sig P W) A O (w32_store K D G) R)")
		(define waits-set "(w32_pending i (w32_sig p w) a o (w32_store k d g) r)")
		(theorem F bwd_hostActs ((M H S E T I P W A O K D G R class)
				(hi "xSet I") (hp "xSet P") (hw "xSet W") (ha "xSet A") (ho "xSet O") (hk "xSet K") (hd "xSet D") (hg "xSet G") (hr "xSet R"))
			(string-append "S = " waits " -> w32_hostStep M H S E T -> bwd_acts M H I P W A O K D G R E T")
			(lets ((parts (parts-eq `(mEqTrd (opsSym ,(item 'anr 0 5)) anl) (list N1 V '(xSetP xSetS xSetS) V V '(xSetP xSetS (xSetP xSetS xSetS)) V)
						(list N1 'hi '(xSetP hp hw) 'ha 'ho '(xSetP hk (xSetP hd hg)) 'hr)))
					(sig (parts-eq (nth parts 2) (list V V) '(hp hw))) (store (parts-eq (nth parts 5) (list V V V) '(hk hd hg))))
				(named `(exp ,(ex '(i1 p1 w1 a1 o1 b1 d1 g1 r1 c1 x1) `(mpbid
					(Lsyl bwd_actsC (iand (iand (iand ,(nth parts 1) (iand ,(nth sig 0) ,(nth sig 1))) (iand ,(nth parts 3) ,(nth parts 4)))
						(iand (iand ,(nth store 0) (iand ,(nth store 1) ,(nth store 2))) ,(nth parts 6))))
					(Lsyl (!! iex c1) (Lsyl (!! iex x1) (iand (iand ,(item 'anr 2 5) ,(item 'anr 3 5)) ,(item 'anr 4 5))))))))))
		(theorem F bwd_actsStepS ((M H S E T class) (bound i p w a o k d g r set))
			(string-append "(S = " waits-set #" /\ bytes_seq k (w32_len k)) /\ bwd_acts M H i p w a o k d g r E T -> w32_hostStep M H S E T")
			(named (ex '(c1 x1) (foldr (λ (x p) `(Lsyl (!! iex ,x) ,p))
				`(iand (iand (iand (iand ,(pth 'anl 'anl) ,(pth 'anl 'anr)) ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anl 'anr)) ,rest) '(i p w a o k d g r c1 x1)))))
		(theorem F bwd_pendingC ((I P W A O K D G R J Q V B U L C X Y class))
			#"((I = J /\ (P = Q /\ W = V)) /\ (A = B /\ O = U)) /\ ((K = L /\ (D = C /\ G = X)) /\ R = Y) -> w32_pending I (w32_sig P W) A O (w32_store K D G) R = w32_pending J (w32_sig Q V) B U (w32_store L C X) Y"
			(proof (by congr)))
		(theorem F bwd_octetsC ((A B N K class)) #"A = B /\ N = K -> (bytes_seq A (w32_len N) <-> bytes_seq B (w32_len K))" (proof (by congr)))
		(theorem F bwd_actsStep ((M H S E T I P W A O K D G R class)
				(hi "xSet I") (hp "xSet P") (hw "xSet W") (ha "xSet A") (ho "xSet O") (hk "xSet K") (hd "xSet D") (hg "xSet G") (hr "xSet R"))
			(string-append "(S = " waits #" /\ bytes_seq K (w32_len K)) /\ bwd_acts M H I P W A O K D G R E T -> w32_hostStep M H S E T")
			(lets ((back (λ (i) `(opsSym ,(at 9 i))))
					(all `(iand (iand (iand ,(back 1) (iand ,(back 2) ,(back 3))) (iand ,(back 4) ,(back 5))) (iand (iand ,(back 6) (iand ,(back 7) ,(back 8))) ,(back 9)))))
				(foldr (λ (x p) `(!! opsUse ,(car x) (La1i ,(cadr x)) ,p))
					`(Lsyl (!! bwd_actsStepS i p w a o k d g r) (iand
						(iand (mEqTrd ,(pth (up 9) 'anl 'anl) (Lsyl bwd_pendingC ,all)) (mpbid (Lsyl bwd_octetsC (iand ,(back 6) ,(back 6))) ,(pth (up 9) 'anl 'anr)))
						(mpbid (Lsyl bwd_actsC ,all) (Lsyl anr ,(up 9)))))
					'((i hi) (p hp) (w hw) (a ha) (o ho) (k hk) (d hd) (g hg) (r hr)))))

		# -- A waiting state has only the steps of the host

		(theorem F bwd_waitsKind ((S I Y A O G R class) (hx "xSet (pr I (pr Y (pr A (pr O (pr G R)))))")) "S = w32_pending I Y A O G R -> bwd_fam u1 S"
			`(!! xPut y hx (mEqTrd anl (sylc xPairEq ,same (opsSym anr)))))
		(theorem F bwd_bootKindOf ((S B class) (q set) (hb "xSet B")) "S = w32_boot q B -> bwd_fam u2 S"
			`(!! xPut y (xSetP ,V hb) (mEqTrd anl (sylc xPairEq ,same (opsSym anr)))))
		(theorem F bwd_kindBoot ((M S E T class)) "w32_bootStep M S E T -> bwd_fam u2 S"
			(named (alone (ex '(e1 g1) (alts `(Lsyl (bwd_bootKindOf ,Z) ,(item 'anr 0 4))
				(ex '(l1 d1) `(Lsyl (bwd_bootKindOf ,(pS Z V V V)) ,first)) (ex '(d1) `(Lsyl (bwd_bootKindOf ,(pS N1 V V)) ,first)))))))
		(theorem F bwd_stepWaits ((M H S E T class)) "bwd_fam u1 S -> w32_step M H S E T -> w32_hostStep M H S E T"
			(let ((other (λ (n set kind) `(sylc (bwd_famNe ,N1 ,set ,(ne 1 n)) anl (Lsyl ,kind anr)))))
				`(exp ,(into rest (alts
					(other 0 Z 'bwd_kindNumeric) (other 0 Z 'bwd_kindMemory) (other 0 Z 'bwd_kindVariable) (other 0 Z 'bwd_kindControl) (other 0 Z 'bwd_kindCall)
					(other 0 Z 'bwd_kindReturn) 'anr (other 2 N2 'bwd_kindBoot) (other 3 N3 'bwd_kindDone))))))
		(theorem F bwd_famNot ((S class) (bound y set)) "bwd_fam u1 S -> ~ S = mz"
			(named (alone (ex '(y1) `(mpbird (Lsyl (noteqd bwd_eqNe) anr) (La1i (xPairNe ,N1)))))))
		(theorem F bwd_stepWaitsI ((M H S E T class)) #"bwd_fam u1 S /\ w32_hostStep M H S E T -> w32_step M H S E T"
			(named `(iand (Lsyl bwd_famNot anl) ,(dis 6 9 'anr))))

		# -- The answers of WASIp1

		(theorem F bwd_replyC ((I J B C E L X Y class)) #"I = J /\ (B = C /\ (E = L /\ X = Y)) -> (wp1_reply I B E X <-> wp1_reply J C L Y)" (proof (by congr)))
		(theorem F bwd_replyI ((I C E X class) (hi "xSet I") (hc "xSet C") (he "xSet E") (hx "xSet X")) "wp1_reply I C E X -> w32_hostReply wp1_host I C E X"
			`(Lsyl (!! xRelI i r hi (xSetP hc (xSetP he hx))) (!! xPut i hi (!! xPut r (xSetP hc (xSetP he hx)) (iand (iand anlr anr)
				(!! xPut t hc (!! xPut e he (!! xPut x hx (iand (mEqTrd ,(at 5 2) (opsSym ,(tuple-eq (at 5 3) (at 5 4) (at 5 5))))
					(mpbird (Lsyl bwd_replyC ,(eqs (at 5 1) (at 5 3) (at 5 4) (at 5 5))) ,(up 5)))))))))))
		(theorem F bwd_replyE ((i c e x set) (bound j r t f z set)) "w32_hostReply wp1_host i c e x -> wp1_reply i c e x"
			(let ((parts (parts-eq `(mEqTrd (opsSym ,first) ,(pth 'anl 'anr)) (list V V V) (list V V V))))
				(named `(Lsyl ,(ex '(j r) `(Lsyl ,(ex '(t f z) `(mpbid (Lsyl bwd_replyC ,(eqs (pth 'anl 'anl) (nth parts 0) (nth parts 1) (nth parts 2))) ,rest)) anr))
					(iand (La1i tru) (!! xRelE j r ,V ,(pS V V V)))))))

		# -- The call of proc_exit with a status that a host takes

		(define few "(Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 u1))))))")
		(define status "(bytes_one (w32_val u20 w))")
		(define input (string-append "(w32_hostInput (w32_importId u2 wp1_module wp1_exit) (w32_sig (bytes_one u20) mz) " status " k mz)"))
		(define size (w32ex-nset 32))
		(define size-set `(xOneSet ,size))
		(define status-set `(xOneSet (xSetP ,size ,V)))
		(define id-set (λ (n) (pS n hi-name hi-exitName)))
		(theorem F bwd_octetC ((A B class) (I X set)) "A = B -> (bytes_at A I X <-> bytes_at B I X)" (proof (by congr)))
		(theorem F bwd_oneSame ((X Y class) (bound i x set) (hx "xSet X")) "bytes_one X = bytes_one Y -> X = Y"
			`(!! opsUse i (La1i ,Z) (!! opsUse x (La1i hx) (mEqTrd (opsSym anr)
				(Lsyl anr (Lsyl (bi1i bytes_oneAt) (mpbid (Lsyl bwd_octetC ,(up 2)) (Lsyl (bi2i bytes_oneAt) (iand anlr anr)))))))))
		(theorem F bwd_statusOne ((w c set) (bound i x set)) (string-append status " = bytes_one (w32_val u20 c) -> w = c")
			`(Lsyl anr (xInjD ,size ,V ,size ,V (!! bwd_oneSame i x (xSetP ,size ,V)))))
		(theorem F bwd_noResults ((P Q class) (R wff) (hp "xSet P") (hq "xSet Q")) "w32_sig P mz = w32_sig Q (bytes_one u20) -> R"
			`(Lsyl (absurd (ax_mp ,size ws_consNe)) (mEqTrd (La1i (w32ex_consOne ,size)) (opsSym (Lsyl anr (xInjD hp ,Z hq ,size-set Lid))))))
		(theorem F bwd_exitReply ((i c e x w k set))
			(string-append "(i = " input #" /\ paLT w " few #") /\ wp1_reply i c e x -> (c = k /\ e = linux_amd64_exitEvent w) /\ x = w32_hostExit w")
			(lets ((same-input (λ (p id sig token) (parts-eq `(mEqTrd (opsSym ,(pth 'anl 'anl)) ,p)
						(list (id-set N2) (pS size-set Z) status-set V Z) (list id sig V V token))))
					(own (λ (p) (same-input p (id-set V) (pS size-set Z) Z)))
					(io (λ (p) (same-input p (pS V hi-name V) (pS '(ws_seqSet hi_paramSeq) size-set) V))))
				(named (ex '(j1 a1 b1) (into rest
					(alts
						`(Lsyl ,(ex '(c1) `(Lsyl
								,(alts
									`(iand (iand (mEqTrd ,(pth 'anr 'anl 'anl) ,(pth 'anl 'anl 'anr)) (mEqTrd ,(pth 'anr 'anl 'anr) (opsSym (Lsyl xEq2 ,(pth 'anl 'anr)))))
										(mEqTrd ,(pth 'anr 'anr) (opsSym (Lsyl xEq2 ,(pth 'anl 'anr)))))
									`(sylc absurd ,first (mpbid (Lsyl word_ltCongL ,(pth 'anl 'anr)) ,(pth 'anl 'anl 'anl))))
								(iand (iand (iand ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anr)) (Lsyl bwd_statusOne (mEqTrd ,(pth 'anl 'anl 'anr) ,(pth 'anr 'anl 'anl)))) ,rest)))
							(iand (iand (iand ,(pth 'anl 'anr) ,(nth (own first) 2)) (opsSym ,(nth (own first) 3))) ,rest))
						(ex '(n1 d1 o1 f1 p1 k1 s1)`(Lsyl (bwd_noResults ,size-set (ws_seqSet hi_paramSeq)) ,(nth (io (item 'anr 0 4)) 1)))))))))
		(theorem F bwd_inputC ((H I J B E X class)) "I = J -> (w32_hostReply H I B E X <-> w32_hostReply H J B E X)" (proof (by congr)))
		(define input-set (pS (id-set N2) (pS size-set Z) status-set V Z))
		(theorem F bwd_exitReplied ((c e x w k set) (bound i set))
			(string-append "paLT w " few #" /\ w32_hostReply wp1_host " input #" c e x -> (c = k /\ e = linux_amd64_exitEvent w) /\ x = w32_hostExit w")
			(named `(!! opsUse i (La1i ,input-set) (Lsyl bwd_exitReply (iand (iand anr ,(pth 'anl 'anl)) (Lsyl bwd_replyE (mpbird (Lsyl bwd_inputC anr) ,(pth 'anl 'anr))))))))
		(define (acts e t) (string-append "bwd_acts M wp1_host (w32_importId u2 wp1_module wp1_exit) (bytes_one u20) mz " status " mz k d mz r " e " " t))
		(theorem F bwd_exitActs ((M class) (k d r w e t set)) (string-append "paLT w " few " -> " (acts "e" "t") #" -> e = linux_amd64_exitEvent w /\ t = mz")
			(let ((other (λ (t p) `(xTag ,N2 ,(set-of t) ,(tag-ne 'u2 t) ,(pth 'anl 'anr) ,p))))
				(named `(exp ,(ex '(c1 x1) `(Lsyl
					,(alts
						(into rest (alts (ex '(z1) (other 'mz first)) (ex '(z1) (other 'u1 (item 'anr 0 3)))))
						(ex '(z1) `(iand ,(pth 'anl 'anl 'anr) ,rest))
						(other '(ms u2) first)
						(other 'u4 (item 'anr 0 3)))
					(iand (Lsyl bwd_exitReplied (iand anl ,(pth 'anr 'anl 'anr))) ,rest)))))))
		(define at-exit (string-append "S = w32_pending (w32_importId u2 wp1_module wp1_exit) (w32_sig (bytes_one u20) mz) " status " mz (w32_store k d mz) r"))
		(define with-parts (λ (thm) `(,thm ,(id-set N2) ,size-set ,Z ,status-set ,Z ,V ,V ,Z ,V)))
		(define is-waiting `(Lsyl (bwd_waitsKind ,(pS (id-set N2) (pS size-set Z) status-set Z (pS V V Z) V)) anl))
		(theorem F pub bwd_exitSteps ((M S class) (k d r w e t set))
			(string-append at-exit #" /\ paLT w " few #" -> w32_step M wp1_host S e t -> e = linux_amd64_exitEvent w /\ t = mz")
			`(exp (sylc bwd_exitActs ,(pth 'anl 'anr) (sylc ,(with-parts 'bwd_hostActs) ,(pth 'anl 'anl) (sylc bwd_stepWaits (Lsyl ,is-waiting anl) anr)))))
		(theorem F bwd_statusC ((X Y class)) "X = Y -> bytes_one (w32_val u20 X) = bytes_one (w32_val u20 Y)" (proof (by congr)))
		(theorem F bwd_bitsC ((N X Y class)) "X = Y -> (yb_bits N X <-> yb_bits N Y)" (proof (by congr)))
		(theorem F bwd_exitAnswer((k w set)) (string-append #"bytes_seq k (w32_len k) /\ yb_bits u20 w -> wp1_reply " input " k (linux_amd64_exitEvent w) (w32_hostExit w)")
			(let ((octets `(mpbird (Lsyl bwd_octetsC (iand ,same ,(at 3 3))) (Lsyl anl ,(up 3)))))
				(named `(!! xPut j1 ,N2 (!! xPut a1 ,status-set (!! xPut b1 ,V (iand
					(iand (iand (mpbird (Lsyl bNatCong ,(at 3 1)) (La1i ,(lia-nat 2))) (mpbird (Lsyl bwd_octetsC (iand ,(at 3 3) ,(at 3 3))) (Lsyl anl ,(up 3)))) ,octets)
					(orld (iand (opsSym ,(tuple-eq (tuple-eq (at 3 1) same same) same (at 3 2) (at 3 3) same))
						(!! xPut c1 ,V (iand (iand (mEqTrd ,(at 4 2) (Lsyl bwd_statusC (opsSym anr))) (mpbird (Lsyl bwd_bitsC anr) (Lsyl anr ,(up 4))))
							(orld (iand (iand (opsSym ,(at 4 3)) (opsSym (Lsyl xEq2 anr))) (opsSym (Lsyl xEq2 anr)))))))))))))))
		(theorem F bwd_answerC ((H I B E X C Y class)) #"B = C /\ X = Y -> (w32_hostReply H I B E X <-> w32_hostReply H I C E Y)" (proof (by congr)))
		(theorem F bwd_exitActsI ((M class) (k d r w set)) (string-append #"bytes_seq k (w32_len k) /\ yb_bits u20 w -> " (acts "(linux_amd64_exitEvent w)" "mz"))
			(named `(!! xPut c1 ,V (!! xPut x1 ,(pS N2 V) (iand
				(iand (mpbird (Lsyl bwd_octetsC (iand ,(at 2 1) ,same)) (Lsyl anl ,(up 2)))
					(mpbird (Lsyl bwd_answerC (iand ,(at 2 1) ,(at 2 2))) (Lsyl (Lsyl (bwd_replyI ,input-set ,V ,(pS (w32ex-nset 60) V) ,(pS N2 V)) bwd_exitAnswer) ,(up 2))))
				,(dis 1 4 `(!! xPut z1 ,V (iand (iand (iand (mEqTrd ,(at 3 2) (opsSym (Lsyl xEq2 anr))) (mpbird (Lsyl bwd_bitsC anr) (Lsyl (Lsyl bwd_bitsWide anr) ,(up 3))))
					(opsSym (Lsyl xEq2 anr))) ,same))))))))
		(theorem F pub bwd_exitStep ((M S class) (k d r w set))
			(string-append at-exit #" /\ (bytes_seq k (w32_len k) /\ yb_bits u20 w) -> w32_step M wp1_host S (linux_amd64_exitEvent w) mz")
			`(Lsyl bwd_stepWaitsI (iand ,is-waiting (Lsyl ,(with-parts 'bwd_actsStep) (iand (iand anl ,(pth 'anr 'anl)) (Lsyl bwd_exitActsI anr))))))
	))
