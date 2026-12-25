# The steps of the module that waits for the host behind its fd_read or fd_write
(define-library (backend wasm proof waits)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (backend object proof tac) up at pth pS ne dis named)
		(only (bootstrap sx lib context) tr sym)
		(only (model wasm wasm32 example hi_program) hi-name hi-exitName hi-writeName hi-unary hi-bits)
		(only (model wasm wasm32 example vec) w32ex-vecSeq)
		(only (model wasm wasm32 example body) w32ex-nset)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof fours) F) backend/wasm/proof/fours:)
		(prefix (only (backend wasm proof replies) F) backend/wasm/proof/replies:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/waits"))
		(import-unit F backend/wasm/proof/fours:F)
		(import-unit F backend/wasm/proof/replies:F)
		(define (s . xs) (string-concatenate xs))
		(define N1 (set-of 'u1))
		(define N2 (set-of 'u2))
		(define N4 (set-of 'u4))
		(define size (w32ex-nset 32))
		(define size-set `(xOneSet ,size))
		(define val-set `(xSetP ,size ,V))

		(def F bwd_waits ((J Z Q O K G V L R class)) class
			"w32_pending (w32_importId J wp1_module Q) wp1_ioSig (bwd_fourArgs Z) O (w32_store K G mz) (w32_toCaller V mz L R w32_afterRequest)")
		(def F bwd_back ((K G V Y L R class)) class "w32_run (w32_store K G mz) V (seq_cons (w32_val u20 Y) mz) L R w32_afterRequest")

		# -- The names and the arguments tell the call

		(theorem F bwd_namesNe () "~ wp1_read = wp1_write"
			(let ((len (λ (xs) `(mpbi (seq_lenCong ,(hi-unary (length xs))) ,(w32ex-vecSeq (map w32ex-nset xs))))))
				`(mt (Lsyl (ax_mp ,(len '(102 100 95 114 101 97 100)) seq_lengthUnique) (mpbird seq_ofCong (La1i ,(len '(102 100 95 119 114 105 116 101))))) ,(ne 7 8))))
		(theorem F bwd_oneWay ((q j n d set)) #"(wp1_direction q j /\ wp1_direction n d) /\ q = n -> j = d"
			(let ((no (λ (p) `(sylc absurd (La1i bwd_namesNe) ,p))))
				`(Lmpd ,(pth 'anl 'anl) (eord
					(exp (Lmpd ,(pth 'anl 'anl 'anr) (eord
						(exp ,(tr (pth 'anl 'anr 'anr) (sym (pth 'anr 'anr))))
						(exp ,(no (tr (sym (pth 'anl 'anr 'anl)) (tr (pth 'anl 'anl 'anr) (pth 'anr 'anl))))))))
					(exp (Lmpd ,(pth 'anl 'anl 'anr) (eord
						(exp ,(no (tr (sym (pth 'anr 'anl)) (tr (sym (pth 'anl 'anl 'anr)) (pth 'anl 'anr 'anl)))))
						(exp ,(tr (pth 'anl 'anr 'anr) (sym (pth 'anr 'anr)))))))))))
		(theorem F bwd_hasInC ((S T I X class)) #"S = T -> (w32_hasAt S I X <-> w32_hasAt T I X)" (proof (by congr)))
		(theorem F bwd_dropOneC ((A B class)) "A = B -> seq_drop A u1 = seq_drop B u1" (proof (by congr)))
		(theorem F bwd_consHeadIs ((X Y A N V class) (x "xSet X") (a "seq_of A N V")) "w32_hasAt (seq_cons X A) mz Y -> Y = X"
			(named (alone (ex '(k v) (tr (sym (pth 'anr 'anl 'anr)) `(mpbid (Lsyl (seq_consHead a) ,(pth 'anr 'anl 'anl)) ,(pth 'anr 'anr)))))))
		(theorem F bwd_consInj ((X Y A B N M V W class) (x "xSet X") (y "xSet Y") (a "seq_of A N V") (b "seq_of B M W")) #"seq_cons X A = seq_cons Y B -> X = Y /\ A = B"
			`(iand (Lsyl (bwd_consHeadIs y b) (mpbid (Lsyl bwd_hasInC Lid) (La1i (w32ex_consHead x a))))
				,(tr '(La1i (Teqcom (ax_mp a w32ex_dropCons))) (tr 'bwd_dropOneC '(La1i (ax_mp b w32ex_dropCons))))))
		(define (args f p k q) (s "seq_cons (w32_val u20 " f ") (seq_cons (w32_val u20 " p ") (seq_cons (w32_val u20 " k ") (bytes_one (w32_val u20 " q "))))"))
		(theorem F bwd_argsSame ((z f p k q set) (bound i x set)) (s (args "z" "mz" "u1" "u8") " = " (args "f" "p" "k" "q") #" -> (z = f /\ mz = p) /\ (u1 = k /\ u8 = q)")
			(lets ((w (λ (n) `(xSetP ,size ,n))) (one (λ (n) `(w32ex_oneSeq ,(w n)))) (on (λ (n s) `(w32ex_consSeq ,(w n) ,s)))
					(e N1) (l3 (one (set-of 'u8))) (r3 (one V)) (l2 (on e l3)) (r2 (on V r3)) (l1 (on Z l2)) (r1 (on V r2))
					(inj (λ (x y a b p) `(Lsyl (bwd_consInj ,(w x) ,(w y) ,a ,b) ,p)))
					(p0 (inj V V l1 r1 'Lid)) (p1 (inj Z V l2 r2 `(Lsyl anr ,p0))) (p2 (inj e V l3 r3 `(Lsyl anr ,p1)))
					(num (λ (n p) `(Lsyl anr (xInjD ,size ,n ,size ,V ,p)))))
				`(iand (iand ,(num V `(Lsyl anl ,p0)) ,(num Z `(Lsyl anl ,p1)))
					(iand ,(num e `(Lsyl anl ,p2)) ,(num (set-of 'u8) `(Lsyl (!! bwd_oneSame i x ,(w (set-of 'u8))) (Lsyl anr ,p2)))))))

		# -- An answer to the call

		(define input "(w32_hostInput (w32_importId j wp1_module q) wp1_ioSig (bwd_fourArgs z) k o)")
		(define id-set (pS V hi-name V))
		(define sig-set (pS '(ws_seqSet hi_paramSeq) size-set))
		(define args-set '(ws_seqSet bwd_argsSeq))
		(theorem F bwd_ioC ((D F B P K Q O A G C H M N U T E X class))
			#"((D = A /\ F = G) /\ (B = C /\ P = H)) /\ ((K = M /\ Q = N) /\ O = U) -> (wp1_io D F B P K Q O T E X <-> wp1_io A G C H M N U T E X)" (proof (by congr)))
		(theorem F bwd_ioReply ((i c e x z j q k o set))
			(s "(i = " input #" /\ wp1_direction q j) /\ wp1_reply i c e x -> bytes_seq c (w32_len k) /\ wp1_io j z k mz u1 u8 o c e x")
			(lets ((g (λ (p) `(Lsyl ,(pth 'anl 'anl) anl)))
					(same-input (λ (p id sig token) (parts-eq (tr (sym (pth 'anl 'anl 'anl)) p) (list id-set sig-set args-set V V) (list id sig V V token))))
					(exits (same-input (pth 'anr 'anl) (pS V hi-name hi-exitName) (pS size-set Z) Z))
					(io (same-input (item 'anr 0 4) (pS V hi-name V) sig-set V))
					(name (nth (parts-eq (nth io 0) (list V hi-name V) (list V hi-name V)) 2))
					(way `(Lsyl bwd_oneWay (iand (iand ,(pth 'anl 'anl 'anr) ,(item 'anr 1 4)) ,name)))
					(given `(Lsyl (!! bwd_argsSame n1 n2) ,(tr (nth io 2) `(Lsyl anr ,(item 'anr 2 4))))))
				(named (ex '(j1 a1 b1) `(Lsyl
					,(alts
						`(Lsyl (bwd_noResults ,size-set (ws_seqSet hi_paramSeq)) ,(sym (nth exits 1)))
						(ex '(n1 d1 o1 f1 p1 k1 s1) `(iand
							(mpbird (Lsyl bwd_octetsC (iand ,same ,(nth io 3))) ,(pth 'anl 'anr 'anr))
							(mpbird (Lsyl bwd_ioC (iand (iand (iand ,way ,(pth given 'anl 'anl)) (iand ,(nth io 3) ,(pth given 'anl 'anr)))
								(iand (iand ,(pth given 'anr 'anl) ,(pth given 'anr 'anr)) ,(nth io 4)))) ,(item 'anr 3 4)))))
					(iand (iand anl ,first) ,rest))))))
		(theorem F bwd_ioReplied ((c e x z j q k o set) (bound i set))
			(s "wp1_direction q j /\\ w32_hostReply wp1_host " input #" c e x -> bytes_seq c (w32_len k) /\ wp1_io j z k mz u1 u8 o c e x")
			(named `(!! opsUse i (La1i ,(pS id-set sig-set args-set V V)) (Lsyl bwd_ioReply (iand (iand anr ,(pth 'anl 'anl))
				(Lsyl bwd_replyE (mpbird (Lsyl bwd_inputC anr) ,(pth 'anl 'anr))))))))

		# -- What the answer does with the state

		(define caller "(w32_toCaller v mz l r w32_afterRequest)")
		(define (waits k o) (s "(bwd_waits j z q " o " " k " g v l r)"))
		(define did (s #"(w32_hostIO e /\ (E. y (x = w32_hostContinue y /\ t = w32_pending (w32_importId j wp1_module q) (w32_sig (seq_rep u20 u4) (bytes_one u20)) (bwd_fourArgs z) y (w32_store c g mz) " caller #") \/ "
			#"E. y (x = w32_hostReturn y /\ w32_typed y (bytes_one u20) /\ w32_resume M (w32_store c g mz) " caller #" y t))) \/ "
			#"E. y (x = w32_hostExit y /\ yb_bits u40 y /\ e = linux_amd64_exitEvent y /\ t = mz) \/ (x = w32_hostTrap /\ w32_trap e t) \/ (x = w32_hostAbort /\ e = mz /\ t = mz)"))
		# the fact is that x has the tag S
		(define (other s t p) `(xTag ,(set-of s) ,(set-of t) ,(tag-ne s t) ,(pth 'anl) ,p))
		(define (kinds s go return abort)
			(let ((no (λ (t p) (other s t p))))
				(alts
					(into rest (alts (ex '(y) (if go go (no 'mz first))) (ex '(y) (if return return (no 'u1 (item 'anr 0 3))))))
					(ex '(y) (no 'u2 (item 'anr 0 4))) (no '(ms u2) first) (if abort abort (no 'u4 (item 'anr 0 3))))))
		(theorem F bwd_didAbort ((M class) (z j q c g v l r x e t set) (bound y set)) (s #"x = w32_hostAbort /\ (" did ") -> t = mz") (named (kinds 'u4 #f #f rest)))
		(theorem F bwd_didWait ((M class) (z j q c g v l r x e t set) (bound y set)) (s #"x = w32_hostContinue u2 /\ (" did ") -> t = " (waits "c" "u2"))
			(named (kinds 'mz (tr rest `(Lsyl bwd_pendingC (iand (iand (iand ,same (iand ,same ,same)) (iand ,same
				(Lsyl anr (xInjD ,Z ,V ,Z ,N2 ,(tr (sym first) 'anl))))) (iand (iand ,same (iand ,same ,same)) ,same)))) #f #f)))
		(theorem F bwd_oneBack ((y set)) "w32_cat (w32_rev (bytes_one (w32_val u20 y))) mz = seq_cons (w32_val u20 y) mz"
			`(mEqTr (ws_appEq (w32ex_revOne ,val-set) mEqId) (mEqTr (ws_appEmptyR (w32ex_oneSeq ,val-set)) (Teqcom (w32ex_consOne ,val-set)))))
		(theorem F bwd_stackC ((A B C D class)) #"A = B /\ C = D -> w32_cat (w32_rev A) C = w32_cat (w32_rev B) D" (proof (by congr)))
		(theorem F bwd_resumed ((M A T class) (y c g v l r set)) (s "A = bytes_one (w32_val u20 y) /\\ w32_resume M (w32_store c g mz) " caller " A T -> T = bwd_back c g v y l r")
			(lets ((parts (parts-eq first (list Z V Z V V (pS N2 Z)) (list Z V V V V V)))
					(not-start (λ (p) `(xTag ,Z ,N1 ,(tag-ne 'mz 'u1) ,same ,p))))
				(named (alts
					(ex '(k1 v1 l1 b1 r1) (tr rest `(Lsyl congr_w32_run ,(eqs same (sym (nth parts 1))
						(tr `(Lsyl bwd_stackC (iand anl ,(sym (nth parts 2)))) '(La1i bwd_oneBack)) (sym (nth parts 3)) (sym (nth parts 4)) (sym (nth parts 5))))))
					`(xTag ,Z ,N2 ,(tag-ne 'mz 'u2) ,same ,first)
					(into rest (alts (not-start first) (ex '(i1 a1) (not-start first))))))))
		(theorem F bwd_didBack ((M class) (z j q c g v l r x e t n set) (bound y set)) (s #"x = wp1_return n /\ (" did ") -> t = bwd_back c g v n l r")
			(named (kinds 'u1 #f `(Lsyl bwd_resumed (iand (Lsyl anr (xInjD ,N1 ,V ,N1 (xOneSet ,val-set) ,(tr (sym (item 'anr 0 3)) 'anl))) ,(item 'anr 2 3))) #f)))

		# -- The steps

		(define with-parts (λ (thm) `(,thm ,id-set (ws_seqSet hi_paramSeq) ,size-set ,args-set ,V ,V ,V ,Z ,(pS Z V Z V V (pS N2 Z)))))
		(define waiting `(bwd_waitsKind ,(pS id-set sig-set args-set V (pS V V Z) (pS Z V Z V V (pS N2 Z)))))
		(theorem F pub bwd_ioSteps ((M S class) (z j q o k g v l r e t set) (bound c x y set))
			(s "S = " (waits "k" "o") #" /\ wp1_direction q j -> w32_step M wp1_host S e t -> E. c E. x ((bytes_seq c (w32_len k) /\ wp1_io j z k mz u1 u8 o c e x) /\ "
				#"(((x = w32_hostAbort -> t = mz) /\ (x = w32_hostContinue u2 -> t = " (waits "c" "u2") #")) /\ A. y (x = wp1_return y -> t = bwd_back c g v y l r)))")
			(let ((told (λ (thm) `(exp (Lsyl ,thm (iand anr ,(pth 'anl 'anr 'anr)))))))
				(named `(exp (Lmpd (sylc ,(with-parts 'bwd_hostActs) ,(pth 'anl 'anl) (sylc bwd_stepWaits (Lsyl ,waiting ,(pth 'anl 'anl)) anr))
					(!! eximd c (!! eximd x (exp (iand (Lsyl bwd_ioReplied (iand ,(pth 'anl 'anl 'anr) ,(pth 'anr 'anl 'anr)))
						(iand (iand ,(told '(!! bwd_didAbort y1)) ,(told '(!! bwd_didWait y1))) (!! iald y ,(told '(!! bwd_didBack y1)))))))))))))

		# -- The end in silence

		(theorem F bwd_ioAbort ((D F B P K Q class) (o set)) #"o = mz \/ o = u2 -> wp1_io D F B P K Q o B mz w32_hostAbort"
			(let ((ends '(La1i (iani (iani mEqId mEqId) mEqId))))
				(named `(eor (orld (orld (iand Lid (orld (orrd ,ends))))) (orrd (iand Lid ,ends))))))
		(theorem F bwd_directionC ((Q J N D class)) #"Q = N /\ J = D -> (wp1_direction Q J <-> wp1_direction N D)" (proof (by congr)))
		(theorem F bwd_argsC ((F P K Q X Y Z W class)) (s #"(F = X /\ P = Y) /\ (K = Z /\ Q = W) -> " (args "F" "P" "K" "Q") " = " (args "X" "Y" "Z" "W")) (proof (by congr)))
		(theorem F bwd_wayNat ((q j set)) "wp1_direction q j -> pNat j"
			`(eor (mpbird (Lsyl bNatCong anr) (La1i ,(lia-nat 0))) (mpbird (Lsyl bNatCong anr) (La1i ,(lia-nat 1)))))
		(define free #"(o = mz \/ o = u2) /\ (bytes_seq k (w32_len k) /\ yb_bits u20 z)")
		(theorem F bwd_abortAnswer ((z j q o k set)) (s #"wp1_direction q j /\ (" free ") -> wp1_reply " input " k mz w32_hostAbort")
			(lets ((g (up 10)) (bits (λ (i p) `(mpbird (Lsyl bwd_bitsC ,(at 10 i)) ,p))) (known (λ (n) `(La1i ,(hi-bits n)))))
				(named `(!! xPut j1 ,V (!! xPut a1 ,args-set (!! xPut b1 ,V (iand
					(iand (iand (mpbird (Lsyl bNatCong ,(at 3 1)) (Lsyl (Lsyl bwd_wayNat anl) ,(up 3)))
							(mpbird (Lsyl bwd_octetsC (iand ,(at 3 3) ,(at 3 3))) (Lsyl ,(pth 'anr 'anr 'anl) ,(up 3))))
						(mpbird (Lsyl bwd_octetsC (iand ,same ,(at 3 3))) (Lsyl ,(pth 'anr 'anr 'anl) ,(up 3))))
					(orrd (!! xPut n1 ,V (!! xPut d1 ,V (!! xPut o1 ,V (!! xPut f1 ,V (!! xPut p1 ,Z (!! xPut k1 ,N1 (!! xPut s1 ,(set-of 'u8) (iand (iand (iand
						,(sym (tuple-eq (tuple-eq (at 10 1) same (at 10 4)) same (at 10 2) (at 10 3) (at 10 6)))
						(mpbird (Lsyl bwd_directionC (iand ,(at 10 4) ,(at 10 5))) (Lsyl anl ,g)))
						(iand (iand (iand (iand ,(bits 7 `(Lsyl ,(pth 'anr 'anr 'anr) ,g)) ,(bits 8 (known 0))) ,(bits 9 (known 1))) ,(bits 10 (known 8)))
							,(tr (at 10 2) (sym `(Lsyl bwd_argsC (iand (iand ,(at 10 7) ,(at 10 8)) (iand ,(at 10 9) ,(at 10 10))))))))
						(mpbird (Lsyl bwd_ioC (iand (iand (iand ,(at 10 5) ,(at 10 7)) (iand ,(at 10 3) ,(at 10 8))) (iand (iand ,(at 10 9) ,(at 10 10)) ,(at 10 6))))
							(Lsyl (Lsyl bwd_ioAbort ,(pth 'anr 'anl)) ,g))))))))))))))))))
		(theorem F bwd_abortActs ((M class) (z j q o k g v l r set))
			(s #"wp1_direction q j /\ (" free ") -> bwd_acts M wp1_host (w32_importId j wp1_module q) (seq_rep u20 u4) (bytes_one u20) (bwd_fourArgs z) o k g mz " caller " mz mz")
			(named `(!! xPut c1 ,V (!! xPut x1 ,(pS N4 Z) (iand
				(iand (mpbird (Lsyl bwd_octetsC (iand ,(at 2 1) ,same)) (Lsyl ,(pth 'anr 'anr 'anl) ,(up 2)))
					(mpbird (Lsyl bwd_answerC (iand ,(at 2 1) ,(at 2 2)))
						(Lsyl (Lsyl (bwd_replyI ,(pS id-set sig-set args-set V V) ,V ,Z ,(pS N4 Z)) bwd_abortAnswer) ,(up 2))))
				,(dis 3 4 `(iand (iand ,(at 2 2) ,same) ,same)))))))
		(define at-wait (s "(S = " (waits "k" "o") #" /\ wp1_direction q j)"))
		(theorem F pub bwd_abortStep ((M S class) (z j q o k g v l r set)) (s at-wait #" /\ (" free ") -> w32_step M wp1_host S mz mz")
			`(Lsyl bwd_stepWaitsI (iand (Lsyl ,waiting ,(pth 'anl 'anl)) (Lsyl ,(with-parts 'bwd_actsStep)
				(iand (iand ,(pth 'anl 'anl) ,(pth 'anr 'anr 'anl)) (Lsyl bwd_abortActs (iand ,(pth 'anl 'anr) anr)))))))
		(theorem F bwd_ioLast ((D F B P K Q T E X class) (o set)) #"o = u2 /\ wp1_io D F B P K Q o T E X -> E = mz /\ X = w32_hostAbort"
			(let ((no (λ (n t) `(sylc absurd (La1i ,(ne 2 n)) ,(tr (sym '(Lsyl anl anl)) '(Lsyl anl anr))))))
				(named `(Lmpd anr (eord (eord (exp ,(no 0 'mz)) (exp ,(no 1 'u1))) (exp (iand ,(pth 'anr 'anr 'anl 'anr) ,(pth 'anr 'anr 'anr))))))))
		(theorem F pub bwd_lastSteps ((M S class) (z j q o k g v l r e t set)) (s at-wait #" /\ o = u2 -> w32_step M wp1_host S e t -> e = mz /\ t = mz")
			(let ((last `(Lsyl bwd_ioLast (iand anl ,(pth 'anr 'anl 'anr)))))
				(named `(exp (Lsyl ,(ex '(c1 x1) `(iand (Lsyl anl ,last) (Lmpd (Lsyl anr ,last) ,(pth 'anr 'anr 'anl 'anl))))
					(iand ,(pth 'anl 'anr) (Lmpd anr (Lsyl (!! bwd_ioSteps c1 x1 y1) ,(pth 'anl 'anl)))))))))
	))
