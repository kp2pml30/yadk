# The induction over a body at an op that calls: fd_read and fd_write come to their call, and a `do` has no step
(define-library (backend wasm proof calling)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model wasm wasm32 example hi_program) hi-lt hi-writeName)
		(only (model wasm wasm32 example body) w32ex-nset)
		(only (backend object proof tac) at up pth named same)
		(only (backend object proof eval) equation)
		(only (backend amd64-baseline proof tac) by-op)
		(only (backend wasm proof imports) read-name)
		(only (bootstrap sx enc gen) sx-sym-ne)
		(only (bootstrap sx lib context) tr sym mp*)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend wasm proof asks) F) backend/wasm/proof/asks:)
		(prefix (only (backend wasm proof callops) F) backend/wasm/proof/callops:)
		(prefix (only (backend wasm proof lets) F) backend/wasm/proof/lets:)
		(prefix (only (backend wasm proof related) F) backend/wasm/proof/related:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/calling"))
		(import-unit F backend/wasm/proof/asks:F)
		(import-unit F backend/wasm/proof/callops:F)
		(import-unit F backend/wasm/proof/lets:F)
		(import-unit F backend/wasm/proof/related:F)

		(define (s . xs) (string-concatenate xs))
		(define (old p) `(Lsyl ,p anl))
		(define (elims names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) p names))
		(define (iexs names) (let ((r (reverse names))) (fold (λ (p x) `(Lsyl (!! iex ,x) ,p)) `(!! iex ,(car r)) (cdr r))))
		(define zero-set '(xSetN pZeroNat))
		(define bv-set `(xSetP ,zero-set (xSetN bwd_nat40)))
		(define natv-set '(La1i sxd_natvSet))

		# -- The state at a call

		(define io-kind #"(sxd_op O = wasip1_read Y S N /\ (D = mz /\ Q = wp1_read) \/ sxd_op O = wasip1_write Y S N /\ (D = u1 /\ Q = wp1_write))")
		(define (pending k) (s "w32_pending (w32_importId D wp1_module Q) wp1_ioSig (bwd_fourArgs Z) mz (w32_store " k " (bwd_table F) mz) "
			"(w32_toCaller (bwd_code (bw_count X (bw_body J))) mz L R w32_afterRequest)"))
		(def F bwd_callIs ((P F A B M G O X J K L R Y S N U V W Q D H I Z class)) wff
			(s #"(bwd_atLet P B M G O X J K L R /\ (" io-kind #" /\ ((yb_at G Y (yb_bv u40) U /\ yb_at G S (yb_bv u40) V) /\ yb_at G N (yb_bv u40) W))) /\ "
				#"(((paRem V u100000000 H /\ wp1_word K mz H) /\ (paRem W u100000000 I /\ wp1_word K u4 I)) /\ (paRem U u100000000 Z /\ A = " (pending "K") "))"))
		(theorem F bwd_callAtS ((P F class) (a b set) (bound m g o x j k l r f a2 n u p c q d h i z set))
			"bwd_callIs P F a b m g o x j k l r f a2 n u p c q d h i z -> bwd_atCall P F a b" (iexs '(m g o x j k l r f a2 n u p c q d h i z)))
		(define F (congr-lemmas F '((bwd_atLet 10 #t) (wp1_word 3 #t))))
		(theorem F congr_bw_count ((A B C D class)) #"A = B /\ C = D -> bw_count A C = bw_count B D" '(sylc bw_countEq anl anr))
		(theorem F congr_bw_body ((A B class)) "A = B -> bw_body A = bw_body B" 'bw_bodyEq)
		(theorem F bwd_callIsC ((P F A B M G O X J K L R Y S N U V W Q D H I Z C O2 X2 J2 K2 Y2 S2 N2 Q2 D2 H2 I2 class))
			(s #"C = A /\ (((O2 = O /\ (X2 = X /\ (J2 = J /\ K2 = K))) /\ ((Y2 = Y /\ (S2 = S /\ N2 = N)) /\ (Q2 = Q /\ D2 = D))) /\ (H2 = H /\ I2 = I)) -> "
				"(bwd_callIs P F C B M G O2 X2 J2 K2 L R Y2 S2 N2 U V W Q2 D2 H2 I2 Z <-> bwd_callIs P F A B M G O X J K L R Y S N U V W Q D H I Z)") (proof (by congr)))
		(define call-sets (s #"(((ws_isSet O /\ (ws_isSet X /\ (ws_isSet J /\ ws_isSet K))) /\ ((ws_isSet Y /\ (ws_isSet S /\ ws_isSet N)) /\ (ws_isSet Q /\ ws_isSet D))) /\ "
			#"(ws_isSet H /\ ws_isSet I))"))
		(define called (s "(w32_pending (w32_importId D wp1_module Q) wp1_ioSig (bwd_fourArgs z) mz (w32_store K (bwd_table F) mz) "
			"(w32_toCaller (bwd_code (bw_count X (bw_body J))) mz l r w32_afterRequest))"))
		(theorem F bwd_callMeets ((P F O X J K Y S N Q D H I class) (b set) (bound m g o x j k l r f a2 n u p c q d h i z c2 set))
			(s call-sets #" /\ bwd_callIs P F " called " b m g O X J K l r Y S N u p c Q D H I z -> bwd_meets (abp_simTo (bwd_rel P F) b) " called)
			(lets ((put (λ (x i path k) `(!! opsUse ,x (Lsyl ,(apply pth (cons 'anl path)) ,(up i)) ,k))))
				`(!! iald c2 (exp (Lmpd anr (eord
					(exp ,(put 'o 2 '(anl anl anl) (put 'x 3 '(anl anl anr anl) (put 'j 4 '(anl anl anr anr anl) (put 'k 5 '(anl anl anr anr anr) (put 'f 6 '(anl anr anl anl)
						(put 'a2 7 '(anl anr anl anr anl) (put 'n 8 '(anl anr anl anr anr) (put 'q 9 '(anl anr anr anl) (put 'd 10 '(anl anr anr anr) (put 'h 11 '(anr anl) (put 'i 12 '(anr anr)
							`(Lsyl bwd_toCall (Lsyl (!! bwd_callAtS m g o x j k l r f a2 n u p c q d h i z)
								(mpbird (Lsyl bwd_callIsC (iand (Lsyl anr ,(up 11)) (iand (iand (iand ,(at 11 1) (iand ,(at 11 2) (iand ,(at 11 3) ,(at 11 4))))
									(iand (iand ,(at 11 5) (iand ,(at 11 6) ,(at 11 7))) (iand ,(at 11 8) ,(at 11 9)))) (iand ,(at 11 10) ,(at 11 11))))) (Lsyl anr ,(up 13)))))))))))))))))
					(exp (Lsyl bwd_toEnded anr))))))))

		# -- The low half of a name's value

		(theorem F bwd_nameLow ((L H Y class) (v set) (bound z set)) #"(bwd_locals L H /\ sx_isNat Y) /\ yb_at H (natv Y) (yb_bv u40) v -> E. z bwd_lowOf L Y v z"
			(lets ((low '(Lsyl anr anr)))
				`(Lmpd (Lsyl bwd_localAt (iand (iand ,(pth 'anl 'anl) (iand ,natv-set (La1i (iani ,bv-set xSetS)))) anr)) (exp
					(Lmpd ,(mp* '(!! word_remTotal z) '(La1i word_powNat) `(La1i (mpbir (ordLtCongR w32ex_pow32) ,(hi-lt 0 (expt 2 32)))) (pth 'anr 'anl 'anr 'anr 'anl)) (!! eximd z (exp
						(iand (iand ,(old (old (pth 'anl 'anr))) (Lsyl anr anl))
							(iand (iand (La1i (iani (iani ,(lia-nat 32) ,(hi-lt 0 32)) bwd_not32)) (iand (Lsyl indNatCv (Lsyl anl anr)) (Lsyl anl ,low))) ,low)))))))))

		# -- From the let to the call

		(define let-body "(sx_bLet X O J)")
		(define kind #"(sxd_op O = wasip1_read (natv Y) (natv S) (natv N) /\ (D = mz /\ Q = wp1_read) \/ sxd_op O = wasip1_write (natv Y) (natv S) (natv N) /\ (D = u1 /\ Q = wp1_write))")
		(define ask (s #"(((sx_isNat Y /\ (sx_isNat S /\ sx_isNat N)) /\ " kind #") /\ (bw_op X O (bw_body J) = bw_io I Y S N X (bw_body J) /\ "
			#"((sx_isNat I /\ bwd_ins (sx_wCall I) = w32_call D) /\ ((bwv_small M F -> bwd_host (bwd_module M F) D wp1_module Q (seq_rep u20 u4) (bytes_one u20)) /\ (ws_isSet Q /\ ws_isSet D)))))"))
		(define site (s "((a = bwd_run F k (bwd_code (bw_body " let-body #")) mz l r /\ (sx_isBTerm " let-body #" /\ (sx_isList sxt_Bind e /\ (bw_fits " let-body
			#" (list_len P) e = sx_True /\ bwd_widths e g)))) /\ ((bwd_mem k m /\ bwd_locals l g) /\ bwd_labels r))"))
		(define values #"((yb_at g (natv Y) (yb_bv u40) u /\ yb_at g (natv S) (yb_bv u40) p) /\ yb_at g (natv N) (yb_bv u40) c)")
		(define lows #"(bwd_lowOf l Y u z /\ (bwd_lowOf l S p h /\ bwd_lowOf l N c i))")
		(define ahead "abp_simAhead (bwd_steps M F) (bwd_bottom P) (bwd_rel P F) a b")
		(theorem F bwd_callAhead ((M P F O X J I D Q Y S N class) (a b k set) (bound e m g l r u p c z h i o x j k2 f a2 n q d c2 h2 i2 set))
			(s "((" ask #" /\ bwd_ofImage M P F) /\ (b = yb_state m g (sxd_term " let-body #") /\ " site #")) /\ (" values #" /\ " lows ") -> " ahead)
			(lets ((ask (pth 'anl 'anl 'anl)) (image (pth 'anl 'anl 'anr)) (site (pth 'anl 'anr 'anr)) (lows (pth 'anr 'anr)) (code (pth ask 'anr 'anl)) (call (pth ask 'anr 'anr))
					(let-ty (pth site 'anl 'anr 'anl)) (types `(Lsyl bwd_letTyped ,let-ty)) (nX (pth types 'anl)) (tO (pth types 'anr 'anl)) (tJ (pth types 'anr 'anr)) (world (pth site 'anr))
					(p-low (pth lows 'anr 'anl)) (c-low (pth lows 'anr 'anr)) (bits (λ (low) (pth low 'anr 'anl)))
					(rem (λ (low) `(mpbid (Lsyl bwd_remC (iand ,same (iand (La1i w32ex_pow32) ,same))) ,(pth low 'anr 'anr))))
					(asked `(Lsyl bwd_askedMem (iand ,(pth world 'anl 'anl) (iand ,(bits p-low) ,(bits c-low)))))
					(sets `(iand (iand (iand (Lsyl sx_indSet ,tO) (iand (Lsyl sx_indSet ,nX) (iand (Lsyl sx_indSet ,tJ) (Lsyl ws_seqSet (Lsyl bwd_octetsVec (Lsyl bwd_memOctets (Lsyl anl ,asked)))))))
						(iand (iand ,natv-set (iand ,natv-set ,natv-set)) ,(pth call 'anr 'anr))) (La1i (iani xSetS xSetS))))
					(is `(iand (iand (iand (iand ,(pth 'anl 'anr 'anl) (iand ,let-ty (Lsyl (!! iex e) ,(pth site 'anl 'anr 'anr))))
								(iand (iand (Lsyl anl ,asked) ,(pth world 'anl 'anr)) (Lsyl anr ,world)))
							(iand ,(pth ask 'anl 'anr) (Lsyl anl anr)))
						(iand (iand (iand ,(rem p-low) ,(pth asked 'anr 'anl)) (iand ,(rem c-low) ,(pth asked 'anr 'anr))) (iand ,(rem (pth lows 'anl)) ,same))))
					(meets `(Lsyl (!! bwd_callMeets m g o x j k2 l r f a2 n u p c q d h2 i2 z c2) (iand ,sets ,is))))
				`(Lsyl abl_aheadHere (Lsyl bwd_okE (iand
					(Lsyl bwd_doesOk (iand (iand (iand ,(mp* 'bw_opTy nX tO `(Lsyl bw_bodyTy ,tJ)) (Lsyl bwd_goodOf (iand ,image ,world)))
							,(mp* 'bwd_bodyLet `(Lsyl sx_isBTermSized ,let-ty) `(Lsyl sx_indSet ,let-ty)))
						(mpbird (Lsyl bwd_doesC ,code) (Lsyl bwd_ioDoes (iand
							(iand (iand ,(pth call 'anl) (Lmpd (Lsyl bwd_imageSmall ,image) ,(pth call 'anr 'anl))) (iand ,lows ,(pth world 'anl 'anl))) ,meets)))))
					,(pth site 'anl 'anl))))))
		(define let-sets '((ax_mp sxd_opSet Lid) sxd_natvSet (ax_mp sxd_trSet Lid)))
		(theorem F bwd_callFound ((M P F O X J I D Q Y S N class) (a b k set) (bound e m g l r u p c z h i o x j k2 f a2 n q d c2 h2 i2 set))
			(s "((" ask #" /\ bwd_ofImage M P F) /\ (b = yb_state m g (sxd_term " let-body #") /\ " site #")) /\ " values " -> " ahead)
			(lets ((locals (pth 'anl 'anr 'anr 'anr 'anl 'anr)) (typed (pth 'anl 'anl 'anl 'anl 'anl))
					(low (λ (z k type value) `(Lsyl (!! bwd_nameLow ,z) (Lsyl (iand (iand ,locals ,type) ,value) ,(up k))))))
				`(Lmpd ,(low 'z 0 (pth typed 'anl) (pth 'anr 'anl 'anl)) (!! opsElim z (exp
					(Lmpd ,(low 'h 1 (pth typed 'anr 'anl) (pth 'anr 'anl 'anr)) (!! opsElim h (exp
						(Lmpd ,(low 'i 2 (pth typed 'anr 'anr) (pth 'anr 'anr)) (!! opsElim i (exp
							(Lsyl (!! bwd_callAhead e m g l r u p c z h i o x j k2 f a2 n q d c2 h2 i2)
								(iand (Lsyl anl ,(up 3)) (iand (Lsyl anr ,(up 3)) (iand (Lsyl anr ,(up 2)) (iand (Lsyl anr ,(up 1)) anr))))))))))))))))
		(theorem F bwd_letAsked ((M P F O X J I D Q Y S N class) (G wff) (bound a b m g s2 k l r e s3 e2 t v n x j u p c z h i o k2 f a2 q d c2 h2 i2 set)
				(has #"G -> yb_op (sxd_prog P) (bwd_words P) (sxd_op O) g m v n e2 -> E. u E. p E. c ((yb_at g (natv Y) (yb_bv u40) u /\ yb_at g (natv S) (yb_bv u40) p) /\ yb_at g (natv N) (yb_bv u40) c)"))
			(s #"G /\ (" ask #" /\ bwd_ofImage M P F) -> bwd_bodyOk M P F " let-body)
			(lets ((site-types (λ path `(Lsyl ,(apply pth (append '(anr anl anr anl bwd_letTyped) path)) anl)))
					(state (tr (old (old (pth 'anl 'anr 'anl))) `(Lsyl abj_restCg (sxn_syl3 sxd_termLet ,(site-types 'anl) ,(site-types 'anr 'anl) ,(site-types 'anr 'anr))))))
				`(!! bwd_bodyBy a b m g s2 (Lmpd (Lsyl (!! bwd_siteOf k l r e) ,(pth 'anl 'anr 'anr)) ,(elims '(k l r e) `(exp (Lmpd (Lsyl (!! bwd_someStep s2 s3) ,(old 'anr)) (!! opsElim s3 (exp
					(Lmpd (Lsyl (!! abl_letOpened e2 t v n x j ,@let-sets) (iand ,state anr)) ,(elims '(e2 t) `(impd (exp ,(elims '(v n) `(exp
						(Lmpd (Lmpd (Lsyl anl anr) (Lsyl has (Lsyl ,(pth 'anl 'anl 'anl 'anl) ,(up 3)))) ,(elims '(u p c) `(exp
							(Lsyl (!! bwd_callFound e m g l r u p c z h i o x j k2 f a2 n q d c2 h2 i2) (iand
								(Lsyl (iand ,(pth 'anl 'anl 'anl 'anr) (iand ,(pth 'anl 'anl 'anr 'anl) anr)) ,(up 4)) anr))))))))))))))))))))

		# -- What the ops say of their step

		(define (from op y k n) (s "(yb_op P L (" op " " y " " k " " n ") G M V W E -> (E. u E. p E. c ((yb_at G " y #" (yb_bv u40) u /\ yb_at G " k #" (yb_bv u40) p) /\ yb_at G " n
			#" (yb_bv u40) c)) /\ ~ V = mz)"))
		(define (from-same op) (s #"f = Y /\ (a = S /\ n = N) -> (" (from op "f" "a" "n") " <-> " (from op "Y" "S" "N") ")"))
		(define (from-small inv)
			`(iand (Lsyl (!! eximi u (!! eximi p (!! eximi c (!! eex r ,(pth 'anl 'anl))))) ,inv)
				(Lsyl (!! eex u (!! eex p (!! eex c (!! eex r (mtd (La1i (xPairNe ,bv-set)) (exp ,(tr (sym (old 'anr)) 'anr))))))) ,inv)))
		(define (from-all same small)
			`(ax_mp tru (!! opsUse f ,natv-set (!! opsUse a ,natv-set (!! opsUse n ,natv-set (mpbid (Lsyl (!! ,same u p c) (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (La1i (!! ,small u p c r))))))))
		(theorem F bwd_readSame ((P L G M V W E Y S N class) (f a n set) (bound u p c set)) (from-same "wasip1_read") (proof (by congr)))
		(theorem F bwd_writeSame ((P L G M V W E Y S N class) (f a n set) (bound u p c set)) (from-same "wasip1_write") (proof (by congr)))
		(theorem F bwd_readFrom ((P L G M V W E class) (f a n set) (bound u p c r set)) (from "wasip1_read" "f" "a" "n") (from-small '(!! abp_opFdReadE u p c r)))
		(theorem F bwd_writeFrom ((P L G M V W E class) (f a n set) (bound u p c r set)) (from "wasip1_write" "f" "a" "n") (from-small '(Lsyl anr (!! abp_opFdWriteE u p c r))))
		(define (from-natv op) (from op "(natv Y)" "(natv S)" "(natv N)"))
		(theorem F bwd_readGives ((P L G M V W E Y S N class) (bound u p c f a n r set)) (from-natv "wasip1_read") (from-all 'bwd_readSame 'bwd_readFrom))
		(theorem F bwd_writeGives ((P L G M V W E Y S N class) (bound u p c f a n r set)) (from-natv "wasip1_write") (from-all 'bwd_writeSame 'bwd_writeFrom))
		(theorem F bwd_mapSame ((P L G M V W E Y class) (n set)) "n = Y -> ((yb_op P L (linux_amd64_mmap n) G M V W E -> ~ V = mz) <-> (yb_op P L (linux_amd64_mmap Y) G M V W E -> ~ V = mz))" (proof (by congr)))
		(theorem F bwd_mapFrom ((P L G M V W E class) (n set) (bound c r set)) "yb_op P L (linux_amd64_mmap n) G M V W E -> ~ V = mz"
			`(Lsyl (!! eex c (!! eex r (mtd (La1i (xPairNe ,bv-set)) (exp ,(tr (sym (old 'anr)) 'anr))))) (Lsyl anr (!! abp_opMmapE c r))))
		(theorem F bwd_mapGives ((P L G M V W E Y class) (bound n c r set)) "yb_op P L (linux_amd64_mmap (natv Y)) G M V W E -> ~ V = mz"
			`(ax_mp tru (!! opsUse n ,natv-set (mpbid (Lsyl bwd_mapSame anr) (La1i (!! bwd_mapFrom c r))))))

		# -- By the head of the op

		(define nats #"(sx_isNat (sx_arg1 O) /\ (sx_isNat (sx_arg2 O) /\ sx_isNat (sx_arg3 O)))")
		(define args "(natv (sx_arg1 O)) (natv (sx_arg2 O)) (natv (sx_arg3 O))")
		(theorem F bwd_sxdOp ((A B class)) "A = B -> sxd_op A = sxd_op B" (proof (by congr)))
		(define (read-as is dec) `(iand (Lsyl anl ,is) ,(tr `(Lsyl bwd_sxdOp (Lsyl anr ,is)) `(La1i ,dec))))
		(theorem F bwd_readIs ((O class)) (s #"sx_isBOp O /\ sx_head O = sym_bFdRead -> " nats #" /\ sxd_op O = wasip1_read " args) (read-as '(sylc bwd_isFdRead anl anr) 'sxd_opFdRead))
		(theorem F bwd_writeIs ((O class)) (s #"sx_isBOp O /\ sx_head O = sym_bFdWrite -> " nats #" /\ sxd_op O = wasip1_write " args) (read-as '(sylc bwd_isFdWrite anl anr) 'sxd_opFdWrite))
		(theorem F bwd_mapIs ((O class)) #"sx_isBOp O /\ sx_head O = sym_bMmap -> sxd_op O = linux_amd64_mmap (natv (sx_arg1 O))"
			(tr '(Lsyl bwd_sxdOp (Lsyl anr (sylc bwd_isMmap anl anr))) '(La1i sxd_opMmap)))
		(generate F (λ (env mutation) (map (λ (row) (equation env (list (car row) '(A K Y S N) '() (list 'bw_op 'A (list (cadr row) 'Y 'S 'N) 'K)) 'bw_io))
			'((bwd_codeRead sx_bFdRead) (bwd_codeWrite sx_bFdWrite)))))
		(define (asks is dec code flag number host sets)
			`(iand (iand (Lsyl anl ,is) ,(flag `(iand (Lsyl anr ,is) (La1i (iani mEqId mEqId)))))
				(iand ,(tr `(sxn_syl3 bw_opEq ,same (Lsyl anr ,dec) ,same) `(La1i ,code))
					(La1i (iani (iani ,(sxb-isnat number) (mEqTr bwv_iwCall (ax_mp (ax_mp tru ,(sxb-natv number)) congr_w32_call))) (iani ,host ,sets))))))
		(define (from-op is gives) `(exp (Lsyl anl (Lsyl ,gives (mpbid (Lsyl abl_opOf (Lsyl anr ,(old is))) anr)))))
		(define asked-names '(a b m g s2 k l r e s3 e2 t v n x j u p c z h i o k2 f a2 q d c2 h2 i2))
		(define (let-of is dec gives . parts)
			`(Lsyl (!! bwd_letAsked ,@asked-names ,(from-op is gives)) (iand anl (iand (Lsyl ,(apply asks (append (list is dec) parts)) anl) anr))))
		(define (let-stmt head) (s #"(sx_isBOp O /\ sx_head O = " head #") /\ bwd_ofImage M P F -> bwd_bodyOk M P F " let-body))
		(theorem F bwd_letRead ((M P F X O J class) (bound a b m g s2 k l r e s3 e2 t v n x j u p c z h i o k2 f a2 q d c2 h2 i2 set)) (let-stmt "sym_bFdRead")
			(let-of 'bwd_readIs '(sylc bwd_isFdRead anl anr) '(!! bwd_readGives u p c f a2 o q) 'bwd_codeRead (λ (p) `(orld ,p)) 0 'bwd_hostRead `(iani ,read-name ,zero-set)))
		(theorem F bwd_letWrite ((M P F X O J class) (bound a b m g s2 k l r e s3 e2 t v n x j u p c z h i o k2 f a2 q d c2 h2 i2 set)) (let-stmt "sym_bFdWrite")
			(let-of 'bwd_writeIs '(sylc bwd_isFdWrite anl anr) '(!! bwd_writeGives u p c f a2 o q) 'bwd_codeWrite (λ (p) `(orrd ,p)) 1 'bwd_hostWrite `(iani ,hi-writeName ,(w32ex-nset 1))))
		(theorem F pub bwd_letIo ((M P F X O J class)) (s #"bwd_ofImage M P F /\ (sx_head O = sym_bFdRead \/ sx_head O = sym_bFdWrite) -> bwd_bodyOk M P F " let-body)
			(lets ((tO `(Lsyl ,(pth 'anr 'anl 'anr 'anl 'bwd_letTyped 'anr 'anl) anl)) (g (up 2)) (fresh (map (λ (x) (string->symbol (string-append "q" (symbol->string x)))) asked-names))
					(one (λ (thm) `(exp (Lmpd (Lsyl ,(old (pth 'anl 'anr)) anl) (Lsyl (!! bwd_bodyOf a b m g) (Lsyl ,thm (iand (iand ,tO anr) (Lsyl ,(pth 'anl 'anl 'anl) ,g)))))))))
				`(!! bwd_bodyBy a b m g p (Lmpd (Lsyl (!! bwd_siteOf k l r d) ,(pth 'anl 'anr 'anr)) ,(elims '(k l r d) `(exp
					(Lmpd ,(old (pth 'anl 'anl 'anr)) (eord ,(one `(!! bwd_letRead ,@fresh)) ,(one `(!! bwd_letWrite ,@fresh))))))))))

		# -- A do

		(theorem F bwd_callValue ((P L O G M V N E class)) #"(sx_isBOp O /\ bwd_calls O) /\ yb_op P L (sxd_op O) G M V N E -> ~ V = mz"
			(let ((by (λ (is gives) `(exp (Lsyl ,gives (mpbid (Lsyl abl_opOf (Lsyl ,is (iand ,(old (pth 'anl 'anl)) anr))) ,(old 'anr)))))))
				(named `(Lmpd ,(pth 'anl 'anr) (eord
					(eord ,(by '(Lsyl anr bwd_readIs) '(Lsyl anr (!! bwd_readGives u p c f a n r))) ,(by '(Lsyl anr bwd_writeIs) '(Lsyl anr (!! bwd_writeGives u p c f a n r))))
					,(by 'bwd_mapIs '(!! bwd_mapGives n c r)))))))
		(theorem F pub bwd_doCall ((M P F O J class)) #"bwd_ofImage M P F /\ bwd_calls O -> bwd_bodyOk M P F (sx_bDo O J)"
			(let ((types `(Lsyl ,(pth 'anr 'anl 'anr 'anl 'bwd_doTyped) ,(up 1))))
				(named `(!! bwd_bodyBy a b m g p (Lmpd (Lsyl (!! bwd_siteOf k l r d) ,(pth 'anl 'anr 'anr)) ,(elims '(k l r d) `(exp
					(Lmpd (Lsyl (!! bwd_someStep p p1) ,(old 'anr)) (!! opsElim p1 (exp (Lmpd (Lsyl (!! abl_doOpened n e o c v u j (ax_mp sxd_opSet Lid) (ax_mp sxd_trSet Lid))
							(iand ,(tr (old (old (pth 'anl 'anr 'anl))) `(Lsyl abj_restCg (sylc sxd_termDo (Lsyl anl ,types) (Lsyl anr ,types)))) anr))
						,(elims '(n e) `(exp (sylc absurd
							(Lsyl bwd_callValue (iand (iand (Lsyl anl (Lsyl ,types anl)) (Lsyl ,(pth 'anl 'anl 'anl 'anr) ,(up 2))) anr)) ,same))))))))))))))
	))
