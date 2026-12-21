# Transpiled once from R3.1.3/fg/sMemStore.mm1 at 53d8059; this is the source
(define-library (frontend wasm module sMemStore)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (frontend wasm module sMemFacts) F) frontend/wasm/module/sMemFacts:)
		(prefix (only (frontend wasm module rebuild) F) frontend/wasm/module/rebuild:)
		(prefix (only (frontend wasm module run2c) F) frontend/wasm/module/run2c:)
		(prefix (only (frontend wasm instr memRun) F) frontend/wasm/instr/memRun:)
		(only (model wasm core cong) ws-cc ws-cw)
		(only (frontend wasm instr mem) fem-app fem-go fem-up)
		(only (model yair irTyping) irt-pj))
	(export F fgms-len fgms-inc fgms-pop fgm-storePf fgm-storePf%m)
	(begin
		(define F (unit "frontend/wasm/module/sMemStore"))
		(import-unit F frontend/wasm/module/sMemFacts:F)
		(import-unit F frontend/wasm/module/rebuild:F)
		(import-unit F frontend/wasm/module/run2c:F)
		(import-unit F frontend/wasm/instr/memRun:F)
		# A one-byte write is bounded by the old graph plus the single new pair, even on a non-sequence memory
		(theorem F fgms_old ((m i b t set)) #"zOp i b t -> bytes_at m i b -> t es. m"
			'(!! sem_eexd s @ exp @ sylc memberFlip (sylc opUnique anl anrl) (Lsyl (bi1i mMember) anrr)))
		(theorem F fgms_new ((E X class) (i b t j set))
			#"pNat E -> zOp i b t -> pAdd E j = i -> bytes_at (bytes_one X) j b -> t = ir_pair E X"
			'(exp @ exp @ exp @ mEqTrd (Lsyl (bi1i ir_pairOp) anllr) @ sylc ir_pairEq
				(mEqTrd (Lsyl Teqcom anlr) @ mEqTrd
					(sylc pAddEq (La1i mEqId) (Lsyl anl (Lsyl (bi1i bytes_oneAt) anr))) (Lsyl pAdd0 an3l))
				(Lsyl anr (Lsyl (bi1i bytes_oneAt) anr))))
		(theorem F fgms_bound ((E X class) (m set) (bound t set))
			#"pNat E -> t ec. seq_write m E (bytes_one X) (ms mz) -> (t = ir_pair E X \/ t es. m)"
			(with-dummies (aux1)
				'(exp @ Lmpd (Lsyl bytes_cleanRel anr) @ !! sem_eexd i @ !! sem_eexd b @ exp @ Lmpd
					(Lsyl (bi1i seq_writeAt) @ Lsyl bsEdge (iand anr anlr)) @ eord
					(!! sem_eexd j @ exp @ Lsyl orl @ Lmpd anrr @ Lmpd (Lsyl anlr anr) @ sylc fgms_new an3l
						anlr) (exp @ Lsyl orr @ sylc fgms_old anlr anrr))))
		(theorem F fgms_writeSet ((E X class) (m set))
			#"pNat E -> ws_isSet X -> ws_isSet (seq_write m E (bytes_one X) (ms mz))"
			'(exp @ !! ir_use p (sylc ir_pairIsSet (Lsyl ws_natSet anl) anr) @ !! ir_use u
				(La1i (! hullExists m p u)) @ Lsyl (!! bsSep aux1) @ !! iald t @ exp @ Lmpd
				(sylc fgms_bound an4l anr) @ eord
				(exp @ sylc memberFlip (Lsyl (bi1i mSetEq) (sylc Teqtr4 anr an3lr)) (Lsyl anr anllr))
				(exp @ sylc inclAt (Lsyl anl anllr) anr)))
		(theorem F fgms_storeSet ((E V class) (m set)) #"pNat E -> pNat V -> ws_isSet (ws_store1 m E V)"
			'(exp @ sylc fgms_writeSet anl (Lsyl ws_natSet (Lsyl anl (Lsyl anl (Lsyl fem_rem anr))))))
		(theorem F fgms_agr ((w e set) (Lo Hi Clo Chi class)) #"fem_tsame w e -> fg_agr w e Lo Hi Clo Chi"
			'(!! iald h @ !! iald i @ !! iald x @ a1d @ bicomd fem_tsCell))
		(theorem F fgms_world ((P B class) (w e set))
			#"fem_tsame w e -> fe_world word_V P B w -> fe_world word_V P B e"
			'(bi2d @ aneqd fem_tsFull fem_tsBud))
		(theorem F fgms_hrMem ((M A B class) (w set)) #"A = B -> (fg_hr M A w <-> fg_hr M B w)"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5) (ws-cw '(fg_hr M A w) 'A))))
		(theorem F fgms_runMem ((R K V L F U A B class))
			#"A = B -> ws_run R K V L F U A = ws_run R K V L F U B"
			(mm1-proof (ws-cc '(ws_run R K V L F U A) 'A)))
		(theorem F fgms_sokEx ((Z X E class) (w set) (bound e set))
			#"fe_heap Z w -> pNat E -> paLT E Z -> ws_w64 Z -> pNat X -> paLT X word_mod8 -> E. e fe_st w E X e"
			(with-dummies (aux1 aux2)
				`(exp @ exp @ exp @ exp @ exp @ Lsyl anr
					,(fem-app '(! fem_sokI mz Z X E w) '(an5l an4lr an3lr anllr anlr anr)))))
		(theorem F fgms_ea ((O I R K V L F U Mem A class))
			#"ws_at K (ms mz) = A -> ws_ea (ws_v1 (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem)) (ws_imm (ws_run (ws_cons (ws_inst O I) R) K V L F U Mem)) = ws_ea A I"
			'(sylc ws_eaEq (mEqTrd (La1i (ws_atEq ws_getStack mEqId)) Lid) (La1i ws_getImmR)))
		(theorem F fgms_nextHit ((M B I R K V L F U Mem A class))
			#"ws_at K (ms mz) = A -> ws_in (ws_pages M) (ws_ea A I) -> ws_next M B (ws_run (ws_cons (ws_inst ws_tStore I) R) K V L F U Mem) = ws_run R (ws_pop (ws_pop K)) V L F U (ws_store1 Mem (ws_ea A I) (ws_at K mz))"
			'(exp @ mEqTrd (La1i (ws_doStore ws_runLive ws_getCode)) @ mEqTrd
				(Lsyl ws_ifT (mpbird (Lsyl ws_inCong (Lsyl fgms_ea anl)) anr)) @ ws_runEqd (La1i ws_getRestR)
				(La1i (ws_popEq (ws_popEq ws_getStack))) (La1i ws_getVars) (La1i ws_getLabels)
				(La1i ws_getFrames) (La1i ws_getUsed)
				(Lmpd (La1i (ws_atEq ws_getStack mEqId))
					(sylc ws_store1Eq (La1i ws_getMem) (Lsyl fgms_ea anl)))))
		(theorem F fgms_nextMiss ((M B I R K V L F U Mem A class))
			#"ws_at K (ms mz) = A -> ~ ws_in (ws_pages M) (ws_ea A I) -> ws_next M B (ws_run (ws_cons (ws_inst ws_tStore I) R) K V L F U Mem) = ws_bounds Mem"
			'(exp @ mEqTrd (La1i (ws_doStore ws_runLive ws_getCode)) @ mEqTrd
				(Lsyl ws_ifF (mtd anr (bi1d (Lsyl ws_inCong (Lsyl fgms_ea anl)))))
				(La1i (ws_prEq mEqId ws_getMem))))
		(theorem F fgms_okHit
			((bound o e b set) (G wff) (M B D S E X class) (F (class e)) (d w set)
				(hh #"G -> yHas (ir_dom (fe_prog M)) d")
				(hr #"G -> (yRun (ir_den word_V (fe_prog M)) d o <-> E. e (fe_st w E X e /\ fe_go o F))")
				(hx #"G -> E. e fe_st w E X e") (hf #"G -> ws_isSet F")
				(hs #"G -> fe_st w E X e -> b = F -> fg_rel M B D (ws_next M B S) b"))
			#"G -> fg_ok M B D S d"
			(mm1-proof
				(mm1-focus
					(tac-bind
						(tac-bind
							(tac-bind
								(mm1-formula #"G -> (yRun (ir_machine word_V (fe_prog M)) d o <-> E. e (fe_st w E X e /\ fe_go o F))")
								(lambda (%v3) (mm1-have 'hr2 %v3 '(syl5bb (ax_mp fe_validProg fe_machRun) hr))))
							mm1-refine-value)
						(lambda (%_)
							(tac-bind
								(tac-bind (tac-bind (mm1-formula #"G -> E. o E. e (fe_st w E X e /\ fe_go o F)") (lambda (%v4) (mm1-have 'he %v4 '(Lsyl excom (Lmpd hx (eximd (exp (Lmpd (Lsyl fgd_goEx (anwl hf)) (eximd (exp (iand anlr anr))))))))))) mm1-refine-value)
								(lambda (%_) (tac-bind (with-dummies (aux1 aux2) '(iand (sem_orN (sem_orN (Lsyl notnot1 hh) (nexd (sylibr notan2 (syld (bi1d hr2) (La1i (eex (Lsyl fek_goNotU anr))))))) (Lsyl notnot1 (Lmpd he (eximd (bi2d hr2))))) (iald (syld (bi1d hr2) (sem_eexd (exp (Lsyl (Lsyl orl orl) (Lmpd anrr (fgd_goJ (syl6 (Lsyl orr (Lsyl orl (Lsyl orl orl))) (Lmpd anrl (anwl hs)))))))))))) mm1-refine-value))))))))
		(theorem F fgms_close
			((bound ls fs u fp cp e fn cb g z bt q set) (G (wff ls fs u fp cp e fn cb g z bt q))
				(M B D S d R A K V P class) (SP Mem (class ls fs u fp cp e fn cb g z bt q))
				(nfs #"G -> ~ fs = mz") (hfc #"G -> fg_fctx M B D e fs fn fp cb u")
				(hlo #"G -> fg_locs e (fg_lt fn) V fp")
				(hlc
					#"G -> fg_lctx M D fn (fg_tb fn fp) (pAdd cb D) e cb (pAdd fp (ws_len (fg_lt fn))) ls g z cp bt")
				(hsg #"G -> fg_seg e A K bt") (nbt #"G -> pNat bt")
				(hw #"G -> fe_world word_V (fe_prog M) B e") (hm #"G -> fg_hr M Mem e")
				(hder #"G -> fg_der (ws_funcs M) (fg_lt fn) (ws_results fn) D (ws_jdg g R A z q)")
				(hq #"G -> ws_le q P") (hnP #"G -> pNat P") (hp #"G -> ws_le (pAdd bt P) (fg_tb fn fp)")
				(hR #"G -> R e. fe_sub M") (hS #"G -> S = ws_run R K V ls fs u Mem") (hV #"G -> ws_isSet V")
				(hd #"G -> d = fe_cfg R SP fp cp u e") (hsp #"G -> SP = pAdd bt (ws_len K)")
				(hrg #"G -> fe_regs SP fp cp u") (hs #"G -> ws_isSet Mem"))
			#"G -> fg_rel M B D S d"
			'(Lmpd hs @ !! sem_eexd m @ exp @ fgb_close2 (anwl nfs) (anwl hfc) (anwl hlo) (anwl hlc)
				(anwl hsg) (anwl nbt) (iand (anwl hw) (mpbird (Lsyl fgms_hrMem anr) (anwl hm)))
				(anwl hder) (anwl hq) (anwl hnP) (anwl hp) (anwl hR)
				(mEqTrd (anwl hS) (Lsyl fgms_runMem (Lsyl Teqcom anr))) (anwl hV) (anwl hd) (anwl hsp)
				(anwl hrg)))
		(define (fgms-len s) `(Lsyl fgl_stkLenNat (Lsyl anl (Lsyl fg_segLen ,s))))
		(define (fgms-inc nb nk len)
			`(mEqTrd (Lsyl fgd_succ1 (sylc pAddNat ,nb ,nk))
				(mEqTrd (Lsyl Teqcom (sylc pAddS ,nb ,nk)) (sylc pAddEq (La1i mEqId) (Lsyl Teqcom ,len)))))
		(define (fgms-pop seg tys nb)
			(fem-app 'fg_segPop (list seg '(La1i (ws_natSet pZeroNat)) (list 'Lsyl 'fg_tysIsSeq tys) nb)))
		(define (fgm-storePf fgd-x fgd-a fgd-hr finish)
			(begin (define eqC (list 'sylc 'fgd_codeOf 'anlr (fgd-x 1)))
				(define sub (list 'mpbid (list 'Lsyl 'fek_elEq eqC) (fgd-a 8)))
				(define ct (list 'mpbid (list 'Lsyl 'fgd_ctC eqC) (fgd-a 4)))
				(define iv (list 'Lsyl 'fg_ctStore ct)) (define sr (list 'Lsyl 'fg_subRest sub))
				(define tmpl
					`(mEqTrd (sylc fg_tmplStore (Lsyl anllr ,sr) (Lsyl anlr ,sr))
						(Lsyl fgr_tStore1 (Lsyl fgm_lit (Lsyl anl ,iv)))))
				(define blk
					`(mpbid (Lsyl fgd_blkC (Lsyl Teqcom ,eqC))
						(mpbid (Lsyl fgd_blkT ,tmpl) (Lsyl anr (sylc fg_blkSub anll ,sub)))))
				(define has
					`(Lmpd ,(fgd-x 2)
						(Lmpd ,(fgd-x 4) (Lmpd (La1i ws_setSet) (Lsyl fgd_hasCfg (Lsyl fg_hasSub ,(fgd-a 8)))))))
				(define (up p) (fem-up p 2)) (define (one p) (list 'anwl p))
				(define (sel n k p) (list 'Lsyl (irt-pj n k) p))
				(define ln
					(list 'fgd_lcN (up 'anll) (up '(Lsyl anlr anr)) (up (fgd-a 1)) (up (fgd-a 2))
						(up (fgd-a 3)))) (define nb (sel 8 2 (list 'Lsyl 'anr ln)))
				(define nf (sel 3 1 (list 'Lsyl 'anl ln))) (define nc (sel 3 2 (list 'Lsyl 'anl ln)))
				(define nl (sel 3 3 (list 'Lsyl 'anl ln)))
				(define seg (list 'mpbid '(Lsyl fgb_segA (Lsyl anl anlr)) (up (fgd-a 6))))
				(define tys '(Lsyl anr anlr))
				(define p1 (fgms-pop seg (list 'Lsyl '(fg_tysCons (orl mEqId)) tys) nb))
				(define s1 (sel 5 5 p1)) (define p2 (fgms-pop s1 tys nb)) (define s2 (sel 5 5 p2))
				(define eq2 (fgms-inc nb (fgms-len s2) (sel 5 3 p2)))
				(define eq1
					(list 'mEqTrd (fgms-inc nb (fgms-len s1) (sel 5 3 p1)) (list 'Lsyl 'Teqcom (up (fgd-a 7)))))
				(define regs (up (fgd-x 4)))
				(define w1
					`(sylc fgd_w64Pred (sylc pAddNat ,nb ,(fgms-len s1))
						(mpbird (Lsyl fgd_w64Cong ,eq1) (Lsyl an3l ,regs))))
				(define w2
					`(sylc fgd_w64Pred (sylc pAddNat ,nb ,(fgms-len s2)) (mpbird (Lsyl fgd_w64Cong ,eq2) ,w1)))
				(define rg2 `(iand (iand (iand ,w2 (Lsyl anllr ,regs)) (Lsyl anlr ,regs)) (Lsyl anr ,regs)))
				(define val32 (list 'Lsyl 'fg_vtI32 (sel 5 2 p1)))
				(define adr32 (list 'Lsyl 'fg_vtI32 (sel 5 2 p2))) (define off32 (up (list 'Lsyl 'anl iv)))
				(define pageW '(La1i fe_hzW)) (define mul '(La1i (ax_mp fg_word32 Teqcom)))
				(define nE `(sylc pAddNat (Lsyl anl ,adr32) (Lsyl anl ,off32)))
				(define nV (list 'Lsyl 'anl val32)) (define oct (list 'Lsyl 'anl (list 'Lsyl 'fem_rem nV)))
				(define hr (up fgd-hr)) (define heap (list 'Lsyl 'anl hr))
				(define irel (list 'Lsyl 'fgm_in (up 'anll)))
				(define v1eq
					`(mEqTrd (sylc ws_atEq ,(sel 5 1 p1) (La1i mEqId))
						(sylc ws_atConsS (La1i pZeroNat) (Lsyl fg_stkSeq (Lsyl anl (Lsyl fg_segLen ,s1))))))
				(define nx
					(up
						`(Lsyl ws_nextCong
							(mEqTrd ,(fgd-x 1)
								(ws_runEqd ,eqC (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId))))))
				(define nxhit `(mEqTrd ,(one nx) (sylc fgms_nextHit ,(one v1eq) (mpbid ,(one irel) anr))))
				(define nxmiss
					`(mEqTrd ,(one nx) (sylc fgms_nextMiss ,(one v1eq) (mtd anr (bi2d ,(one irel))))))
				(define (run th args) (fem-app th (map one args))) (define bb (up blk))
				(define ss '(La1i ws_setSet)) (define cfg (up (fgd-x 2))) (define world (up (fgd-x 3)))
				(define sR (up (list 'Lsyl 'anlr sr))) (define hR (up (list 'Lsyl 'anr sr)))
				(define cv (sel 5 4 p1)) (define ca (sel 5 4 p2)) (define id '(La1i mEqId))
				(define hitRun
					(fem-go
						(run 'fe_rStoreHit
							(list bb ss cfg regs (list 'Lsyl 'anl world) sR (list 'Lsyl 'fg_hasSub hR) eq1 w1
								eq2 w2 cv mul nV (list 'Lsyl 'anr val32) ca mul (list 'Lsyl 'anl adr32)
								(list 'Lsyl 'anr adr32) off32 id pageW)) (list 'anr (one heap) id)))
				(define missRun
					(fem-go
						(run 'fe_rStoreMiss
							(list bb ss cfg regs sR eq1 w1 eq2 w2 cv (list 'Lsyl 'fg_wordVt (sel 5 2 p1)) ca
								mul (list 'Lsyl 'anl adr32) (list 'Lsyl 'anr adr32) off32 id pageW)) '(anr)))
				(define ex
					(fem-app 'fgms_sokEx
						(list (one heap) (one nE) 'anr pageW (one (list 'Lsyl 'anl oct))
							(one (list 'Lsyl 'anr oct))))) (define (hs p) (fem-up p 3))
				(define ts
					(fem-app 'fem_stTs
						(list 'anlr (hs nE) (list 'cv_trD (hs nE) 'anllr '(La1i (ax_mp fe_hzW anr)))
							(hs (list 'Lsyl 'anl oct)) (hs (list 'Lsyl 'anr oct)))))
				(define agr (list 'Lsyl 'fgms_agr ts))
				(define hr2 (fem-app 'fgm_hrStore (list (hs hr) 'anlr (hs nE) 'anllr (hs nV))))
				(define close
					`(fgms_close ,(hs (up '(Lsyl anlr anr))) (sylc fg_fctxAgr ,(hs (up (fgd-a 1))) ,agr)
						,(fem-app 'fg_locsAgr (list (hs (up (fgd-a 2))) (hs nf) agr))
						,(fem-app 'fg_lctxAgr
							(list (hs (up (fgd-a 3))) agr (hs nc) (list 'sylc 'pAddNat (hs nf) (hs nl))))
						,(fem-app 'fg_segAgr (list (hs s2) (hs nb) agr)) ,(hs nb)
						(sylc fgms_world ,ts ,(hs world)) ,hr2 ,(hs 'anrl) ,(hs 'anrr)
						,(hs (up (list 'Lsyl 'anl (list 'Lsyl 'fg_ctPeak ct)))) ,(hs (up (fgd-a 5))) ,(hs hR)
						,(fem-up nxhit 2) (La1i ws_setSet) anr (La1i mEqId) ,(hs rg2)
						(sylc fgms_storeSet ,(hs nE) ,(hs nV)))) (define hh (one (up has)))
				(define hit
					`(fgms_okHit ,hh ,hitRun ,ex (sylc fgd_cfgSet ,(one sR) ,(one rg2)) (exp (exp ,close))))
				(define miss `(fgm_okMiss ,hh ,missRun ,nxmiss))
				(finish
					`(Lmpd (Lsyl anr ,iv)
						(sem_eexd
							(exp
								(Lmpd (Lsyl anr anr) (Lsyl (sem_eexd (exp (casesd (exp ,hit) (exp ,miss)))) (iand anl (Lsyl anl anr))))))))))
		(define (fgm-storePf%m fgd-x fgd-a fgd-hr finish)
			(mm1-lazy
				(tac-bind
					(tac-bind (mm1-call fgd-x 1)
						(lambda (%v5) (tac-return (list 'sylc 'fgd_codeOf 'anlr %v5))))
					(lambda (eqC)
						(tac-bind
							(tac-bind (mm1-call fgd-a 8)
								(lambda (%v6) (tac-return (list 'mpbid (list 'Lsyl 'fek_elEq eqC) %v6))))
							(lambda (sub)
								(tac-bind (tac-bind (mm1-call fgd-a 4) (lambda (%v7) (tac-return (list 'mpbid (list 'Lsyl 'fgd_ctC eqC) %v7)))) (lambda (ct) (let ((iv (list 'Lsyl 'fg_ctStore ct))) (let ((sr (list 'Lsyl 'fg_subRest sub))) (let ((tmpl `(mEqTrd (sylc fg_tmplStore (Lsyl anllr ,sr) (Lsyl anlr ,sr)) (Lsyl fgr_tStore1 (Lsyl fgm_lit (Lsyl anl ,iv)))))) (let ((blk `(mpbid (Lsyl fgd_blkC (Lsyl Teqcom ,eqC)) (mpbid (Lsyl fgd_blkT ,tmpl) (Lsyl anr (sylc fg_blkSub anll ,sub)))))) (tac-bind (tac-bind (mm1-call fgd-x 2) (lambda (%u8) (tac-bind (mm1-call fgd-x 4) (lambda (%u9) (tac-bind (mm1-call fgd-a 8) (lambda (%u10) (tac-return `(Lmpd ,%u8 (Lmpd ,%u9 (Lmpd (La1i ws_setSet) (Lsyl fgd_hasCfg (Lsyl fg_hasSub ,%u10)))))))))))) (lambda (has) (letrec ((up (lambda (p) (fem-up p 2)))) (letrec ((one (lambda (p) (list 'anwl p)))) (letrec ((sel (lambda (n k p) (list 'Lsyl (irt-pj n k) p)))) (tac-bind (tac-bind (tac-bind (mm1-call fgd-a 1) (lambda (%v11) (tac-return (up %v11)))) (lambda (%v14) (tac-bind (tac-bind (mm1-call fgd-a 2) (lambda (%v12) (tac-return (up %v12)))) (lambda (%v15) (tac-bind (tac-bind (mm1-call fgd-a 3) (lambda (%v13) (tac-return (up %v13)))) (lambda (%v16) (tac-return (list 'fgd_lcN (up 'anll) (up '(Lsyl anlr anr)) %v14 %v15 %v16)))))))) (lambda (ln) (let ((nb (sel 8 2 (list 'Lsyl 'anr ln)))) (let ((nf (sel 3 1 (list 'Lsyl 'anl ln)))) (let ((nc (sel 3 2 (list 'Lsyl 'anl ln)))) (let ((nl (sel 3 3 (list 'Lsyl 'anl ln)))) (tac-bind (tac-bind (tac-bind (mm1-call fgd-a 6) (lambda (%v17) (tac-return (up %v17)))) (lambda (%v18) (tac-return (list 'mpbid '(Lsyl fgb_segA (Lsyl anl anlr)) %v18)))) (lambda (seg) (let ((tys '(Lsyl anr anlr))) (let ((p1 (fgms-pop seg (list 'Lsyl '(fg_tysCons (orl mEqId)) tys) nb))) (let ((s1 (sel 5 5 p1))) (let ((p2 (fgms-pop s1 tys nb))) (let ((s2 (sel 5 5 p2))) (let ((eq2 (fgms-inc nb (fgms-len s2) (sel 5 3 p2)))) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call fgd-a 7) (lambda (%v19) (tac-return (up %v19)))) (lambda (%v20) (tac-return (list 'Lsyl 'Teqcom %v20)))) (lambda (%v21) (tac-return (list 'mEqTrd (fgms-inc nb (fgms-len s1) (sel 5 3 p1)) %v21)))) (lambda (eq1) (tac-bind (tac-bind (mm1-call fgd-x 4) (lambda (%v22) (tac-return (up %v22)))) (lambda (regs) (let ((w1 `(sylc fgd_w64Pred (sylc pAddNat ,nb ,(fgms-len s1)) (mpbird (Lsyl fgd_w64Cong ,eq1) (Lsyl an3l ,regs))))) (let ((w2 `(sylc fgd_w64Pred (sylc pAddNat ,nb ,(fgms-len s2)) (mpbird (Lsyl fgd_w64Cong ,eq2) ,w1)))) (let ((rg2 `(iand (iand (iand ,w2 (Lsyl anllr ,regs)) (Lsyl anlr ,regs)) (Lsyl anr ,regs)))) (let ((val32 (list 'Lsyl 'fg_vtI32 (sel 5 2 p1)))) (let ((adr32 (list 'Lsyl 'fg_vtI32 (sel 5 2 p2)))) (let ((off32 (up (list 'Lsyl 'anl iv)))) (let ((pageW '(La1i fe_hzW))) (let ((mul '(La1i (ax_mp fg_word32 Teqcom)))) (let ((nE `(sylc pAddNat (Lsyl anl ,adr32) (Lsyl anl ,off32)))) (let ((nV (list 'Lsyl 'anl val32))) (let ((oct (list 'Lsyl 'anl (list 'Lsyl 'fem_rem nV)))) (let ((hr (up fgd-hr))) (let ((heap (list 'Lsyl 'anl hr))) (let ((irel (list 'Lsyl 'fgm_in (up 'anll)))) (let ((v1eq `(mEqTrd (sylc ws_atEq ,(sel 5 1 p1) (La1i mEqId)) (sylc ws_atConsS (La1i pZeroNat) (Lsyl fg_stkSeq (Lsyl anl (Lsyl fg_segLen ,s1))))))) (tac-bind (tac-bind (tac-bind (mm1-call fgd-x 1) (lambda (%u23) (tac-return `(Lsyl ws_nextCong (mEqTrd ,%u23 (ws_runEqd ,eqC (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId) (La1i mEqId))))))) (lambda (%v24) (tac-return (up %v24)))) (lambda (nx) (let ((nxhit `(mEqTrd ,(one nx) (sylc fgms_nextHit ,(one v1eq) (mpbid ,(one irel) anr))))) (let ((nxmiss `(mEqTrd ,(one nx) (sylc fgms_nextMiss ,(one v1eq) (mtd anr (bi2d ,(one irel))))))) (letrec ((run (lambda (th args) (fem-app th (map one args))))) (let ((bb (up blk))) (let ((ss '(La1i ws_setSet))) (tac-bind (tac-bind (mm1-call fgd-x 2) (lambda (%v25) (tac-return (up %v25)))) (lambda (cfg) (tac-bind (tac-bind (mm1-call fgd-x 3) (lambda (%v26) (tac-return (up %v26)))) (lambda (world) (let ((sR (up (list 'Lsyl 'anlr sr)))) (let ((hR (up (list 'Lsyl 'anr sr)))) (let ((cv (sel 5 4 p1))) (let ((ca (sel 5 4 p2))) (let ((id '(La1i mEqId))) (let ((hitRun (fem-go (run 'fe_rStoreHit (list bb ss cfg regs (list 'Lsyl 'anl world) sR (list 'Lsyl 'fg_hasSub hR) eq1 w1 eq2 w2 cv mul nV (list 'Lsyl 'anr val32) ca mul (list 'Lsyl 'anl adr32) (list 'Lsyl 'anr adr32) off32 id pageW)) (list 'anr (one heap) id)))) (let ((missRun (fem-go (run 'fe_rStoreMiss (list bb ss cfg regs sR eq1 w1 eq2 w2 cv (list 'Lsyl 'fg_wordVt (sel 5 2 p1)) ca mul (list 'Lsyl 'anl adr32) (list 'Lsyl 'anr adr32) off32 id pageW)) '(anr)))) (let ((ex (fem-app 'fgms_sokEx (list (one heap) (one nE) 'anr pageW (one (list 'Lsyl 'anl oct)) (one (list 'Lsyl 'anr oct)))))) (letrec ((hs (lambda (p) (fem-up p 3)))) (let ((ts (fem-app 'fem_stTs (list 'anlr (hs nE) (list 'cv_trD (hs nE) 'anllr '(La1i (ax_mp fe_hzW anr))) (hs (list 'Lsyl 'anl oct)) (hs (list 'Lsyl 'anr oct)))))) (let ((agr (list 'Lsyl 'fgms_agr ts))) (let ((hr2 (fem-app 'fgm_hrStore (list (hs hr) 'anlr (hs nE) 'anllr (hs nV))))) (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call fgd-a 1) (lambda (%v27) (tac-return (up %v27)))) (lambda (%v28) (tac-return (hs %v28)))) (lambda (%u29) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call fgd-a 2) (lambda (%v30) (tac-return (up %v30)))) (lambda (%v31) (tac-return (hs %v31)))) (lambda (%v32) (tac-return (list %v32 (hs nf) agr)))) (lambda (%v33) (tac-return (fem-app 'fg_locsAgr %v33)))) (lambda (%u34) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call fgd-a 3) (lambda (%v35) (tac-return (up %v35)))) (lambda (%v36) (tac-return (hs %v36)))) (lambda (%v37) (tac-return (list %v37 agr (hs nc) (list 'sylc 'pAddNat (hs nf) (hs nl)))))) (lambda (%v38) (tac-return (fem-app 'fg_lctxAgr %v38)))) (lambda (%u39) (tac-bind (tac-bind (tac-bind (mm1-call fgd-a 5) (lambda (%v40) (tac-return (up %v40)))) (lambda (%v41) (tac-return (hs %v41)))) (lambda (%u42) (tac-return `(fgms_close ,(hs (up '(Lsyl anlr anr))) (sylc fg_fctxAgr ,%u29 ,agr) ,%u34 ,%u39 ,(fem-app 'fg_segAgr (list (hs s2) (hs nb) agr)) ,(hs nb) (sylc fgms_world ,ts ,(hs world)) ,hr2 ,(hs 'anrl) ,(hs 'anrr) ,(hs (up (list 'Lsyl 'anl (list 'Lsyl 'fg_ctPeak ct)))) ,%u42 ,(hs hR) ,(fem-up nxhit 2) (La1i ws_setSet) anr (La1i mEqId) ,(hs rg2) (sylc fgms_storeSet ,(hs nE) ,(hs nV)))))))))))) (lambda (close) (let ((hh (one (up has)))) (let ((hit `(fgms_okHit ,hh ,hitRun ,ex (sylc fgd_cfgSet ,(one sR) ,(one rg2)) (exp (exp ,close))))) (let ((miss `(fgm_okMiss ,hh ,missRun ,nxmiss))) (mm1-call finish `(Lmpd (Lsyl anr ,iv) (sem_eexd (exp (Lmpd (Lsyl anr anr) (Lsyl (sem_eexd (exp (casesd (exp ,hit) (exp ,miss)))) (iand anl (Lsyl anl anr))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
