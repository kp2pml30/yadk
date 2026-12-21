# Transpiled once from R3.1.3/backend/refMem.mm1 at 53d8059; this is the source
(define-library (backend amd64 layout refMem)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 layout frame) F) backend/amd64/layout/frame:)
		(prefix (only (frontend wasm instr memFacts) F) frontend/wasm/instr/memFacts:))
	(export F)
	(begin
		(define F (unit "backend/amd64/layout/refMem"))
		(import-unit F backend/amd64/layout/frame:F)
		(import-unit F frontend/wasm/instr/memFacts:F)
		# The fixed source heap occupies [H,H+Z) inside a possibly longer native image
		(def F p4_fits ((H Z N class) (dummy t set)) wff #"E. t (finiteNat t /\ pAdd (pAdd H Z) t = N)")
		(def F p4_matches ((N H Z class) (w set) (M class) (dummy i set)) wff
			#"((bytes_seq M N /\ p4_fits H Z N) /\ fe_heap Z w) /\ A. i (word_below Z i -> fe_hb w i (x_at M (pAdd H i)))")
		(theorem F p4R_seq ((M W A B N class) (s #"bytes_seq M N") (wr #"p4_wr8 M A B W")) #"bytes_seq W N"
			(with-dummies (aux1 aux2) '(mpbi (xSqCong (Teqtr (ax_mp wr anllr) (x_seqLength s))) (ax_mp wr an3l))))
		(theorem F p4R_target ((M W Q B class) (n #"pNat Q") (wr #"p4_wr8 M (x_addr Q) B W")) #"x_at W Q = B"
			(with-dummies (aux1)
				'(Teqtr (Teqcom (x_atMapped n))
					(Teqtr (Teqcom (wrW_byteCong (Tadd0 (pAddNat tu400000 n)))) (ax_mp (ax_mp wr anlr) anr)))))
		(theorem F p4R_outside
			((G wff) (Q A class) (q #"G -> pNat Q") (a #"G -> pNat A") (ne #"G -> ~ Q = A"))
			#"G -> paLT Q A \/ ~ paLT Q (pAdd A u1)"
			'(casesd
				(exp @ orld @ Lmpd
					(Lmpd (mpbid (Lsyl ordLtCongR (Lsyl bkS_fadd1 (anwl a))) anr)
						(sylc xi_ltSuccOr (anwl q) (anwl a))) @ eord (exp (sylc absurd (anwll ne) anr))
					(La1i Lid)) (exp @ orrd anr)))
		(theorem F p4R_outSet ((M W Q B class) (bound i set) (q #"pNat Q") (wr #"p4_wr8 M (x_addr Q) B W"))
			#"pNat i -> ~ i = Q -> x_at W i = x_at M i"
			(let* ((off '(La1i (x_offsetAddr q))))
				`(exp
					(Lmpd
						(mpbird (oreqd (Lsyl ordLtCongR ,off) (noteqd (Lsyl ordLtCongR (Lsyl Taddeq1 ,off))))
							(p4R_outside anl (La1i q) anr)) (Lsyl (ax_mp (ax_mp wr anr) eal) anl)))))
		(theorem F p4R_out ((M W Q B I class) (q #"pNat Q") (wr #"p4_wr8 M (x_addr Q) B W"))
			#"pNat I -> ~ I = Q -> x_at W I = x_at M I"
			'(exp @ !! opsUseNat i anl @ mEqTrd (Lsyl x_atCong (opsSym anrr)) @ mEqTrd
				(Lmpd (mpbird (noteqd (Lsyl Teqeq1 anrr)) (anwl anr))
					(Lsyl (p4R_outSet q wr) (Lsyl indNatCv anrl))) (Lsyl x_atCong anrr)))
		(theorem F p4R_hbQ ((w set) (Q Q2 B class)) #"Q = Q2 -> (fe_hb w Q B <-> fe_hb w Q2 B)"
			'(!! exeqd aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux4 @ aneq1d @ aneq1d @ aneq1d @ aneq2d @ Lsyl ir_eqeq2 Lid))
		(theorem F p4R_point
			((M W N H Z E B class) (w d set) (bound i set) (old #"p4_matches N H Z w M") (h #"pNat H")
				(e #"pNat E") (lim #"paLT E word_mod64") (b #"pNat B") (oct #"paLT B word_mod8")
				(st #"fe_st w E B d") (wr #"p4_wr8 M (x_addr (pAdd H E)) B W"))
			#"word_below Z i -> fe_hb d i (x_at W (pAdd H i))"
			(mm1-proof
				(let*
					((ni '(Lsyl indNatCv anl)) (nq '(pAddNat h e)) (hit '(fe_stHb st e lim b oct))
						(away '(fe_stAway st e lim b oct)) (val '(p4R_target (pAddNat h e) wr)))
					(refine
						`(casesd
							(exp
								(mpbird (Lsyl p4R_hbQ anr) (mpbird (Lsyl fem_hbCongB (mEqTrd (Lsyl x_atCong (Lsyl Taddeq2 anr)) (La1i ,val))) (La1i ,hit))))
							(exp
								(mpbird (Lsyl ,away anr) (mpbird (Lsyl fem_hbCongB (Lmpd (mtd anr (Lmpd (La1i h) (sylc word_cancel (anwl ,ni) (La1i e)))) (Lsyl (p4R_out ,nq wr) (sylc pAddNat (La1i h) (anwl ,ni))))) (Lsyl (ax_mp (ax_mp old anr) (!! eal i)) anl)))))))))
		# Every permitted native byte write preserves the relation with every YAIR single-byte update
		(theorem F pub p4_refStore
			((M W N H Z E B class) (w d set) (old #"p4_matches N H Z w M") (h #"pNat H") (e #"pNat E")
				(hit #"paLT E Z") (z #"ws_w64 Z") (b #"pNat B") (oct #"paLT B word_mod8")
				(st #"fe_st w E B d") (wr #"p4_wr8 M (x_addr (pAdd H E)) B W"))
			#"p4_matches N H Z d W"
			(with-dummies (aux1 aux2 aux3)
				'(iani
					(iani (iani (p4R_seq (ax_mp old an3l) wr) (ax_mp old anllr))
						(fe_stHeap st (ax_mp old anlr) e hit z b oct))
					(!! ax_gen i @ !! p4R_point i old h e (ordTrans e hit (ax_mp z anr)) b oct st wr))))
		# A native write at a valid offset has a logical successor; its effect operands are value,address,handle,world
		(theorem F pub p4_refStoreReady
			((M N H Z E B P class) (w set) (old #"p4_matches N H Z w M") (e #"pNat E") (hit #"paLT E Z")
				(z #"ws_w64 Z") (b #"pNat B") (oct #"paLT B word_mod8"))
			#"fem_sok P B E w"
			(with-dummies (aux1) '(fem_sokI (ax_mp old anlr) e hit z b oct)))
		(theorem F pub p4_refStoreResult
			((w d f q set) (E B class) (e #"pNat E") (b #"pNat B") (eff #"f = ir_eStore8")
				(args #"q = ir_pair B (ir_l3 E fe_hM w)"))
			#"ir_effR word_V f q d <-> fe_st w E B d"
			'(fem_effRSt (ws_natSet b) (ws_natSet e) eff args))
		# At a ready read, the native fetched octet is exactly the result of the YAIR operation
		(theorem F pub p4_refLoad
			((M N H Z P class) (w set) (bound e set) (old #"p4_matches N H Z w M") (h #"pNat H")
				(hit #"word_below Z e") (z #"ws_w64 Z"))
			#"x_fetch M (x_addr (pAdd H e)) /\ fer_op word_V P ir_fLoad8 (ir_l3 e fe_hM w) (x_byte M (x_addr (pAdd H e)))"
			(mm1-proof
				(let* ((e '(indNatCv (ax_mp hit anl))))
					(let*
						((q `(pAddNat h ,e))
							(lim `(ax_mp tru (bkM_addLtD (La1i h) (La1i ,e) (La1i (ax_mp hit anr))))))
						(with-dummies (aux1 aux2)
							`(iani
								(ax_mp (wrW_fetchAt (ax_mp old an3l) ,q (wrW_ltLe ,q ,lim (ax_mp old anllr)) mEqId mEqId) anl)
								(fem_opLoad (mpbir (fem_hbCongB (x_atMapped ,q)) (ax_mp hit (ax_mp (ax_mp old anr) (!! eal e)))) ,e (ordTrans ,e (ax_mp hit anr) (ax_mp z anr)))))))))))
