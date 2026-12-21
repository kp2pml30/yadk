(define-library (R3.1.3 top block)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top rules) F) R3.1.3/top/rules:)
		(only (backend amd64 step auto) tags-ne)
		(only (model amd64 mem sem) bkM-lt)
		(only (backend amd64 block sNode) bkA bkE))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/block"))
		(import-unit F R3.1.3/top/rules:F)
		(theorem F tm_sigZ () #"tm_sig cz mz"
			(with-dummies () '(iani (iani ir_czIsSet r34t_listCz)
				(ax_mp (! mEqId mz) @ !! iald n @ !! iald y @ exp @ exp @ sylc absurd (Lsyl ordZeroLeast anlr) (Lsyl (r34t_nthLt r34t_listCz) anr)))))
		(theorem F tm_valCong ((X Y class)) #"X = Y -> (bk_valTy X <-> bk_valTy Y)" (proof (by cong)))
		(theorem F tm_sigIs ((S K class)) #"tm_sig S K -> ir_isSet S /\ bk_list S K" (with-dummies (aux1 aux2) 'anl))
		(theorem F tm_sigVal ((S K class) (bound n y set)) #"tm_sig S K -> pNat n -> bk_nth S n y -> bk_valTy y"
			(with-dummies () '(Lsyl (!! eal y) (Lsyl (!! eal n) anr))))
		(theorem F tm_sigS ((S K K2 X class) (hX #"ir_isSet X") (hv #"bk_valTy X") (hs #"tm_sig S K") (eK #"ms K = K2")) #"tm_sig (ir_pair X S) K2"
			(with-dummies () '(iani (iani (ir_pairIsSet hX (anl (tm_sigIs hs))) (ax_mp (r34t_listCons hX (anl (tm_sigIs hs)) (anr (tm_sigIs hs))) (bi1i (r34t_listCongN eK))))
				(ax_mp (! mEqId mz) @ !! iald n @ !! iald y @ exp @ exp @ Lmpd (Lsyl (!! r34t_nthPair k hX (anl (tm_sigIs hs))) anr) @ eord
					(exp @ mpbird (Lsyl tm_valCong anrr) (La1i hv))
					(!! sem_eexd k @ exp @ sylc (ax_mp hs (!! tm_sigVal k y)) (Lsyl indNatCv (Lsyl anl anr)) (Lsyl anrr anr))))))
		(theorem F tm_notMem ((Y class)) #"bk_valTy Y -> ~ Y = ir_tMem ir_w64"
			(let ((no (lambda (k s) `(mpbird (noteqd Teqeq1) (La1i ,(tags-ne k s 2 '(ir_pairIsSet ir_czIsSet ir_catS1)))))))
				(with-dummies () `(eori (eori ,(no 0 'ir_czIsSet) ,(no 0 '(ir_pairIsSet ir_czIsSet ir_catS1))) (!! eex s ,(no 1 'ir_setIsSet))))))
		(theorem F tm_nthCongL ((L K J X class)) #"L = K -> (bk_nth L J X <-> bk_nth K J X)" (proof (by cong)))
		(theorem F tm_fstSnd ((A X class)) #"A = X -> bk_fst (bk_snd A) = bk_fst (bk_snd X)" (proof (by cong)))
		(theorem F tm_sndSnd ((A X class)) #"A = X -> bk_snd (bk_snd A) = bk_snd (bk_snd X)" (proof (by cong)))
		(theorem F tm_lenCong ((A X class)) #"A = X -> bk_len A = bk_len X" (proof (by cong)))
		(theorem F tm_parts ((L J V S B K class) (hV #"ir_isSet V"))
			#"ir_isSet S -> ir_isSet B -> bk_list S K -> bk_at L J = ir_block V S B -> (bk_sig L J = S /\ bk_k L J = K) /\ bk_body L J = B"
			(let*
				((sn '(sylc r34t_fsnd (La1i hV) (sylc ir_pairIsSet an3l anllr)))
					(sg `(mEqTrd (Lsyl tm_fstSnd anr) (mEqTrd (Lsyl xi_k_bk_fst_0 ,sn) (sylc r34t_ffst an3l anllr)))))
				`(exp @ exp @ exp @ iand (iand ,sg (mEqTrd (Lsyl tm_lenCong ,sg) (Lsyl bkS_listLen anlr)))
					(mEqTrd (Lsyl tm_sndSnd anr) (mEqTrd (Lsyl xi_k_bk_snd_0 ,sn) (sylc r34t_fsnd an3l anllr))))))
		# The start of a block: its parameters
		(theorem F tm_envStart ((L D J S K class)) #"tm_sig S K -> bk_sig L J = S -> bk_k L J = K -> tm_env L D J mz mz S"
			(with-dummies (aux1 aux2 aux3)
				'(exp @ exp @ !! iald n @ !! iald y @ exp @ exp @ iand
					(iand (mpbird (Lsyl ordLtCongR (mEqTrd (La1i bkS_enStart) anllr)) (Lmpd anr (Lsyl r34t_nthLt (Lsyl (Lsyl anr tm_sigIs) an4l))))
						(bkS_Tsyl3 p4cS_tyParam anlr (mpbird (Lsyl ordLtCongR anllr) (Lmpd anr (Lsyl r34t_nthLt (Lsyl (Lsyl anr tm_sigIs) an4l))))
							(mpbird (Lsyl tm_nthCongL an3lr) anr)))
					(exp @ sylc absurd (Lsyl (Lsyl tm_notMem (bkS_Tsyl3 (!! tm_sigVal n y) an4l anlr anr)) anl) anr))))
		# Fewer nodes than `bk_fs` on the spine and in every group
		(def F tm_small ((L J class) (dummy m set)) wff
			#"paLT (bk_n L J) bk_fs /\ A. m (word_below (ms (bk_n L J)) m -> paLT (bk_gl L J m) bk_fs)")
		(theorem F tm_gokKind ((L D J M class))
			#"tm_gok L D J M -> (bk_isOp (bk_node L J M mz) \/ bk_isEff (bk_node L J M mz)) \/ bk_isBr (bk_node L J M mz)"
			(with-dummies (aux1 aux2) '(Lsyl (eori (Lsyl orl p4cL_midKind) (Lsyl orr (!! eximi x @ !! eximi b @ !! eximi c anll))) anl)))
		(theorem F tm_glLt ((L J M class)) #"tm_gl L J M -> paLT (bk_gl L J M) bk_fs"
			'(!! eex g @ mpbird (Lsyl word_ltCongL (Lsyl xi_glUniq anl)) anr))
		(theorem F tm_allChain ((L D J N class)) #"pNat N -> p4c_endOk L J N mz -> tm_all L D J mz N -> bk_chain L J N"
			(with-dummies ()
				'(exp @ exp @ iand anll @ iand (Lsyl p4cL_endOkEnd anlr) @ !! iald i @ exp @ Lsyl tm_gokKind @
					Lmpd (Lsyl ordZeroLeast (word_belowNat anr)) (Lmpd anr (Lsyl (!! eal i) anlr)))))
		(theorem F tm_endGl ((L J M class)) #"bk_isEnd (bk_node L J M mz) -> bk_gl L J M = u1"
			(with-dummies (aux1)
				'(Lsyl xi_glUniq @ Lsyl orl @ iand (casesd (exp @ sylc bkL_endNot anl (Lsyl orr anr)) (La1i Lid)) (La1i mEqId))))
		(theorem F tm_glCong ((L J M M2 class)) #"M = M2 -> bk_gl L J M = bk_gl L J M2" (proof (by cong)))
		(def F local tm_nodes ((L D J class) (dummy m n set)) wff
			#"E. n bk_chain L J n /\ (p4c_endOk L J (bk_n L J) mz /\ A. m (word_below (bk_n L J) m -> p4c_grpOk L D J m))")
		(theorem F tm_allNodes ((L D J N class)) #"pNat N -> paLT N bk_fs -> p4c_endOk L J N mz -> tm_all L D J mz N -> tm_nodes L D J /\ tm_small L J"
			(let*
				((ch '(bkS_Tsyl3 tm_allChain an3l anlr anr)) (nis `(Lsyl xi_nUniq ,ch))
					(node (lambda (below h) `(Lmpd (Lsyl ordZeroLeast (word_belowNat ,below)) @ Lmpd ,below @ Lsyl (!! eal m) (Lsyl anr ,h)))))
				`(exp @ exp @ exp @ iand
					(iand (!! tm_exI n (Lsyl (!! eximi n anr) an3l) @ mpbird (Lsyl xi_k_bk_chain_2 anr) (Lsyl ,ch anl))
						(iand (mpbird (tm_endCong ,nis (La1i mEqId)) anlr)
							(!! iald m @ exp @ Lsyl anl ,(node `(mpbid (Lsyl xBelowBound (Lsyl ,nis anl)) anr) 'anl))))
					(iand (mpbird (Lsyl word_ltCongL ,nis) anllr)
						(!! iald m @ exp @ Lmpd
							(bkS_Tsyl3 bkS_LltSucc (word_belowNat anr) (Lsyl an3l anl) (Lsyl anr (mpbid (Lsyl xBelowBound (Tsuceqd (Lsyl ,nis anl))) anr))) @ eord
							(exp @ mpbird (Lsyl word_ltCongL (mEqTrd (Lsyl tm_glCong anr) (Lsyl tm_endGl (Lsyl p4cL_endOkEnd (Lsyl anlr anll))))) (La1i ,(bkM-lt 1 64)))
							(exp @ Lsyl tm_glLt @ Lsyl anr ,(node '(iand (Lsyl anl anlr) anr) 'anll)))))))
		(theorem F tm_tailNodes ((L D J W class) (nW #"pNat W") (lW #"paLT W bk_fs")) #"tm_tail L D J mz W -> tm_nodes L D J /\ tm_small L J"
			(with-dummies () '(!! eex n @ Lmpd anr @ Lmpd anlr @
				sylc tm_allNodes an3l (bkS_Tsyl3 ordTrans an3l (mpbid (La1i (ordLtCongR (Tadd01 nW))) anllr) (La1i lW)))))
		(def F local tm_sigAll ((S K class) (dummy i t set)) wff #"bk_list S K /\ A. i (word_below K i -> E. t (bk_nth S i t /\ bk_valTy t))")
		(theorem F tm_sigAllI ((S K class)) #"tm_sig S K -> tm_sigAll S K"
			(with-dummies () '(iand (Lsyl anr tm_sigIs) @ !! iald i @ exp @ Lmpd (bkS_Tsyl3 (!! bkS_listNth t) (Lsyl (Lsyl anr tm_sigIs) anl) (word_belowNat anr) (Lsyl anr anr)) @
				!! eximd t @ exp @ iand anr (bkS_Tsyl3 (!! tm_sigVal i t) anll (word_belowNat anlr) anr))))
		(theorem F tm_sigAllCong ((G wff) (S K S2 K2 class) (hS #"G -> S = S2") (hK #"G -> K = K2")) #"G -> (tm_sigAll S K <-> tm_sigAll S2 K2)" (proof (by cong)))
		(theorem F tm_exBlock ((X V S B class) (bound v s b set)) #"(ir_isSet V /\ ir_isSet S) /\ ir_isSet B -> X = ir_block V S B -> E. v E. s E. b X = ir_block v s b"
			'(exp @ !! tm_exI v (Lsyl anll anl) @ !! tm_exI s (Lsyl anlr anll) @ !! tm_exI b (Lsyl anr an3l) @
				mEqTrd (Lsyl anr (Lsyl anll anl)) @ opsSym @ sylc ir_pairEq anllr @ sylc ir_pairEq anlr anr))
		# A block whose tree follows the rules from its signature is supported and small
		(theorem F tm_blockI
			((P wff) (L D J V S B K W class) (hV #"ir_isSet V") (hs #"tm_sig S K") (nK #"pNat K") (nW #"pNat W") (lW #"paLT W bk_fs") (ha #"P -> bk_at L J = ir_block V S B") (hb #"P -> tm_sp L D J K S B W"))
			#"P -> p4c_blockOk L D J /\ tm_small L J"
			(let*
				((sB '(Lsyl tm_spSet hb)) (sS '(La1i (anl (tm_sigIs hs)))) (pt `(Lmpd ha (bkS_Tsyl3 (tm_parts hV) ,sS ,sB (La1i (anr (tm_sigIs hs))))))
					(sg `(Lsyl anll ,pt)) (k `(Lsyl anlr ,pt))
					(body `(Lsyl (tm_tailNodes nW lW) (Lmpd (bkS_Tsyl3 tm_envStart (La1i hs) ,sg ,k) (Lmpd (mEqTrd (La1i bkS_enStart) ,k)
						(Lmpd (mEqTrd (La1i bkS_nodeStart) (Lsyl anr ,pt)) (sylc tm_spUse hb (La1i pZeroNat))))))))
				(with-dummies (aux1 aux2 aux3 aux4)
					`(iand (iand (iand (sylc (!! tm_exBlock v s b) (iand (iand (La1i hV) ,sS) ,sB) ha) (mpbird (tm_sigAllCong ,sg ,k) (La1i (tm_sigAllI hs)))) (Lsyl anl ,body))
						(Lsyl anr ,body)))))))
