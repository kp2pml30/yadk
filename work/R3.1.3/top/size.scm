(define-library (R3.1.3 top size)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 top accept) F) R3.1.3/top/accept:)
		(only (model amd64 mem sem) bkM-add bkM-lt bkM-mul bkM-nat bkM-suc)
		(only (R3.1.3 stagebe R3.2.3 bk sNode) bkA bkE))
	(export F)
	(begin
		(define F (unit "R3.1.3/top/size"))
		(import-unit F R3.1.3/top/accept:F)
		# `G -> ws_le A 512` from `e`, `G -> A = n`
		(define (is n e) `(mpbird (Lsyl word_ltCongL ,e) (La1i (ax_mp ,(bkM-lt n 513) (bi2i (ordLtCongR ,(bkM-suc 512)))))))
		(define (alternatives or hs) (if (null? (cdr hs)) (car hs) (list or (alternatives or (cdr hs)) (car hs))))
		# An immediate takes 2 slots
		(theorem F tm_immLe ((L D J M T V class) (f a k set)) #"p4c_immV L D f V /\ a = cz -> bk_node L J M T = ir_op f a k -> ws_le (p4c_size L J M T) u200"
			`(exp ,(is 2 '(sylc p4c_sizeImm anr anl))))
		(theorem F tm_binLe ((L J M T class) (bound f a k x y set))
			#"bk_node L J M T = ir_op f a k /\ a = ir_l2 x y -> f = ir_fEq64 \/ f = ir_fAdd64 \/ f = ir_fSub64 \/ f = ir_fLtU64 -> ws_le (p4c_size L J M T) u200"
			(let ((n '(Lsyl (mEqTrd anl (bkS_n3Eq (La1i mEqId) anr (La1i mEqId))) anl)))
				`(exp @ Lmpd anr ,(alternatives 'eord
					(map (λ (x) `(exp ,(is (cadr x) `(sylc (!! ,(car x) f x y k) (anwl ,n) ,(caddr x)))))
						'((p4cU_size 14 anr) (p4cP3_szAS 4 (Lsyl orr anr)) (p4cP3_szAS 4 (Lsyl orl anr)) (p4cP3_szEq 7 anr)))))))
		(theorem F tm_op0Le ((L D J M T class)) #"p4c_op0 L D J M T -> ws_le (p4c_size L J M T) u200"
			(with-dummies (aux1 aux2 aux3) `(!! eex f @ !! eex a @ !! eex k @ imp @ Lcom12 @ Lsyl ,(alternatives 'eori
				(list `(!! eex e @ exp ,(is 9 '(Lsyl (!! p4c_sizeGet f2) (mEqTrd anr (bkS_n3Eq (Lsyl anl anl) (La1i mEqId) (La1i mEqId))))))
					'(!! eex h @ !! eex e @ Lsyl (! tm_immLe _ D _ _ _ _ _ _ _) @ Lsyl (anim1 (!! p4cI_immT h e)) anl)
					'(!! eex v @ !! eex s @ Lsyl (! tm_immLe _ D _ _ _ _ _ _ _) @ Lsyl (anim1 (!! p4cI_immA v s)) anl)
					'(imp @ Lcom12 @ !! eex x @ !! eex y @ exp @ exp @ sylc (!! tm_binLe f a k x y) (iand anr (Lsyl anl anll)) anlr)
					'(!! eex l @ Lsyl (! tm_immLe _ D _ _ _ _ _ _ _) @ Lsyl (anim1 (Lsyl p4cI_immC orr)) anl)
					'(!! eex l @ Lsyl (! tm_immLe _ D _ _ _ _ _ _ _) @ Lsyl (anim1 (Lsyl p4cI_immC orl)) anl))) anr)))
		(theorem F tm_eff0Le ((L J M T class)) #"p4c_eff0 L J M T -> ws_le (p4c_size L J M T) u200"
			(with-dummies (aux1 aux2 aux3) `(!! eex f @ !! eex a @ !! eex k @ imp @ Lcom12 @ !! eex e @ exp
				,(is 9 '(Lsyl p4c_sizeSet (mEqTrd anr (bkS_n3Eq (Lsyl anl anl) (La1i mEqId) (La1i mEqId))))))))
		(theorem F tm_unLe ((L J M T class) (f a k x set)) #"p4c_unary f -> a = ir_l1 x -> bk_node L J M T = ir_op f a k -> ws_le (p4c_size L J M T) u200"
			`(exp @ exp ,(is 3 '(Lsyl p4cB_unSize (iand (mEqTrd anr (bkS_n3Eq (La1i mEqId) anlr (La1i mEqId))) anll)))))
		(theorem F tm_op1Le ((L D J M T class)) #"p4c_op1 L D J M T -> ws_le (p4c_size L J M T) u200"
			(let ((un (λ (u) `(imp @ Lcom12 @ !! eex x @ Lsyl (Lcom12 (Lsyl tm_unLe ,u)) anl))))
				(with-dummies (aux1 aux2) `(!! eex f @ !! eex a @ !! eex k @ imp @ Lcom12 @ Lsyl ,(alternatives 'eori (list
					`(imp @ Lcom12 @ !! eex x @ !! eex y @ exp @ exp
						,(is 18 '(Lsyl p4cB_bySize (Lsyl orl (iand anr (iand anlr (Lsyl anl anll)))))))
					(un '(Lsyl orl orr)) (un '(eori (Lsyl orl orl) orr))
					`(!! eex h @ exp ,(is 2 '(Lsyl p4c_sizeMem (mEqTrd anr (bkS_n3Eq (Lsyl anl (Lsyl anl anl)) (Lsyl anr (Lsyl anl anl)) (La1i mEqId)))))))) anr))))
		(theorem F tm_eff1Le ((L D J M T class)) #"p4c_eff1 L D J M T -> ws_le (p4c_size L J M T) u200"
			(with-dummies (aux1) `(!! eex f @ !! eex a @ !! eex k @ imp @ Lcom12 @ imp @ Lcom12 @ !! eex x @ !! eex y @ !! eex z @ exp @ exp
				,(is 18 '(Lsyl p4cB_bySize (Lsyl orr (Lsyl (!! iex z) (iand anr (iand anlr (Lsyl anl anll))))))))))
		(theorem F tm_leWs ((A B class)) #"pNat A -> word_le A B -> ws_le A B"
			(with-dummies () '(!! sem_eexd k @ exp @ mpbid (Lsyl ordLtCongR (Lsyl Tsuceq (Lsyl anr anr))) (fgl_nLeAdd anl (Lsyl indNatCv (Lsyl anl anr))))))
		# A jump has at most 64 arguments
		(theorem F tm_jumpLe ((L J M T class) (x a s set))
			#"bk_node L J M T = ir_jmp x a -> bk_list a (bk_len s) /\ ~ paLT bk_fs (pAdd (bk_en L J M T) (bk_len s)) -> ws_le (p4c_size L J M T) u200"
			(let*
				((n64 (bkM-nat 64)) (nl '(La1i bkL_lenNat)) (en '(La1i bkS_enNat)) (sum `(sylc pAddNat ,en ,nl))
					(le `(mpbird (Lsyl word_ltCongL (Lsyl bkS_listLen anrl)) (fgl_nLeTr ,nl ,sum (fgl_nLeAddL ,en ,nl)
						(sylc tm_leWs ,sum (r34h_nlt (La1i ,n64) ,sum anrr))))))
				`(exp @ mpbird (Lsyl word_ltCongL (Lsyl p4c_sizeJmp anl)) @
					fgl_nLeTr (La1i (pAddNat (pMulNat ,(bkM-nat 4) bkL_lenNat) ,(bkM-nat 2))) (La1i (pAddNat (pMulNat ,(bkM-nat 4) ,n64) ,(bkM-nat 2)))
						(fgl_nLeAddR (La1i (pMulNat ,(bkM-nat 4) bkL_lenNat)) (La1i (pMulNat ,(bkM-nat 4) ,n64)) (La1i ,(bkM-nat 2)) (fgl_nLeMul ,nl (La1i ,n64) (La1i ,(bkM-nat 4)) ,le))
						,(is 258 `(La1i (Teqtr (Taddeq1 ,(bkM-mul 4 64)) ,(bkM-add 256 2)))))))
		(theorem F tm_endLe ((L J M T class)) #"p4c_endOk L J M T -> ws_le (p4c_size L J M T) u200"
			(with-dummies (aux1 aux2 aux3 aux4) `(eori (!! eex x ,(is 3 '(Lsyl p4c_sizeExit anl)))
				(!! eex x @ !! eex a @ imp @ Lcom12 @ !! eex s @ exp @ sylc tm_jumpLe anr (Lsyl anl (Lsyl anr anl))))))
		(theorem F tm_nodeLe ((L D class) (j M T set))
			#"p4c_src L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> ws_le (p4c_size L j M T) u200"
			(with-dummies () (bkE 4 `(Lmpd ,(fold (λ (acc i) `(Lmpd ,(bkA 4 i) ,acc)) `(Lsyl (!! p4c_kind x b c) ,(bkA 4 1)) '(2 3 4)) (La1i (eori (eori
				(Lsyl (eori (eori (! tm_op0Le _ D _ _ _) tm_eff0Le) (eori (! tm_op1Le _ D _ _ _) (! tm_eff1Le _ D _ _ _))) anl)
				(Lsyl (!! eex x @ !! eex b @ !! eex c ,(is 6 '(Lsyl p4c_sizeBr anl))) anr)) (Lsyl tm_endLe anl)))))))
		(theorem F tm_ltWs ((A B class)) #"pNat A -> pNat B -> paLT A B -> ws_le A B"
			'(exp @ exp @ bkS_Tsyl3 ordTrans anll anr (Lsyl ordLtSuccSelf anlr)))
		(theorem F tm_addLe ((G wff) (A B C E class) (nA #"G -> pNat A") (nB #"G -> pNat B") (nC #"G -> pNat C") (nE #"G -> pNat E") (hA #"G -> ws_le A C") (hB #"G -> ws_le B E"))
			#"G -> ws_le (pAdd A B) (pAdd C E)"
			'(fgl_nLeTr (sylc pAddNat nA nB) (sylc pAddNat nC nB) (fgl_nLeAddR nA nC nB hA)
				(mpbird (sylc ws_leCong (Daddcom nC nB) (Daddcom nC nE)) (fgl_nLeAddR nB nE nC hB))))
		# A prefix sum of terms of at most `C`
		(def F local tm_cap ((F C X class)) wff #"pNat (x_at F X) /\ ws_le (x_at F X) C")
		(def F local tm_caps ((F N C class) (dummy i set)) wff #"(pNat C /\ pNat N) /\ A. i (word_below N i -> tm_cap F C i)")
		(def F local tm_sumP ((F N C X class)) wff #"ws_le X N -> ws_le (bk_sum F X) (pMul X C)")
		(theorem F tm_capCong ((F C X Y class)) #"X = Y -> (tm_cap F C X <-> tm_cap F C Y)" (proof (by cong)))
		(theorem F tm_sumPCong ((F N C X Y class)) #"X = Y -> (tm_sumP F N C X <-> tm_sumP F N C Y)" (proof (by cong)))
		(theorem F tm_capAt ((F N C class) (y set)) #"tm_caps F N C -> word_below N y -> tm_cap F C y"
			(with-dummies () '(Lsyl (!! get i @ bi1d @ imeqd xBelowIdx (Lsyl tm_capCong (bi2i mSetEq))) anr)))
		(theorem F tm_capsN ((F N C class)) #"tm_caps F N C -> pNat C /\ pNat N" (with-dummies (aux1) 'anl))
		(theorem F tm_sumStep ((F N C class) (y set)) #"tm_caps F N C /\ pNat y -> tm_sumP F N C y -> tm_sumP F N C (ms y)"
			(let*
				((ny '(Lsyl anr anll)) (caps '(Lsyl anl anll)) (nC `(Lsyl (Lsyl anl tm_capsN) ,caps)) (nN `(Lsyl (Lsyl anr tm_capsN) ,caps))
					(lt `(mpbid (sylc ordSucc ,ny ,nN) anr)) (c `(sylc tm_capAt ,caps (iand (Lsyl bkS_Tfin ,ny) ,lt))))
				`(exp @ exp @ mpbird (sylc ws_leCong (Lsyl bkS_sumSucc ,ny) (DmulS1 ,ny ,nC))
					(tm_addLe (La1i bkS_sumNat) (Lsyl anl ,c) (sylc pMulNat ,ny ,nC) ,nC (Lmpd (bkS_Tsyl3 tm_ltWs ,ny ,nN ,lt) anlr) (Lsyl anr ,c)))))
		(theorem F tm_sumLe ((F N C class)) #"tm_caps F N C -> ws_le (bk_sum F N) (pMul N C)"
			(with-dummies () '(Lmpd (fgl_leId (Lsyl anr tm_capsN)) (Lmpd (Lsyl anr tm_capsN) (!! interpIndD x y tm_sumPCong tm_sumPCong tm_sumPCong tm_sumPCong
				(a1d (mpbird (sylc ws_leCong (La1i bkS_sumZero) (Dmul01 (Lsyl anl tm_capsN))) (La1i (ordLtSuccSelf pZeroNat)))) tm_sumStep)))))
		(theorem F tm_sumCap ((G wff) (F N C Q R class) (h #"G -> tm_caps F N C") (nQ #"pNat Q") (l #"G -> ws_le N Q") (e #"pMul Q C = R")) #"G -> ws_le (bk_sum F N) R"
			(let ((nC '(Lsyl (Lsyl anl tm_capsN) h)) (nN '(Lsyl (Lsyl anr tm_capsN) h)))
				`(mpbid (La1i (ordLtCongR (Tsuceq e))) (fgl_nLeTr (La1i bkS_sumNat) (sylc pMulNat ,nN ,nC) (Lsyl tm_sumLe h)
					(mpbird (sylc ws_leCong (Dmulcom ,nN ,nC) (Dmulcom (La1i nQ) ,nC)) (fgl_nLeMul ,nN (La1i nQ) ,nC l))))))
		(theorem F tm_capEq ((G wff) (F C X Y class) (e #"G -> x_at F X = Y") (n #"pNat Y") (l #"G -> ws_le Y C")) #"G -> tm_cap F C X"
			'(iand (mpbird (Lsyl bNatCong e) (La1i n)) (mpbird (Lsyl word_ltCongL e) l)))
		(theorem F tm_groupLe ((L D class) (j M set)) #"((p4c_src L D /\ tm_small L j) /\ word_below (bk_nb L) j) /\ word_below (ms (bk_n L j)) M -> ws_le (p4c_gsz L j M) u8000"
			(let*
				((n64 (bkM-nat 64)) (src '(Lsyl anll (Lsyl anl anl)))
					(small '(Lmpd anr (Lsyl (!! get m @ bi1d @ imeqd xBelowIdx (Lsyl word_ltCongL @ Lsyl tm_glCong (bi2i mSetEq))) (Lsyl anr (Lsyl anlr anl))))))
				(with-dummies (aux1 aux2) `(tm_sumCap
					(iand (La1i (iani ,(bkM-nat 512) pTheNat)) (!! iald t @ exp @ tm_capEq (Lsyl p4cL_szAt (word_belowNat anr)) p4cL_sizeNat
						(Lmpd anr (Lmpd anlr (sylc tm_nodeLe ,src (Lsyl anr (Lsyl anl anl)))))))
					,n64 (bkS_Tsyl3 tm_ltWs (La1i pTheNat) (La1i ,n64) ,small) ,(bkM-mul 64 512)))))
		(theorem F tm_blockLe ((L D class) (j set)) #"(p4c_src L D /\ tm_small L j) /\ word_below (bk_nb L) j -> ws_le (p4c_bsz L j) u200000"
			(let ((n64 (bkM-nat 64)))
				(with-dummies (aux1 aux2 aux3) `(tm_sumCap
					(iand (La1i (iani ,(bkM-nat 32768) (pSuccNat pTheNat))) (!! iald m @ exp @ tm_capEq (Lsyl p4cL_gszAt (word_belowNat anr)) bkS_sumNat tm_groupLe))
					,n64 (mpbird (sylc ordSucc (La1i pTheNat) (La1i ,n64)) (Lsyl anl anlr)) ,(bkM-mul 64 32768)))))
		(def F local tm_smalls ((L class) (dummy j set)) wff #"A. j (word_below (bk_nb L) j -> tm_small L j)")
		(theorem F tm_totalCap ((L D class)) #"p4c_src L D -> tm_smalls L -> ws_le (p4c_total L) (pAdd p4_k0 (pMul (bk_nb L) u200000))"
			(let ((k0 `(La1i ,(bkM-nat 21))))
				(with-dummies () `(exp @ tm_addLe ,k0 (La1i bkS_sumNat) ,k0 (La1i (ax_mp ,(bkM-nat 2097152) (ax_mp bkL_lenNat pMulNat))) (fgl_leId ,k0)
					(Lsyl tm_sumLe @ iand (La1i (iani ,(bkM-nat 2097152) bkL_lenNat)) (!! iald j @ exp @ tm_capEq (Lsyl p4cL_bszAt (word_belowNat anr)) bkS_sumNat
						(Lsyl tm_blockLe (iand (iand anll (Lmpd anr (Lsyl (!! eal j) anlr))) anr))))))))
		# A supported block list with fewer than 64 nodes in every group and spine has at most `2^21` slots in a block, after
		# the startup's
		(theorem F pub tm_totalLe ((L D class) (bound j set)) #"p4c_src L D -> A. j (word_below (bk_nb L) j -> tm_small L j) -> ws_le (p4c_total L) (pAdd p4_k0 (pMul (bk_nb L) u200000))"
			'tm_totalCap)))
