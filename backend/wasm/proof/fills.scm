# The element segment written into the null table is the table of the functions
(define-library (backend wasm proof fills)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic word lia)
		(only (backend object proof tac) up at pth named)
		(only (backend wasm proof valtac) uses)
		(backend wasm proof tac)
		(prefix (only (backend wasm proof segments) F) backend/wasm/proof/segments:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/fills"))
		(import-unit F backend/wasm/proof/segments:F)

		(theorem F bwd_goesAt ((S T class) (i c set) (bound b set)) "A. b (bytes_at S i b -> bytes_at T i b) -> bytes_at S i c -> bytes_at T i c"
			(let ((at-c `(Lsyl bwv_edge (iand ,same (iand ,same (bi2i mSetEq)))))) `(!! get b (bi1d (imeqd ,at-c ,at-c)))))
		(theorem F bwd_sameSeq ((G wff) (S N T class) (bound i b c set) (hs "G -> seq_of S N seq_univ") (ht "G -> seq_of T N seq_univ")
				(h "G -> bytes_at S i b -> bytes_at T i b")) "G -> S = T"
			`(Lmpd (!! iald i (!! iald b (ibid h
					(exp (Lmpd (sylc (!! seq_total c) (Lsyl hs anl) (Lsyl anl (sylc seq_bound (Lsyl ht anl) anr)))
						(!! opsElim c (exp (mpbid
							(Lsyl bwv_edge (iand ,same (iand ,same (Lsyl (bi2i mSetEq) (sxn_syl3 seq_unique (Lsyl ht ,(up 2))
								(Lmpd anr (Lsyl (Lsyl (!! bwd_goesAt b) (!! iald b h)) ,(up 2))) ,(pth 'anl 'anr))))))
							anr))))))))
				(sylc seq_ext hs ht)))

		(theorem F bwd_nullSeq ((N class)) "pNat N -> seq_of (seq_rep mz N) N seq_univ"
			`(Lmpd Lid ,(uses `((x (La1i ,Z))) '(imp V (seq_of (seq_rep x V) V V)) '(sylc seq_repSeq Lid (La1i seq_univAt)))))

		(theorem F bwd_filledAt ((N J I class)) #"((pNat J /\ paLT J N) /\ pNat N) /\ pAdd u1 J = I -> (pNat I /\ paLT I (ms N)) /\ (~ I = mz /\ pAdd wb_3 J = pAdd u2 I)" (proof (by lia :cert ((#false ((0 -1) (1 1))) ((gt ((0 1))) ((0 1)))))))
		(theorem F bwd_overNone ((I class)) #"pNat I /\ paLT mz I -> ~ paLT I u1" (proof (by lia :cert ((0 1)))))
		(theorem F bwd_pastOne ((I class)) #"pNat I /\ ~ I = mz -> ~ paLT I u1" '(Lsyl bwd_overNone (iand anl (sylc ordNonzero anl anr))))
		(theorem F bwd_backOne ((I D N class)) #"((pNat I /\ pNat D) /\ pNat N) /\ (paLT I (ms N) /\ pAdd u1 D = I) -> paLT D N" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F bwd_oneMore ((N class)) "pNat N -> pAdd (pAdd u1 N) mz = ms N" (proof (by lia)))
		(theorem F bwd_outOfFill ((N class) (i set) (bound j set)) #"(pNat N /\ word_below (ms N) i) /\ ~ seq_win u1 N i -> i = mz"
			`(casesda anr(Lmpd (Lsyl (!! bwd_gap j) (iand (iand (La1i ,(lia-nat 1)) (Lsyl indNatCv ,(pth 'anl 'anl 'anr 'anl))) (Lsyl bwd_pastOne (iand (Lsyl indNatCv ,(pth 'anl 'anl 'anr 'anl)) anr))))
				(!! opsElim j (exp (sylc absurd ,(pth 'anl 'anl 'anr) (Lsyl (!! iex j) (iand (iand ,(pth 'anr 'anl)
					(Lsyl bwd_backOne (iand (iand (iand (Lsyl indNatCv ,(pth 'anl 'anl 'anl 'anr 'anl)) (Lsyl indNatCv ,(pth 'anr 'anl))) ,(pth 'anl 'anl 'anl 'anl))
						(iand ,(pth 'anl 'anl 'anl 'anr 'anr) ,(pth 'anr 'anr))))) ,(pth 'anr 'anr)))))))))
		(define size "(natv (list_len F))")
		(define filled (string-append "seq_write (seq_rep mz (ms " size ")) u1 (bwv_refs " size ") " size))
		(theorem F bwd_fill ((F class) (bound i b c j set)) (string-append "pNat " size " -> " filled " = bwd_table F")
			(let ((j-in `(Lsyl (bi1i bwv_refsAt) ,rest)))
				`(!! bwd_sameSeq i b c
					(Lmpd bwd_oneMore(Lmpd (La1i pZeroNat) (Lmpd (La1i ,(lia-nat 1)) (Lmpd bwv_refsSeq (Lsyl seq_writeSeq (Lsyl bwd_nullSeq pSuccNat))))))
					bwd_tableSeq
					(exp (Lmpd (Lsyl (bi1i (!! seq_writeAt j)) anr) (eord
						(!! opsElim j (exp ,(lets ((is `(Lsyl bwd_filledAt (iand (iand (iand (Lsyl indNatCv ,(pth 'anr 'anl 'anl 'anl)) ,(pth 'anr 'anl 'anl 'anr)) ,(pth 'anl 'anl)) ,(pth 'anr 'anl 'anr)))))
							`(Lsyl (bi2i bwd_tableIs) (iand (iand (Lsyl bwv_finOf ,(pth is 'anl 'anl)) ,(pth is 'anl 'anr)) (orrd (iand ,(pth is 'anr 'anl)
								(mEqTrd (Lsyl anr ,j-in) (Lsyl congr_w32_some ,(pth is 'anr 'anr))))))))))
						(exp ,(let ((r `(Lsyl (bi1i seq_repAt) ,rest)))
							`(Lsyl (bi2i bwd_tableIs) (iand (Lsyl anl ,r) (orld (iand (Lsyl (!! bwd_outOfFill j) (iand (iand ,(pth 'anl 'anl) (Lsyl anl ,r)) ,first)) (Lsyl anr ,r)))))))))))))
	))
