# The entries of vectors
(define-library (backend wasm proof looks)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) at up pth)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend wasm proof valtac)
		(prefix (only (bootstrap sx rec fn) F) bootstrap/sx/rec/fn:)
		(prefix (only (backend wasm proof codes) F) backend/wasm/proof/codes:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/looks"))
		(import-unit F backend/wasm/proof/codes:F)
		(import-unit F bootstrap/sx/rec/fn:F)
		(theorem F bwv_finOf ((y set)) "pNat y -> finiteNat y" '(!! eex n (mpbid (Lsyl bFin (Lsyl (bi1i mSetEq) anr)) anl)))
		(theorem F bwv_hasIs((S I X class) (bound i x set)) #"w32_hasAt S I X <-> E. i E. x (i = I /\ x = X /\ bytes_at S i x)" 'biid)
		(theorem F bwv_edge ((S T class) (i j b c set)) #"S = T /\ (i = j /\ b = c) -> (bytes_at S i b <-> bytes_at T j c)"
			'(bitrd (Lsyl seq_edgeCong anl) (bitrd (Lsyl edgeL (Lsyl (bi1i mSetEq) (Lsyl anl anr))) (Lsyl edgeR (Lsyl (bi1i mSetEq) (Lsyl anr anr))))))
		(define both `(iand ,(at 2 1) ,(at 2 2)))
		(theorem F pub bwv_hasOf((S class) (i x set)) "bytes_at S i x -> w32_hasAt S i x"
			`(Lsyl (bi2i (!! bwv_hasIs j y)) ,(puts '((j (La1i xSetS)) (y (La1i xSetS)))
				(λ (lf eqs) `(iand ,both (mpbird (Lsyl bwv_edge (iand ,same ,both)) ,(up 2)))))))

		# -- A vector with 1 more value in front

		(theorem F pub bwv_hasHead ((X S class)) #"xSet X /\ w32_vec S -> w32_hasAt (seq_cons X S) mz X" '(Lsyl (bi2i (!! bwv_hasIs i x)) (!! bwv_headAt i x)))
		(theorem F bwv_nextAt ((S class) (x k y set)) #"w32_vec S /\ bytes_at S k y -> w32_hasAt (seq_cons x S) (ms k) y"
			(let ((fin '(Lsyl anl (Lsyl anl (sylc seq_bound anl anr)))))
				`(Lsyl (bi2i (!! bwv_hasIs i b)) ,(puts `((i (Lsyl ws_natSet (Lsyl pSuccNat (Lsyl indNatCv ,fin)))) (b (La1i xSetS)))
					(λ (lf eqs) `(iand ,both (mpbird (sxn_syl3 seq_consTail (Lsyl anl ,(up 2)) (Lsyl ,fin ,(up 2)) ,(at 2 1))
						(mpbird (Lsyl bwv_edge (iand ,same (iand ,same ,(at 2 2)))) (Lsyl anr ,(up 2))))))))))
		(theorem F bwv_nextOf ((S K Y class) (x set)) #"w32_vec S /\ w32_hasAt S K Y -> w32_hasAt (seq_cons x S) (ms K) Y"
			`(Lmpd (Lsyl (bi1i (!! bwv_hasIs k y)) anr) (!! opsElim k (!! opsElim y (exp
				(mpbid ,(rw `((k . ,(pth 'anr 'anl 'anl)) (y . ,(pth 'anr 'anl 'anr))) '(w32_hasAt V (ms k) y) #f)
					(Lsyl bwv_nextAt (iand ,(pth 'anl 'anl) ,(pth 'anr 'anr)))))))))
		(theorem F pub bwv_hasNext ((X S K Y class)) #"(xSet X /\ w32_vec S) /\ w32_hasAt S K Y -> w32_hasAt (seq_cons X S) (ms K) Y"
			`(!! bwv_use x ,(pth 'anl 'anl) (mpbid ,(rw '((s . (Lsyl seq_consCongX anr))) '(w32_hasAt s V V) #f) (Lsyl bwv_nextOf (iand ,(pth 'anl 'anl 'anr) (Lsyl anr anl))))))
		(theorem F bwv_backOf ((S class) (x i b set) (bound j set)) #"w32_vec S /\ bytes_at (seq_cons x S) i b -> (i = mz /\ b = x) \/ E. j (i = ms j /\ bytes_at S j b)"
			(let* ((fin '(Lsyl anl (Lsyl anl (sylc seq_bound (sylc seq_consSeq anl (La1i seq_univAt)) anr)))))
				`(casesd
					(exp (orld (iand anr (mpbid (sylc seq_consHead (Lsyl anl anl) anr) (Lsyl anr anl)))))
					(exp (orrd (sylc (!! eximd j (exp (iand (Lsyl anr anr) (mpbid (sxn_syl3 seq_consTail ,(pth 'anl 'anl 'anl) (Lsyl bwv_finOf(Lsyl anl anr)) (Lsyl anr anr)) ,(pth 'anl 'anl 'anr)))))
						Lid (sylc (!! rec_pdNz p q j) (Lsyl (Lsyl indNatCv ,fin) anl) anr)))))))
		(theorem F pub bwv_consBack ((X S class) (i b set) (bound j set))
			#"(xSet X /\ w32_vec S) /\ bytes_at (seq_cons X S) i b -> (i = mz /\ b = X) \/ E. j (i = ms j /\ bytes_at S j b)"
			`(!! bwv_use x ,(pth 'anl 'anl) (mpbid (oreqd (aneqd (La1i Lbiid) (Lsyl Teqeq2 anr)) (La1i Lbiid))
				(Lsyl (!! bwv_backOf j) (iand ,(pth'anl 'anl 'anr) (mpbird (Lsyl seq_edgeCong (Lsyl seq_consCongX anr)) (Lsyl anr anl)))))))
		(theorem F pub bwv_catMt ((T class)) "w32_vec T -> w32_cat mz T = T" 'ws_appEmptyL)
		(theorem F pub bwv_catOne ((X S T class)) #"(xSet X /\ w32_vec S) /\ w32_vec T -> w32_cat (seq_cons X S) T = seq_cons X (w32_cat S T)"
			`(Lmpd anr (Lmpd ,(pth 'anl 'anr) (Lsyl (!! sxb_appConsS i b j k m w) (Lsyl ws_univ ,(pth 'anl 'anl))))))

		# -- A vector whose value at i is T

		(theorem F pub bwv_fnSeq ((R N class) (bound i b c t set) (T (class i))
				(ha #"bytes_at R i b <-> word_below N i /\ b = T") (hc #"bytes_at R i c <-> word_below N i /\ c = T")
				(hs "word_below N i -> xSet T") (ht "t ec. R -> E. i E. b zOp i b t"))
			"pNat N -> seq_of R N seq_univ"
			`(iand (iand (iand (iand Lid (La1i (!! ax_gen t ht)))
					(!! iald i (exp (!! bwv_put b (Lsyl hs anr) (Lsyl (bi2i ha) (iand (Lsyl anr anl) anr))))))
					(!! iald i (!! iald b (exp (iand (Lsyl anl (Lsyl (bi1i ha) anr)) (La1i seq_univAt))))))
				(!! iald i (!! iald b (!! iald c (exp (exp (Lsyl (bi1i mSetEq) (mEqTrd (Lsyl anr (Lsyl (bi1i ha) anlr)) (opsSym (Lsyl anr (Lsyl (bi1i hc) anr))))))))))))
))
