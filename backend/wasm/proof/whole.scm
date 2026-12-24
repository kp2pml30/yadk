# What the code needs of the module is what the module has
(define-library (backend wasm proof whole)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) at up pth num)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (model wasm wasm32 example vec) w32ex-vecSeq)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-nset)
		(only (model wasm wasm32 example hi_program) hi-writeName hi-exitName)
		(only (backend wasm proof imports) read-name imports)
		(only (backend wasm proof exports) export-sets)
		(backend wasm proof valtac)
		(prefix (only (backend wasm proof exports) F) backend/wasm/proof/exports:))
	(export F)
	(begin
		(define F (unit "backend/wasm/proof/whole"))
		(import-unit F backend/wasm/proof/exports:F)
		(define (tr a b) `(mEqTrd ,a ,b))
		(define zero '(xSetN pZeroNat))
		(define one (w32ex-nset 1))

		# -- The parts of the module of a program within the limits

		(define funcs "(bwv_fs (bwd_funcs F))")
		(define table "(w32_some (ms (natv (list_len F))))")
		(define elems "(bytes_one (bwd_elem (natv (list_len F))))")
		(define parts (string-append "(bwd_types (natv M)) " funcs " " table " " elems " bwd_exports"))
		(def F bwv_whole ((M F class)) class (string-append "bwv_mod " parts))
		(def F bwv_small ((M F class)) wff #"(sx_isNat M /\ sx_isList sxt_WFunc F) /\ (paLT (natv M) u1000 /\ paLT (natv (list_len F)) u1000000)")
		# in G -> bwv_small by P
		(define (m-nat p) `(Lsyl natvNat (Lsyl ,(pth 'anl 'anl) ,p)))
		(define (m-few p) `(Lsyl ,(pth 'anr 'anl) ,p))
		(define (n-few p) `(Lsyl ,(pth 'anr 'anr) ,p))
		(define (list-of p) `(Lsyl ,(pth 'anl 'anr) ,p))
		(define (funcs-seq p) `(Lsyl bwd_funcsVec ,(list-of p)))
		(define (n-nat p) `(Lsyl seq_nat ,(funcs-seq p)))
		(theorem F pub bwv_wholeSets ((M F class)) (string-append "bwv_small M F -> bwv_sets " parts)
			`(iand (iand (iand (Lsyl ws_seqSet (Lsyl bwv_typesSeq ,(m-nat 'Lid))) (Lsyl ws_seqSet (Lsyl bwv_fsSeq ,(funcs-seq 'Lid))))
				(iand (Lsyl bwv_someSet (Lsyl ws_natSet (Lsyl pSuccNat ,(n-nat 'Lid)))) (Lsyl ws_seqSet (Lsyl w32ex_oneSeq (Lsyl bwv_elemSet ,(n-nat 'Lid))))))
				(La1i (ws_seqSet ,(w32ex-vecSeq export-sets)))))

		# -- The functions

		(theorem F bwv_hasUnder ((S N K X class)) #"seq_of S N seq_univ /\ w32_hasAt S K X -> paLT K N"
			`(Lmpd (Lsyl (bi1i (!! bwv_hasIs i x)) anr) (!! opsElim i (!! opsElim x (exp (mpbid ,(rw `((k . ,(pth 'anr 'anl 'anl))) '(paLT k V) #f)
				(Lsyl anr (Lsyl anl (sylc seq_bound ,(pth 'anl 'anl) (Lsyl anr anr))))))))))
		(theorem F bwv_defType ((J class) (l c set)) "w32_funcType (w32_defined J l c) J"
			(with-dummies (m n) `(ax_mp tru (orrd ,(puts '((x (La1i xSetS)) (y (La1i xSetS))) (λ (lf eqs) (lf '(= V (w32_defined V x y)) same)))))))
		(define (three-of k) `(sylc pAddNat (La1i bwv_3nat) ,k))
		(theorem F pub bwv_wholeFunc ((M F K P class) (bound g set))
			#"(bwv_small M F /\ (pNat K /\ (pNat P /\ ~ paLT (natv M) P))) /\ bwv_defAt (bwd_funcs F) K P -> yb_bits u20 (pAdd wb_3 K) /\ E. g w32_funcAt (bwv_whole M F) (pAdd wb_3 K) g (w32_sig (seq_rep u40 P) mz)"
			(let* ((fits (pth 'anl 'anl)) (k (pth 'anl 'anr 'anl)))
				`(Lmpd anr (Lsyl (!! opsElim l (!! opsElim c (exp (iand
					(sylc w32ex_bits32 ,(three-of k) (Lsyl bwv_refFew (iand (iand ,(n-nat fits) ,(n-few fits)) (iand ,k (Lsyl bwv_hasUnder (iand ,(funcs-seq fits) anr))))))
					,(puts `((g (La1i ,(w32ex-pairs one 'bwd_addSet 'xSetS 'xSetS)))) (λ (lf eqs) (lf '(w32_funcAt V V g V)
						`(Lsyl bwv_modFunc (iand (iand (Lsyl bwv_wholeSets ,fits) (La1i bwd_addSet))
							(iand (iand (Lsyl bwv_fsHas (iand (iand (Lsyl w32ex_vecOf ,(funcs-seq fits)) ,k) anr)) (La1i bwv_defType))
								(Lsyl bwv_typesHas (iand ,(m-nat fits) ,(pth 'anl 'anr 'anr))))))))))))) anl))))

		# -- What the instructions need

		(define (import-at i name has type)
			(puts `((f (La1i ,(list-ref imports i)))) (λ (lf eqs) (lf '(w32_funcAt V V f V)
				`(Lsyl bwv_modFunc (iand (iand bwv_wholeSets (La1i ,(if (= i 2) one zero))) (iand (iand (Lsyl ,has (Lsyl w32ex_vecOf ,(funcs-seq 'Lid))) (La1i (hi_importType ,name))) (Lsyl ,type ,(m-nat 'Lid)))))))))
		(theorem F bwv_localAt ((j set)) #"pNat j /\ paLT j u1000 -> w32_hasAt (seq_rep u40 u1000) j u40"
			`(Lsyl (bi2i (!! bwv_hasIs i x)) ,(puts `((i (La1i xSetS)) (x (La1i ,(num 64)))) (λ (lf eqs)
				`(iand (iand ,(at 2 1) ,(at 2 2)) (Lsyl (bi2i seq_repAt) (iand (iand (Lsyl bwv_finOf ,(lf '(pNat i) 'anl)) ,(lf '(paLT i V) 'anr)) ,(at 2 2))))))))
		(theorem F pub bwv_wholeEnv ((M F class)) "bwv_small M F -> bwv_env (bwv_whole M F) (seq_rep u40 u1000)"
			`(Lsyl (bi2i (!! bwv_envIs l h j f)) (iand
				(iand ,(puts `((l (La1i ,(w32ex-nset 16))) (h (La1i ,(w32ex-nset 65536)))) (λ (lf eqs) (lf '(and (w32_memLimits V l h) (w32_limitsOk l h)) '(iand (Lsyl bwv_modMem bwv_wholeSets) (La1i bwv_limitsOk)))))
					(La1i (!! ax_gen j (exp bwv_localAt))))
				(iand (iand ,(import-at 0 read-name 'bwv_fsRead 'bwv_typesIo) ,(import-at 1 hi-writeName 'bwv_fsWrite 'bwv_typesIo)) ,(import-at 2 hi-exitName 'bwv_fsExit 'bwv_typesExit)))))
		(theorem F pub bwv_wholeTypes ((M F class)) "bwv_small M F -> bwv_typesHave (bwd_types (natv M)) M"
			`(Lsyl (bi2i (!! bwv_haveIs j)) (!! iald j (exp (Lsyl bwv_typesHas (iand ,(m-nat 'anl) anr))))))

		(define known "(bw_arities F (sx_B1 (sx_B1 sx_Z)) sx_noArity)")
		(define nat3 `(La1i ,(sxb-isnat 3)))
		(theorem F bwv_natv3 ((A class)) "pAdd (natv (sx_B1 (sx_B1 sx_Z))) A = pAdd wb_3 A" `(ax_mp tru (Lsyl congr_pAdd (iand (La1i (ax_mp tru ,(sxb-natv 3))) ,same))))
		(define checked (string-append #"(bwv_small M F /\ bw_all_ok F " known " M = sx_True)"))
		(define (known-is p) `(sxn_syl3 bw_aritiesTy ,(list-of p) ,nat3 (La1i sx_isArities_noArity)))
		(theorem F bwv_wholeKnown ((M F K class) (bound g set))
			(string-append checked #" /\ (sx_isNat K /\ ~ sx_head (bw_arity " known #" K) = sym_Z) -> (~ paLT (natv M) (natv (nat_pred (bw_arity " known #" K))) /\ yb_bits u20 (natv K)) /\ E. g w32_funcAt (bwv_whole M F) (natv K) g (w32_sig (seq_rep u40 (natv (nat_pred (bw_arity " known " K)))) mz)")
			(let* ((fits (pth 'anl 'anl)) (m `(Lsyl ,(pth 'anl 'anl) ,fits)) (k (pth 'anr 'anl))
					(from `(Lsyl bwv_arityOf (iand (iand (iand ,k ,m) (iand ,(known-is fits) ,(list-of fits))) (iand (iand ,nat3 ,(pth 'anl 'anr)) ,(pth 'anr 'anr)))))
					(few (pth 'anr 'anr 'anl))
					(func `(Lsyl (!! bwv_wholeFunc g) (iand (iand (Lsyl ,fits anl) (iand ,(pth 'anr 'anl 'anl) (iand (Lsyl natvNat (Lsyl nat_predTy (sylc bw_arityTy (Lsyl ,(known-is fits) anl) (Lsyl ,k anl)))) ,few))) ,(pth 'anr 'anr 'anr)))))
				`(Lmpd (Lsyl (bi1i (!! bwv_fromIs k)) ,from) (!! opsElim k (exp
					(mpbird ,(rw `((v . ,(tr (pth 'anr 'anl 'anr) '(La1i bwv_natv3)))) '(and (and Z (yb_bits V v)) (ex g (w32_funcAt V v g V))) #f)
						(iand (iand ,few (Lsyl anl ,func)) (Lsyl anr ,func))))))))
		(theorem F bwv_nextFew ((N class)) #"pNat N /\ paLT N u1000000 -> paLT (ms N) u100000000" (proof (by lia :cert ((0 1)))))
		(define F (congr-lemmas F '((w32_tableSize 2 #t))))
		(theorem F pub bwv_wholeTails ((M F class)) (string-append checked " -> bwv_tails (bwv_whole M F) " known " M")
			`(Lsyl (bi2i (!! bwv_tailsIs n j f g)) (iand
				(iand ,(puts `((n (Lsyl ws_natSet (Lsyl pSuccNat ,(n-nat 'anl))))) (λ (lf eqs) (lf '(and (w32_tableSize V n) (yb_bits V n))
						`(iand (Lsyl bwv_modTable (Lsyl bwv_wholeSets anl)) (sylc w32ex_bits32 (Lsyl pSuccNat ,(n-nat 'anl)) (Lsyl bwv_nextFew (iand ,(n-nat 'anl) ,(n-few 'anl))))))))
					(!! iald j (exp (Lsyl bwv_modType (iand (Lsyl bwv_wholeSets (Lsyl anl anl)) (Lsyl bwv_typesHas (iand ,(m-nat '(Lsyl anl anl)) anr)))))))
				(iand ,(m-few 'anl) (!! iald f (exp (!! bwv_wholeKnown g)))))))
		(theorem F pub bwv_wholeCode ((M F class)) (string-append checked " -> bwv_codeEnv (bwv_whole M F) (seq_rep u40 u1000) " known " M")
			`(iand (iand (Lsyl bwv_wholeEnv anl) bwv_wholeTails) (iand ,(pth 'anl 'anl 'anl) ,(known-is 'anl))))
))
