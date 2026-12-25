# The functions of the module with the imports in front, and the table's elements
(define-library (backend wasm proof imports)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic word lia) lia-nat)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (backend object proof tac) at up pth)
		(only (model wasm wasm32 example vec) w32ex-vecSeq)
		(only (model wasm wasm32 example body) w32ex-pairs w32ex-nset)
		(only (model wasm wasm32 example hi_program) hi-types hi-name hi-writeName hi-exitName hi-lt hi-bits)
		(backend wasm proof valtac)
		(prefix (only (backend wasm proof vectors) F) backend/wasm/proof/vectors:))
	(export F read-name imports)
	(begin
		(define F (unit "backend/wasm/proof/imports"))
		(import-unit F backend/wasm/proof/vectors:F)
		(define (tr a b) `(mEqTrd ,a ,b))
		(define zero '(xSetN pZeroNat))
		(define one (w32ex-nset 1))
		(define read-name `(ws_seqSet ,(w32ex-vecSeq (map w32ex-nset '(102 100 95 114 101 97 100)))))
		(define imports (list (w32ex-pairs zero zero hi-name read-name) (w32ex-pairs zero zero hi-name hi-writeName) (w32ex-pairs zero one hi-name hi-exitName)))
		(define (import-set i) (list-ref imports i))
		(define F (congr-lemmas F '((w32_offer 3 #f) (w32_import 3 #f) (w32_segment 2 #f) (bwv_every 2 #t))))

		# -- The imports in front of the functions S

		(def F bwv_fs ((S class)) class
			"seq_cons (w32_import wp1_module wp1_read mz) (seq_cons (w32_import wp1_module wp1_write mz) (seq_cons (w32_import wp1_module wp1_exit u1) S))")
		(define (vec-of ps) `(La1i (w32ex_vecOf ,(w32ex-vecSeq ps))))
		(theorem F bwv_fsCat ((S class)) "w32_vec S -> w32_cat bwd_imports S = bwv_fs S"
			(let ((one-more (λ (i q) (tr `(Lsyl bwv_catOne (iand (La1i (iani ,(import-set i) (w32ex_vecOf ,(w32ex-vecSeq (list-tail imports (+ i 1)))))) Lid)) `(Lsyl seq_consCong ,q)))))
				(one-more 0 (one-more 1 (one-more 2 'bwv_catMt)))))
		(theorem F bwv_seq2 ((S N class)) "seq_of S N seq_univ -> seq_of (seq_cons (w32_import wp1_module wp1_exit u1) S) (ms N) seq_univ" `(sylc ws_consSeq (La1i (ws_univ ,(import-set 2))) Lid))
		(theorem F bwv_seq1 ((S N class)) "seq_of S N seq_univ -> seq_of (seq_cons (w32_import wp1_module wp1_write mz) (seq_cons (w32_import wp1_module wp1_exit u1) S)) (ms (ms N)) seq_univ"
			`(sylc ws_consSeq (La1i (ws_univ ,(import-set 1))) bwv_seq2))
		(theorem F bwv_fsSeq ((S N class)) "seq_of S N seq_univ -> seq_of (bwv_fs S) (ms (ms (ms N))) seq_univ" `(sylc ws_consSeq (La1i (ws_univ ,(import-set 0))) bwv_seq1))
		(define vec2 `(Lsyl w32ex_vecOf bwv_seq2))
		(define vec1 `(Lsyl w32ex_vecOf bwv_seq1))
		(define (first i vec) `(Lsyl bwv_hasHead (iand (La1i ,(import-set i)) ,vec)))
		(define (next i vec p) `(Lsyl bwv_hasNext (iand (iand (La1i ,(import-set i)) ,vec) ,p)))
		(define (at-place eq p) `(mpbird ,(rw `((o . ,eq)) '(w32_hasAt V o V) #f) ,p))
		(theorem F bwv_fsRead ((S class)) "w32_vec S -> w32_hasAt (bwv_fs S) mz (w32_import wp1_module wp1_read mz)" (first 0 vec1))
		(theorem F bwv_fsWrite ((S class)) "w32_vec S -> w32_hasAt (bwv_fs S) u1 (w32_import wp1_module wp1_write mz)" (at-place '(La1i Tb10) (next 0 vec1 (first 1 vec2))))
		(theorem F bwv_two () "u2 = ms (ms mz)" (proof (by lia)))
		(theorem F bwv_fsExit ((S class)) "w32_vec S -> w32_hasAt (bwv_fs S) u2 (w32_import wp1_module wp1_exit u1)"
			(at-place '(La1i bwv_two) (next 0 vec1 (next 1 vec2 (first 2 'Lid)))))
		(theorem F bwv_threeMore ((K class)) "pNat K -> pAdd wb_3 K = ms (ms (ms K))" (proof (by lia)))
		(theorem F pub bwv_fsHas ((S K A class)) #"(w32_vec S /\ pNat K) /\ w32_hasAt S K A -> w32_hasAt (bwv_fs S) (pAdd wb_3 K) A"
			(let ((v (pth 'anl 'anl)))
				(at-place '(Lsyl bwv_threeMore (Lsyl anr anl)) (next 0 `(Lsyl ,vec1 ,v) (next 1 `(Lsyl ,vec2 ,v) (next 2 v 'anr))))))
		(theorem F bwv_fsFew ((N class)) #"pNat N /\ paLT N u1000000 -> paLT (ms (ms (ms N))) u100000000" (proof (by lia :cert ((0 1)))))
		(theorem F pub bwv_fsList ((S N class)) #"seq_of S N seq_univ /\ paLT N u1000000 -> w32_list (bwv_fs S)"
			'(sylc w32ex_listOf (Lsyl bwv_fsSeq anl) (sylc w32ex_bits32 (Lsyl bwv_nat3 (Lsyl seq_nat anl)) (Lsyl bwv_fsFew (iand (Lsyl seq_nat anl) anr)))))

		# -- The types of the imports

		(define import-ok #"E. m E. n E. j E. y (G = w32_import m n j /\ yb_bits u20 j /\ w32_hasAt Y j y)")
		(def F bwv_importOk ((Y G class) (dummy m n j y set)) wff import-ok)
		(theorem F bwv_importIs ((Y G class) (bound m n j y set)) (string-append "bwv_importOk Y G <-> " import-ok) 'biid)
		(define offer-at #"A. a A. b A. j (G = w32_import a b j -> E. v (w32_hasAt Y j v /\ w32_sigOk v /\ w32_offer a b v e. wp1_offers))")
		(def F bwv_offerAt ((Y G class) (dummy a b j v set)) wff offer-at)
		(theorem F bwv_offerIs ((Y G class) (bound a b j v set)) (string-append "bwv_offerAt Y G <-> " offer-at) 'biid)
		(define F (congr-lemmas F '((bwv_importOk 2 #t) (bwv_offerAt 2 #t))))
		(define (el-of p) `(Lsyl ,p (iand ,same (bi2i mSetEq))))
		(theorem F bwv_importAt ((Y class) (b set) (bound g set)) "b ec. {g | bwv_importOk Y g} <-> bwv_importOk Y b" `(!! mBeta g ,(el-of 'congr_bwv_importOk)))
		(theorem F bwv_importIn ((Y A class) (bound g set)) "xSet A -> bwv_importOk Y A -> A e. {g | bwv_importOk Y g}" (list '!! 'sx_abI 'g 'w (rw '((g . Lid)) '(bwv_importOk V g) #f)))
		(theorem F bwv_offerIt ((Y class) (b set) (bound g set)) "b ec. {g | bwv_offerAt Y g} <-> bwv_offerAt Y b" `(!! mBeta g ,(el-of 'congr_bwv_offerAt)))
		(theorem F bwv_offerIn ((Y A class) (bound g set)) "xSet A -> bwv_offerAt Y A -> A e. {g | bwv_offerAt Y g}" (list '!! 'sx_abI 'g 'w (rw '((g . Lid)) '(bwv_offerAt V g) #f)))
		(theorem F bwv_importOf ((Y N J Z class) (n "xSet N") (j "xSet J") (z "xSet Z") (b "yb_bits u20 J")) "w32_hasAt Y J Z -> bwv_importOk Y (w32_import wp1_module N J)"
			`(Lsyl (bi2i (!! bwv_importIs m n j y)) ,(puts `((m (La1i ,hi-name)) (n (La1i n)) (j (La1i j)) (y (La1i z)))
				(λ (lf eqs) (lf '(and (and (= V (w32_import m n j)) (yb_bits V j)) (w32_hasAt V j y)) `(iand (iand ,same (La1i b)) Lid))))))
		(theorem F bwv_offerOf ((Y N J Z class) (n "xSet N") (j "xSet J") (z "xSet Z") (s "w32_sigOk Z") (o "w32_offer wp1_module N Z e. wp1_offers")) "w32_hasAt Y J Z -> bwv_offerAt Y (w32_import wp1_module N J)"
			(let* ((id '(Lsyl (hi_identify n j) (opsSym (Lsyl anr anl)))) (v 'anr))
				`(Lsyl (bi2i (!! bwv_offerIs a b j v)) (!! iald a (!! iald b (!! iald j (exp (!! bwv_put v (La1i z) (iand
					(iand (mpbird ,(rw `((j . (Lsyl anl ,id)) (v . ,v)) '(w32_hasAt V j v) #f) (Lsyl anl anl)) (mpbird (Lsyl congr_w32_sigOk ,v) (La1i s)))
					(sylc xElL (opsSym ,(rw `((a . (Lsyl ,(pth 'anr 'anl) ,id)) (b . (Lsyl ,(pth 'anr 'anr) ,id)) (v . ,v)) '(w32_offer a b v) #t)) (La1i o)))))))))))
		(theorem F bwv_offerNone ((Y G J L C class)) "G = w32_defined J L C -> bwv_offerAt Y G"
			`(Lsyl (bi2i (!! bwv_offerIs a b j v)) (!! iald a (!! iald b (!! iald j (exp (xTag ,zero ,one (xLtNe pZeroNat ,(hi-lt 0 1)) anr anl)))))))

		(define (offered at)
			(let ((eq '(Lsyl Teqeq1 (bi2i mSetEq))))
				`(ax_mp tru (!! xPut o ,(w32ex-pairs hi-name read-name (car hi-types)) (iand anr (Lsyl (bi2i (!! mBeta v (oreqd (oreqd ,eq ,eq) ,eq))) ,at))))))
		(theorem F bwv_readOffered () "w32_offer wp1_module wp1_read wp1_ioSig e. wp1_offers" (offered '(orld (orld anr))))
		# what the 3 imports of the module are, with the types for functions with up to M parameters
		(define types-sets (list (car hi-types) (car hi-types) (cadr hi-types)))
		(define at-types '(bwv_typesIo bwv_typesIo bwv_typesExit))
		(define names (list read-name hi-writeName hi-exitName))
		(define (three thm more) (zip (λ (i p) (list 'Lsyl (append (list thm (list-ref names i) (if (= i 2) one zero) (list-ref types-sets i)) (list-ref more i)) p)) (iota 0 1 3) at-types))
		(define import-facts (three 'bwv_importOf (list '(w32ex_bitsZero) '(w32ex_bitsZero) '(w32ex_bitsOne))))
		(define offer-facts (three 'bwv_offerOf '((hi_ioOk bwv_readOffered) (hi_ioOk hi_writeOffered) (hi_exitOk hi_exitOffered))))
		(define (in-by thm i p) `(Lmpd ,p (La1i (ax_mp ,(import-set i) (!! ,thm g)))))
		(theorem F bwv_importsAll ((M class) (bound g set)) "pNat M -> bwv_every bwd_imports {g | bwv_importOk (bwd_types M) g}"
			(let ((one-more (λ (i q) `(Lsyl bwv_everyOne (iand (iand (La1i (iani ,(import-set i) (w32ex_vecOf ,(w32ex-vecSeq (list-tail imports (+ i 1)))))) ,(in-by 'bwv_importIn i (list-ref import-facts i))) ,q)))))
				(one-more 0 (one-more 1 (one-more 2 '(La1i bwv_everyNo))))))
		(theorem F bwv_funcIs ((M Y G class) (bound j p r l c set)) #"bwv_funcOk M Y G <-> E. j E. p E. r E. l E. c (G = w32_defined j l c /\ yb_bits u20 j /\ w32_hasAt Y j (w32_sig p r) /\ w32_bodyOk M p r l c)" 'biid)
		(theorem F bwv_3few () "paLT (ms (ms (ms mz))) u100000000" (proof (by lia)))
		(theorem F pub bwv_fsOk((Z M S class)) #"(pNat M /\ w32_list S) /\ bwv_funcsOk Z (bwd_types M) S -> w32_funcsOk Z (bwd_types M) (bwv_fs S)"
			(let ((s-list '(Lsyl anr anl)))
				(puts `((a (La1i (ws_seqSet ,(w32ex-vecSeq imports)))) (b (Lsyl ws_seqSet (Lsyl anl ,s-list))))
					(λ (lf eqs) `(iand (iand ,(lf '(and (and (= V (w32_cat a b)) (w32_list a)) (w32_list b))
							`(iand (iand (opsSym (Lsyl bwv_fsCat (Lsyl anl ,s-list))) (La1i (w32ex_listOf ,(w32ex-vecSeq imports) (w32ex_bits32 (bwv_nat3 pZeroNat) bwv_3few)))) ,s-list))
						(!! iald i (!! iald f (exp (Lsyl (bi1i (!! bwv_importIs m n j y)) (Lsyl (bi1i (!! bwv_importAt g)) (Lsyl bwv_everyGet (iand (Lsyl ,(lf '(bwv_every a V) '(Lsyl (!! bwv_importsAll g) (Lsyl anl anl))) anl) anr))))))))
						(!! iald i (!! iald f (exp (Lsyl (bi1i (!! bwv_funcIs j p r l c)) (Lsyl bwv_funcsGet (iand (Lsyl ,(lf '(bwv_funcsOk V V b) 'anr) anl) anr)))))))))))

		(theorem F bwv_defOffer ((Z Y G class)) "bwv_funcOk Z Y G -> bwv_offerAt Y G"
			'(Lsyl (!! eex j (!! eex p (!! eex r (!! eex l (!! eex c (Lsyl bwv_offerNone (Lsyl anl (Lsyl anl anl)))))))) (bi1i (!! bwv_funcIs j p r l c))))
		(theorem F bwv_offerGet ((Y class) (x set) (bound a b j v set)) #"bwv_offerAt Y x /\ x = w32_import a b j -> E. v (w32_hasAt Y j v /\ w32_sigOk v /\ w32_offer a b v e. wp1_offers)"
			'(Lmpd anr (Lsyl eal (Lsyl eal (Lsyl eal (Lsyl (bi1i (!! bwv_offerIs a b j v)) anl))))))
		(theorem F pub bwv_fsOffers ((Z M S class)) #"(pNat M /\ w32_vec S) /\ bwv_funcsOk Z (bwd_types M) S -> bwv_offersOk (bwd_types M) (bwv_fs S)"
			(let* ((m '(Lsyl anl anl)) (v '(Lsyl anr anl)) (of (λ (vec) `(Lsyl ,vec ,v)))
					(one-more (λ (i vec q) `(Lsyl bwv_everyOne (iand (iand (iand (La1i ,(import-set i)) ,vec) ,(in-by 'bwv_offerIn i `(Lsyl ,(list-ref offer-facts i) ,m))) ,q))))
					(own '(Lsyl (bi2i (!! bwv_everyIs i x)) (!! iald i (!! iald x (exp (Lsyl (bi2i (!! bwv_offerIt g)) (Lsyl bwv_defOffer (Lsyl bwv_funcsGet (iand (Lsyl anr anl) anr)))))))))
					(all (one-more 0 (of vec1) (one-more 1 (of vec2) (one-more 2 v own)))))
				`(Lsyl (bi2i (!! bwv_offersIs i a b j v)) (!! iald i (!! iald a (!! iald b (!! iald j (exp (Lmpd (Lsyl (bi1i (!! bwv_hasIs k x)) anr) (Lsyl (!! opsElim k (!! opsElim x (exp
					(Lsyl (!! bwv_offerGet a b j v) (iand (Lsyl (bi1i (!! bwv_offerIt g)) (Lsyl bwv_everyGet (iand anl ,(pth 'anr 'anr)))) ,(pth 'anr 'anl 'anr))))))
						(Lsyl ,all anl)))))))))))

		# -- The table's elements

		(theorem F bwv_elemIs ((N class)) "bwd_elem N = w32_segment u1 (bwv_refs N)" 'mEqId)
		(theorem F bwv_elemSet ((N class)) "pNat N -> xSet (bwd_elem N)"
			`(mpbird ,(rw '((e . (La1i bwv_elemIs))) '(xSet e) #f) ,(uses '((r (Lsyl ws_seqSet bwv_refsSeq))) '(xSet (w32_segment V r)) `(xSetP ,one xSetS))))
		(theorem F bwv_3nat () "pNat wb_3" (lia-nat 3))
		(theorem F bwv_lowFew ((N class)) #"pNat N /\ paLT N u1000000 -> paLT N u100000000" (proof (by lia :cert ((0 1)))))
		(theorem F bwv_refFew((N K class)) #"(pNat N /\ paLT N u1000000) /\ (pNat K /\ paLT K N) -> paLT (pAdd wb_3 K) u100000000" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F bwv_refOk ((N S class) (j v set)) #"((pNat N /\ paLT N u1000000) /\ seq_of S N seq_univ) /\ bytes_at (bwv_refs N) j v -> w32_elemOk (bwv_fs S) v"
			(let* ((ref '(Lsyl (bi1i bwv_refsAt) anr)) (k `(Lsyl indNatCv (Lsyl ,(pth 'anl 'anl) ,ref))))
				`(orrd (Lmpd (sylc (!! seq_total b) (Lsyl anr anl) (Lsyl anl ,ref)) (!! opsElim b (exp ,(puts `((i (La1i bwd_addSet)) (f (La1i xSetS)))
					(λ (lf eqs) (lf '(and (and (= V (w32_some i)) (yb_bits V i)) (w32_hasAt V i f)) `(iand (iand (Lsyl (Lsyl anr ,ref) anl)
							(Lsyl (sylc w32ex_bits32 (sylc pAddNat (La1i bwv_3nat) ,k) (Lsyl bwv_refFew (iand ,(pth 'anl 'anl) (iand ,k (Lsyl ,(pth 'anl 'anr) ,ref))))) anl))
						(Lsyl bwv_fsHas (iand (iand (Lsyl w32ex_vecOf ,(pth 'anl 'anl 'anr)) (Lsyl ,k anl)) (Lsyl bwv_hasOf anr)))))))))))))
		(theorem F pub bwv_elemsAre ((T N S class)) #"((pNat N /\ paLT N u1000000) /\ seq_of S N seq_univ) /\ ~ T = mz -> w32_elemsOk T (bwv_fs S) (bytes_one (bwd_elem N))"
			(let* ((n (pth 'anl 'anl)) (refs-set `(Lsyl ws_seqSet (Lsyl bwv_refsSeq (Lsyl anl ,n)))))
				`(iand (iand (sylc w32ex_listOf (Lsyl w32ex_oneSeq (Lsyl bwv_elemSet (Lsyl anl ,n))) (La1i w32ex_bitsOne)) (orrd anr))
					(!! iald i (!! iald s (exp ,(puts `((a (La1i ,one)) (p (Lsyl ,refs-set anl)))
						(λ (lf eqs) `(iand ,(lf '(and (and (= V (w32_segment a p)) (yb_bits V a)) (w32_list p))
								`(iand (iand ,(tr '(Lsyl anr (Lsyl (bi1i bytes_oneAt) anr)) '(La1i bwv_elemIs)) (La1i w32ex_bitsOne))
									(Lsyl (sylc w32ex_listOf (Lsyl bwv_refsSeq (Lsyl anl ,n)) (sylc w32ex_bits32 (Lsyl anl ,n) (Lsyl bwv_lowFew ,n))) anl)))
							(!! iald j (!! iald v (exp (Lsyl bwv_refOk (iand (Lsyl ,(pth 'anl 'anl) ,(up 3)) (mpbid (Lsyl bwv_edge (iand (Lsyl ,(at 2 2) anl) (iand ,same ,same))) anr)))))))))))))))
))
