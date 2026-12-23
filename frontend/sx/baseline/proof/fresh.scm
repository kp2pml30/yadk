# What ref_new makes, and the word that a new object gets
(define-library (frontend sx baseline proof fresh)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(prefix (only (model yair bottom example) F) model/yair/bottom/example:)
		(prefix (only (frontend sx baseline proof exec) F) frontend/sx/baseline/proof/exec:)
		(prefix (only (frontend sx baseline proof nodes) F) frontend/sx/baseline/proof/nodes:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/fresh"))
		(import-unit F frontend/sx/baseline/proof/nodes:F)
		(import-unit F frontend/sx/baseline/proof/exec:F)
		(import-unit F model/yair/bottom/example:F)
		(define V 'xSetS)
		(define x-is '(Lsyl (bi2i mSetEq) anl))
		(define y-is '(Lsyl (bi2i mSetEq) anr))
		(theorem F skvBelowC ((N class) (x y set)) #"x =s y -> (word_below N x <-> word_below N y)" '(aneqd bFin (Lsyl word_ltCongL (bi2i mSetEq))))
		(theorem F skvRepAt ((X N class) (i w set)) #"pr i w e. seq_rep X N <-> word_below N i /\ w = X"
			`(ax_mp (!! relationAt x y (exp (aneqd (Lsyl skvBelowC anl) (Lsyl Teqeq1 ,y-is)))) (ax_mp xEdge bitr3)))
		(theorem F skvRelRep ((X N class)) #"skvRel (seq_rep X N)" (with-dummies (i w) 'skvRelOf))
		(theorem F skvRepNone ((X class)) #"seq_rep X mz = mz"
			(named '(ax_mp tru (!! skvRelEq q1 q2 skvRelRep skvRelMz (binthd (La1i (mt (bi1i skvRepAt) (mt anl bytes_noZeroIndex))) (La1i skvNoMz))))))
		(theorem F skvRepC ((X N M class)) #"N = M -> (xSet (seq_rep X N) <-> xSet (seq_rep X M))" (proof (by congr)))
		(theorem F skvLtSuc ((I N class)) #"(pNat I /\ pNat N) /\ paLT I N -> paLT I (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F skvLtSame ((I N class)) #"pNat N /\ I = N -> paLT I (ms N)" (proof (by lia :cert ((0 1)))))
		(theorem F skvSplit ((a b c wff)) #"(a \/ ~ a /\ b) /\ c <-> a /\ c \/ ~ a /\ (b /\ c)"
			'(ax_mp tru (bitrd (La1i andir) (oreqd (La1i Lbiid) (La1i anass)))))
		(theorem F skvBelowSuc ((N class) (i set)) #"pNat N -> (word_below (ms N) i <-> i = N \/ ~ i = N /\ word_below N i)"
			(let ((nat '(word_belowNat anr)))
				`(ibid
					(exp ,(el2 `(Lmpd ,(snd 'anr) (sylc abp_mvLtS ,nat anl))
						`(exp (orrd (iand (la_ltNe (Lsyl ,nat anl) anr) (iand ,(fst (snd (up 1))) anr))))
						`(exp (orld anr))))
					(exp ,(el2 'anr
						`(exp (iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) ,(fst (up 1)))) (Lsyl skvLtSame (iand ,(fst (up 1)) anr))))
						`(exp (iand ,(pth 'anr 'anr 'anl) (Lsyl skvLtSuc (iand (iand (word_belowNat (Lsyl anr anr)) ,(fst (up 1))) ,(pth 'anr 'anr 'anr))))))))))
		(theorem F skvRepSuc ((X N class)) #"pNat N -> seq_rep X (ms N) = yb_set (seq_rep X N) N X"
			(named `(!! skvRelEq q1 q2 skvRelRep skvRelSet (bitrd (La1i skvRepAt) (bitrd (aneq1d skvBelowSuc) (bitrd (La1i skvSplit)
				(bitr4d (La1i Lbiid) (bitrd (La1i skvSetAt) (oreqd (La1i Lbiid) (aneq2d (La1i skvRepAt)))))))))))
		(theorem F pub skv_repSet ((X N class)) #"pNat N /\ xSet X -> xSet (seq_rep X N)"
			(named `(imp (Lcom12 (!! interpIndD q1 q2 skvRepC skvRepC skvRepC skvRepC (La1i (ax_mp ,(num 0) (bi2i (ax_mp skvRepNone skvSetEq))))
				(exp (mpbird (Lsyl skvSetEq (Lsyl skvRepSuc (Lsyl anr anl)))
					(Lsyl skvSetSet (iand anr (iand (Lsyl abpD_natSet (Lsyl anr anl)) (Lsyl anl anl)))))))))))
		(theorem F pub skv_repSlot ((X N I class)) #"(pNat I /\ paLT I N) /\ xSet X -> skv_is (seq_rep X N) I X"
			(named `(!! skvI q1 q2 (Lsyl abpD_natSet ,(pth 'anl 'anl)) anr (bitrd (La1i skvRepAt) (ibid (La1i anr) (exp (iand
				(Lsyl anl (iand (iand (Lsyl lit_fin (mpbird (Lsyl bNatCong ,(snd (up 1))) ,(pth (up 1) 'anl 'anl 'anl)))
					(mpbird (Lsyl word_ltCongL ,(snd (up 1))) ,(pth (up 1) 'anl 'anl 'anr))) (La1i tru)))
				anr)))))))
		(define MZ (num 0))
		(theorem F skvMakes ((H R B O G class) (bound e set))
			#"yo_makes H R B O G <-> (R = mz /\ B = mz) /\ (O = mz /\ G = H) \/ ~ (R = mz /\ B = mz) /\ ((pNat O /\ ~ E. e pr O e e. H) /\ G = yb_set H O (yo_object yo_refKind R B (seq_rep (yo_ofObj mz) R) (seq_rep mz B)))"
			(named '(ibii Lid Lid)))
		(theorem F pub skv_made ((H R B O G class))
			#"yo_makes H R B O G /\ (~ (R = mz /\ B = mz) /\ (pNat R /\ pNat B)) -> skv_obj G O R B (seq_rep (yo_ofObj mz) R) (seq_rep mz B)"
			(let* ((r (pth (up 1) 'anr 'anr 'anl)) (b (pth (up 1) 'anr 'anr 'anr)) (o `(Lsyl abpD_natSet ,(pth 'anr 'anr 'anl 'anl)))
					(slots `(Lsyl skv_repSet (iand ,r (La1i (xSetP ,(num 1) ,MZ))))) (octets `(Lsyl skv_repSet (iand ,b (La1i ,MZ)))))
				(named (el2 '(Lsyl (bi1i (!! skvMakes q1)) anl) `(exp (sylc absurd ,(pth (up 1) 'anr 'anl) ,(fst 'anr)))
					`(exp (iand (iand ,o (iand (iand (Lsyl abpD_natSet ,r) (Lsyl abpD_natSet ,b)) (iand ,slots ,octets)))
						(sylc skv_isEq (iand (iand (opsSym ,(pth 'anr 'anr 'anr)) ,refl) ,refl)
							(Lsyl skv_here (iand ,o (Lsyl abpD_prSet (Lsyl abpD_prSet (Lsyl abpD_prSet (Lsyl abpD_prSet ,octets)))))))))))))
		(theorem F sktKeepsC ((H G I class)) #"G = I -> (skt_keeps H G <-> skt_keeps H I)" (proof (by congr)))
		(theorem F pub skt_keepsNew ((H R B O G class)) #"yo_makes H R B O G /\ ~ (R = mz /\ B = mz) -> skt_keeps H G /\ skt_free H O"
			(named `(iand ,(el2 '(Lsyl (bi1i (!! skvMakes q1)) anl) `(exp (sylc absurd ,(snd (up 1)) ,(fst 'anr)))
				`(exp (mpbird (Lsyl sktKeepsC ,(pth 'anr 'anr 'anr)) (Lsyl skt_keepsSet (iand (La1i skt_keepsRef) (Lsyl skt_freeNew ,(up 1))))))) skt_freeNew)))
		(theorem F pub skt_tagged ((H G O T R S D W E class))
			#"((skv_obj G O R u8 S D /\ mem_raw_storeRel D mz u8 W E) /\ (skt_keeps H G /\ skt_free H O)) /\ ((pNat T /\ (pNat R /\ paLT R u100)) /\ (xSet E /\ W = pAdd (pMul u100 T) R)) -> skt_keeps H (yb_set G O (yo_object yo_refKind R u8 S E)) /\ skt_node (yb_set G O (yo_object yo_refKind R u8 S E)) O T R S"
			(let ((obj (pth 'anl 'anl 'anl 'anl)))
				`(iand (Lsyl skt_keepsSet (Lsyl anr anl))
					(Lsyl skt_nodeSet (iand (iand (iand ,(pth obj 'anl) (iand ,(pth obj 'anr 'anr 'anl) ,(pth 'anr 'anr 'anl))) ,(fst 'anr))
						(iand (Lmpd ,(pth 'anl 'anl 'anr) (La1i (ax_mp pZeroNat mem_raw_storeLoad))) ,(pth 'anr 'anr 'anr)))))))
		(define (at-names specs goal whole thm) (named (with-sets specs (λ (d lf rl eq) (lf goal `(Lsyl ,thm ,(rl whole (snd (up d)))))))))
		(theorem F pub skt_isNodeC ((H O T R S L class)) #"xSet L /\ (skt_node H O T R S /\ skt_rest H S mz R L) -> skt_is H O (pr T L)"
			(let ((s (λ path (apply pth (cons `(Lsyl skt_nodeSets ,(fst 'anr)) path)))))
				(at-names `((q1 ,(s 'anl 'anl)) (q2 ,(s 'anl 'anr)) (q3 ,(s 'anr 'anl)) (q4 ,(s 'anr 'anr)) (q5 anl))
					'(skt_is H q1 (pr q2 q5)) '(and (skt_node H q1 q2 q3 q4) (skt_rest H q4 mz q3 q5)) 'skt_isNode)))
		(theorem F pub skt_restNilC ((H S R class)) #"xSet S /\ xSet R -> skt_rest H S R R mz"
			(named (with-sets '((q1 anl) (q2 anr)) (λ (d lf rl eq) (lf '(skt_rest H q1 q2 q2 mz) '(La1i skt_restNil))))))
		(theorem F pub skt_restConsC ((H S P R O V B class))
			#"((xSet S /\ xSet P) /\ ((xSet R /\ xSet O) /\ (xSet V /\ xSet B))) /\ ((paLT P R /\ skv_is S P (yo_ofObj O)) /\ (skt_is H O V /\ skt_rest H S (ms P) R B)) -> skt_rest H S P R (pr V B)"
			(at-names `((q1 ,(pth 'anl 'anl 'anl)) (q2 ,(pth 'anl 'anl 'anr)) (q3 ,(pth 'anl 'anr 'anl 'anl)) (q4 ,(pth 'anl 'anr 'anl 'anr))
					(q5 ,(pth 'anl 'anr 'anr 'anl)) (q6 ,(pth 'anl 'anr 'anr 'anr)))
				'(skt_rest H q1 q2 q3 (pr q5 q6)) '(and (and (paLT q2 q3) (skv_is q1 q2 (yo_ofObj q4))) (and (skt_is H q4 q5) (skt_rest H q1 (ms q2) q3 q6))) 'skt_restCons))
		(theorem F skv64 ()#"pMul u8 u8 = u40" (proof (by lia)))
		(theorem F skvBitsC ((N M X class)) #"N = M -> (yb_bits N X <-> yb_bits M X)" (proof (by congr)))
		(theorem F skvNoLt8 () #"~ paLT u8 u8" (proof (by lia)))
		(theorem F skvRepWritable () #"mem_raw_writable (seq_rep mz u8) mz u8"
			(named `(ax_mp (iani (bi2i seq_bytes (ax_mp ,(bkM-nat 8) skmRepSeq)) (iani ,(bkM-nat 8) skvNoLt8)) skmTakeSeq)))
		(theorem F pub skv_wordStored ((W class) (bound d set)) #"pNat W /\ paLT W word_mod64 -> E. d mem_raw_storeRel (seq_rep mz u8) mz u8 W d"
			`(Lmpd (iand (iand (orrd ,refl) (La1i skvRepWritable)) (mpbird (La1i (ax_mp skv64 skvBitsC)) skxBits))
				(La1i (ax_mp ,(bkM-nat 0) (!! abp_storeSet d (ax_mp (iani ,(bkM-nat 8) ,MZ) skv_repSet))))))
))
