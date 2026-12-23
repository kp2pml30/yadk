# The store of the program at its start, in an arena with nothing in it
(define-library (backend object proof fresh)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof tac)
		(prefix (only (backend object proof slots) F) backend/object/proof/slots:)
		(prefix (only (backend object proof heapnew) F) backend/object/proof/heapnew:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/fresh"))
		(import-unit F backend/object/proof/slots:F)
		(import-unit F backend/object/proof/heapnew:F)
		(define V 'xSetS)
		(define obj (pS V V V V V))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (all names p) (foldr (λ (x p) `(!! iald ,x ,p)) p names))

		(def F obl_void () class #"yb_set mz mz (yo_object yo_refKind mz mz mz mz)")
		(def F obl_nowhere () class #"yb_set mz mz mz")
		(theorem F obl_inNone ((A class) (Q wff)) #"A e. mz -> Q" '(Lsyl xNone (iand (La1i mEqId) Lid)))
		(theorem F obl_atNone ((i b set) (Q wff)) #"bytes_at mz i b -> Q" (named '(!! eex p (sylc absurd (La1i mNoBits) anr))))
		(theorem F obl_soleAt ((A W V class) (hA #"xSet A") (hW #"xSet W")) #"pr A W e. yb_set mz mz V -> A = mz /\ W = V"
			'(Lsyl (eori Lid (Lsyl obl_inNone anr)) (bi1i (obl_setAt hA hW))))
		(define (sole p) `(Lsyl (obl_soleAt ,V ,V) ,p))
		(theorem F obl_voidZone ((O W R B class) (Q wff) (hO #"xSet O") (hV #"xSet W")) #"obl_zone obl_void obl_nowhere O W R B -> Q"
			'(sylc absurd anl (Lsyl anl (Lsyl (obl_soleAt hO hV) anrl))))
		(theorem F obl_voidFresh ((P class)) #"pNat P -> obl_fresh obl_void P"
			(named (all '(o e) `(exp (mtbird (Lsyl ordLtCongR ,(fst (sole 'anr))) (Lsyl ordZeroLeast anl))))))
		(theorem F obl_emptyIs ((k r b s d set)) #"yo_object k r b s d = yo_object yo_refKind mz mz mz mz -> (r = mz /\ b = mz) /\ (s = mz /\ d = mz)"
			(of-names `((k1 ,(num 7)) (r1 ,(num 0)) (b1 ,(num 0)) (s1 ,(num 0)) (d1 ,(num 0)))
				'(imp (= OBJ (yo_object k1 r1 b1 s1 d1)) (and (and (= r r1) (= b b1)) (and (= s s1) (= d d1)))) 'obl_objInj))
		(theorem F obl_voidCells ((W L P N class)) #"T. -> obl_cells W L obl_nowhere obl_void P N"
			(named (all '(o k r b s d) `(exp (Lmpd (Lsyl (obl_soleAt ,V ,obj) anr) (exp (orld
				(iand anrl (iand (Lsyl anl (Lsyl obl_emptyIs anrr)) (Lsyl anr (Lsyl anr (Lsyl obl_emptyIs anrr))))))))))))
		(theorem F obl_voidAddrs () #"T. -> obl_addrs obl_void obl_nowhere"
			(named `(iand (mpbird (La1i (obl_setAt ,(num 0) ,(num 0))) (orld (iand ,same ,same))) (iand
				,(all '(o v w) `(exp (exp (mEqTrd ,(snd (sole 'anlr)) (opsSym ,(snd (sole 'anr)))))))
				,(all '(o v) `(exp (!! xPut e ,(pS (num 7) (num 0) (num 0) (num 0) (num 0)) (mpbird (La1i (obl_setAt ,V ,V)) (orld (iand ,(fst (sole 'anlr)) anr))))))))))
		(theorem F obl_voidHeap ((W L P N class)) #"obl_space W P N -> obl_heap W L obl_nowhere obl_void P N"
			(named `(iand (iand Lid (iand (Lsyl obl_voidFresh anll) (La1i (ax_mp tru obl_voidCells))))
				(iand ,(all '(o v r b e w c f) `(exp (exp (exp (Lsyl (obl_voidZone ,V ,V) anllr))))) (La1i (ax_mp tru obl_voidAddrs))))))

		# --Memory
		(theorem F obl_splitNone ((W class)) #"T. -> obl_split W mz W"
			(named `(!! iald i (iand (!! iald b (ibid (exp (orrd anr)) (exp (Lsyl (eori obl_atNone Lid) anr))))
				(La1i (mt anl (!! nexi b (mt obl_atNone (ax_mp tru notnot1)))))))))
		(theorem F obl_zeroOct ((N class)) #"pNat N -> bytes_seq (seq_rep mz N) N" (named 'obl_repOct))
		(theorem F obl_sliceZero ((R K S class)) #"pNat R /\ pNat K -> bytes_slice (seq_write S R (seq_rep mz K) K) R K = seq_rep mz K"
			(named '(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ bitrd (La1i (bicom (!! bytes_sliceAt j))) @ bitrd
				(seq_writeSliceAt (Lsyl (bi1i seq_bytes) (Lsyl obl_zeroOct anr)) anl) (La1i seq_repAt))))
		(theorem F obl_zeroSpace ((R K S class)) #"pNat R /\ pNat K -> obl_space (seq_write S R (seq_rep mz K) K) R K"
			'(iand Lid (iand (mpbird (Lsyl xSeqC obl_sliceZero) (Lsyl obl_zeroOct anr)) obl_sliceZero)))
		(theorem F obl_noWindow ((i set) (Q wff)) #"word_below mz i -> Q" '(sylc absurd (Lsyl ordZeroLeast (word_belowNat Lid)) anr))
		(theorem F obl_sliceNil ((W P class)) #"T. -> bytes_slice W P mz = seq_rep mz mz"
			(named '(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ bitrd (La1i (bicom (!! bytes_sliceAt j))) @ bitrd
				(seq_guardIff (La1i @ Lsyl anl (bi1i (!! bytes_sliceAt j))) (La1i @ Lsyl anl (bi1i seq_repAt)) (exp (Lsyl obl_noWindow anr)))
				(La1i seq_repAt))))
		(theorem F obl_noSpace ((W class)) #"T. -> obl_space W mz mz"
			'(iand (La1i (iani pZeroNat pZeroNat)) (iand (mpbird (Lsyl xSeqC obl_sliceNil) (La1i (ax_mp pZeroNat obl_zeroOct))) obl_sliceNil)))
		(theorem F obl_inWindow ((R K J I class)) #"pNat R /\ (pNat K /\ pNat J) -> ~ paLT u800000000000 (pAdd R K) -> paLT J K /\ pAdd R J = I -> paLT I u800000000000"
			(proof (by lia :cert ((0 -1) (1 1) (2 1)))))
		(theorem F obl_windowUnder ((R K class)) #"(pNat R /\ pNat K) /\ ~ paLT u800000000000 (pAdd R K) -> obl_under (seq_write mz R (seq_rep mz K) K)"
			(named `(!! iald i (Lcom12 (!! eex b (Lcom12 (exp (Lmpd (Lsyl (bi1i (!! seq_writeAt j)) anr) (eord
				(!! opsElim j (exp ,(let ((below '(Lsyl anl anrl)))
					(mps 'obl_inWindow `(iand (Lsyl anll ,(up 2)) (iand (Lsyl anlr ,(up 2)) (word_belowNat ,below))) `(Lsyl anr ,(up 2)) `(iand (Lsyl anr ,below) (Lsyl anr anrl))))))
				(exp (Lsyl obl_atNone anrr)))))))))))
		(theorem F obl_noneUnder () #"T. -> obl_under mz" (named '(!! iald i (La1i (!! eex b obl_atNone)))))

		(define (stored split under heap end) `(iand (iand ,split ,under) (iand ,heap ,end)))
		(define is '(and (and (obl_split N mz w1) (obl_under w1)) (and (obl_heap w1 L obl_nowhere obl_void P k1) (and (= (pAdd P k1) Q) (not (paLT TOP Q))))))
		(theorem F pub obl_mapped ((L K R Q class) (n set) (hK #"xSet K"))
			#"(pNat R /\ pNat K) /\ ~ paLT u800000000000 (pAdd R K) -> n = seq_write mz R (seq_rep mz K) K /\ pAdd R K = Q -> obl_store n mz obl_void L obl_nowhere R Q"
			`(exp ,(put-names '() `((w1 ,V) (k1 hK)) (λ (lf eq) (lf is (stored '(La1i (ax_mp tru obl_splitNone))
				'(mpbird (Lsyl congr_obl_under anrl) (Lsyl obl_windowUnder anl))
				`(Lsyl obl_voidHeap (mpbird (Lsyl congr_obl_space (iand anrl (iand ,same ,same))) (Lsyl obl_zeroSpace anll)))
				`(iand anrr (mpbid (noteqd (Lsyl congr_paLT (iand ,same anrr))) anlr))))))))
		(theorem F pub obl_unmapped ((L class)) #"obl_store mz mz obl_void L obl_nowhere mz mz"
			`(ax_mp tru ,(put-names '() `((w1 ,(num 0)) (k1 ,(num 0))) (λ (lf eq) (lf is (stored 'obl_splitNone 'obl_noneUnder '(Lsyl obl_voidHeap obl_noSpace)
				`(iand (La1i (pAdd0 pZeroNat)) (La1i (ax_mp ,(cadr (num (expt 2 47))) ordZeroLeast)))))))))
		))
