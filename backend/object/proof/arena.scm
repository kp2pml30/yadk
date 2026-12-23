# The arena in the memory of the output
(define-library (backend object proof arena)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(prefix (only (backend object proof access) F) backend/object/proof/access:)
		(prefix (only (backend object proof temps) F) backend/object/proof/temps:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/arena"))
		(import-unit F backend/object/proof/access:F)
		(import-unit F backend/object/proof/temps:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))

		(def F obl_under ((W class) (dummy i b set)) wff #"A. i (E. b bytes_at W i b -> paLT i u800000000000)")
		(theorem F obl_underOf ((W class) (bound i b set)) #"obl_under W -> E. b bytes_at W i b -> paLT i u800000000000" '(!! eal i))
		(theorem F obl_one1 ((K class)) #"K = u1 -> paLT mz K" (proof (by lia :cert ((0 -1)))))
		(theorem F obl_one8 ((K class)) #"K = u8 -> paLT mz K" (proof (by lia :cert ((0 -1)))))
		(theorem F obl_first ((W K Q class) (bound q b set)) #"mem_raw_size K /\ mem_raw_readable W Q K -> pNat Q /\ q = Q -> E. b bytes_at W q b"
			`(exp (!! opsUseNat z (La1i pZeroNat) (Lsyl (!! obl_has z q b) (iand (iand (Lsyl anl anlr) (Lsyl anr anll))
				(iand (iand (Lsyl anl anr) (mpbird (Lsyl congr_paLT (iand (Lsyl anr anr) ,same)) (Lsyl (eor obl_one1 obl_one8) (Lsyl anl anll))))
					(mEqTrd (Lsyl Taddeq2 (Lsyl anr anr)) (mEqTrd (Lsyl pAdd0 (Lsyl anl anlr)) (opsSym (Lsyl anr anlr))))))))))
		(theorem F obl_ltTrans ((X Y Z class)) #"(pNat X /\ (pNat Y /\ pNat Z)) /\ paLT Y Z -> paLT X Y -> paLT X Z" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F obl_below47 ((Q class)) #"pNat Q /\ paLT Q u800000000000 -> paLT Q (pow2 u40)"
			(let ((a (expt 2 47)) (b (expt 2 64)))
				`(mpbird (La1i (ordLtCongR abp_pow64)) (sylc obl_ltTrans (iand (iand anl (La1i (iani ,(bkM-nat a) ,(bkM-nat b)))) (La1i ,(bkM-lt a b))) anr))))
		(theorem F obl_bits47 ((Q class)) #"pNat Q /\ paLT Q u800000000000 -> yb_bits u40 Q"
			`(iand (La1i (iani (iani ,(bkM-nat 64) ,(bkM-lt 0 64)) (ordIrrefl ,(bkM-nat 64)))) (iand anl obl_below47)))
		(theorem F pub obl_underAt ((W K Q class)) #"obl_under W -> pNat Q /\ (mem_raw_size K /\ mem_raw_readable W Q K) -> yb_bits u40 Q"
			`(exp (Lsyl obl_bits47 (iand anrl (!! opsUseNat q anrl (mpbid (Lsyl congr_paLT (iand (Lsyl anr anr) ,same))
				(sylc (!! obl_underOf q b) anll (sylc (!! obl_first q b) (Lsyl anrr anl) (iand (Lsyl anrl anl) (Lsyl anr anr))))))))))
		(theorem F obl_outKeep ((M A K X M2 class) (i set) (bound b set))
			#"~ seq_win A K i /\ mem_raw_storeRel M A K X M2 -> E. b bytes_at M2 i b -> E. b bytes_at M i b" '(!! eximd b (bi1d (imp abp_atKeep))))
		(theorem F pub obl_underStore((W A K X W2 class)) #"obl_under W -> pNat A /\ mem_raw_storeRel W A K X W2 -> obl_under W2"
			`(exp (!! iald i (exp (casesd
				(Lcom12 (!! eex j (exp (sylc (!! obl_underOf i b) ,(pth 'anr 'anl 'anl)
					(Lsyl (!! obl_has j i b) (iand ,(let ((w (pth 'anr 'anl 'anr))) `(iand (Lsyl anl ,w) (Lsyl (Lsyl anr (Lsyl anl anr)) ,w))) anl))))))
				(exp (sylc (!! obl_underOf i b) ,(up 3) (sylc obl_outKeep (iand anr ,(pth (up 2) 'anr 'anr)) anlr))))))))

		(def F obl_store ((N M H L A P Q class) (dummy w k set)) wff
			#"E. w E. k ((obl_split N M w /\ obl_under w) /\ (obl_heap w L A H P k /\ (pAdd P k = Q /\ ~ paLT u800000000000 Q)))")
		(theorem F pub obl_loaded ((N M W Q K X class)) #"obl_split N M W -> pNat Q /\ mem_raw_loadRel W Q K X -> mem_raw_loadRel N Q K X"
			`(exp (mpbird ,(mps 'obl_loadIn '(iand (Lsyl obl_splitSym anl) anrl) '(Lsyl (Lsyl anr anl) anrr)) anrr)))
		(theorem F pub obl_stored ((M Q K X class) (n w set) (bound n2 w2 set))
			#"obl_split n M w -> pNat Q /\ mem_raw_readable w Q K -> mem_raw_size K /\ yb_bits (pMul u8 K) X -> E. n2 E. w2 ((mem_raw_storeRel n Q K X n2 /\ mem_raw_storeRel w Q K X w2) /\ obl_split n2 M w2)"
			(let ((split `(Lsyl obl_splitSym ,(up 2))))
				`(exp (exp (Lmpd
					,(mps `(!! abp_storeSet n2 ,V) (pth (up 1) 'anr 'anl) `(iand (iand anrl ,(mps 'obl_readable `(iand ,split ,(pth (up 1) 'anr 'anl)) (pth (up 1) 'anr 'anr))) anrr))
					(!! eximd n2 (exp (Lmpd
						,(mps `(!! abp_storeSet w2 ,V) (pth (up 2) 'anr 'anl) `(iand (iand (Lsyl anl anlr) ,(pth (up 2) 'anr 'anr)) (Lsyl anr anlr)))
						(!! eximd w2 (exp (iand (iand anlr anr) (mpbird (Lsyl congr_obl_split (iand ,same (iand ,same (Lsyl (Lsyl anr anr) anr))))
							(Lsyl obl_splitSym (Lsyl anr ,(mps 'obl_storeIn `(iand (Lsyl obl_splitSym ,(up 4)) ,(pth (up 3) 'anr 'anl)) (pth (up 3) 'anr 'anr) 'anlr)))))))))))))))
		(def F obl_good ((S R M H L A G P Q J class) (b set) (dummy n g set)) wff
			#"A. n A. g (obl_store n M H L A P Q /\ obl_env L A G g P Q -> pr (yb_state n g J) b e. obl_expand S R)")))
