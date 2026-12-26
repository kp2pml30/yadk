# Words that go up to where they may lie over their old places: the last one first, so each is read before anything is written there
(define-library (frontend lisp reader proof copies)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V congr)
		(prefix (only (backend baseline proof forks) F) backend/baseline/proof/forks:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/copies"))
		(import-unit F backend/baseline/proof/forks:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define same '(La1i mEqId))

		# N has at T the K words that M has at S, and is the same but there
		(def F local lrwMoves ((M N S T I X class)) wff "mem_raw_loadRel M (pAdd S (pMul u8 I)) u8 X -> mem_raw_loadRel N (pAdd T (pMul u8 I)) u8 X")
		(def F lrw_words ((M N S T K class) (dummy i x set)) wff
			#"A. i A. x ((pNat i /\ paLT i K) -> mem_raw_loadRel M (pAdd S (pMul u8 i)) u8 x -> mem_raw_loadRel N (pAdd T (pMul u8 i)) u8 x)")
		(def F lrw_copied ((M N S T K class)) wff #"blm_same (blm_span T (pAdd T (pMul u8 K))) M N /\ lrw_words M N S T K")

		# -- Numbers
		(define nats #"((pNat S /\ pNat T) /\ pNat K) /\ ~ paLT T S")
		(theorem F lrwLast ((I K class)) #"(pNat I /\ pNat K) /\ paLT I (ms K) -> ~ paLT K I" (proof (by lia :cert ((0 1)))))
		(theorem F lrwPlaceNat ((S K class)) #"pNat S /\ pNat K -> pNat (pAdd S (pMul u8 K))" (proof (by lia)))
		(theorem F lrwBelow ((S T I K class)) (str "(" nats #") /\ (pNat I /\ paLT I K) -> ~ paLT (pAdd (pAdd T (pMul u8 K)) mz) (pAdd (pAdd S (pMul u8 I)) u8)")
			(proof (by lia :cert ((0 1) (1 8)))))
		(theorem F lrwFrom ((T K class)) #"pNat T /\ pNat K -> ~ paLT (pAdd (pAdd T (pMul u8 K)) mz) T /\ ~ paLT (pAdd T (pMul u8 (ms K))) (pAdd (pAdd T (pMul u8 K)) u8)" (proof (by lia)))
		(theorem F lrwUnder ((T K class)) #"pNat T /\ pNat K -> ~ paLT T T /\ ~ paLT (pAdd T (pMul u8 (ms K))) (pAdd T (pMul u8 K))" (proof (by lia)))
		(theorem F lrwNoneAt ((T class)) "pNat T -> pAdd T (pMul u8 mz) = T" (proof (by lia)))

		(theorem F lrwLoadC ((M Q X Y class)) "X = Y -> (mem_raw_loadRel M Q u8 X <-> mem_raw_loadRel M Q u8 Y)" (proof (by congr)))

		# -- No word
		(theorem F lrw_copyNone ((M S T class)) "T. -> lrw_copied M M S T mz"
			(named '(iand blm_same0 (!! iald i (!! iald x (exp (sylc absurd (Lsyl blu_ltNone anrl) anrr)))))))

		# -- 1 word more: U is M with the last word X at its new place, and N has those before it from U
		(theorem F lrwWordC ((M N S T I J X class)) "I = J -> (lrwMoves M N S T I X <-> lrwMoves M N S T J X)" (proof (by congr)))
		(theorem F lrwWordAt ((M N S T K class) (bound i x set)) #"lrw_words M N S T K /\ (pNat i /\ paLT i K) -> lrwMoves M N S T i x"
			(named '(Lmpd anr (Lsyl (!! eal x) (Lsyl (!! eal i) anl)))))
		(define at-last "(pAdd T (pMul u8 K))")
		(define last-span (str "(blm_span (pAdd " at-last " mz) (pAdd " at-last " u8))"))
		(define more (str "((" nats #") /\ (mem_raw_loadRel M (pAdd S (pMul u8 K)) u8 X /\ (blm_same " last-span #" M U /\ mem_raw_loadRel U " at-last #" u8 X))) /\ lrw_copied U N S T K"))
		(define s-nat (on 'anl 'anl 'anl 'anl 'anl))
		(define t-nat (on 'anl 'anl 'anl 'anl 'anr))
		(define k-nat (on 'anl 'anl 'anl 'anr))
		(define first-same (on 'anl 'anr 'anr 'anl))
		(define (g p) `(Lsyl ,p anl))
		(theorem F lrwOldWord ((M U N S T K X class) (bound i x set)) (str "(" more #") /\ (pNat i /\ paLT i K) -> lrwMoves M N S T i x")
			`(syld
				(Lsyl (blm_sameLoad blm_addSet xSetS) (iand ,(g first-same) (iand (Lsyl lrwPlaceNat (iand ,(g s-nat) anrl))
					(Lsyl blk_clear (orrd (Lsyl lrwBelow (iand ,(g (on 'anl 'anl)) anr)))))))
				(Lsyl lrwWordAt (iand ,(g (on 'anr 'anr)) anr))))
		(theorem F lrwLastWord ((M U N S T K X class) (x set) (hX "xSet X")) (str more #" -> lrwMoves M N S T K x")
			`(exp (mpbird (Lsyl lrwLoadC (sylc abp_loadUniq anr ,(g (on 'anl 'anr 'anl))))
				(Lmpd ,(g (on 'anl 'anr 'anr 'anr)) (Lsyl (blm_sameLoad blm_addSet hX) (iand ,(g (on 'anr 'anl)) (iand (Lsyl lrwPlaceNat (iand ,(g t-nat) ,(g k-nat)))
					(Lsyl blk_clear (orld (Lsyl ordIrrefl (Lsyl lrwPlaceNat (iand ,(g t-nat) ,(g k-nat)))))))))))))
		(theorem F lrw_copyMore ((M U N S T K X class) (hT "xSet T") (hX "xSet X")) (str more " -> lrw_copied M N S T (ms K)")
			(named (let* ((place `(Lsyl lrwPlaceNat (iand ,t-nat ,k-nat))) (whole `(iand ,t-nat (Lsyl lrwPlaceNat (iand ,t-nat (Lsyl pSuccNat ,k-nat))))) (tk `(iand ,t-nat ,k-nat)))
				`(iand
					(Lsyl blm_sameThen (iand
						(Lmpd ,first-same (Lsyl (blk_sameMore hT blm_addSet) (iand (iand ,whole (iand (sylc pAddNat ,place (La1i ,(bkM-nat 0))) (sylc pAddNat ,place (La1i ,(bkM-nat 8))))) (Lsyl lrwFrom ,tk))))
						(Lmpd ,(on 'anr 'anl) (Lsyl (blk_sameMore hT blm_addSet) (iand (iand ,whole (iand ,t-nat ,place)) (Lsyl lrwUnder ,tk))))))
					(!! iald i (!! iald x (exp (Lmpd (sylc word_compare anrl ,(g k-nat)) (eord
						(exp (Lmpd (sylc obl_leNe (iand (Lsyl anrl anl) ,(g (g k-nat))) anr) (eord
							(exp (mpbid (Lsyl lrwWordC anr) ,(g (g (g '(lrwLastWord hX))))))
							(exp (sylc absurd ,(g (g `(Lsyl lrwLast (iand (iand anrl ,(g k-nat)) anrr)))) anr)))))
						(exp (Lsyl lrwOldWord (iand (Lsyl anl anl) (iand (Lsyl anrl anl) anr)))))))))))))
))
