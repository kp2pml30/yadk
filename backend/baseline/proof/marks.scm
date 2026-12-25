# A change that is logged, seen from each mark of an open branch: what the places had there is still known, with 1 change more behind it
(define-library (backend baseline proof marks)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) field offset)
		(only (backend baseline proof walk) le)
		(prefix (only (backend baseline proof forks) F) backend/baseline/proof/forks:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/marks"))
		(import-unit F backend/baseline/proof/forks:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define change (offset "blc_size_change"))
		(define (sized text) (foldr (λ (c r) (str (if (eqv? c #\@) (number-text change) (list->string (list c))) r)) "" (string->list text)))

		(theorem F blh_inBoth ((S T A class)) #"A e. blm_and S T -> A e. S \/ A e. T"
			(let ((in (λ (or) `(exp (,or (Lsyl (bi2i (!! df_clel z)) (Lsyl (!! iex z) (iand anll anr))))))))
				(named `(Lsyl (!! eex z (Lmpd (Lsyl (bi1i (!! mBeta x (oreqd xClel xClel))) anr) (eord ,(in 'orld) ,(in 'orrd)))) (bi1i (!! df_clel z))))))
		(theorem F blh_clearBoth ((B S T class)) #"blm_clear B S /\ blm_clear B T -> blm_clear B (blm_and S T)"
			(named '(!! iald u (!! iald v (syl5 blh_inBoth (eord (Lsyl (!! eal v) (Lsyl (!! eal u) anl)) (Lsyl (!! eal v) (Lsyl (!! eal u) anr))))))))

		# --Numbers
		(theorem F blh_before ((D I J O class)) (sized #"((pNat D /\ (pNat I /\ pNat J)) /\ (pNat O /\ ~ paLT u10 O)) /\ paLT I J -> ~ paLT (pAdd (pAdd D (pMul @ J)) mz) (pAdd (pAdd (pAdd D (pMul @ I)) O) u8)") (proof (by lia :cert ((0 1) (1 24)))))
		(theorem F blh_below ((A Q E F O class)) #"((pNat A /\ pNat Q) /\ ((pNat E /\ pNat F) /\ ~ paLT F E)) /\ (pNat O /\ ~ paLT Q (pAdd A F)) -> ~ paLT (pAdd Q O) (pAdd A E)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blh_under ((A Q D J E Z O class)) (sized #"(((pNat A /\ pNat Q) /\ (pNat D /\ pNat J)) /\ (((pNat E /\ pNat Z) /\ ~ paLT Z E) /\ (pNat O /\ ~ paLT u8 O))) /\ (~ paLT D (pAdd A Z) /\ ~ paLT (pAdd A E) (pAdd Q u10)) -> ~ paLT (pAdd (pAdd D (pMul @ J)) mz) (pAdd (pAdd Q O) u8)") (proof (by lia :cert ((3 1) (1 1) (0 1) (2 1)))))
		(define (less a b) `(iani (iani ,(bkM-nat a) ,(bkM-nat b)) ,(le a b)))
		(define arena (offset "blc_size_arena"))
		(define ends (field "changes-end"))

		# --What is apart from the new change
		(theorem F blh_wordOff ((A D I J O class)) #"(blk_behind A D /\ (pNat I /\ pNat J)) /\ ((pNat O /\ ~ paLT u10 O) /\ paLT I J) -> blm_clear (pAdd (blu_at D I) O) (bla_log A (blu_at D J))"
			`(Lsyl blh_clearBoth (iand
				(Lsyl blk_clear (orld (Lsyl anr (Lsyl blk_logUp (iand (iand anll (iand ,(on 'anl 'anr 'anl) ,(on 'anr 'anl 'anl))) (La1i ,(less ends arena)))))))
				(Lsyl blk_clear (orrd (Lsyl blh_before (iand (iand (iand ,(on 'anl 'anl 'anl 'anr) anlr) anrl) anrr)))))))
		(theorem F blh_nameOff ((A N D J O class)) #"((blk_behind A D /\ pNat J) /\ blk_isName N) /\ (pNat O /\ ~ paLT u8 O) -> blm_clear (pAdd (blk_name A N) O) (bla_log A (blu_at D J))"
			(let* ((a (on 'anl 'anl 'anl 'anl 'anl)) (q `(Lsyl blk_nameNat (iand ,a ,(on 'anl 'anr 'anl)))) (in `(Lsyl blk_inTable (iand ,a anlr))))
				`(Lsyl blh_clearBoth (iand
					(Lsyl blk_clear (orld (Lsyl blh_below (iand (iand (iand ,a ,q) (La1i ,(less ends (field "places")))) (iand anrl ,(fst in))))))
					(Lsyl blk_clear (orrd (Lsyl blh_under (iand (iand (iand (iand ,a ,q) (iand ,(on 'anl 'anl 'anl 'anl 'anr) ,(on 'anl 'anl 'anr))) (iand (La1i ,(less (field "known") arena)) anr))
						(iand ,(on 'anl 'anl 'anl 'anr) ,(snd in))))))))))

		# --The change
		(define given
			(str #"(((blk_behind A D /\ pNat J) /\ blk_isName T) /\ (blm_same (bla_log A (blu_at D J)) W M /\ bla_change M (blu_at D J) (blk_name A T) U V)) /\ "
				#"(blm_same (bla_place (blk_name A T)) M O /\ bla_words W (blk_name A T) U V)"))
		(define (g . xs) (apply on (append '(anl anl) xs)))
		(define table `(Lmpd ,(on 'anr 'anl) (Lsyl blk_sameTable (iand ,(g 'anl 'anl 'anl 'anl) ,(g 'anr)))))
		(theorem F blh_kept ((A D J T U V W M O class)) (str given " -> blu_kept W O D J")
			(let ((word (λ (o p)
					(define off `(Lsyl blk_logWord (iand ,(on 'anl 'anl 'anl 'anl 'anl 'anl) (iand ,(on 'anl 'anr 'anl) (La1i ,(bkM-nat o))))))
					`(Lmpd (Lmpd ,p (Lsyl (blm_sameLoad blm_addSet xSetS) (iand ,(on 'anl 'anl 'anl 'anr 'anl) (iand ,(fst off)
							(Lsyl blh_wordOff (iand (iand ,(on 'anl 'anl 'anl 'anl 'anl 'anl) (iand ,(on 'anl 'anr 'anl) ,(on 'anl 'anl 'anl 'anl 'anl 'anr)))
								(iand (La1i (iani ,(bkM-nat o) ,(le o 16))) ,(on 'anl 'anr 'anr))))))))
						(Lsyl (blm_sameLoad blm_addSet xSetS) (iand (Lsyl ,table ,(on 'anl 'anl)) ,off))))))
				(named `(!! iald i (exp (!! iald p (!! iald x (!! iald y (exp (iand ,(word 0 (on 'anr 'anl)) (iand ,(word 8 (on 'anr 'anr 'anl)) ,(word 16 (on 'anr 'anr 'anr)))))))))))))
		(theorem F blh_entry ((A D J T U V W M O class) (hU "xSet U") (hV "xSet V")) (str given " -> blu_entry O D J (blk_name A T) U V")
			(let* ((d (g 'anl 'anl 'anl 'anr)) (at `(Lsyl anl (Lsyl blk_logNat (iand ,d ,(g 'anl 'anr)))))
					(word (λ (o set p) `(Lmpd ,p (Lsyl (blm_sameLoad blm_addSet ,set) (iand ,table (Lsyl blk_logWord (iand ,(g 'anl 'anl) (iand ,(g 'anl 'anr) (La1i ,(bkM-nat o)))))))))))
				`(iand ,(word 0 'blm_addSet `(mpbid ,(congr 'congr_mem_raw_loadRel same `(Lsyl blm_zero ,at) same same) ,(on 'anl 'anr 'anr 'anl)))
					(iand ,(word 8 'hU (on 'anl 'anr 'anr 'anr 'anl)) ,(word 16 'hV (on 'anl 'anr 'anr 'anr 'anr))))))
		(theorem F blh_other ((A D J T N U V W M O X Y class) (hX "xSet X") (hY "xSet Y"))
			(str "(" given #") /\ blk_isName N -> ~ blk_name A T = blk_name A N -> bla_words W (blk_name A N) X Y -> bla_words O (blk_name A N) X Y")
			(let* ((a (on 'anl 'anl 'anl 'anl 'anl 'anl 'anl 'anl)) (q `(Lsyl blk_nameNat (iand ,a ,(on 'anl 'anr 'anl))))
					(clear (λ (o) `(Lsyl blh_nameOff (iand (iand ,(on 'anl 'anl 'anl 'anl 'anl) anlr) (La1i (iani ,(bkM-nat o) ,(le o 8))))))))
				`(exp (syld
					(Lsyl (blk_sameWords blm_addSet hX hY) (iand ,(on 'anl 'anl 'anl 'anr 'anl)
						(iand ,q (iand (mpbird ,(congr 'congr_blm_clear `(Lsyl blm_zero ,q) same) ,(clear 0)) ,(clear 8)))))
					(Lsyl (blk_else hX hY) (iand (iand ,(on 'anl 'anl 'anr 'anl) (iand ,a (iand ,(on 'anl 'anl 'anl 'anl 'anr 'anl) ,(on 'anl 'anr 'anl)))) anr))))))
		# at the mark D, J changes ago, each place has what it had there, now 1 + J changes ago
		(theorem F pub blh_logged ((A D J T N U V W M O X Y class) (hJ "xSet J") (hU "xSet U") (hV "xSet V") (hX "xSet X") (hY "xSet Y"))
			(str "(" given #") /\ blk_isName N -> blu_had W D J (blk_name A N) X Y -> blu_had O D (ms J) (blk_name A N) X Y")
			`(Lsyl (blu_hadMore hJ blm_addSet hU hV blm_addSet hX hY)
				(iand (iand ,(on 'anl 'anl 'anl 'anl 'anr) (Lsyl blh_kept anl)) (iand (Lsyl (blh_entry hU hV) anl) (iand ,(on 'anl 'anr 'anr) (blh_other hX hY))))))
))
