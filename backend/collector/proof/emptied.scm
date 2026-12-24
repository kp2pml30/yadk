# After a collection the old half is 0 whole: the objects are cleared, and behind them it was 0 but for the page's word
(define-library (backend collector proof emptied)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(prefix (only (backend collector proof blanks) F) backend/collector/proof/blanks:)
		(prefix (only (backend collector proof grown) F) backend/collector/proof/grown:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/emptied"))
		(import-unit F backend/collector/proof/blanks:F)
		(import-unit F backend/collector/proof/grown:F)
		(define str string-append)
		(define span (λ (u a b) (str "E. k (obl_space " u " " a " k /\\ pAdd " a " k = " b ")")))

		# --The word of the page
		(theorem F cgd_wipeEnd_ ((P K Q class)) #"(pNat P /\ pNat K) /\ pAdd P K = Q -> pAdd P (pAdd K u8) = pAdd Q u8" (proof (by lia :cert ((0 1)))))
		(theorem F cgd_wipe ((W P Q W2 class) (bound k set)) (str (span "W" "P" "Q") " -> mem_raw_storeRel W Q u8 mz W2 -> " (span "W2" "P" "(pAdd Q u8)"))
			(named `(Lsyl (!! eex p (exp (Lsyl (!! cgu_spaceI k j) (iand
				,(mps 'cgc_zeroNext 'anll '(mpbird (Lsyl cgv_storeC (Lsyl anr anl)) anr))
				(Lsyl cgd_wipeEnd_ (iand (Lsyl anl anll) (Lsyl anr anl))))))) (!! cgd_rename k p))))
		(theorem F cgd_wiped ((W P Q E W2 class) (bound k set))
			(str "(" (span "W" "P" "Q") #" /\ " (span "W" "(pAdd Q u8)" "E") #") /\ (mem_raw_storeRel W Q u8 mz W2 /\ pNat Q) -> " (span "W2" "P" "E"))
			(named `(Lsyl (!! cgd_spans k) (iand ,(mps '(!! cgd_wipe k) 'anll 'anrl)
				,(mps '(!! cgw_freeKeep k) `(iand anrr (iand anrl (orld (Lsyl ordIrrefl (sylc pAddNat anrr (La1i ,(bkM-nat 8))))))) 'anlr)))))

		# --No turn of the collection has changed it
		(theorem F cgd_offC ((T A B class)) #"A = B -> (~ paLT T A <-> ~ paLT T B)" (proof (by congr)))
		(theorem F cgd_spanKept ((W V O P T E D N H class) (bound k set))
			(str #"((cgm_kept W V O P T E D N /\ (((pNat O /\ pNat P) /\ (pNat T /\ pNat E)) /\ (pNat D /\ pNat N))) /\ ((~ paLT P E \/ ~ paLT T H) /\ ~ paLT P (pAdd D N))) -> "
				(span "W" "P" "H") " -> " (span "V" "P" "H"))
			(let ((g (λ path (apply pth (cons 'anl path)))))
				(named `(!! eximd k (exp (iand
					,(mps 'cga_sameSpace `(Lsyl cgu_sliceSame (Lsyl cgu_keptSame (iand ,(g 'anl 'anl) (iand (iand ,(g 'anl 'anr) (Lsyl anl anrl)) (iand (iand
							(orld (Lsyl ordIrrefl ,(g 'anl 'anr 'anl 'anl 'anr)))
							(Lmpd ,(g 'anr 'anl) (eord (exp (orld anr)) (exp (orrd (mpbird (Lsyl cgd_offC (Lsyl anr anlr)) anr))))))
							(orld ,(g 'anr 'anr)))))))
						'anrl)
					anrr))))))

		# --The half
		(define sides #"((O = pAdd B u10000 /\ T = pAdd O S) \/ (T = pAdd B u10000 /\ O = pAdd T S))")
		(define nats "((pNat B /\\ pNat S) /\\ (pNat O /\\ pNat T))")
		(define given (str "(" nats #" /\ (pNat P /\ ~ paLT P O))"))
		(theorem F cgd_half1_ ((B S O T P class)) (str given #" /\ (O = pAdd B u10000 /\ T = pAdd O S) -> ~ paLT T (pAdd O S) /\ ~ paLT P (pAdd B u10000)") (proof (by lia :cert (((1 -1)) ((2 1) (0 -1))))))
		(theorem F cgd_half2_ ((B S O T P class)) (str given #" /\ (T = pAdd B u10000 /\ O = pAdd T S) -> ~ paLT P (pAdd T S) /\ ~ paLT P (pAdd B u10000)") (proof (by lia :cert (((2 1) (1 -1)) ((2 1) (1 -1) (0 -1))))))
		(theorem F cgd_half ((B S O T P class)) (str given #" /\ " sides #" -> (~ paLT P (pAdd T S) \/ ~ paLT T (pAdd O S)) /\ ~ paLT P (pAdd B u10000)")
			`(Lmpd anr (eord
				(exp (iand (orrd (Lsyl anl (Lsyl cgd_half1_ (iand anll anr)))) (Lsyl anr (Lsyl cgd_half1_ (iand anll anr)))))
				(exp (iand (orld (Lsyl anl (Lsyl cgd_half2_ (iand anll anr)))) (Lsyl anr (Lsyl cgd_half2_ (iand anll anr))))))))
		(theorem F cgd_wordsI ((T G class) (bound j set)) #"E. j (pNat j /\ pAdd T (pMul u8 j) = G) -> cgm_words T G" 'Lid)
		(theorem F cgd_halfPast ((C S B O P Q T class)) (str "cgm_halves C S B O P Q T -> " given #" /\ " sides)
			(named `(iand (iand cge_halvesNats (Lsyl (!! cgu_wordsPast j) (iand (Lsyl anl (Lsyl anr cge_halvesNats)) (Lsyl (!! cgd_wordsI j) (Lsyl anl (Lsyl anr (!! cge_halvesE j)))))))
				(Lsyl anr (Lsyl anl (!! cge_halvesE j))))))
		(theorem F pub cgd_emptied ((W W2 V C S B O P Q T X N class) (bound k set))
			(str #"((cgm_halves C S B O P Q T /\ (cgm_page W S B O Q T /\ " (span "W" "P" "Q") #")) /\ (mem_raw_storeRel W Q u8 mz W2 /\ pNat Q)) /\ "
				#"((cgm_kept W2 V O P T (pAdd T S) X N /\ obl_within X N B u10000) /\ " (span "V" "O" "P") ") -> obl_space V O S")
			(let* ((past '(Lsyl cgd_halfPast (Lsyl anl anll))) (n (λ path (apply pth (append (list past 'anl 'anl) path)))) (within '(Lsyl anr anrl)) (half `(Lsyl cgd_half ,past)))
				(named `(Lsyl (!! cgd_spanFull k) (iand ,(n 'anl 'anr) (Lsyl (!! cgd_spans k) (iand anrr
					,(mps '(!! cgd_spanKept k)
						`(iand (iand (Lsyl anl anrl) (iand (iand (iand ,(n 'anr 'anl) ,(pth past 'anl 'anr 'anl)) (iand ,(n 'anr 'anr) (sylc pAddNat ,(n 'anr 'anr) ,(n 'anl 'anr)))) (Lsyl anl ,within)))
							(iand (Lsyl anl ,half) (Lsyl cgm_le (iand (iand (iand (sylc pAddNat ,(pth within 'anl 'anl) ,(pth within 'anl 'anr)) (sylc pAddNat ,(n 'anl 'anl) (La1i ,(bkM-nat 65536)))) ,(pth past 'anl 'anr 'anl))
								(iand ,(pth within 'anr 'anr) (Lsyl anr ,half))))))
						`(Lsyl (!! cgd_wiped k) (iand (iand ,(pth 'anl 'anl 'anr 'anr) (Lsyl anl (Lsyl anr (Lsyl (!! cge_pageE k) ,(pth 'anl 'anl 'anr 'anl))))) ,(pth 'anl 'anr)))))))))))
	))
