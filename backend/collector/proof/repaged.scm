# What a collection leaves, with the words of the request in the page
(define-library (backend collector proof repaged)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(prefix (only (backend collector proof settled) F) backend/collector/proof/settled:)
		(prefix (only (backend collector proof asked) F) backend/collector/proof/asked:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/repaged"))
		(import-unit F backend/collector/proof/settled:F)
		(import-unit F backend/collector/proof/asked:F)
		(define str string-append)
		(define eight `(La1i ,(bkM-nat 8)))

		# --The halves and the page
		(define first #"(O = pAdd B u10000 /\ T = pAdd O S)")
		(define second #"(T = pAdd B u10000 /\ O = pAdd T S)")
		(define given #"((((pNat B /\ pNat S) /\ (pNat O /\ pNat T)) /\ (pNat P /\ pNat Q)) /\ ((~ paLT u800000000000 (pAdd B (pAdd u10000 (pMul u2 S))) /\ ~ paLT (pAdd O S) (pAdd Q u8)) /\ ~ paLT Q P))")
		(define places #"((~ paLT O (pAdd B u10000) /\ ~ paLT T (pAdd B u10000)) /\ (~ paLT u800000000000 P /\ ~ paLT u800000000000 (pAdd T S)))")
		(theorem F cgd_sides1_ ((B S O P Q T class)) (str given #" /\ " first #" -> ~ paLT T P /\ " places)
			(proof (by lia :cert (((1 -1) (3 1) (4 1)) ((((0 -1)) ((1 -1) (0 -1))) (((2 1) (0 1) (3 1) (4 1)) ((2 1) (0 1) (1 1))))))))
		(theorem F cgd_sides2_ ((B S O P Q T class)) (str given #" /\ " second #" -> ~ paLT O (pAdd T S) /\ " places)
			(proof (by lia :cert (((1 -1)) ((((0 -1) (1 -1)) ((0 -1))) (((2 1) (0 1) (1 1) (3 1) (4 1)) ((2 1) (0 1))))))))
		(theorem F cgd_sidesOf_ ((B S O P Q T class)) (str given #" /\ (" first #" \/ " second ") -> cgm_sides B O P T (pAdd T S)")
			(let ((side (λ (or by) `(exp (iand (,or (Lsyl anl (Lsyl ,by (iand anll anr)))) (Lsyl anr (Lsyl ,by (iand anll anr))))))) (nat (λ path (apply pth (append '(anl anl) path)))))
				`(iand (iand (iand ,(nat 'anl 'anl 'anl) (iand ,(nat 'anl 'anr 'anl) ,(nat 'anr 'anl))) (iand ,(nat 'anl 'anr 'anr) (sylc pAddNat ,(nat 'anl 'anr 'anr) ,(nat 'anl 'anl 'anr))))
					(Lmpd (Lmpd anr (eord ,(side 'orrd 'cgd_sides1_) ,(side 'orld 'cgd_sides2_))) (exp (iand (iand (Lsyl anl anr) (Lsyl anl (Lsyl anr anr))) (Lsyl anr (Lsyl anr anr))))))))
		(define past #"(cgm_halves C S B O P Q T /\ (pNat Q /\ ~ paLT Q P))")
		(theorem F cgd_sidesOf ((C S B O P Q T class)) (str past " -> cgm_sides B O P T (pAdd T S)")
			(let ((h '(Lsyl (!! cge_halvesE j) anl)))
				(named `(Lsyl cgd_sidesOf_ (iand (iand
					(iand (Lsyl cge_halvesNats anl) (iand (Lsyl anl (Lsyl anr (Lsyl anl (Lsyl cgd_halfPast anl)))) anrl))
					(iand (iand ,(pth h 'anl 'anl 'anr 'anr) ,(pth h 'anr 'anr)) anrr)) ,(pth h 'anl 'anr))))))
		(define roots "(pAdd B (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 u1)))))))")
		(theorem F cgd_wordPast_ ((B P Q class)) (str #"((pNat B /\ pNat P) /\ pNat Q) /\ (~ paLT P (pAdd B u10000) /\ ~ paLT Q P) -> ~ paLT Q " roots #" /\ ~ paLT Q (pAdd B u8)")
			(proof (by lia :cert (((0 1) (1 1)) ((0 1) (1 1))))))
		(theorem F cgd_wordPast ((C S B O P Q T class)) (str past " -> ~ paLT Q " roots #" /\ ~ paLT Q (pAdd B u8)")
			'(Lsyl cgd_wordPast_ (iand (iand (iand (Lsyl anl (Lsyl anl (Lsyl cge_halvesNats anl))) (Lsyl anl (Lsyl anr (Lsyl anl (Lsyl cgd_halfPast anl))))) anrl)
				(iand (Lsyl anr (Lsyl cgd_half (Lsyl cgd_halfPast anl))) anrr))))

		# --The words behind a collection
		(define (asked w) (str "cgd_asked " w " B X J K W1 O1 K1 W3 Y2 O2 K2"))
		(theorem F cgd_askedUp ((N M W B X J K W1 O1 K1 W3 Y2 O2 K2 class)) (str #"obl_split N M W /\ pNat B -> " (asked "W") " -> " (asked "N"))
			(let ((word (λ (k . path) (mps 'cgu_loadUp `(iand anll (sylc pAddNat anlr (La1i ,(bkM-nat k)))) (apply pth (append '(anr anl) path))))))
				`(exp (iand (iand (iand (iand ,(word 8 'anl 'anl 'anl) ,(word 16 'anl 'anl 'anr)) (iand ,(word 32 'anl 'anr 'anl) (iand ,(word 40 'anl 'anr 'anr 'anl) ,(word 72 'anl 'anr 'anr 'anr))))
					(iand (iand ,(word 48 'anr 'anl 'anl) ,(word 56 'anr 'anl 'anr)) (iand ,(word 64 'anr 'anr 'anl) ,(word 80 'anr 'anr 'anr)))) (Lsyl anr anr)))))
		(theorem F cgd_askedThere ((M W W2 C S B O P Q T X N J K W1 O1 K1 W3 Y2 O2 K2 class) (u w set))
			(str "((" past #" /\ (cgm_page W S B O Q T /\ mem_raw_storeRel W Q u8 mz W2)) /\ ((cgm_kept W2 w O P T (pAdd T S) X N /\ obl_split u M w) /\ ((pNat X /\ pNat N) /\ X = " roots "))) -> "
				(asked "W") " -> " (asked "u") #" /\ mem_raw_loadRel u B u8 O")
			(let* ((c (λ path (apply pth (cons 'anl path)))) (halves (c 'anl 'anl)) (sides `(Lsyl cgd_sidesOf ,halves)) (nat-b (pth sides 'anl 'anl 'anl)) (nat-q (pth halves 'anr 'anl)) (store (c 'anl 'anr 'anr)) (kept (c 'anr 'anl 'anl))
					(split `(iand ,(c 'anr 'anl 'anr) ,nat-b)) (off `(Lsyl cgd_wordPast ,halves)))
				(named `(exp (iand
					,(mps 'cgd_askedUp split `(Lsyl cgd_askedKept (iand (iand (iand ,kept ,sides) ,(c 'anr 'anr)) (Lsyl cgd_askedStore (iand (iand (iand (iand ,nat-b ,nat-q) (orrd ,(fst off))) ,store) anr)))))
					,(mps 'cgu_loadUp split (mps 'cgu_keptWord
						`(iand (iand ,kept (iand (iand ,(pth sides 'anl 'anl 'anr) ,(pth sides 'anl 'anr)) ,(c 'anr 'anr 'anl)))
							(iand ,nat-b (iand ,(mps 'cgm_pageOff sides `(iand (iand ,nat-b ,eight) (Lsyl cgd_pageHead_ ,nat-b)))
								(orrd (Lsyl cgd_rootsPast_ (iand (iand ,(c 'anr 'anr 'anl 'anl) ,nat-b) ,(c 'anr 'anr 'anr)))))))
						(mps 'cgs_wordKeep `(iand (iand (iand ,nat-q ,nat-b) (orrd ,(snd off))) ,store) `(Lsyl anl (Lsyl anr (Lsyl anl (Lsyl (!! cge_pageE k) ,(c 'anl 'anr 'anl)))))))))))))

		(define start (str
			#"(((cgm_ready W L C S A I B O P Q T X R Z /\ E. k (obl_space W P k /\ pAdd P k = Q)) /\ cgd_void I) /\ "
			#"(mem_raw_storeRel W Q u8 mz W2 /\ mem_raw_storeRel W2 B u8 T U))"))
		(define after #"(cgm_collected M W2 L C S A I B O P T X R Z u g /\ (pNat D /\ (~ paLT D g /\ ~ paLT (pAdd T S) (pAdd D u8))))")
		(theorem F cgd_askedThen ((M W W2 U L C S A I B O P Q T X R Z J K W1 O1 K1 W3 Y2 O2 K2 g D class) (u set) (bound k set))
			(str "(" start #" /\ " after #") /\ " (asked "W") " -> (" (asked "u") #" /\ mem_raw_loadRel u B u8 O) /\ cgd_placed B S O T g D")
			(let* ((c (λ path (apply pth (append '(anl anl) path)))) (r (λ path (apply pth (cons `(Lsyl (!! cgu_readyE n) ,(c 'anl 'anl 'anl 'anl)) path)))) (b (λ path (apply pth (cons 'anr path)))) (within (r 'anr 'anr 'anr 'anl)))
				(named `(Lmpd (Lsyl (!! cgd_collectedE w f i a k l m j) ,(pth 'anl 'anr 'anl)) ,(elim '(w f i a) `(iand
					,(mps 'cgd_askedThere
						`(iand (iand (iand ,(r 'anl 'anl 'anl) ,(r 'anl 'anl 'anr 'anl)) (iand ,(r 'anl 'anr 'anl) ,(c 'anl 'anr 'anl)))
							(iand (iand (Lsyl anr (Lsyl cgd_bothE ,(b 'anl 'anl))) (Lsyl anl (Lsyl cgd_bothE ,(b 'anl 'anl)))) (iand ,(pth within 'anl) ,(r 'anr 'anl 'anl))))
						'anlr)
					(Lsyl cgd_place (iand (iand ,(r 'anl 'anl 'anl) ,(b 'anr 'anl 'anl 'anl)) ,(c 'anr 'anr)))))))))

		# --After the 2 stores
		(theorem F cgd_newPast_ ((B D class)) (str #"(pNat B /\ pNat D) /\ ~ paLT D (pAdd B u10000) -> ~ paLT D " roots) (proof (by lia :cert ((0 1)))))
		(theorem F pub cgd_turned ((M W W2 U L C S A I B O P Q T X R Z J K W1 O1 K1 W3 Y2 O2 K2 g D class) (u set) (bound k v n set))
			(str "(" start #" /\ " after #") /\ " (asked "W") " -> "
				#"E. v E. n (((mem_raw_storeRel u B u8 T v /\ mem_raw_storeRel v D u8 B n) /\ cgd_free M U L C S A I O P T X R Z n g D) /\ "
				"((" (asked "v") #" /\ " (asked "n") #") /\ mem_raw_loadRel u B u8 O))")
			(let* ((there '(Lsyl (!! cgd_askedThen k) anl)) (placed (pth there 'anr)) (at (λ path (apply pth (cons `(Lsyl cgd_placedE ,placed) path)))) (nat-b (at 'anl 'anl 'anl 'anl)) (nat-d (at 'anl 'anr 'anr))
					(one `(Lsyl cgd_askedStore (iand (iand (iand (iand ,nat-b ,nat-b) (orld (Lsyl ordIrrefl (sylc pAddNat ,nat-b ,eight)))) ,(pth 'anr 'anl 'anl)) ,(pth there 'anl 'anl)))))
				`(Lmpd (Lsyl (!! cgd_settled k v n) anl) (!! eximd v (!! eximd n (exp (iand anr (iand
					(iand ,one (Lsyl cgd_askedStore (iand (iand (iand (iand ,nat-b ,nat-d) (orrd (Lsyl cgd_newPast_ (iand (iand ,nat-b ,nat-d) ,(pth `(Lsyl cgd_near ,placed) 'anr 'anr 'anr))))) ,(pth 'anr 'anl 'anr)) ,one)))
					,(pth there 'anl 'anr)))))))))
	))
