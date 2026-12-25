# The start of a 2nd arm: `undo` gives each place back what it had at the start of the 1st one, for this branch and those around it
(define-library (backend baseline proof forks)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add bkM-mul)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (frontend sx baseline proof blocks) number-text)
		(only (backend baseline proof common) field offset pre ok-goal contract contract-steps)
		(only (backend baseline proof walk) le)
		(prefix (only (backend baseline proof undo) F) backend/baseline/proof/undo:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/forks"))
		(import-unit F backend/baseline/proof/undo:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define change (offset "blc_size_change"))
		# TEXT with the size of a change for each @
		(define (sized text) (foldr (λ (c r) (str (if (eqv? c #\@) (number-text change) (list->string (list c))) r)) "" (string->list text)))

		# --1 turn: D is the last change, before it was T that had X and Y
		(theorem F blk_back ((M D class)) (sized #"blm_area M D @ -> pAdd D @ = pAdd D @ /\ (yb_bits u40 (pAdd D @) /\ yb_bits u40 D)")
			`(iand ,same (iand (blm_atBits ,(bkM-nat change) (ordIrrefl ,(bkM-nat change))) blm_baseBits)))
		(define turn
			(list "blk_turn" "undo" '(D T X Y U Q) '() (ok-goal "undo" '("D" "A" "U" "Q"))
				(sized (str #"((blm_area M D @ /\ blm_area M T blc_size_place) /\ (~ pAdd D @ = Q /\ (yb_bits u40 U /\ yb_bits u40 Q))) /\ "
					#"((mem_raw_loadRel M D u8 T /\ (mem_raw_loadRel M (pAdd D blf_change_what) u8 X /\ mem_raw_loadRel M (pAdd D blf_change_value) u8 Y)) /\ "
					"blm_apart (pAdd D mz) (pAdd D @) (pAdd T mz) (pAdd T blc_size_place))"))
				(list #"blm_same (bla_place T) M m /\ bla_words m T X Y" '(and (blm_same (bla_place T) M m) (bla_words m T X Y))
					(λ (ask) `(iand ,(ask 'same) (iand ,((ask 'load) 'T 0) ,((ask 'load) 'T 8)))))
				(list
					(list 'params (list (list 'at 'D change) '(at A 0) 'U 'Q)) (list 'changes "(bla_place T)")
					(list 'bases (list (list 'D "D" 'hD change (pre 'anl 'anl 'anl)) (list 'T "T" 'hT 16 (pre 'anl 'anl 'anr))))
					(list 'values (list (list 'X "X" 'hX `(Lsyl blm_loadBits ,(pre 'anr 'anl 'anr 'anl))) (list 'Y "Y" 'hY `(Lsyl blm_loadBits ,(pre 'anr 'anl 'anr 'anr)))
						(list 'U "U" 'hU (pre 'anl 'anr 'anr 'anl)) (list 'Q "Q" 'hQ (pre 'anl 'anr 'anr 'anr))))
					(list 'loads (list (list 'D 0 '(at T 0) (pre 'anr 'anl 'anl)) (list 'D 8 'X (pre 'anr 'anl 'anr 'anl)) (list 'D 16 'Y (pre 'anr 'anl 'anr 'anr))))
					(list 'subs (list (list 'T 0 16 '(La1i (blm_spanHas blm_addSet blm_addSet)))))
					(list 'aparts (list (list 'D 0 change 'T 0 16 (pre 'anr 'anr))))
					(list 'facts (list (list (list 'eq (list 'at 'D change) 'Q) 'no (pre 'anl 'anr 'anl)) (list (list 'sub (list 'at 'D change) change) '(at D 0) `(Lsyl blk_back ,(pre 'anl 'anl 'anl)))))
					(list 'keep '((T 0) (T 8))))))
		(define F (apply contract (cons F turn)))

		# --The places of the names, and the log, which is behind the arena
		(def F blk_name ((A N class)) class "pAdd (pAdd A blf_places) (pMul blc_size_place N)")
		(def F blk_table ((A class)) class "blm_span (pAdd A blf_places) (pAdd A blf_known)")
		(def F blk_isName ((N class)) wff #"pNat N /\ paLT N blc_names")
		(def F blk_behind ((A C class)) wff #"(pNat A /\ pNat C) /\ ~ paLT C (pAdd A blc_size_arena)")
		(def F blk_change ((M A C I class) (dummy n x y set)) wff #"E. n E. x E. y (blk_isName n /\ blu_entry M C I (blk_name A n) x y)")
		(def F blk_log ((M A C K class) (dummy i set)) wff #"A. i ((pNat i /\ paLT i K) -> blk_change M A C i)")
		# from W to M the changes behind C, K of them, are undone, for the mark C and for each before it
		(def F blk_undone ((W M A C K class) (dummy j c n x y set)) wff
			(str #"blm_same (blk_table A) W M /\ A. j A. c A. n A. x A. y (((pNat j /\ C = blu_at c j) /\ (blk_behind A c /\ blk_isName n)) -> "
				"blu_had W c (pAdd j K) (blk_name A n) x y -> blu_had M c j (blk_name A n) x y)"))
		(define F (congr-lemmas F '((blk_change 4 #t) (blk_undone 5 #t) (blu_had 6 #t) (bla_place 1 #f))))
		(define places (field "places"))
		(define known (field "known"))
		(define names (offset "blc_names"))
		(define arena (offset "blc_size_arena"))
		(define table-is `(iani (iani ,(bkM-nat places) ,(bkM-nat known)) (Teqtr (Taddeq2 ,(bkM-mul 16 names)) ,(bkM-add places (* 16 names)))))
		(define arena-is `(iani (iani ,(bkM-nat known) ,(bkM-nat arena)) (ax_mp (iani (iani ,(bkM-nat arena) ,(bkM-nat known)) ,(bkM-lt known arena)) blm_leLt)))

		# --Numbers
		(theorem F blk_nameIn1 ((A N F E Z class)) #"((pNat A /\ pNat N) /\ paLT N Z) /\ (((pNat F /\ pNat E) /\ pAdd F (pMul u10 Z) = E) /\ pNat Z) -> ~ paLT (pAdd (pAdd A F) (pMul u10 N)) (pAdd A F) /\ ~ paLT (pAdd A E) (pAdd (pAdd (pAdd A F) (pMul u10 N)) u10)"
			(proof (by lia :cert (#false ((1 16) (0 1))))))
		(theorem F blk_sumNat ((A F class)) #"pNat A /\ pNat F -> pNat (pAdd A F)" '(imp pAddNat))
		(theorem F blk_nameNat1 ((A N F class)) #"(pNat A /\ pNat N) /\ pNat F -> pNat (pAdd (pAdd A F) (pMul u10 N))" (proof (by lia)))
		(theorem F blk_nameNat ((A N class)) #"pNat A /\ pNat N -> pNat (blk_name A N)" `(Lsyl blk_nameNat1 (iand Lid (La1i ,(bkM-nat places)))))
		(theorem F blk_nameUp ((A N K F O class)) #"((pNat A /\ (pNat N /\ pNat K)) /\ (pNat F /\ pNat O)) /\ paLT N K -> ~ paLT (pAdd (pAdd (pAdd A F) (pMul u10 K)) O) (pAdd (pAdd (pAdd A F) (pMul u10 N)) u10)" (proof (by lia :cert ((0 16)))))
		(theorem F blk_nameDown ((A N K F O class)) #"((pNat A /\ (pNat N /\ pNat K)) /\ ((pNat F /\ pNat O) /\ ~ paLT u8 O)) /\ paLT K N -> ~ paLT (pAdd (pAdd (pAdd A F) (pMul u10 N)) mz) (pAdd (pAdd (pAdd (pAdd A F) (pMul u10 K)) O) u8)" (proof (by lia :cert ((0 1) (1 16)))))
		(theorem F blk_atMore ((C J K class)) (sized #"(pNat C /\ pNat J) /\ pNat K -> pAdd (pAdd C (pMul @ J)) (pMul @ K) = pAdd C (pMul @ (pAdd J K))") (proof (by lia)))
		(theorem F blk_atNext ((C K class)) (sized #"pNat C /\ pNat K -> pAdd C (pMul @ (ms K)) = pAdd (pAdd C (pMul @ K)) @") (proof (by lia)))
		(theorem F blk_atNone ((C class)) (sized "pNat C -> pAdd C (pMul @ mz) = C") (proof (by lia)))
		(theorem F blk_atNe ((C K class)) (sized #"pNat C /\ pNat K -> ~ pAdd (pAdd C (pMul @ K)) @ = C") (proof (by lia)))
		(theorem F blk_addNext ((J K class)) #"pNat J /\ pNat K -> pAdd J (ms K) = ms (pAdd J K)" (proof (by lia)))
		(theorem F blk_addNone ((J class)) "pNat J -> pAdd J mz = J" (proof (by lia)))
		(theorem F blk_logUp ((A C I O E Z class)) (sized #"(((pNat A /\ pNat C) /\ ~ paLT C (pAdd A Z)) /\ (pNat I /\ pNat O)) /\ ((pNat E /\ pNat Z) /\ ~ paLT Z E) -> pNat (pAdd (pAdd C (pMul @ I)) O) /\ ~ paLT (pAdd (pAdd C (pMul @ I)) O) (pAdd A E)")
			(proof (by lia :cert (#false ((1 1) (0 1))))))
		# the change K in the room of 1 + K, and the K before it
		(theorem F blk_logNat ((C K class)) (sized #"pNat C /\ pNat K -> pNat (pAdd C (pMul @ K)) /\ pNat (pMul @ K)") (proof (by lia)))
		(theorem F blk_logPart ((C K class)) (sized #"pNat C /\ pNat K -> ~ paLT (pAdd C (pMul @ K)) C /\ ~ paLT (pAdd C (pMul @ (ms K))) (pAdd (pAdd C (pMul @ K)) @)") (proof (by lia)))
		(theorem F blk_logRest ((C K class)) (sized #"pNat C /\ pNat K -> ~ paLT (pAdd C (pMul @ (ms K))) (pAdd C (pMul @ K))") (proof (by lia)))
		(theorem F blk_lowPart ((B K Q W class)) #"((pNat B /\ pNat K) /\ ~ paLT u800000000000 (pAdd B K)) /\ ((pNat Q /\ pNat W) /\ (~ paLT Q B /\ ~ paLT (pAdd B K) (pAdd Q W))) -> ~ paLT u800000000000 (pAdd Q W)" (proof (by lia :cert ((2 1) (0 1)))))
		(theorem F blk_part ((M B K Q W class)) #"blm_area M B K /\ ((pNat Q /\ pNat W) /\ (~ paLT Q B /\ ~ paLT (pAdd B K) (pAdd Q W))) -> blm_area M Q W"
			`(iand (iand ,(on 'anr 'anl) (Lsyl blk_lowPart (iand ,(on 'anl 'anl) anr)))
				,(mps 'abp_winRead (on 'anl 'anl 'anl 'anl) (on 'anr 'anl 'anl) (on 'anr 'anl 'anr) (on 'anr 'anr 'anl) (on 'anr 'anr 'anr) (on 'anl 'anr))))

		# --What is apart from a place, from all places
		(theorem F blk_spanIs ((X Y class) (u v set)) "pr u v e. blm_span X Y -> u = X /\\ v = Y"
			(named '(Lsyl (!! eex a (!! eex b (iand (mEqTrd (opsSym anll) anrl) (mEqTrd (opsSym anlr) anrr)))) (!! xRelE a b xSetS xSetS))))
		(define apart-span
			(let ((is '(Lsyl blk_spanIs anr)))
				(named `(!! iald u (!! iald v (exp (mpbird (oreqd (noteqd ,(congr 'congr_paLT same (snd is))) (noteqd ,(congr 'congr_paLT (fst is) same))) anl)))))))
		(theorem F blk_clear ((B X Y class)) #"~ paLT B Y \/ ~ paLT X (pAdd B u8) -> blm_clear B (blm_span X Y)"
			apart-span)
		(theorem F blk_free ((B X Y class)) #"~ paLT B Y \/ ~ paLT X (pAdd B u1) -> blm_free B (blm_span X Y)" apart-span)
		(theorem F blk_logWord ((A C I O class)) #"blk_behind A C /\ (pNat I /\ pNat O) -> pNat (pAdd (blu_at C I) O) /\ blm_clear (pAdd (blu_at C I) O) (blk_table A)"
			`(Lmpd (Lsyl blk_logUp (iand Lid (La1i ,arena-is))) (exp (iand anrl (Lsyl blk_clear (orld anrr))))))
		(theorem F blk_inTable ((A N class)) #"pNat A /\ blk_isName N -> ~ paLT (blk_name A N) (pAdd A blf_places) /\ ~ paLT (pAdd A blf_known) (pAdd (blk_name A N) blc_size_place)"
			`(Lsyl blk_nameIn1 (iand (iand (iand anl anrl) anrr) (La1i (iani ,table-is ,(bkM-nat names))))))
		(theorem F blk_less1 ((B Y W class)) #"(((pNat B /\ pNat Y) /\ pNat W) /\ ~ paLT Y W) /\ ~ paLT B Y -> ~ paLT B W" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blk_less2 ((B X V class)) #"(((pNat B /\ pNat X) /\ pNat V) /\ ~ paLT V X) /\ ~ paLT X (pAdd B u8) -> ~ paLT V (pAdd B u8)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F blk_less3 ((B X V class)) #"(((pNat B /\ pNat X) /\ pNat V) /\ ~ paLT V X) /\ ~ paLT X (pAdd B u1) -> ~ paLT V (pAdd B u1)" (proof (by lia :cert ((1 1) (0 1)))))
		(define (less-span under)
			`(Lmpd ,(on 'anr 'anr) (eord
				(exp (orld (Lsyl blk_less1 (iand (iand (iand (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anl 'anl 'anl 'anr 'anr)) ,(on 'anl 'anl 'anr 'anr)) ,(on 'anl 'anr 'anl 'anr)) anr))))
				(exp (orrd (Lsyl ,under (iand (iand (iand (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anl 'anl 'anl 'anr 'anl)) ,(on 'anl 'anl 'anr 'anl)) ,(on 'anl 'anr 'anl 'anl)) anr)))))))
		(theorem F blk_less ((B X Y V W class)) #"((pNat B /\ (pNat X /\ pNat Y)) /\ (pNat V /\ pNat W)) /\ ((~ paLT V X /\ ~ paLT Y W) /\ (~ paLT B Y \/ ~ paLT X (pAdd B u8))) -> ~ paLT B W \/ ~ paLT V (pAdd B u8)"
			(less-span 'blk_less2))
		(theorem F blk_lessOctet ((B X Y V W class)) #"((pNat B /\ (pNat X /\ pNat Y)) /\ (pNat V /\ pNat W)) /\ ((~ paLT V X /\ ~ paLT Y W) /\ (~ paLT B Y \/ ~ paLT X (pAdd B u1))) -> ~ paLT B W \/ ~ paLT V (pAdd B u1)"
			(less-span 'blk_less3))
		(define (at-span clear n)
			(of-names '((u hU) (v hV)) `(imp (and (,clear B S) (wcel (pr u v) S)) (or (not (paLT B v)) (not (paLT u (pAdd B ,n))))) '(imp (Lsyl (!! eal v) (!! eal u)))))
		(theorem F blk_clearAt ((B S U V class) (hU "xSet U") (hV "xSet V")) #"blm_clear B S /\ pr U V e. S -> ~ paLT B V \/ ~ paLT U (pAdd B u8)" (at-span 'blm_clear '(u8)))
		(theorem F blk_freeAt ((B S U V class) (hU "xSet U") (hV "xSet V")) #"blm_free B S /\ pr U V e. S -> ~ paLT B V \/ ~ paLT U (pAdd B u1)" (at-span 'blm_free '(u1)))
		# what changes only the octets from V to W changes only those from X to Y
		(theorem F blk_sameMore ((X Y V W M N class) (hX "xSet X") (hY "xSet Y"))
			#"((pNat X /\ pNat Y) /\ (pNat V /\ pNat W)) /\ (~ paLT V X /\ ~ paLT Y W) -> blm_same (blm_span V W) M N -> blm_same (blm_span X Y) M N"
			(named `(exp (iand
				(!! iald b (!! iald x (exp (Lmpd
					(iand anrl (Lsyl blk_clear (Lsyl blk_less (iand (iand (iand anrl ,(on 'anl 'anl 'anl 'anl)) ,(on 'anl 'anl 'anl 'anr))
						(iand ,(on 'anl 'anl 'anr) (Lsyl (blk_clearAt hX hY) (iand anrr (La1i (blm_spanHas hX hY)))))))))
					(Lsyl (!! eal x) (Lsyl (!! eal b) ,(on 'anl 'anr 'anl)))))))
				(iand (Lsyl (Lsyl anl anr) anr)
					(!! iald b (!! iald x (exp (Lmpd
						(iand anrl (Lsyl blk_free (Lsyl blk_lessOctet (iand (iand (iand anrl ,(on 'anl 'anl 'anl 'anl)) ,(on 'anl 'anl 'anl 'anr))
							(iand ,(on 'anl 'anl 'anr) (Lsyl (blk_freeAt hX hY) (iand anrr (La1i (blm_spanHas hX hY)))))))))
						(Lsyl (!! eal x) (Lsyl (!! eal b) ,(on 'anl 'anr 'anr 'anr))))))))))))
		(theorem F blk_sameWords ((S M N Q X Y class) (hQ "xSet Q") (hX "xSet X") (hY "xSet Y"))
			#"blm_same S M N /\ (pNat Q /\ (blm_clear Q S /\ blm_clear (pAdd Q u8) S)) -> bla_words M Q X Y -> bla_words N Q X Y"
			`(exp (iand
				(Lmpd (Lsyl anl anr) (Lsyl (blm_sameLoad hQ hX) (iand anll (iand ,(on 'anl 'anr 'anl) ,(on 'anl 'anr 'anr 'anl)))))
				(Lmpd (Lsyl anr anr) (Lsyl (blm_sameLoad blm_addSet hY) (iand anll (iand (sylc pAddNat ,(on 'anl 'anr 'anl) (La1i ,(bkM-nat 8))) ,(on 'anl 'anr 'anr 'anr))))))))
		(theorem F blk_twoNames ((T N class)) #"(pNat T /\ pNat N) /\ ~ T = N -> paLT T N \/ paLT N T"
			`(Lmpd (sylc word_compare anll anlr) (eord
				(exp (Lmpd ,(mps 'obl_leNe 'anll 'anr) (eord (exp (sylc absurd ,(on 'anl 'anl 'anr) (opsSym anr))) (exp (orrd anr)))))
				(exp (orld anr)))))
		(theorem F blk_elseClear ((A T N O class)) #"((pNat A /\ (pNat T /\ pNat N)) /\ ~ T = N) /\ (pNat O /\ ~ paLT u8 O) -> blm_clear (pAdd (blk_name A N) O) (bla_place (blk_name A T))"
			(let ((nats (on 'anl 'anl 'anl)))
				`(Lsyl blk_clear (Lmpd (Lsyl blk_twoNames (iand ,(on 'anl 'anl 'anr) anlr)) (eord
					(exp (orld (Lsyl blk_nameUp (iand (iand ,nats (iand (La1i ,(bkM-nat places)) ,(on 'anl 'anr 'anl))) anr))))
					(exp (orrd (Lsyl blk_nameDown (iand (iand ,nats (iand (iand (La1i ,(bkM-nat places)) ,(on 'anl 'anr 'anl)) ,(on 'anl 'anr 'anr))) anr)))))))))
		(theorem F blk_else ((W M A T N X Y class) (hX "xSet X") (hY "xSet Y"))
			#"(blm_same (bla_place (blk_name A T)) W M /\ (pNat A /\ (pNat T /\ pNat N))) /\ ~ blk_name A T = blk_name A N -> bla_words W (blk_name A N) X Y -> bla_words M (blk_name A N) X Y"
			(let* ((nat `(Lsyl blk_nameNat (iand ,(on 'anl 'anr 'anl) ,(on 'anl 'anr 'anr 'anr))))
					(clear (λ (o) `(Lsyl blk_elseClear (iand (iand anlr (Lsyl (con3 (Lsyl Taddeq2 Tmuleq2)) anr)) (La1i (iani ,(bkM-nat o) ,(le o 8))))))))
				`(Lsyl (blk_sameWords blm_addSet hX hY)
					(iand anll (iand ,nat (iand (mpbird ,(congr 'congr_blm_clear `(Lsyl blm_zero ,nat) same) ,(clear 0)) ,(clear 8)))))))
		(theorem F blk_sameTable ((W M A T class)) #"pNat A /\ blk_isName T -> blm_same (bla_place (blk_name A T)) W M -> blm_same (blk_table A) W M"
			`(Lmpd (Lsyl blk_nameNat (iand anl anrl)) (exp (Lsyl (blk_sameMore blm_addSet blm_addSet)
				(iand (iand (iand (sylc pAddNat anll (La1i ,(bkM-nat places))) (sylc pAddNat anll (La1i ,(bkM-nat known))))
						(iand (sylc pAddNat anr (La1i ,(bkM-nat 0))) (sylc pAddNat anr (La1i ,(bkM-nat 16)))))
					(Lmpd (Lsyl blk_inTable anl) (exp (iand (mpbid (noteqd ,(congr 'congr_paLT '(Lsyl blm_zero anlr) same)) anrl) anrr))))))))

		# --The log behind the arena
		(theorem F blk_keep ((W M A C K class)) #"blm_same (blk_table A) W M /\ blk_behind A C -> blu_kept W M C K"
			(let ((word (λ (o p) `(Lmpd ,p (Lsyl (blm_sameLoad blm_addSet xSetS)
					(iand ,(on 'anl 'anl 'anl) (Lsyl blk_logWord (iand ,(on 'anl 'anl 'anr) (iand ,(on 'anl 'anr 'anl) (La1i ,(bkM-nat o)))))))))))
				(named `(!! iald i (exp (!! iald p (!! iald x (!! iald y (exp (iand ,(word 0 (on 'anr 'anl)) (iand ,(word 8 (on 'anr 'anr 'anl)) ,(word 16 (on 'anr 'anr 'anr)))))))))))))
		(theorem F blk_moved ((W C I D J P X Y class)) "blu_at C I = blu_at D J -> blu_entry W C I P X Y -> blu_entry W D J P X Y"
			(let ((word (λ (p) `(mpbid ,(congr 'congr_mem_raw_loadRel same '(Lsyl Taddeq1 anl) same same) ,p))))
				`(exp (iand ,(word (on 'anr 'anl)) (iand ,(word (on 'anr 'anr 'anl)) ,(word (on 'anr 'anr 'anr)))))))
		(theorem F blk_moveMark ((W C D J K P X Y class)) #"((pNat D /\ pNat J) /\ pNat K) /\ C = blu_at D J -> blu_entry W C K P X Y -> blu_entry W D (pAdd J K) P X Y"
			'(Lsyl blk_moved (mEqTrd (Lsyl Taddeq1 anr) (Lsyl blk_atMore anl))))
		(theorem F blk_logAt ((M A C K class)) #"pNat K /\ blk_log M A C (ms K) -> blk_change M A C K"
			(named `(!! opsUseNat i anl (mpbid ,(congr 'congr_blk_change same same same 'anrr)
				(Lmpd (iand (mpbird (Lsyl obl_natC anrr) anll) (mpbird ,(congr 'congr_paLT 'anrr same) (Lsyl blu_ltSelf anll))) (Lsyl (!! eal i) anlr))))))
		(theorem F blk_logKept ((W M A C K class)) #"(blu_kept W M C K /\ pNat K) /\ blk_log W A C (ms K) -> blk_log M A C K"
			(named `(!! iald i (exp (Lmpd
				(Lmpd (iand anrl (Lsyl blu_ltUp (iand (iand anrl ,(on 'anl 'anl 'anr)) anrr))) (Lsyl (!! eal i) anlr))
				(!! eximd n (!! eximd x (!! eximd y (anim2d (Lsyl (blu_keptAt xSetS blm_addSet xSetS xSetS) (iand ,(on 'anl 'anl 'anl) anr)))))))))))

		# --1 change undone more
		(theorem F blk_moreAt ((W M A C K T X Y J D N U V class) (hX "xSet X") (hY "xSet Y") (hU "xSet U") (hV "xSet V"))
			(str #"(((pNat A /\ pNat K) /\ (blk_isName T /\ blu_entry W C K (blk_name A T) X Y)) /\ (blm_same (bla_place (blk_name A T)) W M /\ bla_words M (blk_name A T) X Y)) /\ "
				#"((blm_same (blk_table A) W M /\ (pNat J /\ C = blu_at D J)) /\ (blk_behind A D /\ blk_isName N)) -> "
				"blu_had W D (pAdd J (ms K)) (blk_name A N) U V -> blu_had M D (pAdd J K) (blk_name A N) U V")
			(let* ((g (λ xs (apply on (cons 'anl (cons 'anl xs))))) (a (λ xs (apply on (cons 'anl (cons 'anr xs))))) (c (λ xs (apply on (cons 'anr xs))))
					(k (g 'anl 'anr)) (j (c 'anl 'anr 'anl)) (jk `(sylc pAddNat ,j ,k)))
				`(syld (Lsyl bi1 ,(congr 'congr_blu_had same same `(Lsyl blk_addNext (iand ,j ,k)) same same same))
					(Lsyl (blu_hadLess blm_addSet hU hV)
						(iand (iand ,jk (Lsyl blk_keep (iand ,(c 'anl 'anl) ,(c 'anr 'anl))))
							(iand ,(mps 'blk_moveMark `(iand (iand (iand ,(c 'anr 'anl 'anl 'anr) ,j) ,k) ,(c 'anl 'anr 'anr)) (g 'anr 'anr))
								(iand ,(a 'anr) (exp (Lsyl (blk_else hU hV) (iand (iand ,(on 'anl 'anl 'anr 'anl) (iand ,(on 'anl 'anl 'anl 'anl 'anl) (iand ,(on 'anl 'anl 'anl 'anr 'anl 'anl) ,(on 'anl 'anr 'anr 'anr 'anl)))) anr))))))))))
		(theorem F blk_more ((W M Z A C K T X Y class) (hX "xSet X") (hY "xSet Y"))
			(str #"(((pNat A /\ pNat K) /\ (blk_isName T /\ blu_entry W C K (blk_name A T) X Y)) /\ (blm_same (bla_place (blk_name A T)) W M /\ bla_words M (blk_name A T) X Y)) /\ "
				"blk_undone M Z A C K -> blk_undone W Z A C (ms K)")
			(let ((table (λ (g) (mps 'blk_sameTable `(iand ,(pth g 'anl 'anl 'anl 'anl) ,(pth g 'anl 'anl 'anr 'anl)) (pth g 'anl 'anr 'anl)))))
				(named `(iand (Lsyl blm_sameThen (iand ,(table 'Lid) anrl))
					(!! iald j (!! iald c (!! iald n (!! iald x (!! iald y (exp (syld
						(Lsyl (blk_moreAt hX hY xSetS xSetS) (iand anll (iand (iand ,(table 'anl) anrl) anrr)))
						(Lmpd anr (Lsyl (!! eal y) (Lsyl (!! eal x) (Lsyl (!! eal n) (Lsyl (!! eal c) (Lsyl (!! eal j) ,(on 'anl 'anr 'anr))))))))))))))))))
		(theorem F blk_undoneNone ((W A C class)) "T. -> blk_undone W W A C mz"
			(named `(iand blm_same0 (!! iald j (!! iald c (!! iald n (!! iald x (!! iald y
				(exp (Lsyl bi1 ,(congr 'congr_blu_had same same '(Lsyl blk_addNone (Lsyl anl anrl)) same same same)))))))))))

		# --The loop
		(define (goal m at steps) (str "blp_ok P L R bln_undo " m " (sxd_from1 (cgr_w " at " (cgr_w A (cgr_w U (cgr_w C mz))))) b " steps))
		(define T (apply contract-steps turn))
		(define (steps k) (str "(pAdd (pMul " (number-text T) " " k ") N)"))
		(def F blk_then ((P L R A U C N K W class) (b set) (dummy m set)) wff (str "A. m (blk_undone W m A C K -> " (goal "m" "C" "N") ")"))
		(def F blk_ready ((P L M A U C N K class)) wff
			#"(blm_ready P L M A N /\ (yb_bits u40 U /\ yb_bits u40 C)) /\ (blk_log M A C K /\ (blm_area M C (pMul blc_size_change K) /\ blk_behind A C))")
		(def F blk_loops ((P L R A U C N K class) (b set) (dummy w set)) wff
			(str #"A. w (blk_ready P L w A U C N K /\ blk_then P L R A U C N K w b -> " (goal "w" "(blu_at C K)" (steps "K")) ")"))
		(theorem F blk_loopsC ((P L R A U C N K J class) (b set)) "K = J -> (blk_loops P L R A U C N K b <-> blk_loops P L R A U C N J b)" (proof (by congr)))
		(theorem F blk_okC ((P L R A U C I M X Y E D class) (b set))
			#"X = Y /\ E = D -> (blp_ok P L R I M (sxd_from1 (cgr_w X (cgr_w A (cgr_w U (cgr_w C mz))))) b E <-> blp_ok P L R I M (sxd_from1 (cgr_w Y (cgr_w A (cgr_w U (cgr_w C mz))))) b D)"
			(proof (by congr)))
		(theorem F blk_okM ((P L R I M W E D class) (b set)) "M = W -> (blp_ok P L R I M E b D <-> blp_ok P L R I W E b D)" (proof (by congr)))
		(theorem F blk_stepsNone ((N class)) (str "pNat N -> " (steps "mz") " = N") (proof (by lia)))
		(theorem F blk_stepsNext ((K N class)) (str #"pNat K /\ pNat N -> " (steps "(ms K)") " = pAdd " (number-text T) " " (steps "K")) (proof (by lia)))
		(theorem F blk_stepsNat ((K N class)) (str #"pNat K /\ pNat N -> pNat " (steps "K")) (proof (by lia)))
		(theorem F blk_thenAt1 ((P L R A U C N K W class) (b set) (bound m set)) (str #"blk_then P L R A U C N K W b /\ blk_undone W m A C K -> " (goal "m" "C" "N")) (named '(imp (!! eal m))))
		(theorem F blk_thenAt ((P L R A U C N K W M class) (b set) (hM "xSet M")) (str #"blk_then P L R A U C N K W b /\ blk_undone W M A C K -> " (goal "M" "C" "N"))
			(of-names '((m hM)) `(imp (and (blk_then P L R A U C N K W b) (blk_undone W m A C K)) ,(cdr (ok-goal "undo" '("C" "A" "U" "C")))) '(!! blk_thenAt1 m)))
		(theorem F blk_loopsAt ((P L R A U C N K class) (b set) (bound w set))
			(str #"blk_loops P L R A U C N K b /\ (blk_ready P L w A U C N K /\ blk_then P L R A U C N K w b) -> " (goal "w" "(blu_at C K)" (steps "K"))) (named '(imp (!! eal w))))
		(theorem F blk_noTurn ((P L R A U C N class) (b set)) "blk_loops P L R A U C N mz b"
			(named `(ax_mp tru (!! iald w (La1i (mpbird (Lsyl blk_okC (iand (Lsyl blk_atNone ,(on 'anl 'anr 'anr 'anr 'anl 'anr)) (Lsyl blk_stepsNone ,(on 'anl 'anl 'anl 'anl 'anr))))
				(Lsyl (blk_thenAt xSetS) (iand anr (La1i (ax_mp tru blk_undoneNone))))))))))

		# --1 turn of it: what is given behind the turn, then the turn
		(define F (congr-lemmas F '((blm_area 3 #t))))
		(theorem F blk_sameArea ((S W M B K class) (hB "xSet B")) #"blm_same S W M /\ blm_area W B K -> blm_area M B K"
			(let ((is (congr 'congr_blm_area same same 'anrr)))
				(named `(!! opsUseNat k ,(on 'anr 'anl 'anl 'anr) (mpbid ,is (Lsyl (blm_sameArea hB xSetS) (iand anll (mpbird ,is anlr))))))))
		(theorem F blk_readyNext ((P L W M A U C N K class) (hA "xSet A") (hC "xSet C"))
			#"(pNat K /\ blk_ready P L W A U C N (ms K)) /\ blm_same (blk_table A) W M -> blk_ready P L M A U C N K"
			(let* ((r (λ xs (apply on (cons 'anl (cons 'anr xs))))) (k (on 'anl 'anl)) (behind (r 'anr 'anr 'anr)) (c (pth behind 'anl 'anr)))
				`(iand (iand (iand ,(r 'anl 'anl 'anl) (Lsyl (blk_sameArea hA) (iand anr ,(r 'anl 'anl 'anr)))) ,(r 'anl 'anr))
					(iand (Lsyl blk_logKept (iand (iand (Lsyl blk_keep (iand anr ,behind)) ,k) ,(r 'anr 'anl)))
						(iand (Lsyl blk_part (iand (Lsyl (blk_sameArea hC) (iand anr ,(r 'anr 'anr 'anl)))
								(iand (iand ,c ,(snd `(Lsyl blk_logNat (iand ,c ,k)))) (iand (Lsyl blm_leEq ,c) (Lsyl blk_logRest (iand ,c ,k)))))) ,behind)))))
		(theorem F blk_thenNext ((P L R W M A U C N K T X Y class) (b set) (hX "xSet X") (hY "xSet Y"))
			(str #"(((pNat A /\ pNat K) /\ (blk_isName T /\ blu_entry W C K (blk_name A T) X Y)) /\ (blm_same (bla_place (blk_name A T)) W M /\ bla_words M (blk_name A T) X Y)) /\ "
				"blk_then P L R A U C N (ms K) W b -> blk_then P L R A U C N K M b")
			(named '(!! iald z (exp (Lsyl (blk_thenAt xSetS) (iand anlr (Lsyl (blk_more hX hY) (iand anll anr))))))))
		(theorem F blk_placeIn ((A Q F E Z class)) #"((pNat A /\ pNat Q) /\ ((pNat F /\ pNat E) /\ (pNat Z /\ ~ paLT Z E))) /\ (~ paLT Q (pAdd A F) /\ ~ paLT (pAdd A E) (pAdd Q u10)) -> ~ paLT Q A /\ ~ paLT (pAdd A Z) (pAdd Q u10)" (proof (by lia :cert (((1 1)) ((2 1) (0 1))))))
		(theorem F blk_placeOff ((A Q C D E Z class)) #"(((pNat A /\ pNat Q) /\ (pNat C /\ pNat D)) /\ ((pNat E /\ pNat Z) /\ ~ paLT Z E)) /\ ((~ paLT C (pAdd A Z) /\ ~ paLT D C) /\ ~ paLT (pAdd A E) (pAdd Q u10)) -> ~ paLT (pAdd D mz) (pAdd Q u10)" (proof (by lia :cert ((3 1) (0 1) (1 1) (2 1)))))
		(theorem F blk_turnNext ((P L R W A U C N K T X Y class) (b set) (hW "xSet W") (hA "xSet A") (hU "xSet U") (hC "xSet C") (hX "xSet X") (hY "xSet Y"))
			(str #"((pNat K /\ blk_loops P L R A U C N K b) /\ (blk_ready P L W A U C N (ms K) /\ blk_then P L R A U C N (ms K) W b)) /\ (blk_isName T /\ blu_entry W C K (blk_name A T) X Y) -> "
				(goal "W" "(blu_at C (ms K))" (steps "(ms K)")))
			(let* ((k (on 'anl 'anl 'anl)) (r (λ xs (apply on (append '(anl anr anl) xs)))) (entry (λ xs (apply on (append '(anr anr) xs))))
					(a (r 'anr 'anr 'anr 'anl 'anl)) (c (r 'anr 'anr 'anr 'anl 'anr)) (n (r 'anl 'anl 'anl 'anr)) (ck `(iand ,c ,k)) (d (fst `(Lsyl blk_logNat ,ck)))
					(q `(Lsyl blk_nameNat (iand ,a ,(on 'anr 'anl 'anl))))
					(in`(Lsyl blk_inTable (iand ,a ,(on 'anr 'anl)))) (part `(Lsyl blk_logPart ,ck))
					(area-d `(Lsyl blk_part (iand ,(r 'anr 'anr 'anl) (iand (iand ,d (La1i ,(bkM-nat change))) ,part))))
					(area-t `(Lsyl blk_part (iand ,(r 'anl 'anl 'anr) (iand (iand ,q (La1i ,(bkM-nat 16)))
						(Lsyl blk_placeIn (iand (iand (iand ,a ,q) (La1i (iani (iani ,(bkM-nat places) ,(bkM-nat known)) (iani ,(bkM-nat arena) (ax_mp ,arena-is anr))))) ,in))))))
					(off `(orld (Lsyl blk_placeOff (iand (iand (iand (iand ,a ,q) (iand ,c ,d)) (La1i ,arena-is)) (iand (iand ,(r 'anr 'anr 'anr 'anr) ,(fst part)) ,(snd in)))))))
				`(mpbird (Lsyl blk_okC (iand (Lsyl blk_atNext ,ck) (Lsyl blk_stepsNext (iand ,k ,n))))
					(Lsyl (!! blk_turn m hW hA blm_addSet blm_addSet hX hY hU hC)
						(iand (iand (iand ,(r 'anl 'anl 'anl 'anl) (Lsyl blk_stepsNat (iand ,k ,n))) ,(r 'anl 'anl 'anr))
							(iand
								(!! iald m (exp (Lsyl (!! blk_loopsAt m) (iand ,(on 'anl 'anl 'anl 'anr) (iand
									(Lsyl (blk_readyNext hA hC) (iand (iand ,(on 'anl 'anl 'anl 'anl) ,(on 'anl 'anl 'anr 'anl))
										(Lmpd (Lsyl anl anr) (Lsyl blk_sameTable (iand ,(on 'anl 'anl 'anr 'anl 'anr 'anr 'anr 'anl 'anl) ,(on 'anl 'anr 'anl))))))
									(Lsyl (blk_thenNext hX hY) (iand
										(iand (iand (iand ,(on 'anl 'anl 'anr 'anl 'anr 'anr 'anr 'anl 'anl) ,(on 'anl 'anl 'anl 'anl)) anlr) anr) ,(on 'anl 'anl 'anr 'anr))))))))
								(iand (iand (iand ,area-d ,area-t) (iand (Lsyl blk_atNe ,ck) ,(r 'anl 'anr)))
									(iand (iand (mpbird ,(congr 'congr_mem_raw_loadRel same `(Lsyl blm_zero ,d) same same) ,(entry 'anl)) ,(entry 'anr)) ,off))))))))
		# all turns: from K changes behind the mark C the loop goes on at C, in a constant number of steps for each change
		(theorem F pub blk_undo ((P L R A U C N K class) (b set) (hA "xSet A") (hU "xSet U") (hC "xSet C")) "pNat K -> blk_loops P L R A U C N K b"
			(named `(!! interpInd x y blk_loopsC blk_loopsC blk_loopsC blk_loopsC blk_noTurn
				(exp (!! iald w (exp (Lmpd (Lsyl blk_logAt (iand ,(on 'anl 'anl) ,(on 'anr 'anl 'anr 'anl)))
					(!! opsElim n (!! opsElim u (!! opsElim v (exp (blk_turnNext xSetS hA hU hC xSetS xSetS))))))))))))
))
