# What changes none of the words that the sink holds keeps its state: so do the rows that write only the stack, or only words of a higher rank
(define-library (backend baseline proof held)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof blocks) number-text)
		(backend object proof tac)
		(only (backend baseline proof walk) le)
		(only (backend baseline proof common) field offset)
		(backend baseline proof regions)
		(only (backend baseline proof relate) core-of logs tables)
		(only (backend baseline proof turns) idle)
		(prefix (only (backend baseline proof labels) F) backend/baseline/proof/labels:)
		(prefix (only (backend baseline proof turns) F) backend/baseline/proof/turns:))
	(export F held)
	(begin
		(define F (unit "backend/baseline/proof/held"))
		(import-unit F backend/baseline/proof/labels:F)
		(import-unit F backend/baseline/proof/turns:F)
		(define str string-append)
		(define (on . steps) (apply pth (cons 'Lid steps)))
		(define (n k) `(La1i ,(bkM-nat k)))

		# --An octet that nothing changes
		(theorem F blr_octetOver ((Q Y U class)) #"((pNat Q /\ pNat Y) /\ pNat U) /\ (~ paLT Q U /\ ~ paLT U Y) -> ~ paLT Q Y" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blr_octetUnder ((Q X V class)) #"((pNat Q /\ pNat X) /\ pNat V) /\ (~ paLT V (pAdd Q u1) /\ ~ paLT X V) -> ~ paLT X (pAdd Q u1)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blr_farFree ((S T Q class)) #"blm_far S T /\ (pNat Q /\ blm_under Q (pAdd Q u1) T) -> blm_free Q S"
			(let* ((f '(Lsyl (!! blm_farAt1 x y u v) (iand (Lsyl anl anll) (iand anlr anrl)))) (nats (fst f)) (q (on 'anl 'anl 'anr 'anl)) (under (on 'anr 'anr 'anr)))
				(named `(!! iald x (!! iald y (exp (Lmpd ,(on 'anl 'anr 'anr) (!! opsElim u (!! opsElim v (exp (Lmpd ,(snd f) (eord
					(exp (orld (Lsyl blr_octetOver (iand (iand (iand (Lsyl ,q anl) (Lsyl ,(pth nats 'anl 'anr) anl)) (Lsyl ,(pth nats 'anr 'anl) anl)) (iand (Lsyl ,(fst under) anl) anr)))))
					(exp (orrd (Lsyl blr_octetUnder (iand (iand (iand (Lsyl ,q anl) (Lsyl ,(pth nats 'anl 'anl) anl)) (Lsyl ,(pth nats 'anr 'anr) anl)) (iand (Lsyl ,(snd under) anl) anr)))))))))))))))))

		# --The words that the sink holds
		(define held
			(list '("stop" "next") '("rank" "lowest") '("final" "top") '("blocks" "block-count") '("shift" "stage") '("gen" "scope") '("opens" "spare") '("rows" "head-frame") '("numbers" "types") '("places" End)))
		(def F blr_held ((A S class)) class (region-text held))
		(define order "bls_order A B C O S")
		(define keeps #"(blm_far Sx (blr_held A S) /\ blm_same Sx M N)")
		(define core "bls_core J V M A B C O S G I Q H U D E X Ls T")
		(define (far-of p far t) `(Lsyl blm_farLess (iand ,far ,(region-less p t held))))

		(theorem F blr_setHeld ((J Sx M N A B C O S class)) (str "(" order #" /\ " keeps #") /\ bls_set J M A -> bls_set J N A")
			(named `(!! iald b (!! iald x (exp (syld (Lmpd anr (Lsyl (!! eal x) (Lsyl (!! eal b) anlr)))
				(Lsyl (blm_sameLoad xSetS xSetS) (iand ,(on 'anl 'anl 'anr 'anr) (iand anrl
					(Lsyl blm_farClear (iand ,(far-of (on 'anl 'anl 'anl) (on 'anl 'anl 'anr 'anl) tables) anr)))))))))))
		(theorem F blr_octetTo ((A O S I Q J class))
			#"((pNat A /\ pNat S) /\ (pNat O /\ pNat I)) /\ ((pNat Q /\ pNat J) /\ (~ paLT (pAdd A S) (pAdd (pAdd (pAdd O I) Q) u10) /\ paLT J I)) -> ~ paLT (pAdd A S) (pAdd (pAdd O J) u1)"
			(proof (by lia :cert ((0 1) (1 1)))))
		(theorem F blr_afterHeld ((A B C O S I Q Sx class)) (str "(" order #" /\ (pNat I /\ bls_room A O S I Q)) /\ blm_far Sx (blr_held A S) -> blo_after O I Sx")
			(let* ((order (on 'anl 'anl 'anl)) (nat (λ (lemma) `(Lsyl ,lemma ,order))) (i (on 'anl 'anl 'anr 'anl)) (room (on 'anl 'anl 'anr 'anr)) (places `(La1i ,(bkM-nat (field "places")))) (oj `(sylc pAddNat ,(nat 'bls_natO) anrl)))
				(named `(!! iald j (exp (Lsyl blr_farFree (iand ,(far-of order 'anlr '(("places" End))) (iand ,oj (Lsyl blm_underEnds (iand
					(iand (iand ,oj (sylc pAddNat ,oj ,(n 1))) (iand (Lsyl blr_fieldNat (iand ,(nat 'bls_natA) ,places)) ,(nat 'bls_natEnd)))
					(iand (Lsyl bls_nameFrom (iand (iand (iand ,(nat 'bls_natA) ,(nat 'bls_natO)) anrl)
							(Lsyl bls_upO (iand ,order (La1i (iani ,(bkM-nat (field "places")) ,(le (field "places") (offset "blc_size_arena"))))))))
						(Lsyl blr_octetTo (iand (iand (iand ,(nat 'bls_natA) ,(nat 'bls_natS)) (iand ,(nat 'bls_natO) ,i)) (iand (iand ,(fst room) anrl) (iand ,(snd room) anrr)))))))))))))))
		(theorem F pub blr_heldCore ((J V M N A B C O S Sx G I Q H U D E X Ls T class) (hA "xSet A") (hB "xSet B") (hC "xSet C") (hO "xSet O") (hG "xSet G"))
			(str core #" /\ " keeps " -> bls_core J V N A B C O S G I Q H U D E X Ls T")
			(let* ((c (λ (k) (core-of 'anl k))) (p (c 'order))
					(kept (λ (name set k) `(Lmpd ,(c k) (Lsyl (blm_sameLoad blm_addSet ,set) (iand anrr (iand (Lsyl blr_fieldNat (iand (Lsyl bls_natA ,p) ,(n (field name)))) ,(region-far-word p name 'anrl held))))))))
				`(iand
					(iand (iand ,p (iand (Lsyl (blk_sameArea hA) (iand anrr ,(c 'area))) (Lsyl blr_setHeld (iand (iand ,p anr) ,(c 'set)))))
						(iand ,(c 'gen-below) (iand (iand ,(kept "gen" 'hG 'gen) (iand ,(kept "opens" 'hB 'opens) ,(kept "opens-end" 'hC 'opens-end)))
							(iand ,(kept "changes-end" 'hO 'changes-end) (iand ,(kept "out" 'hO 'out) ,(kept "out-end" 'blm_addSet 'out-end))))))
					(iand (iand (iand (iand (Lsyl blo_keep (iand (iand ,(pth (c 'to) 'anl 'anl) anrr) (iand ,(c 'nat-o) (Lsyl blr_afterHeld (iand (iand ,p (iand ,(c 'nat-i) ,(c 'room))) anrl)))))
								,(pth (c 'to) 'anl 'anr)) ,(pth (c 'to) 'anr)) ,(kept "pos" 'blm_addSet 'pos))
						(iand ,(c 'room) (iand ,(c 'places-type) (Lsyl bls_placesFar (iand (iand ,p (iand ,(far-of p 'anrl '(("places" O))) anrr)) ,(c 'places)))))))))
		(theorem F pub blr_heldMore ((A B C O S Sx W M N Z F Rg Qu Hw class) (hZ "xSet Z")) (str "(" order #" /\ " keeps #") /\ bls_more W M A B C O Z F Rg Qu Hw -> bls_more W N A B C O Z F Rg Qu Hw")
			(let* ((order (on 'anl 'anl)) (same (on 'anl 'anr 'anr)) (apart (λ (t) `(iand ,order (iand ,(far-of order (on 'anl 'anr 'anl) t) ,same)))))
				`(iand (iand (Lsyl bls_queueKeep (iand ,(apart idle) ,(on 'anr 'anl 'anl))) (Lsyl bls_waitsKeep (iand ,(apart idle) ,(on 'anr 'anl 'anr)))) (Lsyl (bll_withinStays hZ) (iand ,(apart logs) anrr)))))
		(theorem F pub blr_heldTable ((M N A B C O S Sx Nb V Ls Ad K class))
			(str "((" order #" /\ " keeps #") /\ (pNat Nb /\ ~ paLT B (pAdd (pAdd A blc_size_arena) (pMul u8 Nb)))) /\ blt_table M A Nb V Ls Ad K -> blt_table N A Nb V Ls Ad K")
			(let ((order (on 'anl 'anl 'anl)))
				`(Lmpd anr (Lsyl blt_tableStays (iand (iand ,order (iand ,(far-of order (on 'anl 'anl 'anr 'anl) '(("arena" B))) ,(on 'anl 'anl 'anr 'anr))) ,(on 'anl 'anr))))))
))
