# A change of the memory as `blm_same` has it, for the octets of a block at work
(define-library (frontend lisp reader proof sames)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend lisp push ops) use-all)
		(prefix (only (frontend lisp reader proof holes) F) frontend/lisp/reader/proof/holes:)
		(prefix (only (backend baseline proof links) F) backend/baseline/proof/links:)
		(prefix (only (backend baseline proof links) F) backend/baseline/proof/links:)
		(prefix (only (logic bytes lookup) F) logic/bytes/lookup:)
		(prefix (only (logic bytes sets) F) logic/bytes/sets:)
		(prefix (only (logic bytes slice) F) logic/bytes/slice:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/reader/proof/sames"))
		(import-unit F frontend/lisp/reader/proof/holes:F)
		(import-unit F backend/baseline/proof/links:F)
		(import-unit F backend/baseline/proof/links:F)
		(import-unit F logic/bytes/lookup:F)
		(import-unit F logic/bytes/sets:F)
		(import-unit F logic/bytes/slice:F)
		(def F lrl_readable ((M I J class) (dummy a k set)) wff "A. a A. k (lrl_span I J a k -> mem_raw_readable M a k)")
		(def F lrl_spares ((X I J H class) (dummy a k n set)) wff #"A. a A. k (lrl_span I J a k /\ lrl_clear H a k -> A. n (pNat n /\ paLT n k -> blm_free (pAdd a n) X))")

		# -- 2 slices of the same length, 1 with all octets of the other
		(theorem F lrlFreeC ((X A B class)) "A = B -> (blm_free A X <-> blm_free B X)" (proof (by congr)))
		(def F local lrlFreeAt ((X A K N class)) wff #"pNat N /\ paLT N K -> blm_free (pAdd A N) X")
		(def F local lrlFreeFrom ((X A K class) (dummy n set)) wff "A. n lrlFreeAt X A K n")
		(theorem F lrlFreeAtC ((X A K N J class)) "N = J -> (lrlFreeAt X A K N <-> lrlFreeAt X A K J)" (proof (by congr)))
		(theorem F lrlFreeUse ((X A K class) (n set)) "lrlFreeFrom X A K -> lrlFreeAt X A K n" (use-all '(n1) '(n) 'lrlFreeAtC))
		(theorem F lrlOctetGoes ((X M N class) (a k set) (bound i b set))
			#"(blm_same X M N /\ (pNat a /\ lrlFreeFrom X a k)) /\ bytes_at (bytes_slice M a k) i b -> bytes_at (bytes_slice N a k) i b"
			(let ((free (fst (quote anl))))
				`(!! opsUse j1 (La1i blm_addSet) (mpbird (Lsyl (!! bytes_sliceIndex j1) ,(sym 'anr)) ,(let ((in `(mpbid (Lsyl (!! bytes_sliceIndex j1) ,(sym 'anr)) ,(snd 'anl))))
					`(iand ,(fst in) (Lmpd ,(snd in) (Lsyl (!! blm_sameOctet j1 b) (iand ,(fst free) (iand
						(mpbird (Lsyl bNatCong anr) (sylc pAddNat ,(fst (snd free)) (Lsyl indNatCv ,(fst (fst in)))))
						(mpbird (Lsyl lrlFreeC anr) (Lmpd (iand (Lsyl indNatCv ,(fst (fst in))) ,(snd (fst in))) (Lsyl lrlFreeUse ,(snd (snd free))))))))))))))) 
		(theorem F lrlSliceSame ((X M N class) (a k set))
			#"(blm_same X M N /\ mem_raw_readable M a k) /\ (pNat a /\ lrlFreeFrom X a k) -> bytes_slice M a k = bytes_slice N a k"
			(let* ((goes (λ (p) `(Lsyl (!! lrlOctetGoes i1 b1) (iand (iand ,(fst (fst p)) ,(snd p)) anr)))) (m (snd 'anl)) (n '(sylc (blm_sameRead xSetS xSetS) (Lsyl anl anl) (Lsyl anr anl))))
				`(Lmpd (!! iald i1 (!! iald b1 (ibid
						(exp ,(goes 'anl))
						(exp (Lmpd (Lmpd (Lsyl anl (Lmpd anr (Lsyl (!! bytes_bound i1 b1) ,(down n)))) (Lsyl (!! bytes_total i1 c1) ,(down m)))
							(Lcom12 (!! eex c1 (Lcom12 (exp ,(let ((there `(Lsyl (!! lrlOctetGoes i1 c1) (iand (iand ,(fst (fst (down 'anl))) ,(snd (down 'anl))) anr))))
								`(mpbird (Lsyl edgeR (Lmpd ,there (Lmpd ,(snd 'anl) (Lsyl (!! bytes_unique i1 b1 c1) ,(down (down n)))))) anr))))))))))) 
					(Lmpd ,n (Lsyl (!! bytes_ext i1 b1) ,m)))))

		# -- What is outside of the holes
		(def F local lrlSparesAt ((X I J H A K class)) wff #"lrl_span I J A K /\ lrl_clear H A K -> lrlFreeFrom X A K")
		(theorem F lrlSparesC ((X I J H A K B L class)) #"A = B /\ K = L -> (lrlSparesAt X I J H A K <-> lrlSparesAt X I J H B L)" (proof (by congr)))
		(theorem F lrlSparesUse ((X I J H class) (a k set)) "lrl_spares X I J H -> lrlSparesAt X I J H a k" (use-all '(a1 k1) '(a k) 'lrlSparesC))
		(def F local lrlReadableAt ((M I J A K class)) wff "lrl_span I J A K -> mem_raw_readable M A K")
		(theorem F lrlReadableC ((M I J A K B L class)) #"A = B /\ K = L -> (lrlReadableAt M I J A K <-> lrlReadableAt M I J B L)" (proof (by congr)))
		(theorem F lrlReadableUse ((M I J class) (a k set)) "lrl_readable M I J -> lrlReadableAt M I J a k" (use-all '(a1 k1) '(a k) 'lrlReadableC))
		(theorem F pub lrl_sameBut ((X M N I J H class)) #"(blm_same X M N /\ lrl_readable M I J) /\ lrl_spares X I J H -> lrl_but M N I J H"
			`(!! iald a1 (!! iald k1 (exp (Lsyl lrlSliceSame (iand
				(iand ,(fst (fst 'anl)) (Lmpd ,(fst 'anr) (Lsyl lrlReadableUse ,(snd (fst 'anl)))))
				(iand ,(fst (snd (fst (fst 'anr)))) (Lmpd anr (Lsyl lrlSparesUse ,(snd 'anl))))))))))
		(theorem F lrlSpanStart ((I A N class)) #"((pNat I /\ pNat A) /\ pNat N) /\ ~ paLT A I -> ~ paLT (pAdd A N) I" (proof (by lia :cert ((0 1)))))
		(theorem F lrlSpanEnd ((J A K N class)) #"((pNat J /\ pNat A) /\ (pNat K /\ pNat N)) /\ (~ paLT J (pAdd A K) /\ paLT N K) -> ~ paLT J (pAdd (pAdd A N) u1)" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F lrlOctetOver ((Q Y U class)) #"((pNat Q /\ pNat Y) /\ pNat U) /\ (~ paLT Q U /\ ~ paLT U Y) -> ~ paLT Q Y" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrlOctetUnder ((Q X V class)) #"((pNat Q /\ pNat X) /\ pNat V) /\ (~ paLT V (pAdd Q u1) /\ ~ paLT X V) -> ~ paLT X (pAdd Q u1)" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lrlFarFree ((S T Q class)) #"blm_far S T /\ (pNat Q /\ blm_under Q (pAdd Q u1) T) -> blm_free Q S"
			(let* ((far `(Lsyl (!! blm_farAt1 x1 y1 u1 v1) (iand ,(fst (down (quote anl))) (iand ,(snd (quote anl)) ,(fst (quote anr)))))) (nats (fst far)) (q (fst (snd (down (quote anl))))) (bounds (snd (snd (quote anr)))))
				`(!! iald x1 (!! iald y1 (exp ,(open (snd (snd (quote anl))) (list (quote (u1 v1)) (cases* (snd far)
					`(orld (Lsyl lrlOctetOver (iand ,(down `(iand (iand ,q ,(snd (fst nats))) ,(fst (snd nats)))) (iand ,(down (fst bounds)) anr))))
					`(orrd (Lsyl lrlOctetUnder (iand ,(down `(iand (iand ,q ,(fst (fst nats))) ,(snd (snd nats)))) (iand ,(down (snd bounds)) anr)))))))))))) 
		(theorem F lrlFarOctet ((X I J A K N class)) #"(blm_far X (blm_span I J) /\ lrl_span I J A K) /\ (pNat N /\ paLT N K) -> blm_free (pAdd A N) X"
			(let* ((span (snd 'anl)) (ni (fst (fst (fst span)))) (nj (snd (fst (fst span)))) (na (fst (snd (fst span)))) (nk (snd (snd (fst span)))) (nn (fst 'anr)) (at `(sylc pAddNat ,na ,nn)))
				`(Lsyl lrlFarFree (iand ,(fst 'anl) (iand ,at (Lsyl blm_underEnds (iand (iand (iand ,at (sylc pAddNat ,at (La1i ,(nat 1)))) (iand ,ni ,nj))
					(iand (Lsyl lrlSpanStart (iand (iand (iand ,ni ,na) ,nn) ,(fst (snd span)))) (Lsyl lrlSpanEnd (iand (iand (iand ,nj ,na) (iand ,nk ,nn)) (iand ,(snd (snd span)) ,(snd 'anr))))))))))))
		(theorem F pub lrl_farSpares ((X I J H class)) "blm_far X (blm_span I J) -> lrl_spares X I J H"
			`(!! iald a1 (!! iald k1 (exp (!! iald n1 (exp (Lsyl lrlFarOctet (iand (iand ,(fst (quote anl)) ,(fst (snd (quote anl)))) anr))))))))
))
