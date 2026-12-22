# The loads of the bottom's memory seen in the ELF's memory
(define-library (backend amd64-bootstrap proof valload)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-mul)
		(prefix (only (backend amd64-bootstrap proof let) F) backend/amd64-bootstrap/proof/let:)
		(prefix (only (backend amd64-bootstrap proof val) F) backend/amd64-bootstrap/proof/val:)
		(prefix (only (backend amd64-bootstrap proof opload) F) backend/amd64-bootstrap/proof/opload:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/valload"))
		(import-unit F backend/amd64-bootstrap/proof/let:F)
		(import-unit F backend/amd64-bootstrap/proof/val:F)
		(import-unit F backend/amd64-bootstrap/proof/opload:F)
		(define (fst x) (list 'Lsyl 'anl x))
		(define (snd x) (list 'Lsyl 'anr x))
		# instantiate `A. v` at `V`, a set by HV, by P of `phi -> v = V -> D`
		(define (inst hv p) `(Lsyl (eex Lid) (Lmpd (La1i ,hv) (Lsyl exim (alimi ,p)))))
		(theorem F pub abp_memAt ((N K M class) (bound i o set))
			#"abp_mem N K M -> bytes_at M i o -> bytes_at K i o"
			(with-dummies (p) '(exp (Lsyl anl (Lmpd anr (Lsyl (Lsyl (Lsyl (!! eal o) (!! eal i)) anr) anl))))))
		(theorem F pub abp_memFun ((N K M class) (bound i o p set))
			#"abp_mem N K M -> bytes_at K i o -> bytes_at K i p -> o = p"
			'(Lsyl (Lsyl (!! eal p) (Lsyl (!! eal o) (!! eal i))) (Lsyl anr anl)))
		(theorem F abp_vIx ((bound j set) (G (wff j)) (X B L class) (i b set) (bi #"G -> word_below L i") (e #"G -> pAdd B i = j"))
			#"G -> (bytes_at (bytes_slice X B L) i b <-> bytes_at X j b)"
			'(bitrd (Lsyl bytes_sliceIndex e) (Lsyl bian1 bi)))
		(theorem F abp_vElC ((V class) (a b set)) #"a =s b -> (a ec. V <-> b ec. V)" '(ibid ax_8b (Lsyl ax_8b eqcom)))
		(theorem F abp_vAtC ((B class) (i b c set)) #"b =s c -> (bytes_at B i b <-> bytes_at B i c)"
			'(!! exeqd p @ aneq1d fOpR))
		(theorem F abp_vTotal ((G wff) (N K M A Kn V class) (i set) (bound b set)
				(na #"G -> pNat A") (hm #"G -> abp_mem N K M") (hs #"G -> seq_of (bytes_slice M A Kn) Kn V")
				(bi #"G -> word_below Kn i"))
			#"G -> E. b bytes_at (bytes_slice K A Kn) i b"
			(let* ((e '(opsSym (Lsyl anr (Lsyl anr anl)))) (bi2 '(anwl (anwl bi)))
					(inK `(Lmpd (mpbid (abp_vIx ,bi2 ,e) anr) (Lsyl abp_memAt (anwl (anwl hm))))))
				`(!! opsUseNat j (sylc pAddNat na (word_belowNat bi))
					(Lmpd (sylc (!! seq_total b) (anwl hs) (anwl bi))
						(!! eximd b (exp (mpbird (abp_vIx ,bi2 ,e) ,inK)))))))
		(theorem F abp_vBound ((bound j b b2 set) (G (wff j b)) (N K M A Kn V class) (i set)
				(hm #"G -> abp_mem N K M") (hs #"G -> seq_of (bytes_slice M A Kn) Kn V")
				(bi #"G -> word_below Kn i") (e #"G -> pAdd A i = j") (at #"G -> bytes_at K j b"))
			#"G -> b ec. V"
			(let* ((e2 '(anwl e)) (atM `(mpbid (abp_vIx (anwl bi) ,e2) anr))
					(atK `(Lmpd ,atM (Lsyl abp_memAt (anwl hm))))
					(eq `(Lmpd (anwl at) (Lmpd ,atK (Lsyl abp_memFun (anwl hm)))))
					(bd `(Lsyl anr (sylc seq_bound (anwl hs) anr))))
				`(Lmpd (sylc (!! seq_total b2) hs bi)
					(Lcom12 (!! eex b2 (Lcom12 (exp (mpbid (Lsyl abp_vElC (Lsyl (bi1i mSetEq) ,eq)) ,bd))))))))
		(theorem F abp_vBnd ((bound b set) (G (wff b)) (N K M A Kn V class) (i set)
				(hm #"G -> abp_mem N K M") (hs #"G -> seq_of (bytes_slice M A Kn) Kn V")
				(at #"G -> bytes_at (bytes_slice K A Kn) i b"))
			#"G -> word_below Kn i /\ b ec. V"
			(let ((below `(Lsyl anl (Lsyl (bi1i (!! bytes_sliceAt j)) ,'at)))
					(ex `(Lsyl anr (Lsyl (bi1i (!! bytes_sliceAt j)) ,'at))))
				`(iand ,below (!! opsUse j ,ex
					(!! abp_vBound j b b2 (anwl hm) (anwl hs) (anwl ,below) (Lsyl anl anr) (Lsyl anr anr))))))
		(theorem F abp_vUniq ((bound b c set) (G (wff b c)) (N K M A Kn class) (i set)
				(hm #"G -> abp_mem N K M")
				(ab #"G -> bytes_at (bytes_slice K A Kn) i b") (ac #"G -> bytes_at (bytes_slice K A Kn) i c"))
			#"G -> b =s c"
			(let ((below `(Lsyl anl (Lsyl (bi1i (!! bytes_sliceAt j)) ,'ab)))
					(ex `(Lsyl anr (Lsyl (bi1i (!! bytes_sliceAt j)) ,'ab))))
				`(!! opsUse j ,ex (Lsyl (bi1i mSetEq) (Lmpd (mpbid (abp_vIx (anwl ,below) (Lsyl anl anr)) (anwl ac))
					(Lmpd (Lsyl anr anr) (Lsyl abp_memFun (anwl hm))))))))
		(theorem F pub abp_vSeq ((N K M A Kn V class))
			#"pNat A -> abp_mem N K M -> seq_of (bytes_slice M A Kn) Kn V -> seq_of (bytes_slice K A Kn) Kn V"
			(with-dummies (aux1)
				'(exp @ exp @ iand
					(iand
						(iand (iand (Lsyl seq_nat anr) (La1i (!! ax_gen t bytes_cleanRel)))
							(!! iald i @ exp @ abp_vTotal (anwl anll) (anwl anlr) (anwl anr) anr))
						(!! iald i @ !! iald b @ exp @ abp_vBnd (anwl anlr) (anwl anr) anr))
					(!! iald i @ !! iald b @ !! iald c @ exp @ exp @ abp_vUniq (anwll anlr) anlr anr))))
		(theorem F abp_vFwd ((bound b set) (G (wff b)) (N K M A Kn class) (i set)
				(hm #"G -> abp_mem N K M") (at #"G -> bytes_at (bytes_slice M A Kn) i b"))
			#"G -> bytes_at (bytes_slice K A Kn) i b"
			(let ((below `(Lsyl anl (Lsyl (bi1i (!! bytes_sliceAt j)) ,'at)))
					(ex `(Lsyl anr (Lsyl (bi1i (!! bytes_sliceAt j)) ,'at))))
				`(!! opsUse j ,ex (mpbird (abp_vIx (anwl ,below) (Lsyl anl anr))
					(Lmpd (Lsyl anr anr) (Lsyl abp_memAt (anwl hm)))))))
		(theorem F abp_vBwd ((bound b b2 set) (G (wff b)) (N K M A Kn V class) (i set)
				(hm #"G -> abp_mem N K M") (hs #"G -> seq_of (bytes_slice M A Kn) Kn V")
				(at #"G -> bytes_at (bytes_slice K A Kn) i b"))
			#"G -> bytes_at (bytes_slice M A Kn) i b"
			(let* ((below `(Lsyl anl (Lsyl (bi1i (!! bytes_sliceAt j)) ,'at)))
					(fwd `(!! abp_vFwd b2 (anwl hm) anr))
					(eq `(!! abp_vUniq b2 b (anwl hm) ,fwd (anwl at))))
				`(Lmpd (sylc (!! seq_total b2) hs ,below)
					(Lcom12 (!! eex b2 (Lcom12 (exp (mpbid (Lsyl abp_vAtC ,eq) anr))))))))
		(define (ap f a . bs) (fold (λ (acc b) `(Lmpd ,b ,acc)) `(Lsyl ,f ,a) bs))
		(theorem F pub abp_memLoad ((N K M A Kn X class))
			#"pNat A -> abp_mem N K M -> mem_raw_loadRel M A Kn X -> mem_raw_loadRel K A Kn X"
			(let* ((ld 'anr) (nA 'anll) (hm 'anlr)
					(rdM `(Lsyl (bi1i seq_bytes) (Lsyl anr (Lsyl anl ,ld))))
					(seqK `(Lsyl (bi2i seq_bytes) ,(ap 'abp_vSeq nA hm rdM)))
					(hsl `(anwl ,rdM))
					(ext `(Lmpd (!! iald i @ !! iald b @ ibid (exp (!! abp_vBwd b b2 (anwl ,hm) ,hsl anr))
									(exp (!! abp_vFwd b (anwl ,hm) anr)))
							(Lmpd (Lsyl anr (Lsyl anl ,ld)) (Lsyl (!! bytes_ext i b) ,seqK)))))
				`(exp @ exp @ iand (iand (Lsyl anl (Lsyl anl ,ld)) ,seqK)
					(iand (Lsyl anl (Lsyl anr ,ld)) (mEqTrd ,ext (Lsyl anr (Lsyl anr ,ld)))))))
		(theorem F abp_wrC ((X Y M N S class)) #"X = Y /\ M = N -> (paRem X M S <-> paRem Y N S)" (proof (by congr)))
		(theorem F pub abp_wrapId ((P class)) #"pNat P -> paLT P word_mod64 -> a64_wrap (pAdd P mz) = P"
			'(exp @ Lmpd (mpbid (Lsyl abp_wrC (iand (opsSym (Lsyl pAdd0 anl)) (La1i (Teqcom abp_pow64))))
					(Lmpd anr (Lmpd anl (Lsyl word_remSmall (La1i word_mod64Nat)))))
				(Lsyl abp_remWrap anl)))
		(theorem F abp_pwC ((A B class)) #"A = B -> pow2 A = pow2 B" (proof (by congr)))
		(theorem F pub abp_pow8 () #"pow2 (pMul u8 u8) = word_mod64"
			`(Teqtr (ax_mp ,(bkM-mul 8 8) abp_pwC) abp_pow64))
		(theorem F abp_ldC1 ((K K2 X V B class) (u set))
			#"u = B -> ((mem_raw_loadRel K (a64_wrap (pAdd V mz)) u8 u -> mem_raw_loadRel K2 (abp_cell X) u8 u) <-> (mem_raw_loadRel K (a64_wrap (pAdd V mz)) u8 B -> mem_raw_loadRel K2 (abp_cell X) u8 B))"
			(proof (by congr)))
		(theorem F abp_ldJ1 ((K K2 X V B class) (u set))
			#"(mem_raw_loadRel K (a64_wrap (pAdd V mz)) u8 u -> mem_raw_loadRel K2 (abp_cell X) u8 u) -> u = B -> (mem_raw_loadRel K (a64_wrap (pAdd V mz)) u8 B -> mem_raw_loadRel K2 (abp_cell X) u8 B)"
			'(exp @ mpbid (Lsyl abp_ldC1 anr) anl))
		(theorem F abp_ldI1 ((K K2 X V B class) (bound u set) (hB #"xSet B"))
			#"A. u (mem_raw_loadRel K (a64_wrap (pAdd V mz)) u8 u -> mem_raw_loadRel K2 (abp_cell X) u8 u) -> mem_raw_loadRel K (a64_wrap (pAdd V mz)) u8 B -> mem_raw_loadRel K2 (abp_cell X) u8 B"
			(inst 'hB 'abp_ldJ1))
		(theorem F abp_ldC2 ((K K2 X Y A class) (v set) (bound u set))
			#"v = A -> ((mem_raw_loadRel K (abp_cell Y) u8 v -> A. u (mem_raw_loadRel K (a64_wrap (pAdd v mz)) u8 u -> mem_raw_loadRel K2 (abp_cell X) u8 u)) <-> (mem_raw_loadRel K (abp_cell Y) u8 A -> A. u (mem_raw_loadRel K (a64_wrap (pAdd A mz)) u8 u -> mem_raw_loadRel K2 (abp_cell X) u8 u)))"
			(proof (by congr)))
		(theorem F abp_ldJ2 ((K K2 X Y A class) (v set) (bound u set))
			#"(mem_raw_loadRel K (abp_cell Y) u8 v -> A. u (mem_raw_loadRel K (a64_wrap (pAdd v mz)) u8 u -> mem_raw_loadRel K2 (abp_cell X) u8 u)) -> v = A -> (mem_raw_loadRel K (abp_cell Y) u8 A -> A. u (mem_raw_loadRel K (a64_wrap (pAdd A mz)) u8 u -> mem_raw_loadRel K2 (abp_cell X) u8 u))"
			'(exp @ mpbid (Lsyl abp_ldC2 anr) anl))
		(theorem F abp_ldI2 ((K K2 X Y A class) (bound v u set) (hA #"xSet A"))
			#"A. v (mem_raw_loadRel K (abp_cell Y) u8 v -> A. u (mem_raw_loadRel K (a64_wrap (pAdd v mz)) u8 u -> mem_raw_loadRel K2 (abp_cell X) u8 u)) -> mem_raw_loadRel K (abp_cell Y) u8 A -> A. u (mem_raw_loadRel K (a64_wrap (pAdd A mz)) u8 u -> mem_raw_loadRel K2 (abp_cell X) u8 u)"
			(inst 'hA 'abp_ldJ2))
		(theorem F abp_opLC ((P L G M V M2 E A K A2 K2 class))
			#"A = A2 /\ K = K2 -> (yb_op P L (mem_raw_load A K) G M V M2 E <-> yb_op P L (mem_raw_load A2 K2) G M V M2 E)"
			(proof (by congr)))
		(theorem F abp_opLR ((G M V M2 E A K A2 K2 class) (bound p x set))
			#"A = A2 /\ K = K2 -> (((M2 = M /\ E = mz) /\ E. p E. x ((yb_at G A (yb_bv u40) p /\ mem_raw_loadRel M p K x) /\ V = pr (yb_bv (pMul u8 K)) x)) <-> ((M2 = M /\ E = mz) /\ E. p E. x ((yb_at G A2 (yb_bv u40) p /\ mem_raw_loadRel M p K2 x) /\ V = pr (yb_bv (pMul u8 K2)) x)))"
			(proof (by congr)))
		(theorem F pub abp_opLoadC ((P L G M V M2 E A K class) (bound p x set) (hA #"xSet A") (hK #"xSet K"))
			#"yb_op P L (mem_raw_load A K) G M V M2 E -> (M2 = M /\ E = mz) /\ E. p E. x ((yb_at G A (yb_bv u40) p /\ mem_raw_loadRel M p K x) /\ V = pr (yb_bv (pMul u8 K)) x)"
			(let ((ea '(Lsyl anr anl)) (ek 'anr))
				`(!! opsUse a (La1i hA) (!! opsUse k (La1i hK)
					(mpbid (Lsyl abp_opLR (iand ,ea ,ek))
						(Lsyl (!! abp_opLoadE p x) (mpbid (Lsyl abp_opLC (iand (opsSym ,ea) (opsSym ,ek))) (Lsyl anl anl))))))))
		(theorem F pub abp_ld8Inst((K K2 X Y A B class) (bound v u set) (hA #"xSet A") (hB #"xSet B"))
			#"A. v (mem_raw_loadRel K (abp_cell Y) u8 v -> A. u (mem_raw_loadRel K (a64_wrap (pAdd v mz)) u8 u -> mem_raw_loadRel K2 (abp_cell X) u8 u)) -> mem_raw_loadRel K (abp_cell Y) u8 A -> mem_raw_loadRel K (a64_wrap (pAdd A mz)) u8 B -> mem_raw_loadRel K2 (abp_cell X) u8 B"
			'(exp @ exp @ Lmpd anr (Lsyl (abp_ldI1 hB) (Lmpd (Lsyl anr anl) (Lsyl (abp_ldI2 hA) (Lsyl anl anl))))))
		))
