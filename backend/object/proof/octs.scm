# Reads and writes of octets by the output
(define-library (backend object proof octs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(prefix (only (backend object proof slots) F) backend/object/proof/slots:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/octs"))
		(import-unit F backend/object/proof/slots:F)
		(define V 'xSetS)
		(define word (pS (num 0) (num 64)))
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))

		# --In (((the store /\ the object) /\ the address) /\ the access) /\ the parts of the store
		(define heap-has `(iand ,(pth 'anr 'anr 'anl) ,(pth (up 3) 'anr)))
		(define addr (pth (at 4 2) 'anl 'anl))
		(define nat-q (pth (at 4 2) 'anl 'anr))
		(define nat-p (pth (at 4 2) 'anr 'anl))
		(define sum (pth (at 4 2) 'anr 'anr))
		(define under (pth 'anr 'anl 'anr))
		(theorem F pub obl_octLoad ((M H L A P Q class) (m j set) (bound o h r n s d v p q c set))
			#"obl_store m M H L A P Q /\ yo_has H o h r n s d -> (pr o v e. A /\ pNat q) /\ (pNat p /\ pAdd v p = q) -> mem_raw_loadRel d p j c -> mem_raw_loadRel m q j c /\ yb_bits u40 q"
			(let ((load `(mpbid (Lsyl congr_mem_raw_loadRel (iand ,same (iand ,sum (iand ,same ,same))))
							,(mps '(!! obl_octetsGet o h r n s d v) heap-has `(iand ,addr ,nat-p) (at 4 3)))))
				`(exp (exp (Lmpd ,(pth (up 2) 'anl) ,(elim '(w k)
					`(iand ,(mps 'obl_loaded (pth 'anr 'anl 'anl) `(iand ,nat-q ,load)) ,(mps 'obl_underAt under `(iand ,nat-q (Lsyl anl ,load))))))))))
		(theorem F pub obl_octStore ((M H L A P Q class) (m j e set) (bound o h r n s d v p q c f set))
			#"obl_store m M H L A P Q /\ yo_has H o h r n s d -> (pr o v e. A /\ pNat q) /\ (pNat p /\ pAdd v p = q) -> mem_raw_storeRel d p j c e -> E. f (mem_raw_storeRel m q j c f /\ obl_store f M (yb_set H o (yo_object h r n s e)) L A P Q) /\ yb_bits u40 q"
			(let ((fits `(mpbid (Lsyl congr_mem_raw_readable (iand ,same (iand ,sum ,same)))
							,(mps '(!! obl_octetsFits o h r n s d v) heap-has `(iand ,addr ,nat-p) (at 4 3))))
					(k-of (λ (p) `(Lsyl ,p anl))))
				`(exp (exp (Lmpd ,(pth (up 2) 'anl) ,(elim '(w k)
					`(iand
						(Lmpd ,(mps '(!! obl_stored f i) (pth 'anr 'anl 'anl) `(iand ,nat-q ,fits) `(iand ,(pth (at 4 3) 'anl 'anl) ,(pth (at 4 3) 'anr 'anl)))
							(!! eximd f (!! opsElim i (exp (iand ,(pth 'anrl 'anl)
								(Lsyl (obl_storeI ,V ,V) (iand (iand anrr ,(mps 'obl_underStore (k-of under) `(iand ,(k-of nat-q) ,(pth 'anrl 'anr))))
									(iand ,(mps '(!! obl_octetsPut o h r n s d v q) (k-of heap-has) `(iand ,(k-of addr) (iand ,(k-of nat-p) ,(k-of sum))) `(iand ,(k-of (at 4 3)) ,(pth 'anrl 'anr)))
										,(k-of (pth 'anr 'anr 'anr))))))))))
						,(mps 'obl_underAt under `(iand ,nat-q (iand ,(pth (at 4 3) 'anl 'anl) ,fits))))))))))

		# --The number of bits is a set `n`, so that the type is one
		(theorem F obl_bitsNat ((K class)) #"mem_raw_size K -> pNat (pMul u8 K)" `(sylc pMulNat (La1i ,(bkM-nat 8)) obl_sizeNat))
		(theorem F obl_loadDoes ((P D Y class) (t m n j q c set) (hY #"xSet Y"))
			#"yb_at t Y (yb_bv u40) q -> mem_raw_loadRel m q j c /\ n = pMul u8 j -> obl_does P D (mem_raw_load Y j) t m (yb_bv n) c"
			`(exp (mpbird (Lsyl congr_obl_does (iand ,same (iand ,same (iand ,same (iand ,same (iand ,same (iand (Lsyl xEq2 anrr) ,same)))))))
				(sylc (obl_doesLoad hY ,V ,V ,V) anl anrl))))
		(theorem F obl_wordAt ((L A G P Q class) (t n j z c set))
			#"obl_env L A G t P Q -> yb_at G z (yb_bv (pMul u8 j)) c /\ n = pMul u8 j -> yb_at t (ms (ms z)) (yb_bv (pMul u8 j)) c"
			(let ((as (λ (eq p) `(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (Lsyl xEq2 ,eq))) ,p))))
				`(exp ,(as 'anrr (mps `(obl_envWord ,V ,V) 'anl (as '(opsSym anrr) 'anrl))))))
		(theorem F obl_octNext ((S R M H L A G P Q J N class) (b m x n c set))
			#"obl_good S R M H L A (yb_set G x (pr (yb_bv N) c)) P Q J b -> n = N -> obl_store m M H L A P Q -> obl_next S R L A (yb_set G x (pr (yb_bv n) c)) P Q J m b"
			`(exp (exp (!! iald g (exp (Lmpd (mpbid (Lsyl congr_obl_env (iand ,same (iand ,same (iand (Lsyl congr_yb_set (iand ,same (iand ,same
					(Lsyl xEq1 (Lsyl xEq2 ,(pth (up 2) 'anr)))))) (iand ,same (iand ,same ,same)))))) anr)
				(Lsyl (!! eal g) ,(mps 'obl_goodNext (up 3) 'anlr))))))))

		# --The whole of an op, with S 1, the layout 2, the facts 3, the rest 4, the address `v` 5, the store 6, the address `q` 7,
		# its bits 8, what GET gives of the access REL 9, behind NAMES, and the set `n` 10. PATH goes to the facts, ENV to the store
		# and the environment
		(define (oct-goes path env get rel names then)
			(let* ((fact (λ (d . more) (apply pth (append (list (at d 3)) path more)))) (mem (λ (d last) (apply pth (append (list (at d 2)) env (list last)))))
					(nat-v (λ (d) (mps `(abpD_natAt obl_ms2Set ,word ,V) `(Lsyl (Lsyl anr anll) ,(mem d 'anr)) (pth (at d 5) 'anr))))
					(nat-i (λ (d) (mps `(obl_envNat ,(num 64) ,V) (mem d 'anr) (fact d 'anr 'anl))))
					(got (λ (d)
						(mps get `(iand ,(mem d 'anl) ,(fact d 'anl 'anr))
							`(iand (iand ,(pth (at d 5) 'anl 'anr) (Lsyl indNatCv ,(pth (at d 7) 'anl))) (iand ,(nat-i d) (opsSym ,(pth (at d 7) 'anr))))
							(apply fact (cons d rel))))))
				`(exp (exp (exp (Lmpd ,(mps `(!! obl_envObj v ,V) (mem 4 'anr) (fact 4 'anl 'anl)) ,(elim '(v)
					`(Lmpd ,(mem 5 'anl) ,(elim '(w k)
						`(!! opsUseNat q (sylc pAddNat ,(nat-v 6) ,(nat-i 6))
							(Lmpd (Lsyl anr ,(got 7)) (exp (Lmpd (Lsyl anl ,(got 8)) ,(elim names
								`(!! opsUseNat n (Lsyl obl_bitsNat (Lsyl (Lsyl anl anl) ,(apply fact (cons 9 rel)))) ,(then fact mem nat-v))))))))))))))))
		(define word-n (pS (num 0) V))
		(define (load-set a) (pS (num 2) (num 0) a V))
		(define (store-set a) (pS (num 2) (num 1) a V 'obl_ms2Set))
		# `q` is `v`, as the index is 0
		(define (first-at d nat-v) `(sylc xElL (Lsyl xEq2 (Lsyl xEq2 (opsSym (mEqTrd ,(pth (at d 7) 'anr) (mEqTrd (Lsyl Taddeq2 ,(pth (at d 3) 'anr)) (Lsyl pAdd0 ,(nat-v d)))))))
			,(pth (at d 5) 'anr)))
		# `q` comes into the name 0 by an add: THEN is of the environment after it
		(define (next-at d body-set mem fact then)
			(mps `(obl_octetAt obl_ms2Set obl_ms2Set ,body-set hB hE) (up (- d 1)) `(iand ,(pth (at d 2) 'anl) ,(mem d 'anr))
				`(iand (iand ,(mps '(!! obl_readsObj o v) (pth (at d 6) 'anr 'anl) `(iand ,(fact d 'anl 'anl) ,(pth (at d 5) 'anl 'anr))) (Lsyl (obl_readsWord ,(num 64) ,V) ,(fact d 'anr 'anl)))
					(iand (opsSym ,(pth (at d 7) 'anr)) ,(at d 8)))
				`(!! iald g (exp ,then))))

		(define (load-args d mem name env at-q)
			(let ((eq (pth (at d 10) 'anr)))
				(list `(iand ,(pth (at d 2) 'anl) (iand ,env ,(pth (at d 2) 'anr 'anr)))
					`(iand ,(mps `(obl_loadDoes ,name) at-q `(iand ,(at d 9) ,eq)) (La1i (obl_valWordI ,V ,V)))
					(mps 'obl_octNext (at d 4) eq (mem d 'anl)))))
		(define (load-sets a) `(,(load-set a) hK (xSetP ,word-n ,V) ,word-n ,V hB hE))
		(define (load-first fact mem nat-v)
			(apply mps (append (list `(obl_letGoes ,@(load-sets 'obl_ms2Set)) (up 9)) (load-args 10 mem 'obl_ms2Set (mem 10 'anr) (first-at 10 nat-v)))))
		(define (load-next fact mem nat-v)
			(next-at 10 (pS (num 5) 'obl_ms2Set (load-set (num 0)) 'hK) mem fact
				(apply mps (cons `(obl_letRun ,@(load-sets (num 0))) (load-args 11 mem (num 0) 'anrl 'anrr)))))
		(define (store-args d fact name env at-q)
			(list `(iand ,(pth (at d 2) 'anl) ,env)
				(mps `(obl_doesStore ,name ,V obl_ms2Set ,V ,V) `(iand ,at-q ,(mps 'obl_wordAt env `(iand ,(fact d 'anr 'anr 'anl) ,(pth (at d 10) 'anr))))
					(pth (at d 9) 'anl))
				(mps 'obl_goodNext (at d 4) (pth (at d 9) 'anr))))
		(define (store-first fact mem nat-v)
			(apply mps (append (list `(obl_doGoes ,(store-set 'obl_ms2Set) hK) (up 9)) (store-args 10 fact 'obl_ms2Set (mem 10 'anr) (first-at 10 nat-v)))))
		(define (store-next fact mem nat-v)
			(next-at 10 (pS (num 6) (store-set (num 0)) 'hK) mem fact
				(apply mps (cons `(obl_doRun ,(store-set (num 0)) hK) (store-args 11 fact (num 0) 'anrl 'anrr)))))

		(define octets-of '(!! obl_octLoad o h r n1 s d v p q c))
		(define stores-of '(!! obl_octStore o h r n1 s d v p q c f))
		(theorem F pub obl_goesLoad0 ((P D R M H L A G B E K class) (a b m t x y i j set) (bound o h r n1 s d p c set) (hK #"xSet K") (hB #"xSet B") (hE #"xSet E"))
			#"a = yb_state m t (yb_let (ms (ms x)) (mem_raw_load (ms (ms y)) j) K) -> yb_layout P D /\ ((obl_store m M H L A B E /\ obl_env L A G t B E) /\ ~ x = mz) -> ((yb_at G y yo_any (yo_ofObj o) /\ yo_has H o h r n1 s d) /\ (yb_at G i (yb_bv u40) p /\ mem_raw_loadRel d p j c)) /\ p = mz -> obl_good (yb_step P D) R M H L A (yb_set G x (pr (yb_bv (pMul u8 j)) c)) B E K b -> obl_goes (yb_step P D) R a b"
			(oct-goes '(anl) '(anr anl) octets-of '(anr anr) '() load-first))
		(theorem F pub obl_goesLoad ((P D R M H L A G B E K class) (a b m t x y i j set) (bound o h r n1 s d p c set) (hK #"xSet K") (hB #"xSet B") (hE #"xSet E"))
			#"a = yb_state m t (yb_let mz (yb_add (ms (ms y)) (ms (ms i))) (yb_let (ms (ms x)) (mem_raw_load mz j) K)) -> yb_layout P D /\ ((obl_store m M H L A B E /\ obl_env L A G t B E) /\ ~ x = mz) -> (yb_at G y yo_any (yo_ofObj o) /\ yo_has H o h r n1 s d) /\ (yb_at G i (yb_bv u40) p /\ mem_raw_loadRel d p j c) -> obl_good (yb_step P D) R M H L A (yb_set G x (pr (yb_bv (pMul u8 j)) c)) B E K b -> obl_goes (yb_step P D) R a b"
			(oct-goes '() '(anr anl) octets-of '(anr anr) '() load-next))
		(theorem F pub obl_goesStore0 ((P D R M H L A G B E K class) (a b m t y i j z e set) (bound o h r n1 s d p c set) (hK #"xSet K") (hB #"xSet B") (hE #"xSet E"))
			#"a = yb_state m t (yb_do (mem_raw_store (ms (ms y)) j (ms (ms z))) K) -> yb_layout P D /\ (obl_store m M H L A B E /\ obl_env L A G t B E) -> ((yb_at G y yo_any (yo_ofObj o) /\ yo_has H o h r n1 s d) /\ (yb_at G i (yb_bv u40) p /\ (yb_at G z (yb_bv (pMul u8 j)) c /\ mem_raw_storeRel d p j c e))) /\ p = mz -> obl_good (yb_step P D) R M (yb_set H o (yo_object h r n1 s e)) L A G B E K b -> obl_goes (yb_step P D) R a b"
			(oct-goes '(anl) '(anr) stores-of '(anr anr anr) '(f) store-first))
		(theorem F pub obl_goesStore ((P D R M H L A G B E K class) (a b m t y i j z e set) (bound o h r n1 s d p c set) (hK #"xSet K") (hB #"xSet B") (hE #"xSet E"))
			#"a = yb_state m t (yb_let mz (yb_add (ms (ms y)) (ms (ms i))) (yb_do (mem_raw_store mz j (ms (ms z))) K)) -> yb_layout P D /\ (obl_store m M H L A B E /\ obl_env L A G t B E) -> (yb_at G y yo_any (yo_ofObj o) /\ yo_has H o h r n1 s d) /\ (yb_at G i (yb_bv u40) p /\ (yb_at G z (yb_bv (pMul u8 j)) c /\ mem_raw_storeRel d p j c e)) -> obl_good (yb_step P D) R M (yb_set H o (yo_object h r n1 s e)) L A G B E K b -> obl_goes (yb_step P D) R a b"
			(oct-goes '() '(anr) stores-of '(anr anr anr) '(f) store-next))
		))
