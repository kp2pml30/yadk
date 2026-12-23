# The ops of the program that make a value from others
(define-library (backend object proof moves)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(backend object proof tac)
		(prefix (only (backend object proof lets) F) backend/object/proof/lets:)
		(prefix (only (backend object proof heap) F) backend/object/proof/heap:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/moves"))
		(import-unit F backend/object/proof/lets:F)
		(import-unit F backend/object/proof/heap:F)
		(define V 'xSetS)
		(define (mps f . args) (fold (λ (acc a) `(Lmpd ,a ,acc)) `(Lsyl ,f ,(car args)) (cdr args)))
		(define (elim names p) (foldr (λ (x p) `(!! opsElim ,x ,p)) `(exp ,p) names))
		(define word (pS (num 0) (num 64)))
		(define any-ty (pS (num 2) (num 0)))
		(define from-set '(ax_mp sxd_trSet sxd_from1Set))
		(define (code s) (pS (num 1) s))

		(def F obl_codes ((L P D class) (dummy s b w k set)) wff
			#"A. s A. b A. w (sx_isList__OTy s -> pr (pr (sxd_from1 (yod_ty s)) b) w e. L -> E. k yb_blockAt P D (sxd_from1 (sxd_ty (obl_sig s))) w k)")
		(theorem F obl_codesAt ((L P D class) (bound s b w k set))
			#"obl_codes L P D -> sx_isList__OTy s -> pr (pr (sxd_from1 (yod_ty s)) b) w e. L -> E. k yb_blockAt P D (sxd_from1 (sxd_ty (obl_sig s))) w k"
			'(Lsyl (!! eal w) (Lsyl (!! eal b) (!! eal s))))
		(theorem F obl_codesAtC ((L P D C class) (s w set) (bound k set) (hC #"xSet C"))
			#"obl_codes L P D -> sx_isList__OTy s -> pr (pr (sxd_from1 (yod_ty s)) C) w e. L -> E. k yb_blockAt P D (sxd_from1 (sxd_ty (obl_sig s))) w k"
			(of-names `((s1 ,V) (b1 hC) (w1 ,V))
				'(imp (obl_codes L P D) (imp (sx_isList__OTy s1) (imp (wcel (pr (pr (sxd_from1 (yod_ty s1)) b1) w1) L)
					(ex k (yb_blockAt P D (sxd_from1 (sxd_ty (obl_sig s1))) w1 k)))))
				'(!! obl_codesAt s1 b1 w1 k)))

		# A context is the state, the layout and the environment, facts of the op, and the rest: 4 levels, then K more
		(define (hyp k i) (if (= i 1) (up (+ k 3)) (at (+ k 4) i)))
		(define (env k) (pth (hyp k 2) 'anr 'anl))
		(define (sets k f v u y does val)
			(mps `(obl_letGoes ,f hK ,v ,u ,y hB hE) (hyp k 1) (hyp k 2) `(iand ,does ,val) (hyp k 4)))
		(define (goes body) `(exp (exp (exp ,body))))

		(theorem F obl_zeroBits () #"yb_bits u40 mz"
			`(iani (iani (iani ,(bkM-nat 64) ,(bkM-lt 0 64)) (ordIrrefl ,(bkM-nat 64))) (iani pZeroNat (mpbir (ordLtCongR abp_pow64) ,(bkM-lt 0 (expt 2 64))))))
		(theorem F pub obl_goesEmpty ((P D R L A H G B E K class) (a b m t x set) (hK #"xSet K") (hB #"xSet B") (hE #"xSet E"))
			#"a = yb_state m t (yb_let (ms (ms x)) (yb_const u40 mz) K) -> yb_layout P D /\ (obl_env L A G t B E /\ ~ x = mz) -> obl_addrs H A -> obl_next (yb_step P D) R L A (yb_set G x (pr yo_any (yo_ofObj mz))) B E K m b -> obl_goes (yb_step P D) R a b"
			(goes (sets 0 (pS (num 0) (num 0) (num 64) (num 0)) (list 'xSetP any-ty (pS (num 1) (num 0))) word (num 0)
				`(La1i (ax_mp obl_zeroBits (obl_doesConst ,(num 64) ,(num 0))))
				`(Lsyl (obl_valObjI ,(num 0) ,(num 0)) (iand (La1i obl_zeroBits) (Lsyl obl_addrNull ,(hyp 0 3)))))))
		(theorem F pub obl_goesAny ((P D R L A G B E K X class) (a b m t x y set) (hK #"xSet K") (hB #"xSet B") (hE #"xSet E") (hX #"xSet X"))
			#"a = yb_state m t (yb_let (ms (ms x)) (yb_zext u40 (ms (ms y))) K) -> yb_layout P D /\ (obl_env L A G t B E /\ ~ x = mz) -> yb_at G y yo_any X -> obl_next (yb_step P D) R L A (yb_set G x (pr yo_any X)) B E K m b -> obl_goes (yb_step P D) R a b"
			(goes `(Lmpd ,(mps '(!! obl_envAny w hX) (env 0) (hyp 0 3)) ,(elim '(w)
				(sets 1 (pS (num 1) (num 4) (num 64) 'obl_ms2Set) (list 'xSetP any-ty 'hX) word V
					(mps `(obl_doesZext obl_ms2Set ,V) 'anrr '(Lsyl anl anrl))
					'(Lsyl anr anrl))))))
		(theorem F pub obl_goesOfCode ((P D R L A G B E K S C class) (a b m t x y set) (hK #"xSet K") (hB #"xSet B") (hE #"xSet E") (hS #"xSet S") (hC #"xSet C"))
			#"a = yb_state m t (yb_let (ms (ms x)) (code_ptr_word (ms (ms y))) K) -> yb_layout P D /\ (obl_env L A G t B E /\ ~ x = mz) -> yb_at G y (yb_code S) C -> obl_next (yb_step P D) R L A (yb_set G x (pr yo_any (yo_ofCode S C))) B E K m b -> obl_goes (yb_step P D) R a b"
			(goes `(Lmpd ,(mps '(!! obl_envCode s w hS hC) (env 0) (hyp 0 3)) ,(elim '(s w)
				(sets 1 (pS (num 3) (num 0) 'obl_ms2Set) (list 'xSetP any-ty (pS (num 0) 'hS 'hC)) word V
					(mps `(obl_doesWord obl_ms2Set ,from-set ,V) 'anrr (pth 'anrl 'anl 'anr 'anl 'anr 'anl))
					`(Lsyl (obl_valOfCodeI hS hC ,V) ,(pth 'anrl 'anl 'anr)))))))
		(theorem F pub obl_goesCast ((P D R L A G B E K C class) (a b m t x y s set) (hK #"xSet K") (hB #"xSet B") (hE #"xSet E") (hC #"xSet C"))
			#"a = yb_state m t (yb_let (ms (ms x)) (code_ptr_code (sxd_from1 (sxd_ty (obl_sig s))) (ms (ms y))) K) -> yb_layout P D /\ (obl_env L A G t B E /\ ~ x = mz) -> (obl_codes L P D /\ sx_isList__OTy s) /\ yb_at G y yo_any (yo_ofCode (sxd_from1 (yod_ty s)) C) -> obl_next (yb_step P D) R L A (yb_set G x (pr (yb_code (sxd_from1 (yod_ty s))) C)) B E K m b -> obl_goes (yb_step P D) R a b"
			(goes `(Lmpd ,(mps `(!! obl_envOfCode w ,from-set hC) (env 0) (pth (hyp 0 3) 'anr)) ,(elim '(w)
				`(Lmpd ,(mps `(!! obl_codesAtC k hC) (pth (hyp 1 3) 'anl 'anl) (pth (hyp 1 3) 'anl 'anr) (pth 'anrl 'anr)) ,(elim '(k)
					(let ((entry (pth (up 1) 'anr 'anl)))
						(sets 2 (pS (num 3) (num 1) from-set 'obl_ms2Set) (list 'xSetP (code from-set) 'hC) (code from-set) V
							(mps `(obl_doesCode obl_ms2Set ,from-set ,V ,V) `(iand ,(pth (up 1) 'anr 'anr) ,(pth entry 'anl 'anr 'anl)) 'anr)
							`(Lsyl (obl_valCodeI hC ,V) (iand ,(pth (hyp 2 3) 'anl 'anr) ,entry))))))))))

		# --Equality: only objects are comparable, and those are the same where their addresses are
		(theorem F obl_comparableE ((H X class) (bound o k r b s d set))
			#"yo_comparable H X -> E. o E. k E. r E. b E. s E. d (X = yo_ofObj o /\ yo_has H o k r b s d)"
			`(eor (!! eex s1 (!! eex b1 (sylc absurd (La1i ,(ne 1 0)) anr)))
				,(foldr (λ (x p) `(!! eex ,x ,p))
					(put-names '() `((o ,V) (k ,(num 1)) (r ,V) (b ,V) (s ,V) (d ,V)) (λ (lf eq) (lf '(and (= X (yo_ofObj o)) (yo_has H o k r b s d)) 'Lid)))
					'(o1 r1 b1 c1 d1))))
		(theorem F obl_addrsOf ((W L A H P N class)) #"obl_heap W L A H P N -> obl_addrs H A" 'anrr)
		# the same objects at addresses V and W are at 1
		(theorem F obl_sameAddr ((W L A H P N class) (bound o v e w set)) #"obl_heap W L A H P N -> pr o v e. A /\ pr e w e. A -> o = e -> v = w"
			`(exp (exp ,(mps '(!! obl_addrFun e v w) '(Lsyl obl_addrsOf anll) '(sylc xElL (Lsyl xEq1 anr) (Lsyl anl anlr)) '(Lsyl anr anlr)))))
		(theorem F obl_objEq ((X Y class) (o e set)) #"X = yo_ofObj o /\ Y = yo_ofObj e -> (X = Y <-> o = e)"
			`(ibid
				(exp (Lsyl anr (xInjD ,(num 1) ,V ,(num 1) ,V (mEqTrd (opsSym anll) (mEqTrd anr anlr)))))
				(exp (mEqTrd anll (mEqTrd (Lsyl congr_yo_ofObj anr) (opsSym anlr))))))
		(theorem F obl_eqWords ((X Y V W Z class) (o e set))
			#"(X = yo_ofObj o /\ Y = yo_ofObj e) /\ ((o = e -> V = W) /\ (V = W -> o = e)) -> (X = Y /\ Z = u1 \/ ~ X = Y /\ Z = mz) -> (V = W /\ Z = u1 \/ ~ V = W /\ Z = mz)"
			(let ((same-eq '(bitrd (Lsyl obl_objEq anl) (ibid anrl anrr))))
				`(bi1d (oreqd (aneqd ,same-eq (La1i Lbiid)) (aneqd (noteqd ,same-eq) (La1i Lbiid))))))
		(theorem F pub obl_goesEq ((P D R W L A H M N G B E K X Y Z class) (a b m t x y z set) (hK #"xSet K") (hB #"xSet B") (hE #"xSet E") (hZ #"xSet Z"))
			#"a = yb_state m t (yb_let (ms (ms x)) (yb_eq (ms (ms y)) (ms (ms z))) K) -> yb_layout P D /\ (obl_env L A G t B E /\ ~ x = mz) -> (obl_heap W L A H M N /\ (yb_at G y yo_any X /\ yb_at G z yo_any Y)) /\ ((yo_comparable H X /\ yo_comparable H Y) /\ (X = Y /\ Z = u1 \/ ~ X = Y /\ Z = mz)) -> obl_next (yb_step P D) R L A (yb_set G x (pr (yb_bv u1) Z)) B E K m b -> obl_goes (yb_step P D) R a b"
			(let* ((facts (λ (k . path) (apply pth (cons (hyp k 3) path))))
)
				(goes `(Lmpd (Lsyl (!! obl_comparableE o k r s c d) ,(facts 0 'anr 'anl 'anl)) ,(elim '(o k r s c d)
					`(Lmpd (Lsyl (!! obl_comparableE e i j f g h) ,(facts 1 'anr 'anl 'anr)) ,(elim '(e i j f g h)
						`(Lmpd ,(mps `(!! obl_envObj v ,V) (env 2) `(sylc xElL (Lsyl xEq2 (Lsyl xEq2 ,(pth (up 1) 'anr 'anl))) ,(facts 2 'anl 'anr 'anl))) ,(elim '(v)
							`(Lmpd ,(mps `(!! obl_envObj w ,V) (env 3) `(sylc xElL (Lsyl xEq2 (Lsyl xEq2 ,(pth (up 1) 'anr 'anl))) ,(facts 3 'anl 'anr 'anr))) ,(elim '(w)
								(let* ((heap (facts 4 'anl 'anl)) (addrs `(iand ,(pth (up 1) 'anr 'anl 'anr) ,(pth 'anr 'anl 'anr))))
									(sets 4 (pS (num 1) (num 2) 'obl_ms2Set 'obl_ms2Set) (list 'xSetP (pS (num 0) (num 1)) 'hZ) (pS (num 0) (num 1)) 'hZ
										(mps `(obl_doesEq obl_ms2Set obl_ms2Set ,V ,V hZ) `(iand ,(pth (up 1) 'anr 'anr) ,(pth 'anr 'anr))
											(mps 'obl_eqWords
												`(iand (iand ,(pth (up 3) 'anr 'anl) ,(pth (up 2) 'anr 'anl))
													(iand ,(mps '(!! obl_sameAddr o v e w) heap addrs)
														,(mps '(!! obl_heapSame o k r s c d v e i j f g h w) heap `(iand ,(pth (up 3) 'anr 'anr) ,(pth (up 2) 'anr 'anr)) addrs)))
												(facts 4 'anr 'anr)))
										`(La1i (obl_valWordI ,(num 1) hZ)))))))))))))))
		))
