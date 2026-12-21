# Wave 4c: the compiler's result decoded against `backend/amd64/step/defs`' `p4c_compile`, over the layout bridges of `arith`.
# The result enters by its unfolding `ws_if (c_p4c_ok L D = sx_True) (sx_ok I) sx_err`, E's `cv-eq` instance
# `c_p4c_compile__at_cv_eq` one such; the image bridge is a premise
(define-library (bootstrap sx-compiler bridge image)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(prefix (only (backend amd64 step unfold) F) backend/amd64/step/unfold:)
		(prefix (only (bootstrap sx-compiler bridge hyp) F) bootstrap/sx-compiler/bridge/hyp:)
		(prefix (only (bootstrap sx-compiler export bk cv) F) bootstrap/sx-compiler/export/bk/cv:)
		(prefix (only (bootstrap sx-compiler decode bytes) F) bootstrap/sx-compiler/decode/bytes:)
		(prefix (only (bootstrap sx-compiler bridge hsum) F) bootstrap/sx-compiler/bridge/hsum:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/image"))
		(import-unit F bootstrap/sx-compiler/bridge/hyp:F)
		(import-unit F backend/amd64/step/unfold:F)
		(import-unit F bootstrap/sx-compiler/export/bk/cv:F)
		(import-unit F bootstrap/sx-compiler/decode/bytes:F)
		(import-unit F bootstrap/sx-compiler/bridge/hsum:F)
		(define refl '(La1i mEqId))
		(define (fst p) `(Lsyl anl ,p))
		(define (snd p) `(Lsyl anr ,p))
		(define (proj k n) (if (= n 1) 'Lid (apply an (if (= k (- n 1)) '(r) (append (map (λ (_) 'l) (iota 0 1 (- n 1 k))) (if (= k 0) '() '(r)))))))
		(define (curried n f) (fold (λ (p _) `(exp ,p)) (f (λ (k) (proj k n))) (iota 1 1 n)))
		# the compiler's output: `ok` bytes to `bk_okv` of them, else `bk_error`
		(def F pub sxc_out ((X class)) class #"sxb_case sym_ok (bk_okv (sxb_bytes (sx_arg1 X))) bk_error X")
		(theorem F sxc_okvEq ((A B class)) #"A = B -> bk_okv A = bk_okv B" '(:steps (by cong)))
		(theorem F pub sxc_outOk ((X class)) #"sxc_out (sx_ok X) = bk_okv (sxb_bytes X)"
			'(mEqTr sxb_caseT (ax_mp (ax_mp sx_arg1Node sxb_bytesEq) sxc_okvEq)))
		(theorem F pub sxc_outErr () #"sxc_out sx_err = bk_error" '(ax_mp (sxn_necom sym_ok_ne_err) sxb_caseF))
		(theorem F sxc_outEq ((A B class)) #"A = B -> sxc_out A = sxc_out B" '(:steps (by cong)))
		# sethood of the 2 results: a singleton by `upair`, `bk_okv` by replacement
		(theorem F sxc_seqS ((a b set) (A class)) #"a =s b -> (a = A <-> b = A)"
			'(ibid (exp (mEqTrd (Lsyl Teqcom (Lsyl (bi2i mSetEq) anl)) anr)) (exp (mEqTrd (Lsyl (bi2i mSetEq) anl) anr))))
		(theorem F sxc_eq2 ((A B C class)) #"A = B -> (C = A <-> C = B)" '(:steps (by cong)))
		(theorem F sxc_snEq ((a u set) (A class) (bound w z set)) #"a = A -> upair a a u -> u = {z | z = A}"
			'(exp (!! iald w (bitrd (La1i mMember) (bitrd (Lsyl eal (Lsyl (bi1i ir_singleAt) anr))
				(bitrd (Lsyl sxc_eq2 anl) (La1i (bicom (!! mBeta z sxc_seqS)))))))))
		(theorem F pub sxc_snSet ((A class) (bound a u z set)) #"ws_isSet A -> ws_isSet {z | z = A}"
			(with-dummies (w) '(!! eex a (mpi (! pairExists a a u) (!! eximd u sxc_snEq)))))
		(theorem F pub sxc_errSet () #"ws_isSet bk_error"
			(with-dummies (a u z) '(ax_mp (ax_mp sx_nilSet (ax_mp sx_nilSet ir_pairIsSet)) sxc_snSet)))
		(theorem F sxc_okvFun ((bound x y z set)) #"A. y E. x A. z (z = ir_pair u1 y -> z =s x)"
			'(!! ax_gen y (!! eximi x (!! iald z (exp (Lsyl (bi1i mSetEq) (mEqTrd anr (Lsyl Teqcom anl)))))
				(ax_mp ir_setIsSet (ax_mp (ax_mp tu1 ws_natSet) ir_pairIsSet)))))
		(theorem F sxc_okvMem ((Y class) (t set) (bound y z set)) #"t ec. bk_okv Y <-> E. y (y ec. Y /\ t = ir_pair u1 y)"
			'(!! mBeta z (!! exeqd y (aneq2d sxc_seqS))))
		(theorem F sxc_okvS ((a set) (bound x y z set)) #"ws_isSet (bk_okv a)"
			(with-dummies (w) '(!! eximi x (!! alimi z (bitrd (La1i mMember)
					(bitrd Lid (La1i (bitr (!! exeqi y (aneq1i (bicom mMember))) (bicom sxc_okvMem))))))
				(ax_mp sxc_okvFun (! ax_rep x y z a _)))))
		(theorem F pub sxc_okvSet ((Y class) (bound a set)) #"ws_isSet Y -> ws_isSet (bk_okv Y)"
			(with-dummies (x y z) '(!! eex a (sylc sxb_setEq (Lsyl sxc_okvEq Lid) (La1i sxc_okvS)))))
		(theorem F sxc_outIf ((p wff) (X Y class)) #"sxc_out (ws_if p X Y) = ws_if p (sxc_out X) (sxc_out Y)"
			'(cases (mEqTrd (Lsyl sxc_outEq ws_ifT) (Lsyl Teqcom ws_ifT)) (mEqTrd (Lsyl sxc_outEq ws_ifF) (Lsyl Teqcom ws_ifF))))
		(theorem F sxc_lt ((A B C D class)) #"A = C /\ B = D -> (paLT A B <-> paLT C D)" '(:steps (by cong)))
		(theorem F sxc_p4_extentEq ((A B D class)) #"A = B -> p4_extent A D = p4_extent B D" '(:steps (by cong)))
		(theorem F sxc_hstartEq ((A D R S class)) #"R = S -> p4_hstart A D R = p4_hstart A D S" '(:steps (by cong)))
		(theorem F sxc_resOkEq ((A B D class)) #"A = B -> (p4_resOk A D <-> p4_resOk B D)" '(:steps (by cong)))
		# `True` tests by heads
		(define neFT '(mt Teqcom sym_True_ne_False))
		(theorem F pub sxs_andH ((X Y class))
			#"sx_head (bool_and X Y) = sym_True <-> sx_head X = sym_True /\ sx_head Y = sym_True"
			`(cases (bitrd (Lsyl Teqeq1 (Lsyl sx_headEq ws_ifT)) (bicomd bian1))
				(binthd (mtbird (Lsyl Teqeq1 (mEqTrd (Lsyl sx_headEq ws_ifF) (La1i sx_headNode))) (La1i ,neFT))
					(ax_mp anl con3))))
		(theorem F pub sxs_notH ((X class)) #"sx_head (bool_not X) = sym_True <-> ~ sx_head X = sym_True"
			`(cases (binthd (mtbird (Lsyl Teqeq1 (mEqTrd (Lsyl sx_headEq ws_ifT) (La1i sx_headNode))) (La1i ,neFT)) notnot1)
				(bithd (mEqTrd (Lsyl sx_headEq ws_ifF) (La1i sx_headNode)) Lid)))
		(theorem F pub sxs_boolHd ((X class)) #"sx_isBool X -> (sx_head X = sym_True <-> X = sx_True)"
			(lets ((hd '(mEqTrd (Lsyl sx_headEq anr) (La1i sx_headNode))))
				`(Lmpd sx_isBoolInv (eord (exp (bithd ,hd anr))
					(exp (binthd (mtbird (Lsyl Teqeq1 ,hd) (La1i ,neFT)) (mtbird (Lsyl Teqeq1 anr) (La1i (mt Teqcom sxa_neTF)))))))))
		(define (natlit n) `(La1i (ax_mp sx_isNat_Z ,(sxb-natv n))))
		# the reservation's end
		(theorem F pub sxc_p4_rend ((G T N X class))
			#"sxc_hyp G T -> sx_isNat N -> sx_isc_Data T X -> sx_isNat (c_p4_rend N X) /\ natv (c_p4_rend N X) = p4_rend (natv N) (sxb_data G X)"
			(curried 3 (λ (h)
				(lets ((hs (mp* 'sxc_p4_hstart (h 0) (h 1) (h 2) '(La1i sx_isNat_Z)))
						(ms `(Lsyl (! sxc_p4_maxSum T G X) ,(h 2))))
					`(iand (sylc nat_addTy ,(fst hs) ,(fst ms))
						,(tr (mp* 'sxa_addV (fst hs) (fst ms))
							`(sylc pAddEq ,(tr (snd hs) '(La1i (ax_mp natv_Z sxc_hstartEq))) ,(snd ms))))))))
		# the reservation check `c_p4_resOk`: its end and `x_word` as below 2^64
		(theorem F pub sxc_p4_resOk ((G T N X class))
			#"sxc_hyp G T -> sx_isNat N -> sx_isc_Data T X -> sx_isBool (c_p4_resOk N X) /\ (sx_head (c_p4_resOk N X) = sym_True <-> p4_resOk (natv N) (sxb_data G X))"
			(curried 3 (λ (h)
				(lets ((re (mp* 'sxc_p4_rend (h 0) (h 1) (h 2)))
						(rT (fst re))
						(rv (snd re))
						(ext (mp* 'sxc_p4_extent (h 0) (h 1) (h 2)))
						(m64 (expt 2 64))
						(t1 `(sylc nat_ltTy ,rT (La1i ,(sxb-isnat m64))))
						(t2 `(sylc nat_ltTy ,rT ,(fst ext)))
						(lt1 `(bitrd ,(mp* 'sxa_ltV rT `(La1i ,(sxb-isnat m64))) (Lsyl sxc_lt (iand ,rv ,(natlit m64)))))
						(lt2 `(bitrd ,(mp* 'sxa_ltV rT (fst ext)) (Lsyl sxc_lt (iand ,rv ,(snd ext)))))
						(pN `(mpbid (Lsyl bNatCong ,rv) (Lsyl natvNat ,rT))))
					`(iand (sylc bool_andTy ,t1 (Lsyl bool_notTy ,t2))
						(bitrd (La1i sxs_andH)
							(bitrd (aneqd (Lsyl sxs_boolHd ,t1) (bitrd (La1i sxs_notH) (noteqd (Lsyl sxs_boolHd ,t2))))
								(bitrd (aneqd ,lt1 (noteqd ,lt2)) (aneqd (bicomd (Lsyl bian1 ,pN)) (La1i biid))))))))))
		# the check of `c_p4c_ok` is `p4c_ok`'s bound and reservation
		(theorem F pub sxc_p4c_ok ((G T L Ld D class))
			#"sxc_hyp G T -> sx_isc_Data T D -> sx_isNat (c_p4c_total L) -> natv (c_p4c_total L) = p4c_total Ld -> (c_p4c_ok L D = sx_True <-> paLT (x_addr (p4_extent (p4c_total Ld) (sxb_data G D))) u80000000 /\ p4_resOk (p4c_total Ld) (sxb_data G D))"
			(curried 4 (λ (h)
				(lets ((e (mp* 'sxc_p4_extent (h 0) (h 2) (h 1)))
						(aT `(Lsyl c_x_addrTy ,(fst e)))
						(a (tr (mp* 'sxc_x_addr (fst e)) `(Lsyl sxc_x_addrEq ,(tr (snd e) `(Lsyl sxc_p4_extentEq ,(h 3))))))
						(t1 `(sylc nat_ltTy ,aT (La1i ,(sxb-isnat #x80000000))))
						(r (mp* 'sxc_p4_resOk (h 0) (h 2) (h 1))))
					`(bitrd (bicomd (Lsyl sxs_boolHd (sylc bool_andTy ,t1 ,(fst r))))
						(bitrd (La1i sxs_andH)
							(aneqd
								(bitrd (Lsyl sxs_boolHd ,t1)
									(bitrd ,(mp* 'sxa_ltV aT `(La1i ,(sxb-isnat #x80000000))) (Lsyl sxc_lt (iand ,a ,(natlit #x80000000)))))
								(bitrd ,(snd r) (Lsyl sxc_resOkEq ,(h 3))))))))))
		# an `ws_if` whose then-branches are equal only where the test holds
		(theorem F sxc_ifEqC ((p q wff) (A B C D class)) #"(p <-> q) -> (q -> A = B) -> C = D -> ws_if p A C = ws_if q B D"
			(curried 3 (λ (h)
				(let ((u (λ (k) `(Lsyl ,(h k) anl))))
					`(casesd
						(exp ,(tr `(Lsyl ws_ifT (mpbird ,(u 0) anr)) `(Lmpd anr ,(u 1)) '(Lsyl Teqcom (Lsyl ws_ifT anr))))
						(exp ,(tr `(Lsyl ws_ifF (mtbird ,(u 0) anr)) (u 2) '(Lsyl Teqcom (Lsyl ws_ifF anr)))))))))
		# under `p4c_src` the decoded result `X` is `p4c_compile`, given the decoded total slot count and the image bridge
		# where the size check passes
		(theorem F pub sxc_p4c_compile ((G T L Ld D X I class))
			#"sxc_hyp G T -> sx_isc_Data T D -> sx_isNat (c_p4c_total L) -> natv (c_p4c_total L) = p4c_total Ld -> X = ws_if (c_p4c_ok L D = sx_True) (sx_ok I) sx_err -> (p4c_ok Ld (sxb_data G D) -> sxb_bytes I = p4c_image Ld (sxb_data G D)) -> p4c_src Ld (sxb_data G D) -> sxc_out X = p4c_compile Ld (sxb_data G D)"
			(curried 7 (λ (h)
				(let ((ok `(bitrd ,(mp* 'sxc_p4c_ok (h 0) (h 1) (h 2) (h 3)) (bicomd (Lsyl bian1 ,(h 6))))))
					(tr `(Lsyl sxc_outEq ,(h 4)) '(La1i sxc_outIf)
						(mp* 'sxc_ifEqC ok `(Lsyl (imim2i (mEqTrd (La1i sxc_outOk) sxc_okvEq)) ,(h 5)) '(La1i sxc_outErr))
						'(La1i sxb_iteIf))))))
		# E's instance at code values, the premises of `arith` discharged
		(theorem F pub sxc_p4c_compileCv ((G L Ld D class))
			#"sx_isc_Data sxt_c_CodeVal D -> sx_isNat (c_p4c_total L) -> natv (c_p4c_total L) = p4c_total Ld -> (p4c_ok Ld (sxb_data G D) -> sxb_bytes (c_p4c_image__at_cv_eq L D) = p4c_image Ld (sxb_data G D)) -> p4c_src Ld (sxb_data G D) -> sxc_out (c_p4c_compile__at_cv_eq L D) = p4c_compile Ld (sxb_data G D)"
			(curried 5 (λ (h) (mp* 'sxc_p4c_compile '(La1i sxc_hypCv) (h 0) (h 1) (h 2) refl (h 3) (h 4)))))))
