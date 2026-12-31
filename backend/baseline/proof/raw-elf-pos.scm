(define-library (backend baseline proof raw-elf-pos)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx lib context) tr)
		(only (backend object proof tac) at fst snd)
		(only (backend amd64-baseline proof tac) by-list ih)
		(prefix (only (backend baseline proof raw-elf) F) backend/baseline/proof/raw-elf:)
		(prefix (only (backend amd64-baseline proof enterat) F) backend/amd64-baseline/proof/enterat:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-pos"))
		(import-unit F backend/baseline/proof/raw-elf:F)
		(import-unit F backend/amd64-baseline/proof/enterat:F)
		(define same '(La1i mEqId))
		(theorem F rbe_elemsAt ((H L class) (bound i y z b a c d set)) #"H ∈ sxt_BTy → sx_isList sxt_BTy L → sxd_elems (sx_Cons H L) = sxd_cons H (sxd_elems L)"
			(let ((hset '(Lsyl sxx_elSet anl)))
				`(exp ,(tr '(Lmpd anr (Lmpd anl (Lmpd (La1i sym_Cons_ne_Nil) (Lmpd (La1i (ax_mp sym_Cons_nat ws_natSet))
							(La1i (!! sxb_lstCons i y z b a c d (La1i sxd_idEs) sxd_consKs sx_nilSet))))))
					`(sylc sxd_consKAt (sylc sxb_setEq (Lsyl Teqcom (Lsyl sxd_idEAt ,hset)) ,hset) (La1i sxd_spSet))
					`(sylc sxd_consEq (Lsyl sxd_idEAt ,hset) (La1i mEqId))))))
		(theorem F pub rbe_elemsCons ((H U class)) #"H ∈ sxt_BTy → sx_isList sxt_BTy U → sxd_elems (sx_Cons H U) = sxd_cons H (sxd_elems U)"
			(with-dummies (i y z b a c d) 'rbe_elemsAt))

		# A raw type at a position comes from a parameter there
		(theorem F rbe_sigIs ((U T class) (bound r j h v w set))
			#"rbe_sig U T ↔ sx_isList sxt_BTy U ∧ (∀ r (r ∈ T → ∃ j ∃ h ∃ v (pr j h ∈ sxd_elems U ∧ r = pr (ms j) v ∧ rbe_kind h v))) ∧ ∀ j ∀ h (pr j h ∈ sxd_elems U → ∃ v (rbe_kind h v ∧ ∀ w (pr (ms j) w ∈ T ↔ w = v)))" 'biid)
		(theorem F rbe_sigList ((U T class)) #"rbe_sig U T → sx_isList sxt_BTy U"
			'(Lsyl anll (bi1i (!! rbe_sigIs r j h v w))))
		(theorem F rbe_kindEq ((H T V class)) #"T = V → (rbe_kind H T ↔ rbe_kind H V)"
			'(oreqd (!! exeqd w @ aneq2d Teqeq1) (!! exeqd u @ !! exeqd s @ aneq2d Teqeq1)))
		(theorem F rbe_succSet ((j set)) #"xSet (ms j)" '(!! eximi y mSuccBridge successorExists))
		(theorem F pub rbe_sigAt ((U T class) (y t set) (bound j h set))
			#"rbe_sig U T ∧ pr y t ∈ T → ∃ j ∃ h (y = ms j ∧ pr j h ∈ sxd_elems U ∧ rbe_kind h t)"
			(let ((parts '(xInjD xSetS xSetS rbe_succSet xSetS (mEqTrd (opsSym (Lsyl anr anl)) (Lsyl anlr anr)))))
				`(!! opsUse r (La1i (xSetP xSetS xSetS)) @ Lmpd
					(Lmpd (mpbird (Lsyl sxx_elEq anr) anlr) (Lsyl (!! eal r) (Lsyl anlr (Lsyl (bi1i (!! rbe_sigIs r j h v w)) anll))))
					(!! eximd j @ !! eximd h @ !! opsElim v @ exp @ iand (iand ,(fst parts) (Lsyl anll anr)) (mpbird (Lsyl rbe_kindEq ,(snd parts)) (Lsyl anr anr))))))

		# The two list decoders have the same positions, not necessarily the same values
		(def F local rbe_positions ((M N class) (dummy j set)) wff #"∀ j (pNat j → (abl_pos M j ↔ abl_pos N j))")
		(theorem F rbe_positionsAt ((M N class) (bound j set))
			#"rbe_positions M N ∧ pNat j → (abl_pos M j ↔ abl_pos N j)" '(imp (!! eal j)))
		(theorem F rbe_positionsEq ((M N P Q class)) #"M = P ∧ N = Q → (rbe_positions M N ↔ rbe_positions P Q)"
			`(!! aleqd j @ imeq2d @ bieqd (Lsyl abl_posOf (iand anl ,same)) (Lsyl abl_posOf (iand anr ,same))))
		(theorem F rbe_posCons ((A B M N class) (j set))
			#"(rbe_positions M N ∧ xSet B) ∧ pNat j → abl_pos (sxd_cons A M) j → abl_pos (sxd_cons B N) j"
			(let ((nat-i '(Lsyl (!! abp_msNat i n m) (mpbid (Lsyl abj_natCg (Lsyl anl anr)) anllr))))
				`(exp @ Lmpd (Lsyl (!! abl_posInv i) (iand (La1i xSetS) anr)) @ eord
					(exp (mpbird (Lsyl abl_posOf (iand ,same anr)) (Lsyl abl_posHead (Lsyl anlr anll))))
					(!! opsElim i @ exp @ mpbird (Lsyl abl_posOf (iand ,same (Lsyl anl anr)))
						(Lsyl abl_posNext (iand ,nat-i (mpbid (Lsyl (!! rbe_positionsAt i) (iand (Lsyl anll anll) ,nat-i)) anrr)))))))
		(theorem F rbe_positionsCons ((A B M N class))
			#"rbe_positions M N ∧ (xSet A ∧ xSet B) → rbe_positions (sxd_cons A M) (sxd_cons B N)"
			'(!! ialda j @ ibid (Lsyl rbe_posCons (iand (iand anll (Lsyl anrr anl)) anr))
				(Lsyl rbe_posCons (iand (iand (Lsyl (!! ialda i @ bicomd (!! rbe_positionsAt i)) anll) (Lsyl anrl anl)) anr))))
		(theorem F rbe_listsEq ((U V class))
			#"U = V → (rbe_positions (sxd_ty U) (sxd_elems U) ↔ rbe_positions (sxd_ty V) (sxd_elems V))"
			'(Lsyl rbe_positionsEq (iand sxb_trEq sxb_spEq)))
		(theorem F rbe_lists ((U class)) #"mz = mz → sx_isList sxt_BTy U → rbe_positions (sxd_ty U) (sxd_elems U)"
			(let ((x `(Lsyl sx_elOf ,(at 3 1))) (l (at 3 2)))
				(by-list 'rbe_listsEq
					'(mpbird (Lsyl rbe_positionsEq (La1i (iani sxd_tyNil sxd_elemsNil))) (!! ialda j biidd))
					`(mpbird (Lsyl rbe_positionsEq (iand (sylc sxd_tyCons (Lsyl sx_isBTy_elE ,x) (Lsyl sx_isList__BTyMem ,l)) (sylc rbe_elemsCons ,x ,l)))
						(Lsyl rbe_positionsCons (iand ,(ih 'rbe_listsEq 3) (La1i (iani sxd_trSet xSetS))))))))

		# Totality gives the raw position; the converse uses the exact raw domain
		(theorem F rbe_rawPos ((U T class) (bound j set)) #"rbe_sig U T → abl_pos (sxd_elems U) j → abl_pos T (ms j)"
			'(syl5 (bi1i (!! abl_posIs h)) @ !! opsElim h @ exp @ Lmpd
				(Lmpd anr (Lsyl (!! eal h) (Lsyl (!! eal j) (Lsyl anr (Lsyl (bi1i (!! rbe_sigIs r j h v w)) anl)))))
				(!! opsElim v @ exp @ Lsyl (bi2i (!! abl_posIs w)) @ Lsyl (!! eximi w (mpbird anr anl)) @ Lsyl (!! exanal w) (iand (La1i xSetS) anrr))))
		(theorem F rbe_rawInv ((U T class) (j set)) #"rbe_sig U T ∧ pNat j → abl_pos T (ms j) → abl_pos (sxd_elems U) j"
			(let* ((eq '(mEqTrd (opsSym (Lsyl anr anl)) (Lsyl anll anr)))
					(nj '(Lsyl anlr anll)) (ni `(Lsyl (!! abp_msNat i n m) (mpbid (Lsyl abj_natCg ,eq) (Lsyl pSuccNat ,nj)))))
				`(syl5 (bi1i (!! abl_posIs t)) @ !! opsElim t @ exp @ !! opsUse y (La1i rbe_succSet) @ Lmpd
					(Lsyl (!! rbe_sigAt i h) (iand (Lsyl anl anll) (mpbird (Lsyl abj_posCg anr) anlr)))
					(!! opsElim i @ !! opsElim h @ exp @ mpbird (Lsyl abl_posOf (iand ,same (mpbid (sylc pPeano2 ,nj ,ni) ,eq)))
						(Lsyl (bi2i (!! abl_posIs h)) (Lsyl (!! iex h) (Lsyl anlr anr)))))))
		(theorem F rbe_sigIndex ((U T class) (bound j set)) #"rbe_sig U T ∧ pNat j → (abl_pos (sxd_ty U) j ↔ abl_pos T (ms j))"
			'(bitrd (Lsyl (!! rbe_positionsAt j) (iand (Lsyl (ax_mp mEqId rbe_lists) (Lsyl rbe_sigList anl)) anr))
				(ibid (Lsyl (!! rbe_rawPos j) anl) rbe_rawInv)))
		(theorem F pub rbe_sigPos ((U T class) (j set)) #"rbe_sig U T ∧ pNat j → (abl_pos (sxd_ty U) j ↔ abl_pos T (ms j))"
			`(!! opsUse i (La1i xSetS) @ bitrd (Lsyl abl_posOf (iand ,same (opsSym anr)))
				(bitrd (Lsyl (!! rbe_sigIndex i) (iand anll (mpbird (Lsyl abj_natCg anr) anlr))) (Lsyl abl_posOf (iand ,same (Lsyl Tsuceq anr))))))
	))
