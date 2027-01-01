(define-library (backend baseline proof raw-elf-source)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-good) F) backend/baseline/proof/raw-elf-good:)
		(prefix (only (backend baseline proof raw-elf-progress) F) backend/baseline/proof/raw-elf-progress:)
		(prefix (only (backend baseline proof raw-elf-append) F) backend/baseline/proof/raw-elf-append:)
		(prefix (only (backend amd64-baseline proof goes) F) backend/amd64-baseline/proof/goes:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-source"))
		(import-unit F backend/baseline/proof/raw-elf-good:F)
		(import-unit F backend/baseline/proof/raw-elf-progress:F)
		(import-unit F backend/baseline/proof/raw-elf-append:F)
		(import-unit F backend/amd64-baseline/proof/goes:F)

		(theorem F pub rbe_basisSafe ((W E L Ls Z class))
			#"rbe_Basis W E L Ls Z → ym_wf W (adjoin_class empty_class (pair u1 mz)) empty_class ∧ yb_layout W L ∧ ¬ ym_ub W (adjoin_class empty_class (pair u1 mz)) empty_class"
			'(iand (iand anll (Lsyl anll (Lsyl rbe_staticTable anr))) anlr))
		(theorem F pub rbe_sourceEdge ((W E Ls Z class) (l s g d c t n k m h S D I a R K set) (bound e u set))
			#"rbe_Basis W E l Ls Z ∧ rbe_Live W E l Ls Z s g d c t n k m h S D I a R K → ∃ e ∃ u (e = mz ∧ (s = ym_state g d c e t n k ∧ related (ym_step W l m) s u))"
			(let* ((raw '(Lsyl rbe_liveRaw anr)) (state `(anld (Lsyl rbe_rawState (anld ,raw))))
					(edge `(sylc (!! rbe_rawProgress u) (Lsyl rbe_basisSafe anl) ,raw)))
				`(!! xPut e ym_no_set @ Lmpd (anwl ,edge) @ !! eximd u @ exp @ iand anlr
					(iand (mpbird (Lsyl rbe_setFlag anlr) (anwll ,state)) anr))))
		(theorem F pub rbe_sourceMachine ((W E L Ls Z class) (s g d c t n k m h S D I a R K set))
			#"rbe_head E S D I ∧ rbe_Live W E L Ls Z s g d c t n k m h S D I a R K → ((abl_regsOk S ∧ abl_now (x_len E) E Ls (sx_arg1 S) g m R K) ∧ (sx_isList sxt_Bind D ∧ abl_widths D g)) ∧ abl_set (x_len E) E Ls sx_Nil K"
			(let* ((head '(Lsyl rbe_liveHead anr)) (machine `(Lsyl rbe_headMachine ,head)))
				`(iand (iand (iand (Lsyl anll anll) (anld ,machine)) (iand (anrd anll) (anrd (Lsyl rbe_headCode ,head)))) (anrd ,machine))))
		(theorem F pub rbe_sourceSure ((W E L Ls Z X class) (s g d c t n k m h S D I a R K set))
			#"rbe_Live W E L Ls Z s g d c t n k m h S D I a R K ∧ abl_go (x_len E) X (x_addr I) R K → abp_simSure (elf_regStep (x_len E)) X a"
			(proof
				(go #"abl_go (x_len E) X (x_addr I) R K → ∀ b (b = elf_state (x_addr I) R K → abp_simSure (elf_regStep (x_len E)) X b)" Lid)
				(at #"abl_go (x_len E) X (x_addr I) R K → a = elf_state (x_addr I) R K → abp_simSure (elf_regStep (x_len E)) X a" (by inst go a))
				(sylc at anr (Lsyl rbe_headPC (Lsyl rbe_liveHead anl)))))
	))
