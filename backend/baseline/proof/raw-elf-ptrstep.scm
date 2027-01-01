(define-library (backend baseline proof raw-elf-ptrstep)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (backend object proof tac) fst snd pth)
		(prefix (only (backend baseline proof raw-elf-ptrdecode) F) backend/baseline/proof/raw-elf-ptrdecode:)
		(prefix (only (backend baseline proof raw-elf-rowquiet) F) backend/baseline/proof/raw-elf-rowquiet:)
		(prefix (only (backend baseline proof raw-elf-ptr) F) backend/baseline/proof/raw-elf-ptr:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-ptrstep"))
		(import-unit F backend/baseline/proof/raw-elf-ptrdecode:F)
		(import-unit F backend/baseline/proof/raw-elf-rowquiet:F)
		(import-unit F backend/baseline/proof/raw-elf-ptr:F)

		(define (step decoder cut witnesses layout deps)
			(define post `(iand (anwll (anrd anll)) (iand ,(pth 'anlr 'anl 'anll) ,(pth 'anlr 'anl 'anrl))))
			(define child `(Lsyl (!! rbe_quietLet u c t n b m h R2 K2 ,deps)
				(iand (anwll (anld anll)) (iand ,post (iand (anrd anlr) anr)))))
			`(!! rbe_rowSource l ls Z r s g d c t n k m h S D I a R K x v b j e u ,decoder
				@ !! ,cut ,@witnesses (anld (anld anlr)) (anrd (anld anlr)) (anld (anrd anlr)) (anrd (anrd anlr))
				,@layout anrl (anld (anld anrr)) (anrd (anld anrr)) (anrd anrr) ,child))

		(theorem F pub rbe_stepWord ((W E set) (bound l ls Z r s g d c t n k m h S D I a R K x f v b j set))
			#"(r ⊆ rbe_Good W E l ls Z ∧ (rbe_head E S D I ∧ (rbe_LetSite E ls r k S D I x f v b j ∧ (rbe_fit Z D f ∧ (v = sxd_op f ∧ sx_head f = sym_bWord))))) ∧ (rbe_Basis W E l ls Z ∧ rbe_Live W E l ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E l ls Z h) a"
			(step 'rbe_decodeWord 'rbe_cutWord '(x1 a1 z w h1 R2 K2 p q y) '() 'xSetS))
		(theorem F pub rbe_stepAddr ((W E set) (bound l ls Z r s g d c t n k m h S D I a R K x f v b j z0 set))
			#"(r ⊆ rbe_Good W E l ls Z ∧ (rbe_head E S D I ∧ (rbe_LetSite E ls r k S D I x f v b j ∧ (rbe_fit Z D f ∧ (v = sxd_op f ∧ (sx_head f = sym_bAddr ∧ ∃ z0 rbe_target W l ls Z (sx_arg1 f) z0)))))) ∧ (rbe_Basis W E l ls Z ∧ rbe_Live W E l ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E l ls Z h) a"
			(let* ((sel (snd 'anlr)) (tag (pth sel 'anrr))
					(site `(iand ,(fst sel) (iand ,(pth sel 'anrl) (iand ,(fst tag) ,(pth tag 'anrl)))))
					(layout '((anld (Lsyl rbe_staticTable (Lsyl anlr (anrd (anld anll)))))))
					(go (step 'rbe_decodeAddr 'rbe_cutAddr '(x1 a1 z f1 w R2 K2 p q y i1 b1 w1) layout 'empty_is_set)))
				`(Lsyl ,go (iand (iand anll (iand ,(fst 'anlr) ,site)) anr))))
	))
