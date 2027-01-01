(define-library (backend baseline proof raw-elf-quietrows)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model yair raw bodies) stated)
		(prefix (only (backend baseline proof raw-elf-rowshape) F) backend/baseline/proof/raw-elf-rowshape:)
		(prefix (only (backend baseline proof raw-elf-rowquiet) F) backend/baseline/proof/raw-elf-rowquiet:)
		(prefix (only (backend baseline proof raw-elf-total) F) backend/baseline/proof/raw-elf-total:)
		(prefix (only (backend baseline proof raw-elf-alu) F) backend/baseline/proof/raw-elf-alu:)
		(prefix (only (backend baseline proof raw-elf-partial) F) backend/baseline/proof/raw-elf-partial:)
		(prefix (only (backend baseline proof raw-elf-partialsafe) F) backend/baseline/proof/raw-elf-partialsafe:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-quietrows"))
		(import-unit F backend/baseline/proof/raw-elf-rowshape:F)
		(import-unit F backend/baseline/proof/raw-elf-rowquiet:F)
		(import-unit F backend/baseline/proof/raw-elf-total:F)
		(import-unit F backend/baseline/proof/raw-elf-alu:F)
		(import-unit F backend/baseline/proof/raw-elf-partial:F)
		(import-unit F backend/baseline/proof/raw-elf-partialsafe:F)

		# The decoder retains all SX arguments. The cut fixes the raw effect.
		(define (row F name arity cut guards child)
			(define (sym prefix) (string->symbol (string-append prefix name)))
			(define decode (string->symbol (string-append "rbe_rowDecode" (number->string arity))))
			(define go
				`(!! ,cut x1 v1 h1 R2 K2 p q y
					(anld (anld anlr)) (anrd (anld anlr)) (anld (anrd anlr)) (anrd (anrd anlr))
					anrl (anld (anld anrr)) (anrd (anld anrr)) (anrd anrr) ,@guards
					(Lsyl (!! ,child u c t n b m h j R2 K2) (iand (iand (anwll anll) anlr) anr))))
			(stated F 'pub (sym "rbe_stepBOp") '((W E set) (bound l ls Z r s g d c t n k m h S D I a R K x f v b j set))
				(string-append #"(r ⊆ rbe_Good W E l ls Z ∧ (rbe_head E S D I ∧ (rbe_LetSite E ls r k S D I x f v b j ∧ (rbe_fit Z D f ∧ (v = sxd_op f ∧ sx_head f = sym_b" name
					#"))))) ∧ (rbe_Basis W E l ls Z ∧ rbe_Live W E l ls Z s g d c t n k m h S D I a R K) → abp_simSure (elf_regStep (x_len E)) (rbe_Cut W E l ls Z h) a")
				(list `(!! rbe_rowSource l ls Z r s g d c t n k m h S D I a R K x v b j e u (,decode ,(sym "rbe_rowTag")) ,go))))

		# Use the source Raw and the flagged edge, not a post Raw.
		(define partial-guard
			'((Lsyl rbe_partialSafe (iand (anwl (anrd (anld anll))) (iand anrl (anrd anrr))))))

		(define F (fold (λ (F args) (apply row (cons F args))) F
			`(("Eq" 2 rbe_cutEq () rbe_rowChild)
				("Add" 3 rbe_cutAdd () rbe_rowChild)
				("Remu" 2 rbe_cutRemu ,partial-guard rbe_rowChild)
				("Ltu" 2 rbe_cutLtu () rbe_rowChild)
				("And" 2 rbe_cutAnd () rbe_rowChild)
				("Or" 2 rbe_cutOr () rbe_rowChild)
				("Xor" 2 rbe_cutXor () rbe_rowChild)
				("Lshr" 2 rbe_cutLshr () rbe_rowChild)
				("Zext" 2 rbe_cutZext () rbe_rowChild)
				("Sext" 2 rbe_cutSext () rbe_rowChild)
				("Trunc" 2 rbe_cutTrunc () rbe_rowChild)
				("Sub" 3 rbe_cutSub () rbe_rowChild)
				("Mul" 3 rbe_cutMul () rbe_rowChild)
				("Lts" 3 rbe_cutLts () rbe_rowChild)
				("Shl" 3 rbe_cutShl () rbe_rowChild)
				("Ashr" 3 rbe_cutAshr () rbe_rowChild)
				("ShlBy" 3 rbe_cutShlBy () rbe_rowChild)
				("LshrBy" 3 rbe_cutLshrBy () rbe_rowChild)
				("AshrBy" 3 rbe_cutAshrBy () rbe_rowChild)
				("Divs" 3 rbe_cutDivs ,partial-guard rbe_rowChild)
				("Rems" 3 rbe_cutRems ,partial-guard rbe_rowChild))))
	))
