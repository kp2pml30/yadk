# Transpiled once from R0.2b/pairs/pairfun.mm1 at 4f711e0a82fc; this is the source
(define-library (logic nat pairfun)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic nat injective) F) logic/nat/injective:))
	(export F)
	(begin
		(define F (unit "logic/nat/pairfun"))
		(import-unit F logic/nat/injective:F)
		(theorem F upUnique ((a b u v set)) #"upair a b u -> upair a b v -> u =s v"
			'(exp @ Lsyl ax_ext @ !! iald i @ bitr4d (Lsyl (!! eal i) anl) (Lsyl (!! eal i) anr)))
		(theorem F upInL ((a b c u set)) #"a =s b -> (upair a c u <-> upair b c u)"
			'(!! aleqd i @ bieq2d @ oreq1d eqeq2))
		(theorem F upInR ((a b c u set)) #"a =s b -> (upair c a u <-> upair c b u)"
			'(!! aleqd i @ bieq2d @ oreq2d eqeq2))
		(theorem F partsUnique ((a b s t u v p q set)) #"parts a b s t p -> parts a b u v q -> p =s q"
			'(exp @ sylc upUnique (Lsyl anr anl)
				(mpbird
					(bitrd (Lsyl upInL (sylc upUnique (Lsyl anll anl) (Lsyl anll anr)))
						(Lsyl upInR (sylc upUnique (Lsyl anlr anl) (Lsyl anlr anr)))) (Lsyl anr anr))))
		(theorem F pub opUnique ((a b p q set)) #"zOp a b p -> zOp a b q -> p =s q"
			'(!! eex s @ !! eex t @ Lcom12 @ !! eex u @ !! eex v @ Lcom12 partsUnique))))
