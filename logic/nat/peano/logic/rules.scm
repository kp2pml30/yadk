# Transpiled once from R0.2c/logic/rules.mm1 at 4f711e0a82fc; this is the source
(define-library (logic nat peano logic rules)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic nat peano logic nf) F) logic/nat/peano/logic/nf:))
	(export F)
	(begin
		(define F (unit "logic/nat/peano/logic/rules"))
		(import-unit F logic/nat/peano/logic/nf:F)
		(theorem F pub pa1 ((a b wff)) #"a -> b -> a"
			'ax_1)
		(theorem F pub pa2 ((a b c wff)) #"(a -> b -> c) -> (a -> b) -> a -> c"
			'ax_2)
		(theorem F pub pa3 ((a b wff)) #"(~a -> ~b) -> b -> a"
			'ax_3)
		(theorem F pub paMP ((a b wff) (h #"a -> b") (k #"a")) #"b"
			'(ax_mp k h))
		(theorem F pub paTru () #"T."
			'tru)
		(theorem F pub paGen ((bound x set) (p (wff x)) (h #"p")) #"pAll x p"
			'(!! ax_gen x @ La1i h))
		(theorem F pub paGenGuard ((bound x set) (p (wff x)) (h #"finiteNat x -> p")) #"pAll x p"
			'(!! ax_gen x h))
		(theorem F pub pa4 ((bound x set) (p q (wff x))) #"pAll x (p -> q) -> pAll x p -> pAll x q"
			'(!! al2imi x ax_2))
		(theorem F pub pa5 ((bound x set) (p wff)) #"p -> pAll x p"
			'(!! iald x ax_1))
		(theorem F pub pa10 ((bound x set) (p (wff x))) #"~pAll x p -> pAll x (~pAll x p)"
			'(Lsyl (!! alimi x ax_1) ax_10))
		(theorem F pub pa11 ((bound x y set) (p (wff x y))) #"pAll x (pAll y p) -> pAll y (pAll x p)"
			'(Lsyl (!! alimi y @ Lsyl (!! pullGuard x) @ !! alimi x @ bi1i com12b)
				(Lsyl (!! alcom x y) (!! alimi x @ !! pushGuard y))))))
