# Transpiled from R0.2c/transport/class.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2c transport class)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b machine bridge) F) R0.2b/machine/bridge:))
	(export F)
	(begin
		(define F (unit "R0.2c/transport/class.mm1"))
		(import-unit F R0.2b/machine/bridge:F)
		(theorem F Teqcom ((A B class)) #"A = B -> B = A"
			(fresh '(!! iald i @ bicomd @ !! eal i)))
		(theorem F Teqtr ((A B C class)) #"A = B -> B = C -> A = C"
			'(exp (mEqTrd anl anr)))
		(theorem F Teqtr2 ((A B C class)) #"A = B -> B = C -> C = A"
			'(syl6 Teqcom Teqtr))
		(theorem F Teqtr3 ((A B C class)) #"B = A -> B = C -> A = C"
			'(Lsyl Teqtr Teqcom))
		(theorem F Teqtr4 ((A B C class)) #"A = B -> C = B -> A = C"
			'(syl5 Teqcom Teqtr))
		(theorem F Teqeq1 ((A B C class)) #"A = B -> (A = C <-> B = C)"
			'(ibid Teqtr3 Teqtr))
		(theorem F Teqeq2 ((A B C class)) #"B = C -> (A = B <-> A = C)"
			'(ibid (Lcom12 Teqtr) (Lcom12 Teqtr4)))
		(theorem F Teqeq1d ((G wff) (A B C class) (h #"G -> A = B")) #"G -> (A = C <-> B = C)"
			'(Lsyl Teqeq1 h))
		(theorem F Teqeqd ((G wff) (A B C D class) (h #"G -> A = B") (k #"G -> C = D"))
			#"G -> (A = C <-> B = D)"
			'(bitrd (Lsyl Teqeq1 h) (Lsyl Teqeq2 k)))
		(theorem F Tsuceq ((A B class)) #"A = B -> ms A = ms B"
			'(mSuccEqd Lid))
		(theorem F Tsuceqd ((G wff) (A B class) (h #"G -> A = B")) #"G -> ms A = ms B"
			'(Lsyl Tsuceq h))
		(theorem F Hsuceqd ((Q G wff) (A B class) (h #"Q -> G -> A = B")) #"Q -> G -> ms A = ms B"
			'(exp @ Lsyl Tsuceq (imp h)))
		(theorem F Hsyl5eq ((Q G wff) (A B C class) (h #"Q -> A = B") (k #"Q -> G -> B = C"))
			#"Q -> G -> A = C"
			'(exp @ mEqTrd (anwl h) (imp k)))
		(theorem F Hsyl6eqr ((Q G wff) (A B C class) (h #"Q -> C = B") (k #"Q -> G -> A = B"))
			#"Q -> G -> A = C"
			'(exp @ sylc Teqtr4 (imp k) (anwl h)))
		(theorem F Heqtr4g
			((Q G wff) (A B C D class) (h #"Q -> C = A") (k #"Q -> D = B") (l #"Q -> G -> A = B"))
			#"Q -> G -> C = D"
			'(Hsyl5eq h @ Hsyl6eqr k l))))
