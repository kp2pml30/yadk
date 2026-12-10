# Transpiled from R2.5.1/source/fixtureTraces.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 source fixtureTraces)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.4.1 sys event) F) R2.4.1/sys/event:))
	(export F)
	(begin
		(define F (unit "R2.5.1/source/fixtureTraces.mm1"))
		(import-unit F R2.4.1/sys/event:F)
		(def F fix_oneTrace ((tr set) (B R D class) (dummy e t set)) wff
			#"E. e E. t (sys_writeEvent c1 B R D e /\ zOp e t tr /\ zEmpty t)")
		(def F fix_twoTrace ((tr set) (B R D C S F class) (dummy e t set)) wff
			#"E. e E. t (sys_writeEvent c1 B R D e /\ zOp e t tr /\ fix_oneTrace t C S F)")))
