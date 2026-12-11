# Transpiled once from R2.3.2-hello/source/fixtureTraces.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello source fixtureTraces)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello stage R2.4.1 sys event) F) R2.3.2-hello/stage/R2.4.1/sys/event:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/source/fixtureTraces"))
		(import-unit F R2.3.2-hello/stage/R2.4.1/sys/event:F)
		(def F fix_oneTrace ((tr set) (B R D class) (dummy e t set)) wff
			#"E. e E. t (sys_writeEvent c1 B R D e /\ zOp e t tr /\ zEmpty t)")
		(def F fix_twoTrace ((tr set) (B R D C S F class) (dummy e t set)) wff
			#"E. e E. t (sys_writeEvent c1 B R D e /\ zOp e t tr /\ fix_oneTrace t C S F)")))
