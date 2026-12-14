# Transpiled once from R3.1.3/stage/R3.1.2/fg/run2.mm1 at 53d8059; this is the source
(define-library (R3.1.3 stage R3.1.2 fg run2)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fg defs) F) R3.1.3/fg/defs:)
		(prefix (only (R3.1.3 stage R3.1.2 fg run2a) F) R3.1.3/stage/R3.1.2/fg/run2a:)
		(prefix (only (R3.1.3 stage R3.1.2 fg run2d) F) R3.1.3/stage/R3.1.2/fg/run2d:))
	(export F)
	(begin
		(define F (unit "R3.1.3/stage/R3.1.2/fg/run2"))
		(import-unit F R3.1.3/fg/defs:F)
		# blocks of `fe_prog M`, templates per first instruction and block runs; the stub's `fg_blkSub` and
		# `fg_blk{Entry,Zf,Cp,Ret}` are false without a code-shape hypothesis: proved as `fgr_blkSub`, `fgr_blk{Entry,Zf,Cp,Ret}`
		(import-unit F R3.1.3/stage/R3.1.2/fg/run2a:F)
		(import-unit F R3.1.3/stage/R3.1.2/fg/run2d:F)))
