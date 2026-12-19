# The bridges of SX wave 2: the slot tables and frame slots of the generated SX backend to the old defs, with the
# old-side node lemmas (`node`, through `slots`)
(define-library (SX bridge cc wave2)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX bridge cc codes) F) SX/bridge/cc/codes:)
		(prefix (only (SX bridge cc slotof) F) SX/bridge/cc/slotof:))
	(export F)
	(begin
		(define F (unit "SX/bridge/cc/wave2"))
		(import-unit F SX/bridge/cc/codes:F)
		(import-unit F SX/bridge/cc/slotof:F)))
