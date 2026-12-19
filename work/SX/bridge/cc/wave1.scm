# The bridges of SX wave 1: the generated SX compiler's non-recursive defs to the old defs
(define-library (SX bridge cc wave1)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (SX bridge cc layout) F) SX/bridge/cc/layout:)
		(prefix (only (SX bridge cc fe) F) SX/bridge/cc/fe:)
		(prefix (only (SX bridge tree) F) SX/bridge/tree:)
		(prefix (only (SX cc export bk image) F) SX/cc/export/bk/image:)
		(prefix (only (SX cc export fe walk) F) SX/cc/export/fe/walk:))
	(export F)
	(begin
		# with the export units no bridge imports yet
		(define F (unit "SX/bridge/cc/wave1"))
		(import-unit F SX/bridge/cc/layout:F)
		(import-unit F SX/bridge/cc/fe:F)
		(import-unit F SX/bridge/tree:F)
		(import-unit F SX/cc/export/bk/image:F)
		(import-unit F SX/cc/export/fe/walk:F)))
