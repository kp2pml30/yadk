# The Nat functions of sx-cc-base: the compiler's base export itself, so the bridge and the compiler share 1 nat_pred
(define-library (SX bridge nat base)
	(import (owl toplevel)
		(core file)
		(prefix (only (SX cc full base) F) SX/cc/full/base:))
	(export F)
	(begin
		(define F (unit "SX/bridge/nat/base"))
		(import-unit F SX/cc/full/base:F)))
