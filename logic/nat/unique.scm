# Transpiled once from R0.2b/library/unique.mm1 at 4f711e0a82fc; this is the source
(define-library (logic nat unique)
	(import (owl toplevel)
		(core file)
		(prefix (only (logic nat omega) F) logic/nat/omega:))
	(export F)
	(begin
		(define F (unit "logic/nat/unique"))
		(import-unit F logic/nat/omega:F)
		(theorem F pub zEmptyUnique ((u v set)) #"zEmpty u -> zEmpty v -> u =s v"
			'(exp @ Lsyl ax_ext @ !! iald i @ ibid (Lsyl absurd @ Lsyl (!! eal i) anl)
				(Lsyl absurd @ Lsyl (!! eal i) anr)))
		(theorem F pub zSuccUnique ((a u v set)) #"zSucc a u -> zSucc a v -> u =s v"
			'(exp @ Lsyl ax_ext @ !! iald i @ bitr4d (Lsyl (!! eal i) anl) (Lsyl (!! eal i) anr)))))
