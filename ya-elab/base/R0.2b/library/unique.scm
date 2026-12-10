# Transpiled from R0.2b/library/unique.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b library unique)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b library omega) F) R0.2b/library/omega:))
	(export F)
	(begin
		(define F (unit "R0.2b/library/unique.mm1"))
		(import-unit F R0.2b/library/omega:F)
		(theorem F pub zEmptyUnique ((u v set)) #"zEmpty u -> zEmpty v -> u =s v"
			(fresh
				'(exp @ Lsyl ax_ext @ !! iald i @ ibid (Lsyl absurd @ Lsyl (!! eal i) anl)
					(Lsyl absurd @ Lsyl (!! eal i) anr))))
		(theorem F pub zSuccUnique ((a u v set)) #"zSucc a u -> zSucc a v -> u =s v"
			(fresh '(exp @ Lsyl ax_ext @ !! iald i @ bitr4d (Lsyl (!! eal i) anl) (Lsyl (!! eal i) anr))))))
