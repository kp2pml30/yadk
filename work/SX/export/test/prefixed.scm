# A program over the test programs, exported with the prefix c_ in a unit importing theirs
(define-library (SX export test prefixed)
	(import (owl toplevel)
		(core file)
		(SX lisp sx)
		(only (SX export export) sx-export)
		(SX export test prog)
		(prefix (only (SX export test own) F) SX/export/test/own:))
	(export F sx-export-prefixed)
	(begin
		(define-sx sx-export-prefixed (sx-export-test)
			(define-type Two (or ('pair Nat Nat)))
			# a group of 2 deps' instances: their heads' distinctness is named by the group
			(define-type Gr (or ('gr (Either Gr Nat) (Option Gr)) 'g0))
			(define-fn (fst (p Two)) Nat (match p (('pair a _) (half a))))
			(define-fn (sixteenth (x Nat)) Nat (twice quarter x)))
		(define F (unit "SX/export/test/prefixed"))
		(import-unit F SX/export/test/own:F)
		(generate F (sx-export sx-export-prefixed "c_"))))
