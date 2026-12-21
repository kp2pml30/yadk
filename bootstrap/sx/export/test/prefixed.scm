# A program over the test programs, exported with the prefix c_ in a unit importing theirs
(define-library (bootstrap sx export test prefixed)
	(import (owl toplevel)
		(core file)
		(bootstrap sx lang sx)
		(only (bootstrap sx export export) sx-export)
		(bootstrap sx export test prog)
		(prefix (only (bootstrap sx export test own) F) bootstrap/sx/export/test/own:))
	(export F sx-export-prefixed)
	(begin
		(define-sx sx-export-prefixed (sx-export-test)
			(define-type Two (or ('pair Nat Nat)))
			# a group of 2 deps' instances: their heads' distinctness is named by the group
			(define-type Gr (or ('gr (Either Gr Nat) (Option Gr)) 'g0))
			(define-fn (fst (p Two)) Nat (match p (('pair a _) (half a))))
			(define-fn (sixteenth (x Nat)) Nat (twice quarter x)))
		(define F (unit "bootstrap/sx/export/test/prefixed"))
		(import-unit F bootstrap/sx/export/test/own:F)
		(generate F (sx-export sx-export-prefixed "c_"))))
