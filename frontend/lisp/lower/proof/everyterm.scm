# The codes of all terms, from the induction over terms
(define-library (frontend lisp lower proof everyterm)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (frontend sx baseline proof tac) pth named)
		(prefix (only (frontend lisp lower proof blocked) F) frontend/lisp/lower/proof/blocked:)
		(prefix (only (frontend lisp lower proof termruns) F) frontend/lisp/lower/proof/termruns:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/everyterm"))
		(import-unit F frontend/lisp/lower/proof/blocked:F)
		(import-unit F frontend/lisp/lower/proof/termruns:F)

		(define (typed x n s k) (str "((sx_isLTerm " x " /\\ sx_isNat " n ") /\\ ((sx_isList sxt_OTy " s " /\\ natv (list_len " s ") = natv " n ") /\\ sx_isNat " k "))"))
		(define (code x n s k) (str "lz_codeRuns U I T P Y C L " x " " n " " s " " k " (s_lz_term " x " " n " " s " " k " R D)"))
		(theorem F lzkTermCode ((U I T A O W P Y C L R D X N S K class)) (str "lz_around U I T A O W P Y C L R D /\\ " (typed "X" "N" "S" "K") " -> " (code "X" "N" "S" "K"))
			`(Lsyl lziDoesRun (iand (Lsyl lziAllTerms ,(pth 'anr 'anl 'anl))
				(iand anl (iand (iand ,(pth 'anr 'anl 'anr) ,(pth 'anr 'anr 'anl)) ,(pth 'anr 'anr 'anr))))))
		(theorem F lzkTermsI ((U I T P Y C L R D class) (bound x n s k set))
			(str "A. x A. n A. s A. k (" (typed "x" "n" "s" "k") " -> " (code "x" "n" "s" "k") ") -> lz_termsRun U I T P Y C L R D") 'Lid)
		(theorem F pub lz_termsRunOf ((U I T A O W P Y C L S D class)) "lz_around U I T A O W P Y C L S D -> lz_termsRun U I T P Y C L S D"
			(named '(Lsyl (!! lzkTermsI x n s k) (!! iald x (!! iald n (!! iald s (!! iald k (exp lzkTermCode))))))))
))
