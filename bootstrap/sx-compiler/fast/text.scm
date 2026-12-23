# The octets as facts of the SX evaluator: sxf_octN, the numeral N below 256 is of abs_byte
(define-library (bootstrap sx-compiler fast text)
	(import (owl toplevel)
		(core file)
		(only (backend amd64-bootstrap proof sx lits) lit lt)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(only (bootstrap sx-compiler fast names) sxf-octets)
		(prefix (only (backend amd64-bootstrap proof sx oct) F) backend/amd64-bootstrap/proof/sx/oct:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/fast/text"))
		(import-unit F backend/amd64-bootstrap/proof/sx/oct:F)
		(generate F
			(λ (env mutation)
				(zip
					(λ (name n)
						(list 'local (list 'theorem name '() '() (list 'wcel (lit n) '(abs_byte)))
							`(ax_mp (mpbir (ax_mp tru (Lsyl word_ltCongL ,(sxb-natv n))) ,(lt n 256)) (ax_mp ,(sxb-isnat n) abs_byteI))))
					sxf-octets (iota 0 1 256))))))
