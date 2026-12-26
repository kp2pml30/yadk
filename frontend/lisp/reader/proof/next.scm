# The 3 ways of `next-octet`, before the octet at X of the text that ends at Z: behind the end, at it, where a LF is read, and the octet C with its class K. The row T is next
(define-library (frontend lisp reader proof next)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof common) field leads-goal ok-goal)
		(only (backend baseline proof ways) way)
		(prefix (only (frontend lisp reader proof smallway) F) frontend/lisp/reader/proof/smallway:)
		(prefix (only (backend baseline proof octetloads) F) backend/baseline/proof/octetloads:))
	(export F next-ways)
	(begin
		(define F (unit "frontend/lisp/reader/proof/next"))
		(import-unit F frontend/lisp/reader/proof/smallway:F)
		(import-unit F backend/baseline/proof/octetloads:F)

		# E is the entry I, below K, of the table NAME of the reader, where V is
		(define (entry e name i k v)
			`((below ,i ,k) (base ,e 8) (load ,e 0 ,v)
				(fact (add (at A ,(field (string-append "reader_" name))) (lin 0 (8 ,i))) (at ,e 0)
					,(string-append "cgr_sum (pAdd A blf_reader_" name ") (pAdd mz (pMul u8 " (symbol->string i) ")) " (symbol->string e)))))
		(define row `(,@(entry 'E "tokens" 'T 9 'W) (load A "reader_token" T) (apart A "reader_at" "reader_stop" E 0 8)))
		(define next-ways
			(list
				(list "lrw_nextEnd" "next-octet" '((in "lrw_ready" "reader") (word X) (word Z) (load A "reader_at" X) (load A "reader_stop" Z) (fact (ltu Z X) yes "paLT Z X"))
					'((at A 0)) '() '(still) '() (ok-goal "text-ends" '("A")))
				(list "lrw_nextLine" "next-octet"
					`((in "lrw_ready" "reader") (below X ,(expt 2 48)) (load A "reader_at" X) (load A "reader_stop" X) (fact (ltu X X) no "~ paLT X X") (fact (eq X X) yes) ,@row)
					'((at A 0)) '() '(span A "reader_at" "reader_stop") '((load A "reader_at" (lin 1 (1 X)))) (leads-goal '("A" "(Tb0 (Tb1 u2))" "mz")))
				(list "lrw_nextOctet" "next-octet"
					`((in "lrw_ready" "reader") (base X 1) (word Z) (load A "reader_at" (at X 0)) (load A "reader_stop" Z) (fact (ltu Z (at X 0)) no "~ paLT Z X") (fact (eq (at X 0) Z) no "~ X = Z")
						(octet X 0 C) (apart A "reader_at" "reader_stop" X 0 1) ,@(entry 'D "classes" 'C 256 'K) (apart A "reader_at" "reader_stop" D 0 8) ,@row)
					'((at A 0)) '() '(span A "reader_at" "reader_stop") '((load A "reader_at" (at X 1))) (leads-goal '("A" "C" "K")))))
		(define F (fold (λ (F w) (apply way (cons F w))) F next-ways))
))
