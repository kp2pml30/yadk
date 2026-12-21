# The octets of each instruction form, symbolic in its fields: per case of its tests, `ab_enc` of the form before R. A name
# below 16 is the displacement 8 (x + 16), below 32 8 (x - 16), else 4 octets; a constant below 128 is 1 octet, else 4
(define-library (backend amd64-bootstrap proof sx enc)
	(import (owl toplevel)
		(core file)
		(only (backend amd64-bootstrap proof sx sym) abs-sym abs-unfolds abs-unfold-name abs-mm0)
		(prefix (only (bootstrap sx eval lemmas) F) bootstrap/sx/eval/lemmas:)
		(prefix (only (backend amd64-bootstrap proof export ins) F) backend/amd64-bootstrap/proof/export/ins:))
	(export F)
	(begin
		(define F (unit "backend/amd64-bootstrap/proof/sx/enc"))
		(import-unit F bootstrap/sx/eval/lemmas:F)
		(import-unit F backend/amd64-bootstrap/proof/export/ins:F)
		(define (num n) (if (= n 0) '(sx_Z) (list (if (even? n) 'sx_B0 'sx_B1) (num (quotient n 2)))))
		# the definitions the evaluator opens only at constructors, as rules; nat_lt kept a call, which the cases decide
		(define unfolds '(ab_cell ab_disp ab_quad ab_quad_put))
		(generate F (λ (env mutation) (abs-unfolds env (cons 'nat_lt unfolds))))
		(define options
			(list
				(cons 'intros '(sx_Z_set sx_B0_set sx_B1_set sx_isNat_Z sx_isNat_B0 sx_isNat_B1 sx_isNat_el ws_prSet))
				(cons 'rules (append '(ws_fstPr ws_sndPr) (map abs-unfold-name unfolds)))
				(cons 'equations (list (abs-unfold-name 'nat_lt)))
				(cons 'congs '(sx_indCong))
				'(ctors ws_pr)))
		(define (lt h x n b) (list h (list 'nat_lt x (num n)) (if b '(sx_True) '(sx_False))))
		# the cases of a cell X: below 16, below 32, above
		(define (cells x) (list (list "Lo" (lt 'c1 x 32 #t) (lt 'c2 x 16 #t)) (list "Hi" (lt 'c1 x 32 #t) (lt 'c2 x 16 #f)) (list "Far" (lt 'c1 x 32 #f))))
		(define (disps c) (list (list "Near" (lt 'd1 c 128 #t)) (list "Far" (lt 'd1 c 128 #f))))
		(define (name . ps) (string->symbol (fold (λ (s p) (string-append s p)) "abs_enc" ps)))
		(define goals
			(append
				(map (λ (k) (list (name "Cell" (car k)) '(O M X L R) (cdr k) '(ab_enc (sx_iCell O M X) L R))) (cells 'X))
				(map (λ (k) (list (name "Cell2" (car k)) '(P O M X L R) (cdr k) '(ab_enc (sx_iCell2 P O M X) L R))) (cells 'X))
				(map (λ (k) (list (name "At" (car k)) '(O M C L R) (cdr k) '(ab_enc (sx_iAt O M C) L R))) (disps 'C))
				(foldr append '()
					(map (λ (d) (map (λ (k) (list (name "Imm" (car d) (car k)) '(M X C L R) (append (cdr d) (cdr k)) '(ab_enc (sx_iImm M X C) L R))) (cells 'X)))
						(disps 'C)))
				(map (λ (k) (list (name "Push" (car k)) '(C L R) (cdr k) '(ab_enc (sx_iPush C) L R))) (disps 'C))
				(list
					(list (name "PushLab") '(B L R) '() '(ab_enc (sx_iPushLab B) L R))
					(list (name "Mov") '(C L R) '() '(ab_enc (sx_iMov C) L R))
					(list (name "Jcc") '(O N L R) '() '(ab_enc (sx_iJcc O N) L R))
					(list (name "Raw") '(B L R) '() '(ab_enc (sx_iRaw B) L R)))))
		(define print? #f)
		(generate F
			(λ (env mutation)
				(let ((ds (abs-sym env 'abse options goals))) (if print? (error (abs-mm0 ds)) ds))))))
