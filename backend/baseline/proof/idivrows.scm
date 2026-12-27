# The rows of `divide-signed`, by `add-signed` of signedrows.scm and the ways of idivwalks.scm
#
# (add-idiv F OP NAME) is the row of the op OP, NAME in the compiler
(define-library (backend baseline proof idivrows)
	(import (owl toplevel)
		(core file)
		(backend object proof tac)
		(only (bootstrap sx lib context) sym)
		(only (backend baseline proof common) saved)
		(only (backend baseline proof links) word-at)
		(only (backend baseline proof fetches) reg-parts reg-is as-parts)
		(only (backend baseline proof alus) narrow-contract)
		(only (backend baseline proof chained) chain-from chain-by chain-mov chain-end own-reg fixed-reg)
		(only (backend baseline proof chains) via-way via-emission via-call passing returned)
		(only (backend baseline proof bundles) bundled)
		(only (backend baseline proof itemfree) text-proofs)
		(only (backend baseline proof letrows) inner next-reg)
		(only (backend baseline proof letwords) with-item)
		(only (backend baseline proof opitems) op-words)
		(only (backend baseline proof signeds) signed-few)
		(only (backend baseline proof signedrows) add-signed of-item field-words lit reg-num)
		(only (backend baseline proof idivwalks) idiv-ways)
		(prefix (only (backend baseline proof opitems) F) backend/baseline/proof/opitems:)
		(prefix (only (backend baseline proof signedrows) F) backend/baseline/proof/signedrows:)
		(prefix (only (backend baseline proof idivwalks) F) backend/baseline/proof/idivwalks:))
	(export F add-idiv)
	(begin
		(define F (unit "backend/baseline/proof/idivrows"))
		(import-unit F backend/baseline/proof/opitems:F)
		(import-unit F backend/baseline/proof/signedrows:F)
		(import-unit F backend/baseline/proof/idivwalks:F)
		(define (strs xs) (foldr string-append "" xs))

		# --The text
		(define (num-text k) (if (= k 0) "sx_Z" (strs (list "(" (if (even? k) "sx_B0 " "sx_B1 ") (num-text (quotient k 2)) ")"))))
		(define raw (strs (list "(ab_raw " (foldr (λ (k r) (strs (list "(sx_Cons " (num-text k) " " r ")"))) "sx_Nil" '(#x48 #x99 #x48 #xF7 #xF9)) " X)")))
		(theorem F blr_idivIs ((U W D Y Z X class))
			(strs (list "bl_idiv U W D Y Z X = bl_sx U W (sx_B1 sx_Z) Z (bl_sx U W sx_Z Y (bl_rr " (num-text #x8B) " D " (num-text 2) " " raw "))")) 'mEqId)

		# --The rows
		(define fa '(Qa . "a"))
		(define fb '(Qb . "b"))
		(define fc '(Qc . "c"))
		(define fn '(Qn . "n"))
		(define kept (saved "signed" 1))
		(define (register st) (own-reg (next-reg st)))
		(define (divides rest?)
			(λ (in)
				(λ (to post)
					(let* ((held (chain-by (chain-from to) 3 (post 1) (chain-mov (register in) (fixed-reg 2))))
							(div (chain-by held 5 (post 2) (λ (to low) `(Lsyl blo_doIdiv (iand (iand ,to (La1i tru)) ,low))))))
						(chain-end (if rest? (chain-by div 3 (post 3) (chain-mov (fixed-reg 0) (fixed-reg 2))) div))))))
		(define (results in)
			(λ (to post) (chain-end (chain-by (chain-by (chain-from to) 3 (post 1) (chain-mov (fixed-reg 2) (register in))) 3 (post 2) (chain-mov (register in) (fixed-reg 0))))))
		(define (divide-words st) (append (reg-parts (next-reg st) 'U 'V) (cons (cons (list 'load 'A kept) (as-parts (next-reg st) (word-at st kept))) (op-words st #true '()))))
		(define (result-words st) (append (reg-parts (next-reg st) 'U 'V) (with-item st (text-proofs st 'Qn "n"))))
		(define (add-idiv F o op-name)
			(define ways (idiv-ways op-name))
			(define (way i) (list-ref ways i))
			(define (name s) (string->symbol (strs (list "sx_b" o s))))
			(add-signed F o "sink-divide-signed" op-name (list (name "") 'Nn 'Cb 'Cc) '(Cc) #true of-item `(ax_mp hZ2 (ax_mp hY (ax_mp hW ,(name "_set"))))
				(list (list "" ways (list signed-few signed-few narrow-contract) #false
					(λ (part)
						(define (operand i field k name next)
							(via-way (way i) (field-words field fn)
								(passing (list #false (lit k) #false #false) ((part 'signed) (part name) (reg-num k) (returned (way (+ i 1)) next)))))
						((part 'begun) ways
							(inner 'blr_idivIs
								(operand 1 fc 1 'c-of
									(operand 2 fb 0 'b-of
										(via-emission (way 3) divide-words (divides (equal? op-name "rems"))
											(bundled (via-emission (way 4) result-words results
												(bundled (passing (list #false (λ (st) (sym (reg-is (next-reg st)))) #false)
													(via-call narrow-contract
														(λ (st) (let ((w ((part 'less-of) st))) `(iand (iand ,(next-reg st) ,(fst w)) (Lsyl blr_widthUpTo (iand ,(snd w) ,((part 'width-of) st))))))
														(bundled (returned (way 5) (via-way (way 5) (field-words fa fn) ((part 'end) (way 6))))))))))))))))))))
))
