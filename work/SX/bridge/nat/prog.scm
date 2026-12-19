# The Nat functions of sx-cc-base, without its types and list functions (the export has no size measure for them)
(define-library (SX bridge nat prog)
	(import (owl toplevel)
		(only (SX lisp sx) sx-program-deps sx-program-fns sx-fn-name)
		(only (SX cc base) sx-cc-base)
		(only (SX cc bk emit) sx-cc-bk-emit))
	(export sx-cc-base-nat sx-bk-lohi)
	(begin
		(define sx-cc-base-nat
			(list 'sx-program (sx-program-deps sx-cc-base) '()
				(filter (λ (f) (memq (sx-fn-name f) '(nat-pred nat-subb nat-lt nat-sub nat-half nat-pow2 nat-shr nat-shl nat-mod2k nat-lo8 nat-hi8)))
					(sx-program-fns sx-cc-base))
				'()))
		# the register halves of the backend over the Nat functions: the c-bk-lo demo
		(define sx-bk-lohi
			(list 'sx-program (cons sx-cc-base-nat (sx-program-deps sx-cc-base)) '()
				(filter (λ (f) (memq (sx-fn-name f) '(c-bk-hi c-bk-lo))) (sx-program-fns sx-cc-bk-emit))
				'()))))
