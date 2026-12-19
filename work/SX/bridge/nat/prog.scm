# The Nat functions of sx-cc-base, without its types and list functions (the export has no size measure for them)
(define-library (SX bridge nat prog)
	(import (owl toplevel)
		(only (SX lisp sx) sx-program-deps sx-program-fns sx-fn-name)
		(only (SX cc base) sx-cc-base))
	(export sx-cc-base-nat)
	(begin
		(define sx-cc-base-nat
			(list 'sx-program (sx-program-deps sx-cc-base) '()
				(filter (λ (f) (memq (sx-fn-name f) '(nat-pred nat-subb nat-lt nat-sub nat-half nat-pow2 nat-shr nat-shl nat-mod2k nat-lo8 nat-hi8)))
					(sx-program-fns sx-cc-base))
				'()))))
