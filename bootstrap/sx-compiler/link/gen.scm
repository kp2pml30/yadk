# The link of the compiler to its export: the program `sxv_prog` of the text that sx-join-main makes of sx-top-verified and
# sxv-main. The functions of its deps are in units of their own over base: front, program, io, stack over io, lower and image;
# main has them all
(define-library (bootstrap sx-compiler link gen)
	(import (owl toplevel)
		(only (bootstrap sx lang sx) define-sx)
		(only (bootstrap sx export export) sx-export)
		(bootstrap sx-compiler src sx verified)
		(only (frontend sx baseline io) sx-baseline-io)
		(only (frontend sx link gen) sx-link))
	(export link-verified verified-main verified-link)
	(begin
		(define-sx link-verified (sx-top-verified)
			(define-fn (main (input (List Nat))) Result (sxv-main input)))
		(define prefixes (list (cons sx-top-verified "") (cons sx-baseline-io "k_")))
		# the export of its `main` alone
		(define verified-main (sx-export link-verified "top_" prefixes))
		# a PIECE of (frontend sx link gen)
		(define (verified-link piece) (sx-link 'sxv_prog link-verified "top_" prefixes link-verified piece))))
