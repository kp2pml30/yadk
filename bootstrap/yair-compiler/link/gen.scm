# The link of the YAIR compiler to its export: the program `yc_prog` of the text that sx-join-main makes of sx-yair-compiler and
# yc-main. The functions of its deps are in units of their own over base: front, program, lower and image; main has them
# all
(define-library (bootstrap yair-compiler link gen)
	(import (owl toplevel)
		(only (bootstrap sx lang sx) define-sx)
		(only (bootstrap sx export export) sx-export)
		(bootstrap yair-compiler main)
		(only (frontend sx link gen) sx-link))
	(export link-yair yair-main yair-link)
	(begin
		(define-sx link-yair (sx-yair-compiler)
			(define-fn (main (input (List Nat))) YcOut (yc-main input)))
		(define prefixes (list (cons sx-yair-compiler "")))
		# the export of its `main` alone; `top_main` is the SX compiler's
		(define yair-main (sx-export link-yair "yc_top_" prefixes))
		# a PIECE of (frontend sx link gen)
		(define (yair-link piece) (sx-link 'yc_prog link-yair "yc_top_" prefixes link-yair piece))))
