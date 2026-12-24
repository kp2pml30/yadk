# The theorems of ./text, by octet
(define-library (bootstrap sx-compiler fast names)
	(import (owl toplevel))
	(export sxf-octets)
	(begin
		(define sxf-octets (map (λ (n) (string->symbol (string-append "sxf_oct" (number->string n 10)))) (iota 0 1 256)))))
