# What the text of a program is made of, before it is a program: read.scm makes it of octets, program.scm takes it

(define-library (frontend sx text datum)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base))
	(export sx-datum)
	(begin
		(define-sx sx-datum (sx-cc-base)
			# A name is the number whose digits in base 256 are its octets, the first one highest: `let` is #x6c6574. A list is
			# made of pairs and ends in `dNil`
			(define-type Datum (or ('dName Nat) ('dNumber Nat) 'dNil ('dPair Datum Datum))))))
