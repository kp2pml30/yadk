# The octets of a text to the list of its datums, 1 pass. A comment is `#` with a space or the end of its line behind it, up to
# that end; a name begins with a letter or `_`; a numeral is decimal or `#x` and hexadecimal. The rest of ya-lisp's syntax is
# refused: strings, characters, `#t`, block comments, `,@`, `|names|`, dots, signs, octets outside of ASCII but in comments

(define-library (frontend sx text read)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (frontend sx text datum))
	(export sx-text-read rd-text)
	(begin
		(define-sx sx-text-read (sx-datum)
			# of an octet. `cMark` has the name that a quotation mark stands for, `cInner` is for what a name has, but not as its first
			(define-type Class (or 'cSpace 'cLine 'cHash 'cOpen 'cClose ('cMark Nat) 'cLetter 'cDigit 'cInner 'cBad))
			# what is open at an octet: nothing, a comment, a `#`, a `#x`, a name, a numeral with its base
			(define-type Token (or 'tNone 'tNote 'tHash 'tHex ('tName Nat) ('tNumber Nat Nat)))
			# the lists that are open, the innermost one first, each with what is before it in the list around it, the last one
			# first; a mark waits for its datum
			(define-type Open (or 'oTop ('oList Datum Open) ('oMark Nat Open)))
			# the datums of the innermost list, the last one first
			(define-type ReadState (or 'rBad ('rAt Token Datum Open)))

			(define-fn (rd-among (c Nat) (l (List Nat))) Bool
				(match l ('Nil 'False) (('Cons x r) (if (nat-eq c x) 'True (rd-among c r)))))
			(define-fn (rd-within (c Nat) (from Nat) (to Nat)) Bool (bool-and (nat-le from c) (nat-le c to)))
			(define-fn (rd-letter? (c Nat)) Bool (if (rd-within c 97 122) 'True (if (rd-within c 65 90) 'True (nat-eq c 95))))
			(define-fn (rd-class (c Nat)) Class
				(if (rd-letter? c) 'cLetter
					(if (rd-among c '(Cons 9 (Cons 32 Nil))) 'cSpace
						(if (nat-eq c 40) 'cOpen
							(if (nat-eq c 41) 'cClose
								(if (rd-within c 48 57) 'cDigit
									(if (rd-among c '(Cons 10 (Cons 13 Nil))) 'cLine
										# * + - > ?
										(if (rd-among c '(Cons 42 (Cons 43 (Cons 45 (Cons 62 (Cons 63 Nil)))))) 'cInner
											(if (nat-eq c 35) 'cHash
												# ' is quote, , is unquote, ` is quasiquote
												(if (nat-eq c 39) '(cMark #x71756f7465)
													(if (nat-eq c 44) '(cMark #x756e71756f7465)
														(if (nat-eq c 96) '(cMark #x717561736971756f7465) 'cBad))))))))))))
			# of a digit or a letter, 16 or more for those after f
			(define-fn (rd-value (c Nat)) Nat (if (nat-lt c 65) (nat-sub c 48) (if (nat-lt c 97) (nat-sub c 55) (nat-sub c 87))))
			(define-fn (rd-more (base Nat) (n Nat) (digit Nat)) Nat (nat-add digit (nat-mul base n)))

			(define-fn (rd-rev (d Datum) (acc Datum)) Datum (match d (('dPair x r) (rd-rev r `(dPair ,x ,acc))) (_ acc)))
			# the datum D is complete
			(define-fn (rd-give (d Datum) (ds Datum) (k Open)) ReadState
				(match k
					(('oMark w r) (rd-give `(dPair (dName ,w) (dPair ,d dNil)) ds r))
					(_ `(rAt tNone (dPair ,d ,ds) ,k))))
			# the octet c of class Q, with nothing open
			(define-fn (rd-start (c Nat) (q Class) (ds Datum) (k Open)) ReadState
				(match q
					((or 'cSpace 'cLine) `(rAt tNone ,ds ,k))
					('cHash `(rAt tHash ,ds ,k))
					('cOpen `(rAt tNone dNil (oList ,ds ,k)))
					('cClose (match k (('oList es r) (rd-give (rd-rev ds 'dNil) es r)) (_ 'rBad)))
					(('cMark w) `(rAt tNone ,ds (oMark ,w ,k)))
					('cLetter `(rAt (tName ,c) ,ds ,k))
					('cDigit `(rAt (tNumber 10 ,(rd-value c)) ,ds ,k))
					((or 'cInner 'cBad) 'rBad)))
			# the same behind the name or numeral D
			(define-fn (rd-after (d Datum) (c Nat) (q Class) (ds Datum) (k Open)) ReadState
				(match (rd-give d ds k) (('rAt _ es r) (rd-start c q es r)) ('rBad 'rBad)))
			(define-fn (rd-digit (base Nat) (n Nat) (c Nat) (ds Datum) (k Open)) ReadState
				(let ((v (rd-value c))) (if (nat-lt v base) `(rAt (tNumber ,base ,(rd-more base n v)) ,ds ,k) 'rBad)))
			(define-fn (rd-step (c Nat) (q Class) (t Token) (ds Datum) (k Open)) ReadState
				(match t
					('tNone (rd-start c q ds k))
					('tNote (match q ('cLine `(rAt tNone ,ds ,k)) (_ `(rAt tNote ,ds ,k))))
					('tHash
						(match q
							('cLine `(rAt tNone ,ds ,k))
							(_ (if (nat-eq c 32) `(rAt tNote ,ds ,k) (if (nat-eq c 120) `(rAt tHex ,ds ,k) 'rBad)))))
					('tHex (match q ((or 'cLetter 'cDigit) (rd-digit 16 0 c ds k)) (_ 'rBad)))
					(('tName n)
						(match q
							((or 'cLetter 'cDigit 'cInner) `(rAt (tName ,(rd-more 256 n c)) ,ds ,k))
							(_ (rd-after `(dName ,n) c q ds k))))
					(('tNumber base n)
						(match q
							((or 'cLetter 'cDigit) (rd-digit base n c ds k))
							('cInner 'rBad)
							(_ (rd-after `(dNumber ,n) c q ds k))))))
			(define-fn (rd-all (text (List Nat)) (s ReadState)) ReadState
				(match text
					('Nil s)
					(('Cons c r) (match s (('rAt t ds k) (rd-all r (rd-step c (rd-class c) t ds k))) ('rBad 'rBad)))))
			# the text is read as if a line ended behind it
			(define-fn (rd-text (text (List Nat))) (Option Datum)
				(match (rd-all text '(rAt tNone dNil oTop))
					(('rAt t ds k) (match (rd-step 10 'cLine t ds k) (('rAt 'tNone es 'oTop) `(Some ,(rd-rev es 'dNil))) (_ 'None)))
					('rBad 'None))))))
