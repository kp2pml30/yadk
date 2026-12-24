# The octets of a text to the list of its datums, 1 pass, as `../source/read.mm0` says. Refused, though they are ya-lisp: \ in strings,
# raw strings, characters, symbols in bars, `#x1F`, block comments, all marks but ', dots in words, octets outside of ASCII

(define-library (frontend lisp push read)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (frontend lisp push datum))
	(export lisp-read lps-read)
	(begin
		(define-sx lisp-read (lisp-datum)
			# of an octet. `lhInner` is for what a word has beside digits and signs
			(define-type LClass (or 'lhSpace 'lhLine 'lhHash 'lhOpen 'lhClose 'lhQuote 'lhDot 'lhDouble 'lhDigit 'lhSign 'lhInner 'lhBad))
			# what is being read: nothing, a comment, a `#`, a dot, a word behind #, a sign, a number behind the sign or none, a word or a
			# string. Words and strings have the last octet first
			(define-type LToken
				(or 'lkNone 'lkNote 'lkHash 'lkDot ('lkConst (List Nat)) ('lkSign Nat) ('lkNumber Bool Nat) ('lkWord (List Nat)) ('lkText (List Nat))))
			# the lists and `#u8(` that are open, the innermost one first, each with what is before it in the list around it, the last one
			# first; a list with a dot that waits for its datum, and one with the datum; a mark waits for its datum
			(define-type LOpen
				(or 'lnTop ('lnList LDatum LOpen) ('lnOctets LDatum LOpen) ('lnTail LDatum LOpen) ('lnShut LDatum LDatum LOpen) ('lnMark LOpen)))
			(define-type LState (or 'lrBad ('lrAt LToken LDatum LOpen)))

			(define-fn (lps-within (c Nat) (from Nat) (to Nat)) Bool (bool-and (nat-le from c) (nat-le c to)))
			(define-fn (lps-among (c Nat) (l (List Nat))) Bool
				(match l ('Nil 'False) (('Cons x r) (if (nat-eq c x) 'True (lps-among c r)))))
			(define-fn (lps-inner? (c Nat)) Bool
				(if (lps-within c 97 122) 'True
					# < = > ? @ and capitals; ^ _; $ % &
					(if (lps-within c 60 90) 'True
						(if (lps-within c 94 95) 'True
							# ! * / : ~
							(if (lps-within c 36 38) 'True (lps-among c '(Cons 33 (Cons 42 (Cons 47 (Cons 58 (Cons 126 Nil)))))))))))
			(define-fn (lps-class (c Nat)) LClass
				(if (lps-inner? c) 'lhInner
					(if (lps-among c '(Cons 10 (Cons 13 Nil))) 'lhLine
						(if (lps-among c '(Cons 9 (Cons 11 (Cons 12 (Cons 32 Nil))))) 'lhSpace
							(if (nat-eq c 40) 'lhOpen
								(if (nat-eq c 41) 'lhClose
									(if (lps-within c 48 57) 'lhDigit
										(if (lps-among c '(Cons 43 (Cons 45 Nil))) 'lhSign
											(if (nat-eq c 35) 'lhHash
												(if (nat-eq c 39) 'lhQuote (if (nat-eq c 46) 'lhDot (if (nat-eq c 34) 'lhDouble 'lhBad))))))))))))

			(define-fn (lps-turn (d LDatum) (acc LDatum)) LDatum (match d (('ldPair x r) (lps-turn r `(ldPair ,x ,acc))) (_ acc)))
			(define-fn (lps-reverse (l (List Nat)) (acc (List Nat))) (List Nat)
				(match l ('Nil acc) (('Cons x r) (lps-reverse r `(Cons ,x ,acc)))))
			# the datum D is complete; `quote` is #x71 #x75 #x6f #x74 #x65
			(define-fn (lps-give (d LDatum) (ds LDatum) (k LOpen)) LState
				(match k
					(('lnMark r)
						(lps-give `(ldPair (ldSym (Cons 113 (Cons 117 (Cons 111 (Cons 116 (Cons 101 Nil)))))) (ldPair ,d ldNil)) ds r))
					(('lnTail es r) `(lrAt lkNone ,ds (lnShut ,d ,es ,r)))
					(('lnShut _ _ _) 'lrBad)
					(_ `(lrAt lkNone (ldPair ,d ,ds) ,k))))
			(define-fn (lps-number (minus Bool) (n Nat)) LDatum
				(match minus ('False `(ldInt ,n)) ('True (match n ('Z '(ldInt 0)) (_ `(ldNeg ,(nat-pred n)))))))
			(define-fn (lps-more (n Nat) (c Nat)) Nat (nat-add (nat-sub c 48) (nat-mul 10 n)))

			# `+i`, `-I` and so on, the wrong way round: numbers of R7RS, so no words
			(define-fn (lps-unit? (l (List Nat))) Bool
				(match l
					(('Cons c ('Cons s 'Nil)) (bool-and (lps-among c '(Cons 105 (Cons 73 Nil))) (lps-among s '(Cons 43 (Cons 45 Nil)))))
					(_ 'False)))

			# a word behind #, the wrong way round: t, true, f, false, quote, lambda, if, letrec, seq
			(define-fn (lps-same (l (List Nat)) (m (List Nat))) Bool
				(match l
					('Nil (match m ('Nil 'True) (_ 'False)))
					(('Cons x r) (match m (('Cons y s) (if (nat-eq x y) (lps-same r s) 'False)) ('Nil 'False)))))
			(define-fn (lps-hashed (l (List Nat))) (Option LDatum)
				(if (lps-same l '(Cons 116 Nil)) '(Some ldTrue)
					(if (lps-same l '(Cons 101 (Cons 117 (Cons 114 (Cons 116 Nil))))) '(Some ldTrue)
						(if (lps-same l '(Cons 102 Nil)) '(Some ldFalse)
							(if (lps-same l '(Cons 101 (Cons 115 (Cons 108 (Cons 97 (Cons 102 Nil)))))) '(Some ldFalse)
								(if (lps-same l '(Cons 101 (Cons 116 (Cons 111 (Cons 117 (Cons 113 Nil))))))
									'(Some (ldSym (Cons 35 (Cons 113 (Cons 117 (Cons 111 (Cons 116 (Cons 101 Nil))))))))
									(if (lps-same l '(Cons 97 (Cons 100 (Cons 98 (Cons 109 (Cons 97 (Cons 108 Nil)))))))
										'(Some (ldSym (Cons 35 (Cons 108 (Cons 97 (Cons 109 (Cons 98 (Cons 100 (Cons 97 Nil)))))))))
										(if (lps-same l '(Cons 102 (Cons 105 Nil))) '(Some (ldSym (Cons 35 (Cons 105 (Cons 102 Nil)))))
											(if (lps-same l '(Cons 99 (Cons 101 (Cons 114 (Cons 116 (Cons 101 (Cons 108 Nil)))))))
												'(Some (ldSym (Cons 35 (Cons 108 (Cons 101 (Cons 116 (Cons 114 (Cons 101 (Cons 99 Nil)))))))))
												(if (lps-same l '(Cons 113 (Cons 101 (Cons 115 Nil))))
													'(Some (ldSym (Cons 35 (Cons 115 (Cons 101 (Cons 113 Nil)))))) 'None))))))))))
			# the octets that the list D has
			(define-fn (lps-octets (d LDatum)) (Option (List Nat))
				(match d
					('ldNil '(Some Nil))
					(('ldPair ('ldInt n) r) (if (nat-lt n 256) (match (lps-octets r) (('Some l) `(Some (Cons ,n ,l))) ('None 'None)) 'None))
					(_ 'None)))

			# the octet C of class Q, with nothing being read
			(define-fn (lps-start (c Nat) (q LClass) (ds LDatum) (k LOpen)) LState
				(match q
					((or 'lhSpace 'lhLine) `(lrAt lkNone ,ds ,k))
					('lhHash `(lrAt lkHash ,ds ,k))
					('lhOpen `(lrAt lkNone ldNil (lnList ,ds ,k)))
					('lhClose
						(match k
							(('lnList es r) (lps-give (lps-turn ds 'ldNil) es r))
							(('lnOctets es r) (match (lps-octets (lps-turn ds 'ldNil)) (('Some l) (lps-give `(ldBytes ,l) es r)) ('None 'lrBad)))
							(('lnShut d es r) (lps-give (lps-turn ds d) es r))
							(_ 'lrBad)))
					('lhQuote `(lrAt lkNone ,ds (lnMark ,k)))
					('lhDot `(lrAt lkDot ,ds ,k))
					('lhDouble `(lrAt (lkText Nil) ,ds ,k))
					('lhDigit `(lrAt (lkNumber False ,(nat-sub c 48)) ,ds ,k))
					('lhSign `(lrAt (lkSign ,c) ,ds ,k))
					('lhInner `(lrAt (lkWord (Cons ,c Nil)) ,ds ,k))
					('lhBad 'lrBad)))
			# the same behind the datum D, which only some octets end
			(define-fn (lps-after (d LDatum) (c Nat) (q LClass) (ds LDatum) (k LOpen)) LState
				(match q
					((or 'lhSpace 'lhLine 'lhOpen 'lhClose) (match (lps-give d ds k) (('lrAt _ es r) (lps-start c q es r)) ('lrBad 'lrBad)))
					(_ 'lrBad)))
			(define-fn (lps-step (c Nat) (q LClass) (t LToken) (ds LDatum) (k LOpen)) LState
				(match t
					('lkNone (lps-start c q ds k))
					('lkNote (match q ('lhLine `(lrAt lkNone ,ds ,k)) (_ (if (nat-lt c 128) `(lrAt lkNote ,ds ,k) 'lrBad))))
					('lkHash
						(match q
							('lhLine `(lrAt lkNone ,ds ,k))
							(_ (if (nat-eq c 32) `(lrAt lkNote ,ds ,k) (if (lps-within c 97 122) `(lrAt (lkConst (Cons ,c Nil)) ,ds ,k) 'lrBad)))))
					# only in a list, behind a datum
					('lkDot
						(match k
							(('lnList es r)
								(match ds
									(('ldPair _ _) (match q ((or 'lhSpace 'lhLine 'lhOpen) (lps-start c q ds `(lnTail ,es ,r))) (_ 'lrBad)))
									(_ 'lrBad)))
							(_ 'lrBad)))
					(('lkConst l)
						(match q
							((or 'lhDigit 'lhSign 'lhInner) `(lrAt (lkConst (Cons ,c ,l)) ,ds ,k))
							(_
								(match (lps-hashed l)
									(('Some d) (lps-after d c q ds k))
									# `u8` before (
									('None
										(match q
											('lhOpen (if (lps-same l '(Cons 56 (Cons 117 Nil))) `(lrAt lkNone ldNil (lnOctets ,ds ,k)) 'lrBad))
											(_ 'lrBad)))))))
					(('lkText l)
						(match q
							('lhDouble (lps-give `(ldTyped (Cons 117 (Cons 116 (Cons 102 (Cons 56 Nil)))) (ldBytes ,(lps-reverse l 'Nil))) ds k))
							# \ and what is not ASCII
							(_ (if (nat-eq c 92) 'lrBad (if (nat-lt c 128) `(lrAt (lkText (Cons ,c ,l)) ,ds ,k) 'lrBad)))))
					(('lkSign s)
						(match q
							('lhDigit `(lrAt (lkNumber ,(nat-eq s 45) ,(nat-sub c 48)) ,ds ,k))
							((or 'lhSign 'lhInner) `(lrAt (lkWord (Cons ,c (Cons ,s Nil))) ,ds ,k))
							(_ (lps-after `(ldSym (Cons ,s Nil)) c q ds k))))
					(('lkNumber m n)
						(match q ('lhDigit `(lrAt (lkNumber ,m ,(lps-more n c)) ,ds ,k)) (_ (lps-after (lps-number m n) c q ds k))))
					(('lkWord l)
						(match q
							((or 'lhDigit 'lhSign 'lhInner) `(lrAt (lkWord (Cons ,c ,l)) ,ds ,k))
							(_ (if (lps-unit? l) 'lrBad (lps-after `(ldSym ,(lps-reverse l 'Nil)) c q ds k)))))))
			(define-fn (lps-all (text (List Nat)) (s LState)) LState
				(match text
					('Nil s)
					(('Cons c r) (match s (('lrAt t ds k) (lps-all r (lps-step c (lps-class c) t ds k))) ('lrBad 'lrBad)))))
			# the text is read as if a line ended behind it
			(define-fn (lps-read (text (List Nat))) (Option LDatum)
				(match (lps-all text '(lrAt lkNone ldNil lnTop))
					(('lrAt t ds k) (match (lps-step 10 'lhLine t ds k) (('lrAt 'lkNone es 'lnTop) `(Some ,(lps-turn es 'ldNil))) (_ 'None)))
					('lrBad 'None))))))
