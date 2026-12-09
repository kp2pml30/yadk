(define (check actual expected)
	(unless (equal? actual expected) (error "reader mismatch" (list actual expected))))

(check #"a /\ b \/ λ\n" "a /\\ b \\/ λ\\n")
(check #"" "")
(check #"end\" "end\\")
(check #"first
# second" "first\n# second")
(check '(1 # ignored ) #t
	2 #
	3 # ignored
	4) '(1 2 3 4))
(check (read-ll "(1 #\r\n2) # at EOF") '((1 2)))
(check (read-ll "1#") '(1))
(check '(#t #f #\a #x10 #(1 2) #u8(3) #| outer #| inner |# |# 4)
	(list #true #false 97 16 (vector 1 2) (bytevector 3) 4))
(check (read-ll "#!original\n") '((quote (hashbang "original"))))
(check (list #\space #\# #\a) '(32 35 97))
# `#` cannot continue a symbol, so it ends one and starts a comment
(check (read-ll "a# b") '(a))
(check (read-ll "(a# b\n c)") '((a c)))
# A # comment ends at a carriage return, a ; comment only at a newline
(check (read-ll "# a\rb") '(b))
(check (read-ll "; a\rb\n") '())
(print "reader OK")
