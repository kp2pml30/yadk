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
# A # comment ends at a carriage return
(check (read-ll "# a\rb") '(b))
# `;` is not a comment, but it is still data
(check (list #\; ";" '|;| (read-ll "#\";\"")) (list 59 (list->string '(59)) (string->symbol ";") '(";")))
(check (read-ll "\"a;b\" # c;d") '("a;b"))
(check (read-ll "#| ; |# 1") '(1))
(check (read-ll "1 # comment without a newline") (quote (1)))
# read takes text, not UTF-8 bytes
(check (read "(a \"é\" é-λ)") (list 'a "é" (string->symbol "é-λ")))
(check (read-ll "1 (2) \"three\"") '(1 (2) "three"))
(check (read "1 2") 1)
(check (read-ll "") '())
(check (read-ll "(") #false)
# write then read gives the string back, for every code point below 256 and some above
(define (round-trip s) (check (read (str* s)) s))
(round-trip (list->string (iota 0 1 256)))
(round-trip (list->string (list 955 #x10000 #x1F600 #xFFFD)))

(define (main sys)
	(debug-print "reader OK")
	0)
