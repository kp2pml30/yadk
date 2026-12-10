# An ff prints as #<ff> in print and in str*, as write writes it; it is not a function
(define f (put empty 'a (list 1 2)))
(print f)
(print (list f f))
(print (str* (list f "x")))
(print (function? f))
