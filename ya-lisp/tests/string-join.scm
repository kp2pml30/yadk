# string-append of ASCII leaves fitting 1 leaf, joined in C, is the string the bytes make: the same
# type, length and content, past 1 leaf and with other code points too

(define (slow lst) (bytes->string (foldr render-string #n lst)))

(define (same? lst)
   (let ((a (apply string-append lst)) (b (slow lst)))
      (and (equal? a b) (eq? (type a) (type b)) (= (string-length a) (string-length b)) (string=? a b))))

(define (chars n c) (make-string n c))

(define big (string-append (chars 10 #\λ) (chars 20 #\z)))

(print
   (map same?
      (list
         #n
         (list "")
         (list "" "" "")
         (list "ab" "c" "" "def")
         (list (symbol->string 'sym) (number->string 42 10) "-" (number->string -7 10))
         (list (chars 4000 #\a) (chars 96 #\b))
         (list (chars 4000 #\a) (chars 97 #\b))
         (list (chars 5000 #\a))
         (list "x" (string #\λ) "y")
         (list "x" (chars 300 #\é))
         (list "a" big "b")
         (list (string-append (chars 3000 #\a) (chars 3000 #\b)) "c"))))

(print (string-append "ab" "cd") (string-length (string-append (chars 4096 #\q))) (string-length (string-append (chars 4096 #\q) "r")))
(print (eq? (string->symbol (string-append "a" "b")) 'ab))
