# 3, its square, the square of that and so on, by their remainders by 100000007 and by 2^64 - 59, until there is no memory

(define main (let loop ((x 3)) (do (print (remainder x 100000007) " " (remainder x 18446744073709551557)) (loop (* x x)))))
