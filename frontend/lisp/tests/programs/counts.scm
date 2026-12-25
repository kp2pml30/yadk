# Reads with counts that aren't small integers: 2^29 takes what there is, -2^29 - 1 ends the program as each count below 1 does
(define main
	(do (<- some (expect "read" (read 536870912)))
		(write some)
		(expect "read" (read -536870913))
		(print "not reached")))
