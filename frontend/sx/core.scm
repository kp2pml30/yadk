# The input of the SX compiler: a program of `define-sx` as first-order functions whose only control is a tail call, a call
# that names the function to go on with, and a test of a tag. frontend/sx/lift.scm makes it, untrusted. Variables,
# constructors, constants and functions are numbers

(define-library (frontend sx core)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base))
	(export sx-fs-core)
	(begin
		(define-sx sx-fs-core (sx-cc-base)
			(define-type Core
				(or
					# the value of x; of function f at XS; of g at y, YS where y is the value of f at XS
					('cRet Nat) ('cTail Nat (List Nat)) ('cCall Nat (List Nat) Nat (List Nat))
					# E with x a tree of tag t with the fields XS, constant j, field i of y; with g the tag of y
					('cCon Nat Nat (List Nat) Core) ('cLit Nat Nat Core) ('cGet Nat Nat Nat Core) ('cTag Nat Nat Core)
					# the first if g is the tag t, else the second
					('cIs Nat Nat Core Core)))
			# a function of n parameters, the variables 5, 6, ...; all variables are from 5 on. `cBack`: one that only `cCall`
			# names, n the number of the YS, y being variable 5
			(define-type CFun (or ('cFun Nat Core) ('cBack Nat Core)))
			# a constant tree: its tag and the constants that are its fields
			(define-type CLit (or ('cTree Nat (List Nat))))
			# the constants from 256 on, 0 to 255 being these Nats, and the functions from 2 on. The program is function 2, from
			# the octets of the input to 'ok of those of the output, or to 'err. Constructors 0 to 8 are 'False, 'True, 'Z, 'B0,
			# 'B1, 'Nil, 'Cons, 'ok, 'err
			(define-type CProg (or ('cProg (List CLit) (List CFun)))))))
