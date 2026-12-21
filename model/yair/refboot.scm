# The object layer `refboot` between frontend/sx and the bottom subset, as SX data: a stand-in for the bootstrap, not the
# dialect of docs/spec/yair/ref.yamd. A value is a reference to an immutable object, or a tag. An object is a tree, a tag and
# its fields, or a frame, a return point and its fields. Only the lowering (bootstrap/arena/refboot.scm) knows what they
# look like in memory

(define-library (model yair refboot)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base))
	(export sx-yair-refboot)
	(begin
		(define-sx sx-yair-refboot (sx-cc-base)
			# Names are Nats, 0 to 3 are left to the lowering. A name may be bound again
			(define-type RbTerm
				(or
					# x: a new tree of tag t with the fields XS; a new frame with the return point L and the fields XS
					('rbNew Nat Nat (List Nat) RbTerm) ('rbSave Nat Nat (List Nat) RbTerm)
					# x: the constant tree number j; field i of y; the tag of y
					('rbLit Nat Nat RbTerm) ('rbGet Nat Nat Nat RbTerm) ('rbTag Nat Nat RbTerm)
					# the first if g is the tag t, else the second
					('rbIs Nat Nat RbTerm RbTerm)
					# to block L; to the return point of the frame y; the run ends with the result x
					('rbJump Nat (List Nat)) ('rbBack Nat (List Nat)) ('rbEnd Nat)))
			# the number of parameters, named 4, 5, ..., and the body
			(define-type RbBlock (or ('rbBlock Nat RbTerm)))
			# a constant tree: its tag and the numbers of its fields, which come before it. Constants 0 to 255 are these Nats,
			# those of a program are numbered from 256 on
			(define-type RbTree (or ('rbTree Nat (List Nat))))
			# the constants and the blocks, from number 0 on; the run starts in block 0 with the octets of the input as its only
			# parameter. The tags of the types that input and result are made of are fixed: 'Z 2, 'B0 3, 'B1 4, 'Nil 5, 'Cons 6,
			# 'ok 7
			(define-type RbProg (or ('rbProg (List RbTree) (List RbBlock)))))))
