# Theorems on a frozen library (out/check.sh): out/demo/lib.mm1 as MMU, made by out/freeze.sh, with
# its statements checked against out/demo/lib.mm0, which also gives the notations. The output with
# --out is the frozen declarations as they were read and the new ones; mm0-c judges it against
# out/demo/demo.mm0 joined
#   ya-lisp ya-elab/frozen-demo.scm check --out FILE.mmu

(import (core file) (core main))

(define P (proof-file "out/demo/demo.mm0"))

(frozen P "out/frozen/lib.mmu" "out/demo/lib.mm0")

# frozen a1i and id
(theorem P idd ((a b wff)) #"a -> b -> b"
	(proof
		(same #"b -> b" id)
		(a1i same)))
# the frozen def an unfolds on the left, then on the right
(theorem P pub anl_unfold ((a b wff)) #"a /\ b -> ~(a -> ~b)" 'id)
(theorem P anr_unfold ((a b wff)) #"~(a -> ~b) -> a /\ b" 'id)
# frozen mpd, and a new theorem used by a later one
(theorem P idd2 ((a b wff)) #"a -> b -> b"
	(proof
		(self #"a -> a -> a" ax_1)
		(h #"a -> (a -> a) -> b -> b" (a1i idd))
		(mpd self h)))

(define main (proof-main P))
