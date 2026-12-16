# A theorem with an unnamed hypothesis, written as MMU (out/check.sh): the hypothesis gets a fresh
# name, here past hyp1, which mm0-rs reads
#   ya-lisp ya-elab/unnamed-hyp.scm check --out FILE.mmu

(import (core file) (core main))

(define P (proof-file "out/demo/unnamed.mm0"))

(delimiter P #"( )")
(sort P wff strict provable)
(term P im ((p q wff)) wff)
(infixr P im #"->" 25)
(axiom P ax1 ((a b wff)) #"a -> b -> a")
(axiom P mp ((a b wff) (_ #"a -> b") (_ #"a")) #"b")
(theorem P pub twice ((a b wff) (_ #"a") (hyp1 #"b")) #"(a -> a) -> b"
	(proof
		(weaken #"b -> (a -> a) -> b" ax1)
		(mp weaken hyp1)))

(define main (proof-main P))
