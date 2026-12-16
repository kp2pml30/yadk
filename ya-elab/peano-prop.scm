# The propositional part of examples/peano.mm1 of the pinned mm0 (flake input mm0, tools/link.sh
# links it to third-party/mm0): its lines 1-17 and 416-830, from the configuration do block to
# before `sort nat`. Theorem statements and proofs are MM1's, written as ya-elab forms; the
# theorems whose MM1 binders were implicit take their binders, in order, from peano.mmu. The run:
#   ya-lisp ya-elab/peano-prop.scm check [--only NAME] [--store c|ref] ...

(import (core file) (core main))

(define P (proof-file "../third-party/mm0/examples/peano.mm0"))

(delimiter P #"( [ { ~" #"} ] ) ,")
# Well formed formulas, or propositions - true or false.
(sort P wff strict provable)
# Implication: if p, then q.
(term P im ((p q wff)) wff)
(infixr P im #"->" 25)
# Negation: p is false.
(term P not ((p wff)) wff)
(prefix P not #"~" 41)

# Axiom 1 of Lukasiewicz' axioms for classical propositional logic.
(axiom P ax_1 ((a b wff)) #"a -> b -> a")
# Axiom 2 of Lukasiewicz' axioms for classical propositional logic.
(axiom P ax_2 ((a b c wff)) #"(a -> b -> c) -> (a -> b) -> a -> c")
# Axiom 3 of Lukasiewicz' axioms for classical propositional logic.
(axiom P ax_3 ((a b wff)) #"(~a -> ~b) -> b -> a")
# Modus ponens: from `a -> b` and `a`, infer `b`.
(axiom P ax_mp ((a b wff) (_ #"a -> b") (_ #"a")) #"b")

# MM1's configuration: arguments past a theorem's hypotheses are modus ponens steps, so
# (foo p1 p2) with foo of 1 hypothesis is (ax_mp (foo p1) p2). MM1's set-timeout has no
# counterpart: fuel limits a declaration instead
(define (mp-extra-args e ps)
	(fold (λ (acc p) (list 'ax_mp acc p)) e ps))
(set-option P extra-args mp-extra-args)

(theorem P a1i ((a b wff) (h #"b")) #"a -> b"
	'(ax_1 h))
(theorem P a2i ((a b c wff) (h #"a -> b -> c")) #"(a -> b) -> (a -> c)"
	'(ax_2 h))
(theorem P mpd ((a b c wff) (h1 #"a -> b") (h2 #"a -> b -> c")) #"a -> c"
	'(ax_2 h2 h1))
(theorem P mpi ((a b c wff) (h1 #"b") (h2 #"a -> b -> c")) #"a -> c"
	'(mpd (a1i h1) h2))
(theorem P id ((a wff)) #"a -> a"
	'(mpd (! ax_1 _ a) ax_1))
(theorem P idd ((a b wff)) #"a -> b -> b"
	'(a1i id))
(theorem P syl ((a b c wff) (h1 #"b -> c") (h2 #"a -> b")) #"a -> c"
	'(mpd h2 (a1i h1)))
(theorem P rsyl ((a b c wff) (h1 #"a -> b") (h2 #"b -> c")) #"a -> c"
	'(syl h2 h1))
(theorem P a1d ((a b c wff) (h #"a -> b")) #"a -> c -> b"
	'(syl ax_1 h))
(theorem P a2d ((a b c d wff) (h #"a -> b -> c -> d")) #"a -> (b -> c) -> (b -> d)"
	'(syl ax_2 h))
(theorem P a3d ((a b c wff) (h #"a -> ~b -> ~c")) #"a -> c -> b"
	'(syl ax_3 h))
(theorem P sylc ((a b c d wff) (h #"b -> c -> d") (h1 #"a -> b") (h2 #"a -> c")) #"a -> d"
	'(mpd h2 (syl h h1)))
(theorem P syld ((a b c d wff) (h1 #"a -> b -> c") (h2 #"a -> c -> d")) #"a -> b -> d"
	'(mpd h1 (a2d (a1d h2))))
(theorem P syl5 ((a b c d wff) (h1 #"b -> c") (h2 #"a -> c -> d")) #"a -> b -> d"
	'(syld (a1i h1) h2))
(theorem P syl6 ((a b c d wff) (h1 #"c -> d") (h2 #"a -> b -> c")) #"a -> b -> d"
	'(syld h2 (a1i h1)))
(theorem P imim2 ((a b c wff)) #"(b -> c) -> (a -> b) -> (a -> c)"
	'(a2d ax_1))
(theorem P imim2i ((a b c wff) (h #"b -> c")) #"(a -> b) -> (a -> c)"
	'(imim2 h))
(theorem P imim2d ((a b c d wff) (h #"a -> c -> d")) #"a -> (b -> c) -> (b -> d)"
	'(syl imim2 h))
(theorem P absurd ((a b wff)) #"~a -> a -> b"
	'(a3d ax_1))
(theorem P com12 ((a b c wff) (h #"a -> b -> c")) #"b -> a -> c"
	'(syl (a2i h) ax_1))
(theorem P mpcom ((a b wff)) #"a -> (a -> b) -> b"
	'(com12 id))
(theorem P com23 ((a b c d wff) (h #"a -> b -> c -> d")) #"a -> c -> b -> d"
	'(syl (com12 (imim2d mpcom)) h))
(theorem P eimd ((a b c d wff) (h1 #"a -> b") (h2 #"a -> c -> d")) #"a -> (b -> c) -> d"
	'(syld (rsyl h1 mpcom) h2))
(theorem P absurdr ((a b wff)) #"a -> ~a -> b"
	'(com12 absurd))
(theorem P imim1 ((a b c wff)) #"(a -> b) -> (b -> c) -> (a -> c)"
	'(com12 imim2))
(theorem P imim1i ((a b c wff) (h #"a -> b")) #"(b -> c) -> (a -> c)"
	'(imim1 h))
(theorem P imim1d ((a b c d wff) (h #"a -> b -> c")) #"a -> (c -> d) -> (b -> d)"
	'(syl imim1 h))
(theorem P imimd ((a b c d e wff) (h1 #"a -> b -> c") (h2 #"a -> d -> e")) #"a -> (c -> d) -> (b -> e)"
	'(syld (imim1d h1) (imim2d h2)))
(theorem P imim ((a b c d wff)) #"(a -> b) -> (c -> d) -> (b -> c) -> (a -> d)"
	'(syl5 imim2 (imim2d imim1)))
(theorem P imidm ((a b wff)) #"(a -> a -> b) -> a -> b"
	'(a2i mpcom))
(theorem P eim ((a b c wff)) #"a -> (b -> c) -> (a -> b) -> c"
	'(imim1d mpcom))
(theorem P contra ((a wff)) #"(~a -> a) -> a"
	'(imidm (a3d (a2i absurd))))
(theorem P dne ((a wff)) #"~~a -> a"
	'(syl contra absurd))
(theorem P inot ((a wff)) #"(a -> ~a) -> ~a"
	'(syl contra (imim1 dne)))
(theorem P con2 ((a b wff)) #"(a -> ~b) -> (b -> ~a)"
	'(a3d (syl5 dne id)))
(theorem P notnot1 ((a wff)) #"a -> ~~a"
	'(con2 id))
(theorem P con3 ((a b wff)) #"(a -> b) -> (~b -> ~a)"
	'(syl con2 (imim2i notnot1)))
(theorem P con1 ((a b wff)) #"(~a -> b) -> (~b -> a)"
	'(a3d (imim2i notnot1)))
(theorem P cases ((a b wff) (h1 #"a -> b") (h2 #"~a -> b")) #"b"
	'(contra (syl h1 (con1 h2))))
(theorem P casesd ((a b c wff) (h1 #"a -> b -> c") (h2 #"a -> ~b -> c")) #"a -> c"
	'(cases (com12 h1) (com12 h2)))
(theorem P con1d ((a b c wff) (h #"a -> ~b -> c")) #"a -> ~c -> b"
	'(syl con1 h))
(theorem P con2d ((a b c wff) (h #"a -> b -> ~c")) #"a -> c -> ~b"
	'(syl con2 h))
(theorem P con3d ((a b c wff) (h #"a -> b -> c")) #"a -> ~c -> ~b"
	'(syl con3 h))
(theorem P con4d ((a b c wff) (h #"a -> ~b -> ~c")) #"a -> c -> b"
	'(syl ax_3 h))
(theorem P mt ((a b wff) (h1 #"b -> a") (h2 #"~a")) #"~b"
	'(con3 h1 h2))
(theorem P mt2 ((a b wff) (h1 #"b -> ~a") (h2 #"a")) #"~b"
	'(con2 h1 h2))
(theorem P mtd ((a b c wff) (h1 #"a -> ~b") (h2 #"a -> c -> b")) #"a -> ~c"
	'(mpd h1 (con3d h2)))
(theorem P mti ((a b c wff) (h1 #"~b") (h2 #"a -> c -> b")) #"a -> ~c"
	'(mtd (a1i h1) h2))
(theorem P mt2d ((a b c wff) (h1 #"a -> c") (h2 #"a -> b -> ~c")) #"a -> ~b"
	'(sylc con2 h2 h1))
# Conjunction: `a` and `b` are both true.
# MM1 annotation `@(add-eval @ fn (a b) {(eval a) and (eval b)})`: an evaluator no slice proof uses, dropped
(def P an ((a b wff)) wff #"~(a -> ~b)")
(infixl P an #"/\" 34)
(theorem P anl ((a b wff)) #"a /\ b -> a"
	'(con1 absurd))
(theorem P anr ((a b wff)) #"a /\ b -> b"
	'(con1 ax_1))
(theorem P anli ((a b wff) (h #"a /\ b")) #"a"
	'(anl h))
(theorem P anri ((a b wff) (h #"a /\ b")) #"b"
	'(anr h))
(theorem P ian ((a b wff)) #"a -> b -> a /\ b"
	'(con2d mpcom))
(theorem P iand ((a b c wff) (h1 #"a -> b") (h2 #"a -> c")) #"a -> b /\ c"
	'(sylc ian h1 h2))
(theorem P anld ((a b c wff) (h #"a -> b /\ c")) #"a -> b"
	'(syl anl h))
(theorem P anrd ((a b c wff) (h #"a -> b /\ c")) #"a -> c"
	'(syl anr h))
(theorem P iani ((a b wff) (h1 #"a") (h2 #"b")) #"a /\ b"
	'(ian h1 h2))
(theorem P anwl ((a b c wff) (h #"a -> c")) #"a /\ b -> c"
	'(syl h anl))
(theorem P anwr ((a b c wff) (h #"b -> c")) #"a /\ b -> c"
	'(syl h anr))
(theorem P anll ((a b c wff)) #"a /\ b /\ c -> a"
	'(anwl anl))
(theorem P anlr ((a b c wff)) #"a /\ b /\ c -> b"
	'(anwl anr))
(theorem P anrl ((a b c wff)) #"a /\ (b /\ c) -> b"
	'(anwr anl))
(theorem P anrr ((a b c wff)) #"a /\ (b /\ c) -> c"
	'(anwr anr))
(theorem P anwll ((a b c d wff) (h #"a -> d")) #"a /\ b /\ c -> d"
	'(anwl (anwl h)))
(theorem P anw3l ((a b c d e wff) (h #"a -> e")) #"a /\ b /\ c /\ d -> e"
	'(anwll (anwl h)))
(theorem P anw4l ((a b c d e f wff) (h #"a -> f")) #"a /\ b /\ c /\ d /\ e -> f"
	'(anw3l (anwl h)))
(theorem P anw5l ((a b c d e f g wff) (h #"a -> g")) #"a /\ b /\ c /\ d /\ e /\ f -> g"
	'(anw4l (anwl h)))
(theorem P anw6l ((a b c d e f g h wff) (x #"a -> h")) #"a /\ b /\ c /\ d /\ e /\ f /\ g -> h"
	'(anw5l (anwl x)))
(theorem P anw7l ((a b c d e f g h i wff) (x #"a -> i")) #"a /\ b /\ c /\ d /\ e /\ f /\ g /\ h -> i"
	'(anw6l (anwl x)))
(theorem P anllr ((a b c d wff)) #"a /\ b /\ c /\ d -> b"
	'(anwll anr))
(theorem P an3l ((a b c d wff)) #"a /\ b /\ c /\ d -> a"
	'(anwll anl))
(theorem P an3lr ((a b c d e wff)) #"a /\ b /\ c /\ d /\ e -> b"
	'(anwl anllr))
(theorem P an4l ((a b c d e wff)) #"a /\ b /\ c /\ d /\ e -> a"
	'(anwl an3l))
(theorem P an4lr ((a b c d e f wff)) #"a /\ b /\ c /\ d /\ e /\ f -> b"
	'(anwl an3lr))
(theorem P an5l ((a b c d e f wff)) #"a /\ b /\ c /\ d /\ e /\ f -> a"
	'(anwl an4l))
(theorem P an5lr ((a b c d e f g wff)) #"a /\ b /\ c /\ d /\ e /\ f /\ g -> b"
	'(anwl an4lr))
(theorem P an6l ((a b c d e f g wff)) #"a /\ b /\ c /\ d /\ e /\ f /\ g -> a"
	'(anwl an5l))
(theorem P an6lr ((a b c d e f g h wff)) #"a /\ b /\ c /\ d /\ e /\ f /\ g /\ h -> b"
	'(anwl an5lr))
(theorem P imp ((a b c wff) (h #"a -> b -> c")) #"a /\ b -> c"
	'(sylc h anl anr))
(theorem P exp ((a b c wff) (h #"a /\ b -> c")) #"a -> b -> c"
	'(syl6 h ian))
(theorem P impcom ((a b c wff) (h #"a -> b -> c")) #"b /\ a -> c"
	'(imp (com12 h)))
(theorem P expcom ((a b c wff) (h #"a /\ b -> c")) #"b -> a -> c"
	'(com12 (exp h)))
(theorem P syla ((a b c d wff) (h1 #"(b -> c) -> d") (h2 #"a /\ b -> c")) #"a -> d"
	'(syl h1 (exp h2)))
(theorem P sylan ((a b c d wff) (h #"b /\ c -> d") (h1 #"a -> b") (h2 #"a -> c")) #"a -> d"
	'(syl h (iand h1 h2)))
(theorem P animd ((a b c d e wff) (h1 #"a -> b -> c") (h2 #"a -> d -> e")) #"a -> b /\ d -> c /\ e"
	'(exp (iand (imp (syl5 anl h1)) (imp (syl5 anr h2)))))
(theorem P anim1d ((a b c d wff) (h #"a -> b -> c")) #"a -> b /\ d -> c /\ d"
	'(animd h idd))
(theorem P anim2d ((a b c d wff) (h #"a -> c -> d")) #"a -> b /\ c -> b /\ d"
	'(animd idd h))
(theorem P anim1 ((a b c wff)) #"(a -> b) -> a /\ c -> b /\ c"
	'(anim1d id))
(theorem P anim2 ((a b c wff)) #"(b -> c) -> a /\ b -> a /\ c"
	'(anim2d id))
(theorem P anim ((a b c d wff)) #"(a -> b) -> (c -> d) -> a /\ c -> b /\ d"
	'(exp (syld (anim1d anl) (anim2d anr))))
(theorem P anim2a ((a b c wff)) #"(a -> b -> c) -> (a /\ b -> a /\ c)"
	'(exp (iand anrl (mpd anrr (mpd anrl anl)))))
(theorem P ancom ((a b wff)) #"a /\ b -> b /\ a"
	'(iand anr anl))
(theorem P anrasss ((a b c d wff) (h #"a /\ b /\ c -> d")) #"a /\ c /\ b -> d"
	'(sylan h (iand anll anr) anlr))
(theorem P anim1a ((a b c wff)) #"(a -> b -> c) -> (b /\ a -> c /\ a)"
	'(syl6 ancom (syl5 ancom anim2a)))
(theorem P casesda ((a b c wff) (h1 #"a /\ b -> c") (h2 #"a /\ ~b -> c")) #"a -> c"
	'(casesd (exp h1) (exp h2)))
(theorem P inotda ((a b wff) (h #"a /\ b -> ~b")) #"a -> ~b"
	'(syla inot h))
(theorem P mpand ((a b c wff) (h1 #"a -> b") (h2 #"a /\ b -> c")) #"a -> c"
	'(mpd h1 (exp h2)))
(theorem P mtand ((a b c wff) (h1 #"a -> ~b") (h2 #"a /\ c -> b")) #"a -> ~c"
	'(mtd h1 (exp h2)))
(theorem P mtani ((a b c wff) (h1 #"~b") (h2 #"a /\ c -> b")) #"a -> ~c"
	'(mtand (a1i h1) h2))
# If and only if: `a` implies `b`, and `b` implies `a`.
# MM1 annotation `@(add-eval @ fn (a b) {(eval a) == (eval b)})`: an evaluator no slice proof uses, dropped
(def P iff ((a b wff)) wff #"(a -> b) /\ (b -> a)")
(infixl P iff #"<->" 20)
(theorem P bi1 ((a b wff)) #"(a <-> b) -> a -> b"
	'anl)
(theorem P bi1i ((a b wff) (h #"a <-> b")) #"a -> b"
	'(bi1 h))
(theorem P bi1d ((a b c wff) (h #"a -> (b <-> c)")) #"a -> b -> c"
	'(syl bi1 h))
(theorem P bi1a ((a b c wff) (h #"a -> (b <-> c)")) #"a /\ b -> c"
	'(imp (bi1d h)))
(theorem P bi2 ((a b wff)) #"(a <-> b) -> b -> a"
	'anr)
(theorem P bi2i ((a b wff) (h #"a <-> b")) #"b -> a"
	'(bi2 h))
(theorem P bi2d ((a b c wff) (h #"a -> (b <-> c)")) #"a -> c -> b"
	'(syl bi2 h))
(theorem P bi2a ((a b c wff) (h #"a -> (b <-> c)")) #"a /\ c -> b"
	'(imp (bi2d h)))
(theorem P ibii ((a b wff) (h1 #"a -> b") (h2 #"b -> a")) #"a <-> b"
	'(iani h1 h2))
(theorem P ibid ((a b c wff) (h1 #"a -> b -> c") (h2 #"a -> c -> b")) #"a -> (b <-> c)"
	'(iand h1 h2))
(theorem P ibida ((a b c wff) (h1 #"a /\ b -> c") (h2 #"a /\ c -> b")) #"a -> (b <-> c)"
	'(ibid (exp h1) (exp h2)))
(theorem P biid ((a wff)) #"a <-> a"
	'(ibii id id))
(theorem P biidd ((a b wff)) #"a -> (b <-> b)"
	'(a1i biid))
(theorem P mpbi ((a b wff) (h1 #"a <-> b") (h2 #"a")) #"b"
	'(bi1i h1 h2))
(theorem P mpbir ((a b wff) (h1 #"b <-> a") (h2 #"a")) #"b"
	'(bi2i h1 h2))
(theorem P mpbid ((a b c wff) (h1 #"a -> (b <-> c)") (h2 #"a -> b")) #"a -> c"
	'(mpd h2 (bi1d h1)))
(theorem P mpbird ((a b c wff) (h1 #"a -> (c <-> b)") (h2 #"a -> b")) #"a -> c"
	'(mpd h2 (bi2d h1)))
(theorem P mpbii ((a b c wff) (h1 #"b") (h2 #"a -> (b <-> c)")) #"a -> c"
	'(mpbid h2 (a1i h1)))
(theorem P mpbiri ((a b c wff) (h1 #"b") (h2 #"a -> (c <-> b)")) #"a -> c"
	'(mpbird h2 (a1i h1)))
(theorem P mtbi ((a b wff) (h1 #"a <-> b") (h2 #"~a")) #"~b"
	'(mt (bi2 h1) h2))
(theorem P mtbir ((a b wff) (h1 #"b <-> a") (h2 #"~a")) #"~b"
	'(mt (bi1 h1) h2))
(theorem P mtbid ((a b c wff) (h1 #"a -> (b <-> c)") (h2 #"a -> ~b")) #"a -> ~c"
	'(mtd h2 (bi2d h1)))
(theorem P mtbird ((a b c wff) (h1 #"a -> (c <-> b)") (h2 #"a -> ~b")) #"a -> ~c"
	'(mtd h2 (bi1d h1)))
(theorem P con1b ((a b wff)) #"(~a <-> b) -> (~b <-> a)"
	'(ibid (con1d bi1) (con2d bi2)))
(theorem P con2b ((a b wff)) #"(a <-> ~b) -> (b <-> ~a)"
	'(ibid (con2d bi1) (con1d bi2)))
(theorem P con3b ((a b wff)) #"(a <-> b) -> (~a <-> ~b)"
	'(ibid (con3d bi2) (con3d bi1)))
(theorem P con4b ((a b wff)) #"(~a <-> ~b) -> (a <-> b)"
	'(ibid (con4d bi2) (con4d bi1)))
(theorem P con1bb ((a b wff)) #"(~a <-> b) <-> (~b <-> a)"
	'(ibii con1b con1b))
(theorem P con2bb ((a b wff)) #"(a <-> ~b) <-> (b <-> ~a)"
	'(ibii con2b con2b))
(theorem P con3bb ((a b wff)) #"(a <-> b) <-> (~a <-> ~b)"
	'(ibii con3b con4b))
(theorem P con1bi ((a b wff)) #"(~a -> b) <-> (~b -> a)"
	'(ibii con1 con1))
(theorem P con2bi ((a b wff)) #"(a -> ~b) <-> (b -> ~a)"
	'(ibii con2 con2))
(theorem P con3bi ((a b wff)) #"(a -> b) <-> (~b -> ~a)"
	'(ibii con3 ax_3))
(theorem P notnot ((a wff)) #"a <-> ~~a"
	'(ibii notnot1 dne))
(theorem P bithd ((a b c wff) (h1 #"a -> b") (h2 #"a -> c")) #"a -> (b <-> c)"
	'(ibid (a1d h2) (a1d h1)))
(theorem P binthd ((a b c wff) (h1 #"a -> ~b") (h2 #"a -> ~c")) #"a -> (b <-> c)"
	'(syl con4b (bithd h1 h2)))
(theorem P bith ((a b wff)) #"a -> b -> (a <-> b)"
	'(exp (bithd anl anr)))
(theorem P binth ((a b wff)) #"~a -> ~b -> (a <-> b)"
	'(exp (binthd anl anr)))
(theorem P bicom ((a b wff)) #"(a <-> b) -> (b <-> a)"
	'(ibid bi2 bi1))
(theorem P bicomb ((a b wff)) #"(a <-> b) <-> (b <-> a)"
	'(ibii bicom bicom))
(theorem P bicomd ((a b c wff) (h #"a -> (b <-> c)")) #"a -> (c <-> b)"
	'(syl bicom h))
(theorem P bitrd ((a b c d wff) (h1 #"a -> (b <-> c)") (h2 #"a -> (c <-> d)")) #"a -> (b <-> d)"
	'(ibid (syld (bi1d h1) (bi1d h2)) (syld (bi2d h2) (bi2d h1))))
(theorem P bitr2d ((a b c d wff) (h1 #"a -> (b <-> c)") (h2 #"a -> (c <-> d)")) #"a -> (d <-> b)"
	'(bicomd (bitrd h1 h2)))
(theorem P bitr3d ((a b c d wff) (h1 #"a -> (c <-> b)") (h2 #"a -> (c <-> d)")) #"a -> (b <-> d)"
	'(bitrd (bicomd h1) h2))
(theorem P bitr4d ((a b c d wff) (h1 #"a -> (b <-> c)") (h2 #"a -> (d <-> c)")) #"a -> (b <-> d)"
	'(bitrd h1 (bicomd h2)))
(theorem P bitr ((a b c wff)) #"(a <-> b) -> (b <-> c) -> (a <-> c)"
	'(exp (bitrd anl anr)))
(theorem P bitr2 ((a b c wff)) #"(a <-> b) -> (b <-> c) -> (c <-> a)"
	'(exp (bitr2d anl anr)))
(theorem P bitr3 ((a b c wff)) #"(b <-> a) -> (b <-> c) -> (a <-> c)"
	'(exp (bitr3d anl anr)))
(theorem P bitr4 ((a b c wff)) #"(a <-> b) -> (c <-> b) -> (a <-> c)"
	'(exp (bitr4d anl anr)))
(theorem P sylib ((a b c wff) (h1 #"b <-> c") (h2 #"a -> b")) #"a -> c"
	'(syl (bi1i h1) h2))
(theorem P sylibr ((a b c wff) (h1 #"c <-> b") (h2 #"a -> b")) #"a -> c"
	'(syl (bi2i h1) h2))
(theorem P sylbi ((a b c wff) (h1 #"a <-> b") (h2 #"b -> c")) #"a -> c"
	'(syl h2 (bi1i h1)))
(theorem P sylbir ((a b c wff) (h1 #"b <-> a") (h2 #"b -> c")) #"a -> c"
	'(syl h2 (bi2i h1)))
(theorem P syl5bb ((a b c d wff) (h1 #"b <-> c") (h2 #"a -> (c <-> d)")) #"a -> (b <-> d)"
	'(bitrd (a1i h1) h2))
(theorem P syl5bbr ((a b c d wff) (h1 #"c <-> b") (h2 #"a -> (c <-> d)")) #"a -> (b <-> d)"
	'(syl5bb (bicom h1) h2))
(theorem P syl6bb ((a b c d wff) (h1 #"c <-> d") (h2 #"a -> (b <-> c)")) #"a -> (b <-> d)"
	'(bitrd h2 (a1i h1)))
(theorem P syl6bbr ((a b c d wff) (h1 #"d <-> c") (h2 #"a -> (b <-> c)")) #"a -> (b <-> d)"
	'(syl6bb (bicom h1) h2))
(theorem P syl5bi ((a b c d wff) (h1 #"b <-> c") (h2 #"a -> c -> d")) #"a -> b -> d"
	'(syl5 (bi1 h1) h2))
(theorem P syl5bir ((a b c d wff) (h1 #"c <-> b") (h2 #"a -> c -> d")) #"a -> b -> d"
	'(syl5bi (bicom h1) h2))
(theorem P syl6ib ((a b c d wff) (h1 #"c <-> d") (h2 #"a -> b -> c")) #"a -> b -> d"
	'(syl6 (bi1 h1) h2))
(theorem P syl6ibr ((a b c d wff) (h1 #"d <-> c") (h2 #"a -> b -> c")) #"a -> b -> d"
	'(syl6 (bi2 h1) h2))
(theorem P syl5ibrcom ((a b c d wff) (h1 #"c -> (b <-> d)") (h2 #"a -> d")) #"a -> c -> b"
	'(com12 (syl5 h2 (bi2d h1))))
(theorem P syl5ibcom ((a b c d wff) (h1 #"c -> (b <-> d)") (h2 #"a -> b")) #"a -> c -> d"
	'(syl5ibrcom (bicomd h1) h2))
(theorem P sylbid ((a b c d wff) (h1 #"a -> (b <-> c)") (h2 #"a -> c -> d")) #"a -> b -> d"
	'(syld (bi1d h1) h2))
(theorem P sylibd ((a b c d wff) (h1 #"a -> b -> c") (h2 #"a -> (c <-> d)")) #"a -> b -> d"
	'(syld h1 (bi1d h2)))
(theorem P sylbird ((a b c d wff) (h1 #"a -> (c <-> b)") (h2 #"a -> c -> d")) #"a -> b -> d"
	'(syld (bi2d h1) h2))
(theorem P sylibrd ((a b c d wff) (h1 #"a -> b -> c") (h2 #"a -> (d <-> c)")) #"a -> b -> d"
	'(syld h1 (bi2d h2)))
(theorem P bitr3g ((a b c d e wff) (h1 #"b <-> d") (h2 #"c <-> e") (h #"a -> (b <-> c)")) #"a -> (d <-> e)"
	'(syl5bb (bicom h1) (syl6bb h2 h)))
(theorem P bitr4g ((a b c d e wff) (h1 #"d <-> b") (h2 #"e <-> c") (h #"a -> (b <-> c)")) #"a -> (d <-> e)"
	'(syl5bb h1 (syl6bb (bicom h2) h)))
(theorem P bitr3gi ((a b c d wff) (h1 #"a <-> c") (h2 #"b <-> d") (h #"a <-> b")) #"c <-> d"
	'(bitr3 h1 (bitr h h2)))
(theorem P bitr4gi ((a b c d wff) (h1 #"c <-> a") (h2 #"d <-> b") (h #"a <-> b")) #"c <-> d"
	'(bitr h1 (bitr4 h h2)))
(theorem P impbi ((a b c wff) (h #"a -> (b <-> c)")) #"a /\ b -> c"
	'(imp (bi1d h)))
(theorem P impbir ((a b c wff) (h #"a -> (c <-> b)")) #"a /\ b -> c"
	'(imp (bi2d h)))
(theorem P ancomb ((a b wff)) #"a /\ b <-> b /\ a"
	'(ibii ancom ancom))
(theorem P anass ((a b c wff)) #"a /\ b /\ c <-> a /\ (b /\ c)"
	'(ibii (iand anll (anim1 anr)) (iand (anim2 anl) anrr)))
(theorem P bian2a ((a b wff)) #"(a -> b) -> (a /\ b <-> a)"
	'(ibid (a1i anl) (a2i ian)))
(theorem P bian1a ((a b wff)) #"(b -> a) -> (a /\ b <-> b)"
	'(syl5bb ancomb bian2a))
(theorem P bian1 ((a b wff)) #"a -> (a /\ b <-> b)"
	'(syl bian1a ax_1))
(theorem P bian2 ((a b wff)) #"b -> (a /\ b <-> a)"
	'(syl bian2a ax_1))
(theorem P bibi1 ((a b wff)) #"a -> ((a <-> b) <-> b)"
	'(ibid (com12 bi1) bith))
(theorem P bibi2 ((a b wff)) #"b -> ((a <-> b) <-> a)"
	'(syl5bb bicomb bibi1))
(theorem P noteq ((a b wff)) #"(a <-> b) -> (~a <-> ~b)"
	'con3b)
(theorem P noteqi ((a b wff) (h #"a <-> b")) #"~a <-> ~b"
	'(noteq h))
# MM1 annotation `@(register-eqd 'not)`: a tactic table no slice proof uses, dropped
(theorem P noteqd ((a b c wff) (h #"a -> (b <-> c)")) #"a -> (~b <-> ~c)"
	'(syl noteq h))
(theorem P imeqd ((a b c d e wff) (h1 #"a -> (b <-> c)") (h2 #"a -> (d <-> e)")) #"a -> (b -> d <-> c -> e)"
	'(ibid (imimd (bi2d h1) (bi1d h2)) (imimd (bi1d h1) (bi2d h2))))
(theorem P bibin1 ((a b wff)) #"~a -> ((a <-> b) <-> ~b)"
	'(ibid (com12 (bi1d noteq)) binth))
(theorem P bibin2 ((a b wff)) #"~b -> ((a <-> b) <-> ~a)"
	'(syl5bb bicomb bibin1))
(theorem P imeq1d ((a b c d wff) (h #"a -> (b <-> c)")) #"a -> (b -> d <-> c -> d)"
	'(imeqd h biidd))
(theorem P imeq2d ((a b c d wff) (h #"a -> (c <-> d)")) #"a -> (b -> c <-> b -> d)"
	'(imeqd biidd h))
# MM1 `do (apply (register-eqd 'im) '(imeqd imeq1d imeq2d))`: a tactic table no slice proof uses, dropped
(theorem P imeq1i ((a b c wff) (h #"a <-> b")) #"a -> c <-> b -> c"
	'(imeq1d id h))
(theorem P imeq2i ((a b c wff) (h #"b <-> c")) #"a -> b <-> a -> c"
	'(imeq2d id h))
(theorem P imeqi ((a b c d wff) (h1 #"a <-> b") (h2 #"c <-> d")) #"a -> c <-> b -> d"
	'(bitr (imeq1i h1) (imeq2i h2)))
(theorem P aneqd ((a b c d e wff) (h1 #"a -> (b <-> c)") (h2 #"a -> (d <-> e)")) #"a -> (b /\ d <-> c /\ e)"
	'(ibid (animd (bi1d h1) (bi1d h2)) (animd (bi2d h1) (bi2d h2))))
(theorem P imeq2a ((a b c wff)) #"(a -> (b <-> c)) -> (a -> b <-> a -> c)"
	'(ibid (a2d (imim2i bi1)) (a2d (imim2i bi2))))
(theorem P imeq1a ((a b c wff)) #"(~c -> (a <-> b)) -> (a -> c <-> b -> c)"
	'(bitr4g con3bi con3bi (syl imeq2a (imim2i noteq))))
(theorem P imeq2da ((G a b c wff) (h #"G /\ a -> (b <-> c)")) #"G -> (a -> b <-> a -> c)"
	'(syl imeq2a (exp h)))
(theorem P aneq1d ((a b c d wff) (h #"a -> (b <-> c)")) #"a -> (b /\ d <-> c /\ d)"
	'(aneqd h biidd))
(theorem P aneq2d ((a b c d wff) (h #"a -> (c <-> d)")) #"a -> (b /\ c <-> b /\ d)"
	'(aneqd biidd h))
# MM1 `do (apply (register-eqd 'an) '(aneqd aneq1d aneq2d))`: a tactic table no slice proof uses, dropped
(theorem P aneq ((a b c d wff)) #"(a <-> b) -> (c <-> d) -> (a /\ c <-> b /\ d)"
	'(exp (aneqd anl anr)))
(theorem P aneq1i ((a b c wff) (h #"a <-> b")) #"a /\ c <-> b /\ c"
	'(aneq1d id h))
(theorem P aneq2i ((a b c wff) (h #"b <-> c")) #"a /\ b <-> a /\ c"
	'(aneq2d id h))
(theorem P aneq2a ((a b c wff)) #"(a -> (b <-> c)) -> (a /\ b <-> a /\ c)"
	'(ibid (syl anim2a (imim2i bi1)) (syl anim2a (imim2i bi2))))
(theorem P aneq1a ((a b c wff)) #"(c -> (a <-> b)) -> (a /\ c <-> b /\ c)"
	'(syl5bb ancomb (syl6bb ancomb aneq2a)))
(theorem P aneq1da ((G a b c wff) (h #"G /\ c -> (a <-> b)")) #"G -> (a /\ c <-> b /\ c)"
	'(syl aneq1a (exp h)))
(theorem P aneq2da ((G a b c wff) (h #"G /\ a -> (b <-> c)")) #"G -> (a /\ b <-> a /\ c)"
	'(syl aneq2a (exp h)))
(theorem P anlass ((a b c wff)) #"a /\ (b /\ c) <-> b /\ (a /\ c)"
	'(bitr3 anass (bitr (aneq1i ancomb) anass)))
(theorem P anrass ((a b c wff)) #"a /\ b /\ c <-> a /\ c /\ b"
	'(bitr anass (bitr4 (aneq2i ancomb) anass)))
(theorem P an4 ((a b c d wff)) #"(a /\ b) /\ (c /\ d) <-> (a /\ c) /\ (b /\ d)"
	'(bitr4 anass (bitr4 anass (aneq2i anlass))))
(theorem P anroti ((a b c d wff) (h #"a -> b /\ d")) #"a /\ c -> b /\ c /\ d"
	'(sylib anrass (anim1 h)))
(theorem P anrotri ((a b c d wff) (h #"b /\ d -> a")) #"b /\ c /\ d -> a /\ c"
	'(sylbi anrass (anim1 h)))
(theorem P bian11i ((a b c d wff) (h #"a <-> b /\ c")) #"a /\ d <-> b /\ (c /\ d)"
	'(bitr (aneq1i h) anass))
(theorem P bian21i ((a b c d wff) (h #"a <-> b /\ c")) #"a /\ d <-> (b /\ d) /\ c"
	'(bitr (aneq1i h) anrass))
(theorem P bian12i ((a b c d wff) (h #"a <-> b /\ c")) #"d /\ a <-> b /\ (d /\ c)"
	'(bitr (aneq2i h) anlass))
(theorem P bian22i ((a b c d wff) (h #"a <-> b /\ c")) #"d /\ a <-> (d /\ b) /\ c"
	'(bitr4 (aneq2i h) anass))
(theorem P bian11d ((G a b c d wff) (h #"G -> (a <-> b /\ c)")) #"G -> (a /\ d <-> b /\ (c /\ d))"
	'(syl6bb anass (aneq1d h)))
(theorem P bian21d ((G a b c d wff) (h #"G -> (a <-> b /\ c)")) #"G -> (a /\ d <-> (b /\ d) /\ c)"
	'(syl6bb anrass (aneq1d h)))
(theorem P bian12d ((G a b c d wff) (h #"G -> (a <-> b /\ c)")) #"G -> (d /\ a <-> b /\ (d /\ c))"
	'(syl6bb anlass (aneq2d h)))
(theorem P bian22d ((G a b c d wff) (h #"G -> (a <-> b /\ c)")) #"G -> (d /\ a <-> (d /\ b) /\ c)"
	'(syl6bbr anass (aneq2d h)))
(theorem P bian11da ((G a b c d wff) (h #"G /\ d -> (a <-> b /\ c)")) #"G -> (a /\ d <-> b /\ (c /\ d))"
	'(syl6bb anass (aneq1da h)))
(theorem P bian21da ((G a b c d wff) (h #"G /\ d -> (a <-> b /\ c)")) #"G -> (a /\ d <-> (b /\ d) /\ c)"
	'(syl6bb anrass (aneq1da h)))
(theorem P bian12da ((G a b c d wff) (h #"G /\ d -> (a <-> b /\ c)")) #"G -> (d /\ a <-> b /\ (d /\ c))"
	'(syl6bb anlass (aneq2da h)))
(theorem P bian22da ((G a b c d wff) (h #"G /\ d -> (a <-> b /\ c)")) #"G -> (d /\ a <-> (d /\ b) /\ c)"
	'(syl6bbr anass (aneq2da h)))
(theorem P anidm ((a wff)) #"a /\ a <-> a"
	'(ibii anl (iand id id)))
(theorem P anandi ((a b c wff)) #"a /\ (b /\ c) <-> (a /\ b) /\ (a /\ c)"
	'(bitr3 (aneq1i anidm) an4))
(theorem P anandir ((a b c wff)) #"(a /\ b) /\ c <-> (a /\ c) /\ (b /\ c)"
	'(bitr3 (aneq2i anidm) an4))
(theorem P imandi ((a b c wff)) #"(a -> b /\ c) <-> (a -> b) /\ (a -> c)"
	'(ibii (iand (imim2i anl) (imim2i anr)) (com12 (animd mpcom mpcom))))
(theorem P imancom ((a b c wff)) #"a /\ (b -> c) -> b -> a /\ c"
	'(com12 (anim2d mpcom)))
(theorem P rbida ((a b c d wff) (h1 #"a /\ c -> b") (h2 #"a /\ d -> b") (h #"a /\ b -> (c <-> d)")) #"a -> (c <-> d)"
	'(bitr3d (syla bian2a h1) (bitrd (syla aneq1a h) (syla bian2a h2))))
(theorem P rbid ((a b c wff) (h1 #"b -> a") (h2 #"c -> a") (h #"a -> (b <-> c)")) #"b <-> c"
	'(bitr3 (bian2a h1) (bitr (aneq1a h) (bian2a h2))))
(theorem P bieqd ((a b c d e wff) (h1 #"a -> (b <-> c)") (h2 #"a -> (d <-> e)")) #"a -> ((b <-> d) <-> (c <-> e))"
	'(aneqd (imeqd h1 h2) (imeqd h2 h1)))
(theorem P bieq1d ((a b c d wff) (h #"a -> (b <-> c)")) #"a -> ((b <-> d) <-> (c <-> d))"
	'(bieqd h biidd))
(theorem P bieq2d ((a b c d wff) (h #"a -> (c <-> d)")) #"a -> ((b <-> c) <-> (b <-> d))"
	'(bieqd biidd h))
# MM1 `do (apply (register-eqd 'iff) '(bieqd bieq1d bieq2d))`: a tactic table no slice proof uses, dropped
(theorem P bieq ((a b c d wff)) #"(a <-> b) -> (c <-> d) -> ((a <-> c) <-> (b <-> d))"
	'(exp (bieqd anl anr)))
(theorem P bieq1 ((a b c wff)) #"(a <-> b) -> ((a <-> c) <-> (b <-> c))"
	'(bieq1d id))
(theorem P bieq2 ((a b c wff)) #"(b <-> c) -> ((a <-> b) <-> (a <-> c))"
	'(bieq2d id))
(theorem P impexp ((a b c wff)) #"(a /\ b -> c) <-> (a -> b -> c)"
	'(ibii (exp (exp (mpd (anim1 anr) anll))) (exp (mpd anrr (mpd anrl anl)))))
(theorem P impd ((a b c d wff) (h #"a -> b -> c -> d")) #"a -> b /\ c -> d"
	'(sylibr impexp h))
(theorem P expd ((a b c d wff) (h #"a -> b /\ c -> d")) #"a -> b -> c -> d"
	'(sylib impexp h))
(theorem P com12b ((a b c wff)) #"(a -> b -> c) <-> (b -> a -> c)"
	'(ibii (com23 id) (com23 id)))
# Disjunction: either `a` is true or `b` is true.
(def P or ((a b wff)) wff #"~a -> b")
(infixl P or #"\/" 30)
# made by MM1's derive-eq for `@_ def or`, transcribed from peano.mmu
(theorem P oreqd ((_G _a1 _a2 _b1 _b2 wff) (_ah #"_G -> (_a1 <-> _a2)") (_bh #"_G -> (_b1 <-> _b2)")) #"_G -> ((_a1 \/ _b1) <-> (_a2 \/ _b2))"
	'(imeqd (noteqd _ah) _bh))
(theorem P oreq ((_a1 _a2 _b1 _b2 wff)) #"(_a1 <-> _a2) -> ((_b1 <-> _b2) -> ((_a1 \/ _b1) <-> (_a2 \/ _b2)))"
	'(exp (oreqd anl anr)))
(theorem P oreq1d ((_G _a1 _a2 b wff) (_h #"_G -> (_a1 <-> _a2)")) #"_G -> ((_a1 \/ b) <-> (_a2 \/ b))"
	'(oreqd _h biidd))
(theorem P oreq1 ((_a1 _a2 b wff)) #"(_a1 <-> _a2) -> ((_a1 \/ b) <-> (_a2 \/ b))"
	'(oreq1d id))
(theorem P oreq2d ((_G a _b1 _b2 wff) (_h #"_G -> (_b1 <-> _b2)")) #"_G -> ((a \/ _b1) <-> (a \/ _b2))"
	'(oreqd biidd _h))
(theorem P oreq2 ((a _b1 _b2 wff)) #"(_b1 <-> _b2) -> ((a \/ _b1) <-> (a \/ _b2))"
	'(oreq2d id))
(theorem P orl ((a b wff)) #"a -> a \/ b"
	'absurdr)
(theorem P orr ((a b wff)) #"b -> a \/ b"
	'ax_1)
(theorem P eori ((a b c wff) (h1 #"a -> c") (h2 #"b -> c")) #"a \/ b -> c"
	'(casesd (a1i h1) (imim2i h2)))
(theorem P eord ((a b c d wff) (h1 #"a -> b -> d") (h2 #"a -> c -> d")) #"a -> b \/ c -> d"
	'(com12 (eori (com12 h1) (com12 h2))))
(theorem P eorda ((a b c d wff) (h1 #"a /\ b -> d") (h2 #"a /\ c -> d")) #"a -> b \/ c -> d"
	'(eord (exp h1) (exp h2)))
(theorem P orld ((a b c wff) (h #"a -> b")) #"a -> b \/ c"
	'(syl orl h))
(theorem P orrd ((a b c wff) (h #"a -> c")) #"a -> b \/ c"
	'(syl orr h))
(theorem P eor ((a b c wff)) #"(a -> c) -> (b -> c) -> a \/ b -> c"
	'(exp (eord anl anr)))
(theorem P orimd ((a b c d e wff) (h1 #"a -> b -> c") (h2 #"a -> d -> e")) #"a -> b \/ d -> c \/ e"
	'(eord (syl6 orl h1) (syl6 orr h2)))
(theorem P orim1d ((a b c d wff) (h #"a -> b -> c")) #"a -> b \/ d -> c \/ d"
	'(orimd h idd))
(theorem P orim2d ((a b c d wff) (h #"a -> c -> d")) #"a -> b \/ c -> b \/ d"
	'(orimd idd h))
(theorem P orim1 ((a b c wff)) #"(a -> b) -> a \/ c -> b \/ c"
	'(orim1d id))
(theorem P orim2 ((a b c wff)) #"(b -> c) -> a \/ b -> a \/ c"
	'(orim2d id))
(theorem P oreq1i ((a b c wff) (h #"a <-> b")) #"a \/ c <-> b \/ c"
	'(oreq1d id h))
(theorem P oreq2i ((a b c wff) (h #"b <-> c")) #"a \/ b <-> a \/ c"
	'(oreq2d id h))
(theorem P orim ((a b c d wff)) #"(a -> b) -> (c -> d) -> a \/ c -> b \/ d"
	'(exp (syld (anwl orim1) (anwr orim2))))
(theorem P oreqi ((a b c d wff) (h1 #"a <-> b") (h2 #"c <-> d")) #"a \/ c <-> b \/ d"
	'(bitr (oreq1i h1) (oreq2i h2)))
(theorem P orcom ((a b wff)) #"a \/ b -> b \/ a"
	'con1)
(theorem P orcomb ((a b wff)) #"a \/ b <-> b \/ a"
	'(ibii orcom orcom))
(theorem P or12 ((a b c wff)) #"a \/ (b \/ c) <-> b \/ (a \/ c)"
	'(bitr3 impexp (bitr (imeq1i ancomb) impexp)))
(theorem P orass ((a b c wff)) #"a \/ b \/ c <-> a \/ (b \/ c)"
	'(bitr orcomb (bitr or12 (oreq2 orcomb))))
(theorem P or4 ((a b c d wff)) #"(a \/ b) \/ (c \/ d) <-> (a \/ c) \/ (b \/ d)"
	'(bitr4 orass (bitr4 orass (oreq2 or12))))
(theorem P oridm ((a wff)) #"a \/ a <-> a"
	'(ibii (eor id id) orl))
(theorem P notan2 ((a b wff)) #"~(a /\ b) <-> a -> ~b"
	'(bicom notnot))
(theorem P notan ((a b wff)) #"~(a /\ b) <-> (~a \/ ~b)"
	'(bitr notan2 (imeq1i notnot)))
(theorem P notor ((a b wff)) #"~(a \/ b) <-> (~a /\ ~b)"
	'(con1b (bitr4 notan (oreqi notnot notnot))))
(theorem P iman ((a b wff)) #"a -> b <-> ~(a /\ ~b)"
	'(bitr4 (imeq2i notnot) notan2))
(theorem P imor ((a b c wff)) #"((a \/ b) -> c) <-> ((a -> c) /\ (b -> c))"
	'(ibii (iand (imim1i orl) (imim1i orr)) (imp eor)))
(theorem P andi ((a b c wff)) #"a /\ (b \/ c) <-> a /\ b \/ a /\ c"
	'(ibii (imp (orimd ian ian)) (eor (anim2 orl) (anim2 orr))))
(theorem P andir ((a b c wff)) #"(a \/ b) /\ c <-> a /\ c \/ b /\ c"
	'(bitr ancomb (bitr andi (oreqi ancomb ancomb))))
(theorem P ordi ((a b c wff)) #"a \/ (b /\ c) <-> (a \/ b) /\ (a \/ c)"
	'(ibii (iand (orim2 anl) (orim2 anr)) (com12 (animd mpcom mpcom))))
(theorem P ordir ((a b c wff)) #"(a /\ b) \/ c <-> (a \/ c) /\ (b \/ c)"
	'(bitr orcomb (bitr ordi (aneq orcomb orcomb))))
(theorem P oreq2a ((a b c wff)) #"(~a -> (b <-> c)) -> (a \/ b <-> a \/ c)"
	'imeq2a)
(theorem P oreq1a ((a b c wff)) #"(~c -> (a <-> b)) -> (a \/ c <-> b \/ c)"
	'(syl5bb orcomb (syl6bb orcomb oreq2a)))
(theorem P biim1a ((a b wff)) #"(~a -> b) -> (a -> b <-> b)"
	'(ibid (exp (casesd anr anl)) (a1i ax_1)))
(theorem P biim2a ((a b wff)) #"(b -> ~a) -> (a -> b <-> ~a)"
	'(ibid (exp (syl inot (imp imim2))) (a1i absurd)))
(theorem P bior1a ((a b wff)) #"(a -> b) -> (a \/ b <-> b)"
	'(sylbi (imeq1i notnot) biim1a))
(theorem P bior2a ((a b wff)) #"(b -> a) -> (a \/ b <-> a)"
	'(syl5bb orcomb bior1a))
(theorem P biim1 ((a b wff)) #"a -> (a -> b <-> b)"
	'(syl biim1a absurdr))
(theorem P biim2 ((a b wff)) #"~b -> (a -> b <-> ~a)"
	'(syl biim2a absurd))
(theorem P bior1 ((a b wff)) #"~a -> (a \/ b <-> b)"
	'(syl bior1a absurd))
(theorem P bior2 ((a b wff)) #"~b -> (a \/ b <-> a)"
	'(syl bior2a absurd))
(theorem P em ((p wff)) #"p \/ ~p"
	'id)
(theorem P emr ((p wff)) #"~p \/ p"
	'(orcom em))
(theorem P oriman ((a b wff)) #"(a <-> b) <-> (a \/ b -> a /\ b)"
	'(ibii (eorda (iand anr (imp bi1)) (iand (imp bi2) anr)) (ibida (anrd (imp (imim1i orl))) (anld (imp (imim1i orr))))))
(theorem P nbioran ((a b wff)) #"~(a <-> b) <-> (a \/ b) /\ ~(a /\ b)"
	'(mpbi con1bb (bitr2 oriman iman)))
# Selection: `ifp p a b` is equivalent to `a` if `p` is true,
# and equivalent to `b` if `p` is false.
(def P abstract ifp ((p a b wff)) wff #"p /\ a \/ ~p /\ b")
# made by MM1's derive-eq for `@_ def ifp`, transcribed from peano.mmu
(theorem P ifpeqd ((_G _p1 _p2 _a1 _a2 _b1 _b2 wff) (_ph #"_G -> (_p1 <-> _p2)") (_ah #"_G -> (_a1 <-> _a2)") (_bh #"_G -> (_b1 <-> _b2)")) #"_G -> ((ifp _p1 _a1 _b1) <-> (ifp _p2 _a2 _b2))"
	'(oreqd (aneqd _ph _ah) (aneqd (noteqd _ph) _bh)))
(theorem P ifpeq ((_p1 _p2 _a1 _a2 _b1 _b2 wff)) #"(_p1 <-> _p2) -> ((_a1 <-> _a2) -> ((_b1 <-> _b2) -> ((ifp _p1 _a1 _b1) <-> (ifp _p2 _a2 _b2))))"
	'(exp (exp (ifpeqd (anwl anl) (anwl anr) anr))))
(theorem P ifpeq1d ((_G _p1 _p2 a b wff) (_h #"_G -> (_p1 <-> _p2)")) #"_G -> ((ifp _p1 a b) <-> (ifp _p2 a b))"
	'(ifpeqd _h biidd biidd))
(theorem P ifpeq1 ((_p1 _p2 a b wff)) #"(_p1 <-> _p2) -> ((ifp _p1 a b) <-> (ifp _p2 a b))"
	'(ifpeq1d id))
(theorem P ifpeq2d ((_G p _a1 _a2 b wff) (_h #"_G -> (_a1 <-> _a2)")) #"_G -> ((ifp p _a1 b) <-> (ifp p _a2 b))"
	'(ifpeqd biidd _h biidd))
(theorem P ifpeq2 ((p _a1 _a2 b wff)) #"(_a1 <-> _a2) -> ((ifp p _a1 b) <-> (ifp p _a2 b))"
	'(ifpeq2d id))
(theorem P ifpeq3d ((_G p a _b1 _b2 wff) (_h #"_G -> (_b1 <-> _b2)")) #"_G -> ((ifp p a _b1) <-> (ifp p a _b2))"
	'(ifpeqd biidd biidd _h))
(theorem P ifpeq3 ((p a _b1 _b2 wff)) #"(_b1 <-> _b2) -> ((ifp p a _b1) <-> (ifp p a _b2))"
	'(ifpeq3d id))
(theorem P pub ifppos ((p a b wff)) #"p -> (ifp p a b <-> a)"
	'(bitrd (syl bior2 (con2 anl)) bian1))
(theorem P pub ifpneg ((p a b wff)) #"~p -> (ifp p a b <-> b)"
	'(bitrd (syl bior1 (con3 anl)) bian1))
(theorem P ifpid ((a p wff)) #"ifp p a a <-> a"
	'(cases ifppos ifpneg))
(theorem P ifpnot ((a b p wff)) #"ifp (~p) a b <-> ifp p b a"
	'(bitr4 orcomb (oreq1 (aneq1i notnot))))
(theorem P ifpan1 ((a b c p wff)) #"ifp p a b /\ c <-> ifp p (a /\ c) (b /\ c)"
	'(bitr andir (oreq anass anass)))
(theorem P ifpan2 ((a b c p wff)) #"c /\ ifp p a b <-> ifp p (c /\ a) (c /\ b)"
	'(bitr andi (oreq anlass anlass)))
(theorem P ifpor ((a b c d p wff)) #"ifp p (a \/ b) (c \/ d) <-> ifp p a c \/ ifp p b d"
	(let ((f (λ (x) `(bitr4d ,x (oreqd ,x ,x))))) `(cases ,(f 'ifppos) ,(f 'ifpneg))))
(theorem P ifpeq2a ((a1 a2 b p wff)) #"(p -> (a1 <-> a2)) -> (ifp p a1 b <-> ifp p a2 b)"
	'(oreq1d aneq2a))
(theorem P ifpeq3a ((a b1 b2 p wff)) #"(~p -> (b1 <-> b2)) -> (ifp p a b1 <-> ifp p a b2)"
	'(oreq2d aneq2a))
(theorem P ifptreq ((G a p p0 p1 q0 q1 wff) (h #"G -> (p <-> ifp a p0 p1)") (h0 #"G /\ a -> (p0 <-> q0)") (h1 #"G /\ ~a -> (p1 <-> q1)")) #"G -> (p <-> ifp a q0 q1)"
	'(bitrd h (bitrd (syl ifpeq2a (exp h0)) (syl ifpeq3a (exp h1)))))
(theorem P ifppos2 ((a b c wff)) #"b -> (ifp a b c <-> a \/ c)"
	'(syl6bb (oreq2a bian1) (oreq1d bian2)))
(theorem P ifppos3 ((a b c wff)) #"c -> (ifp a b c <-> ~a \/ b)"
	'(syl5bbr ifpnot ifppos2))
(theorem P ifpneg3 ((a b c wff)) #"~c -> (ifp a b c <-> a /\ b)"
	'(syl bior2 (con3 anr)))
(theorem P ifpneg2 ((a b c wff)) #"~b -> (ifp a b c <-> ~a /\ c)"
	'(syl5bbr ifpnot ifpneg3))
# The constant `true`.
(term P tru () wff)
(prefix P tru #"T." max)
# `true` is true.
(axiom P itru () #"T.")
# The constant `false`.
# MM1 annotation `@(add-eval)`: an evaluator no slice proof uses, dropped
(def P fal () wff #"~T.")
(prefix P fal #"F." max)
# MM1 `do (add-axiom-set! 'axs_prop_calc "Propositional calculus" '(ax_1 ax_2 ax_3 ax_mp itru))`: a tactic table no slice proof uses, dropped
(theorem P trud ((a wff) (h #"T. -> a")) #"a"
	'(h itru))
(theorem P eqtru ((a wff)) #"(a <-> T.) <-> a"
	'(ibii (mpbiri itru id) (bithd id (a1i itru))))
(theorem P notfal () #"~F."
	'(notnot1 itru))
(theorem P efal ((a wff)) #"F. -> a"
	'(absurd notfal))
(theorem P imfal ((a wff)) #"(a -> F.) <-> ~a"
	'(ibii (mpi notfal con3) absurd))
(theorem P eqfal ((a wff)) #"(a <-> F.) <-> ~a"
	'(bitr (bian2 efal) imfal))
(theorem P neqfal ((a wff)) #"(~a <-> F.) <-> a"
	'(bitr4 eqfal notnot))
# The sort of natural numbers, or nonnegative integers.
# In Peano Arithmetic this is the domain of discourse,
# the basic sort over which quantifiers range.

(define main (proof-main P))
