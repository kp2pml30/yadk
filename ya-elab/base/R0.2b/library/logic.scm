# Transpiled from R0.2b/library/logic.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2b library logic)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2b basis set) F) R0.2b/basis/set:))
	(export F foldl foldl%m)
	(begin
		(define F (unit "R0.2b/library/logic.mm1"))
		(import-unit F R0.2b/basis/set:F)
		# verb: an MM1 tactic, ported by hand in (core mm1)
		# fresh: an MM1 tactic, ported by hand in (core mm1)
		# refine-extra-args: an MM1 tactic, ported by hand in (core mm1)
		(set-option F extra-args refine-extra-args)
		(define (foldl l z s) (if (null? l) z (foldl (cdr l) (s z (car l)) s)))
		(define (foldl%m l z s)
			(mm1-lazy
				(if (null? l) (tac-return z)
					(tac-bind (mm1-call s z (car l)) (lambda (%v1) (foldl%m (cdr l) %v1 s))))))
		(theorem F La1i ((a b wff) (h #"b")) #"a -> b"
			'(ax_1 h))
		(theorem F La2i ((a b c wff) (h #"a -> b -> c")) #"(a -> b) -> (a -> c)"
			'(ax_2 h))
		(theorem F Lmpd ((a b c wff) (h1 #"a -> b") (h2 #"a -> b -> c")) #"a -> c"
			'(ax_2 h2 h1))
		(theorem F mpi ((a b c wff) (h1 #"b") (h2 #"a -> b -> c")) #"a -> c"
			'(Lmpd (La1i h1) h2))
		(theorem F Lid ((a wff)) #"a -> a"
			'(Lmpd (! ax_1 _ a) ax_1))
		(theorem F idd ((a b wff)) #"a -> b -> b"
			'(La1i Lid))
		(theorem F Lsyl ((a b c wff) (h1 #"b -> c") (h2 #"a -> b")) #"a -> c"
			'(Lmpd h2 (La1i h1)))
		(theorem F rsyl ((a b c wff) (h1 #"a -> b") (h2 #"b -> c")) #"a -> c"
			'(Lsyl h2 h1))
		(theorem F a1d ((a b c wff) (h #"a -> b")) #"a -> c -> b"
			'(Lsyl ax_1 h))
		(theorem F La2d ((a b c d wff) (h #"a -> b -> c -> d")) #"a -> (b -> c) -> (b -> d)"
			'(Lsyl ax_2 h))
		(theorem F a3d ((a b c wff) (h #"a -> ~b -> ~c")) #"a -> c -> b"
			'(Lsyl ax_3 h))
		(theorem F sylc ((a b c d wff) (h #"b -> c -> d") (h1 #"a -> b") (h2 #"a -> c")) #"a -> d"
			'(Lmpd h2 @ Lsyl h h1))
		(theorem F syld ((a b c d wff) (h1 #"a -> b -> c") (h2 #"a -> c -> d")) #"a -> b -> d"
			'(Lmpd h1 @ La2d @ a1d h2))
		(theorem F syl5 ((a b c d wff) (h1 #"b -> c") (h2 #"a -> c -> d")) #"a -> b -> d"
			'(syld (La1i h1) h2))
		(theorem F syl6 ((a b c d wff) (h1 #"c -> d") (h2 #"a -> b -> c")) #"a -> b -> d"
			'(syld h2 (La1i h1)))
		(theorem F Limim2 ((a b c wff)) #"(b -> c) -> (a -> b) -> (a -> c)"
			'(La2d ax_1))
		(theorem F imim2i ((a b c wff) (h #"b -> c")) #"(a -> b) -> (a -> c)"
			'(Limim2 h))
		(theorem F imim2d ((a b c d wff) (h #"a -> c -> d")) #"a -> (b -> c) -> (b -> d)"
			'(Lsyl Limim2 h))
		(theorem F absurd ((a b wff)) #"~a -> a -> b"
			'(a3d ax_1))
		(theorem F Lcom12 ((a b c wff) (h #"a -> b -> c")) #"b -> a -> c"
			'(Lsyl (La2i h) ax_1))
		(theorem F Lmpcom ((a b wff)) #"a -> (a -> b) -> b"
			'(Lcom12 Lid))
		(theorem F com23 ((a b c d wff) (h #"a -> b -> c -> d")) #"a -> c -> b -> d"
			'(Lsyl (Lcom12 @ imim2d Lmpcom) h))
		(theorem F eimd ((a b c d wff) (h1 #"a -> b") (h2 #"a -> c -> d")) #"a -> (b -> c) -> d"
			'(syld (rsyl h1 Lmpcom) h2))
		(theorem F absurdr ((a b wff)) #"a -> ~a -> b"
			'(Lcom12 absurd))
		(theorem F imim1 ((a b c wff)) #"(a -> b) -> (b -> c) -> (a -> c)"
			'(Lcom12 Limim2))
		(theorem F imim1i ((a b c wff) (h #"a -> b")) #"(b -> c) -> (a -> c)"
			'(imim1 h))
		(theorem F imim1d ((a b c d wff) (h #"a -> b -> c")) #"a -> (c -> d) -> (b -> d)"
			'(Lsyl imim1 h))
		(theorem F imimd ((a b c d e wff) (h1 #"a -> b -> c") (h2 #"a -> d -> e"))
			#"a -> (c -> d) -> (b -> e)"
			'(syld (imim1d h1) (imim2d h2)))
		(theorem F imim ((a b c d wff)) #"(a -> b) -> (c -> d) -> (b -> c) -> (a -> d)"
			'(syl5 Limim2 (imim2d imim1)))
		(theorem F Limidm ((a b wff)) #"(a -> a -> b) -> a -> b"
			'(La2i Lmpcom))
		(theorem F eim ((a b c wff)) #"a -> (b -> c) -> (a -> b) -> c"
			'(imim1d Lmpcom))
		(theorem F contra ((a wff)) #"(~a -> a) -> a"
			'(Limidm (a3d (La2i absurd))))
		(theorem F dne ((a wff)) #"~~a -> a"
			'(Lsyl contra absurd))
		(theorem F inot ((a wff)) #"(a -> ~a) -> ~a"
			'(Lsyl contra (imim1 dne)))
		(theorem F Lcon2 ((a b wff)) #"(a -> ~b) -> (b -> ~a)"
			'(a3d (syl5 dne Lid)))
		(theorem F notnot1 ((a wff)) #"a -> ~~a"
			'(Lcon2 Lid))
		(theorem F con3 ((a b wff)) #"(a -> b) -> (~b -> ~a)"
			'(Lsyl Lcon2 (imim2i notnot1)))
		(theorem F Lcon1 ((a b wff)) #"(~a -> b) -> (~b -> a)"
			'(a3d (imim2i notnot1)))
		(theorem F cases ((a b wff) (h1 #"a -> b") (h2 #"~a -> b")) #"b"
			'(contra @ Lsyl h1 @ Lcon1 h2))
		(theorem F casesd ((a b c wff) (h1 #"a -> b -> c") (h2 #"a -> ~b -> c")) #"a -> c"
			'(cases (Lcom12 h1) (Lcom12 h2)))
		(theorem F con1d ((a b c wff) (h #"a -> ~b -> c")) #"a -> ~c -> b"
			'(Lsyl Lcon1 h))
		(theorem F con2d ((a b c wff) (h #"a -> b -> ~c")) #"a -> c -> ~b"
			'(Lsyl Lcon2 h))
		(theorem F con3d ((a b c wff) (h #"a -> b -> c")) #"a -> ~c -> ~b"
			'(Lsyl con3 h))
		(theorem F con4d ((a b c wff) (h #"a -> ~b -> ~c")) #"a -> c -> b"
			'(Lsyl ax_3 h))
		(theorem F mt ((a b wff) (h1 #"b -> a") (h2 #"~a")) #"~b"
			'(con3 h1 h2))
		(theorem F mt2 ((a b wff) (h1 #"b -> ~a") (h2 #"a")) #"~b"
			'(Lcon2 h1 h2))
		(theorem F mtd ((a b c wff) (h1 #"a -> ~b") (h2 #"a -> c -> b")) #"a -> ~c"
			'(Lmpd h1 (con3d h2)))
		(theorem F mti ((a b c wff) (h1 #"~b") (h2 #"a -> c -> b")) #"a -> ~c"
			'(mtd (La1i h1) h2))
		(theorem F mt2d ((a b c wff) (h1 #"a -> c") (h2 #"a -> b -> ~c")) #"a -> ~b"
			'(sylc Lcon2 h2 h1))
		(theorem F anl ((a b wff)) #"a /\ b -> a"
			'(Lcon1 absurd))
		(theorem F anr ((a b wff)) #"a /\ b -> b"
			'(Lcon1 ax_1))
		(theorem F anli ((a b wff) (h #"a /\ b")) #"a"
			'(anl h))
		(theorem F anri ((a b wff) (h #"a /\ b")) #"b"
			'(anr h))
		(theorem F ian ((a b wff)) #"a -> b -> a /\ b"
			'(con2d Lmpcom))
		(theorem F iand ((a b c wff) (h1 #"a -> b") (h2 #"a -> c")) #"a -> b /\ c"
			'(sylc ian h1 h2))
		(theorem F anld ((a b c wff) (h #"a -> b /\ c")) #"a -> b"
			'(Lsyl anl h))
		(theorem F anrd ((a b c wff) (h #"a -> b /\ c")) #"a -> c"
			'(Lsyl anr h))
		(theorem F iani ((a b wff) (h1 #"a") (h2 #"b")) #"a /\ b"
			'(ian h1 h2))
		(theorem F anwl ((a b c wff) (h #"a -> c")) #"a /\ b -> c"
			'(Lsyl h anl))
		(theorem F anwr ((a b c wff) (h #"b -> c")) #"a /\ b -> c"
			'(Lsyl h anr))
		(theorem F anll ((a b c wff)) #"a /\ b /\ c -> a"
			'(anwl anl))
		(theorem F anlr ((a b c wff)) #"a /\ b /\ c -> b"
			'(anwl anr))
		(theorem F anrl ((a b c wff)) #"a /\ (b /\ c) -> b"
			'(anwr anl))
		(theorem F anrr ((a b c wff)) #"a /\ (b /\ c) -> c"
			'(anwr anr))
		(theorem F anwll ((a b c d wff) (h #"a -> d")) #"a /\ b /\ c -> d"
			'(anwl (anwl h)))
		(theorem F anw3l ((a b c d e wff) (h #"a -> e")) #"a /\ b /\ c /\ d -> e"
			'(anwll (anwl h)))
		(theorem F anw4l ((a b c d e f wff) (h #"a -> f")) #"a /\ b /\ c /\ d /\ e -> f"
			'(anw3l (anwl h)))
		(theorem F anw5l ((a b c d e f g wff) (h #"a -> g")) #"a /\ b /\ c /\ d /\ e /\ f -> g"
			'(anw4l (anwl h)))
		(theorem F anw6l ((a b c d e f g h wff) (x #"a -> h")) #"a /\ b /\ c /\ d /\ e /\ f /\ g -> h"
			'(anw5l (anwl x)))
		(theorem F anw7l ((a b c d e f g h i wff) (x #"a -> i")) #"a /\ b /\ c /\ d /\ e /\ f /\ g /\ h -> i"
			'(anw6l (anwl x)))
		(theorem F anllr ((a b c d wff)) #"a /\ b /\ c /\ d -> b"
			'(anwll anr))
		(theorem F an3l ((a b c d wff)) #"a /\ b /\ c /\ d -> a"
			'(anwll anl))
		(theorem F an3lr ((a b c d e wff)) #"a /\ b /\ c /\ d /\ e -> b"
			'(anwl anllr))
		(theorem F an4l ((a b c d e wff)) #"a /\ b /\ c /\ d /\ e -> a"
			'(anwl an3l))
		(theorem F an4lr ((a b c d e f wff)) #"a /\ b /\ c /\ d /\ e /\ f -> b"
			'(anwl an3lr))
		(theorem F an5l ((a b c d e f wff)) #"a /\ b /\ c /\ d /\ e /\ f -> a"
			'(anwl an4l))
		(theorem F an5lr ((a b c d e f g wff)) #"a /\ b /\ c /\ d /\ e /\ f /\ g -> b"
			'(anwl an4lr))
		(theorem F an6l ((a b c d e f g wff)) #"a /\ b /\ c /\ d /\ e /\ f /\ g -> a"
			'(anwl an5l))
		(theorem F an6lr ((a b c d e f g h wff)) #"a /\ b /\ c /\ d /\ e /\ f /\ g /\ h -> b"
			'(anwl an5lr))
		(theorem F imp ((a b c wff) (h #"a -> b -> c")) #"a /\ b -> c"
			'(sylc h anl anr))
		(theorem F exp ((a b c wff) (h #"a /\ b -> c")) #"a -> b -> c"
			'(syl6 h ian))
		(theorem F impcom ((a b c wff) (h #"a -> b -> c")) #"b /\ a -> c"
			'(imp (Lcom12 h)))
		(theorem F expcom ((a b c wff) (h #"a /\ b -> c")) #"b -> a -> c"
			'(Lcom12 (exp h)))
		(theorem F syla ((a b c d wff) (h1 #"(b -> c) -> d") (h2 #"a /\ b -> c")) #"a -> d"
			'(Lsyl h1 @ exp h2))
		(theorem F sylan ((a b c d wff) (h #"b /\ c -> d") (h1 #"a -> b") (h2 #"a -> c")) #"a -> d"
			'(Lsyl h @ iand h1 h2))
		(theorem F animd ((a b c d e wff) (h1 #"a -> b -> c") (h2 #"a -> d -> e")) #"a -> b /\ d -> c /\ e"
			'(exp (iand (imp (syl5 anl h1)) (imp (syl5 anr h2)))))
		(theorem F anim1d ((a b c d wff) (h #"a -> b -> c")) #"a -> b /\ d -> c /\ d"
			'(animd h idd))
		(theorem F anim2d ((a b c d wff) (h #"a -> c -> d")) #"a -> b /\ c -> b /\ d"
			'(animd idd h))
		(theorem F anim1 ((a b c wff)) #"(a -> b) -> a /\ c -> b /\ c"
			'(anim1d Lid))
		(theorem F anim2 ((a b c wff)) #"(b -> c) -> a /\ b -> a /\ c"
			'(anim2d Lid))
		(theorem F anim ((a b c d wff)) #"(a -> b) -> (c -> d) -> a /\ c -> b /\ d"
			'(exp @ syld (anim1d anl) (anim2d anr)))
		(theorem F anim2a ((a b c wff)) #"(a -> b -> c) -> (a /\ b -> a /\ c)"
			'(exp @ iand anrl @ Lmpd anrr @ Lmpd anrl anl))
		(theorem F ancom ((a b wff)) #"a /\ b -> b /\ a"
			'(iand anr anl))
		(theorem F anrasss ((a b c d wff) (h #"a /\ b /\ c -> d")) #"a /\ c /\ b -> d"
			'(sylan h (iand anll anr) anlr))
		(theorem F anim1a ((a b c wff)) #"(a -> b -> c) -> (b /\ a -> c /\ a)"
			'(syl6 ancom @ syl5 ancom anim2a))
		(theorem F casesda ((a b c wff) (h1 #"a /\ b -> c") (h2 #"a /\ ~b -> c")) #"a -> c"
			'(casesd (exp h1) (exp h2)))
		(theorem F inotda ((a b wff) (h #"a /\ b -> ~b")) #"a -> ~b"
			'(syla inot h))
		(theorem F mpand ((a b c wff) (h1 #"a -> b") (h2 #"a /\ b -> c")) #"a -> c"
			'(Lmpd h1 (exp h2)))
		(theorem F mtand ((a b c wff) (h1 #"a -> ~b") (h2 #"a /\ c -> b")) #"a -> ~c"
			'(mtd h1 (exp h2)))
		(theorem F mtani ((a b c wff) (h1 #"~b") (h2 #"a /\ c -> b")) #"a -> ~c"
			'(mtand (La1i h1) h2))
		(theorem F Lbi1 ((a b wff)) #"(a <-> b) -> a -> b"
			'anl)
		(theorem F bi1i ((a b wff) (h #"a <-> b")) #"a -> b"
			'(Lbi1 h))
		(theorem F bi1d ((a b c wff) (h #"a -> (b <-> c)")) #"a -> b -> c"
			'(Lsyl Lbi1 h))
		(theorem F bi1a ((a b c wff) (h #"a -> (b <-> c)")) #"a /\ b -> c"
			'(imp @ bi1d h))
		(theorem F Lbi2 ((a b wff)) #"(a <-> b) -> b -> a"
			'anr)
		(theorem F bi2i ((a b wff) (h #"a <-> b")) #"b -> a"
			'(Lbi2 h))
		(theorem F bi2d ((a b c wff) (h #"a -> (b <-> c)")) #"a -> c -> b"
			'(Lsyl Lbi2 h))
		(theorem F bi2a ((a b c wff) (h #"a -> (b <-> c)")) #"a /\ c -> b"
			'(imp @ bi2d h))
		(theorem F ibii ((a b wff) (h1 #"a -> b") (h2 #"b -> a")) #"a <-> b"
			'(iani h1 h2))
		(theorem F ibid ((a b c wff) (h1 #"a -> b -> c") (h2 #"a -> c -> b")) #"a -> (b <-> c)"
			'(iand h1 h2))
		(theorem F ibida ((a b c wff) (h1 #"a /\ b -> c") (h2 #"a /\ c -> b")) #"a -> (b <-> c)"
			'(ibid (exp h1) (exp h2)))
		(theorem F Lbiid ((a wff)) #"a <-> a"
			'(ibii Lid Lid))
		(theorem F biidd ((a b wff)) #"a -> (b <-> b)"
			'(La1i Lbiid))
		(theorem F mpbi ((a b wff) (h1 #"a <-> b") (h2 #"a")) #"b"
			'(bi1i h1 h2))
		(theorem F mpbir ((a b wff) (h1 #"b <-> a") (h2 #"a")) #"b"
			'(bi2i h1 h2))
		(theorem F mpbid ((a b c wff) (h1 #"a -> (b <-> c)") (h2 #"a -> b")) #"a -> c"
			'(Lmpd h2 (bi1d h1)))
		(theorem F mpbird ((a b c wff) (h1 #"a -> (c <-> b)") (h2 #"a -> b")) #"a -> c"
			'(Lmpd h2 (bi2d h1)))
		(theorem F mpbii ((a b c wff) (h1 #"b") (h2 #"a -> (b <-> c)")) #"a -> c"
			'(mpbid h2 (La1i h1)))
		(theorem F mpbiri ((a b c wff) (h1 #"b") (h2 #"a -> (c <-> b)")) #"a -> c"
			'(mpbird h2 (La1i h1)))
		(theorem F mtbi ((a b wff) (h1 #"a <-> b") (h2 #"~a")) #"~b"
			'(mt (Lbi2 h1) h2))
		(theorem F mtbir ((a b wff) (h1 #"b <-> a") (h2 #"~a")) #"~b"
			'(mt (Lbi1 h1) h2))
		(theorem F mtbid ((a b c wff) (h1 #"a -> (b <-> c)") (h2 #"a -> ~b")) #"a -> ~c"
			'(mtd h2 (bi2d h1)))
		(theorem F mtbird ((a b c wff) (h1 #"a -> (c <-> b)") (h2 #"a -> ~b")) #"a -> ~c"
			'(mtd h2 (bi1d h1)))
		(theorem F con1b ((a b wff)) #"(~a <-> b) -> (~b <-> a)"
			'(ibid (con1d Lbi1) (con2d Lbi2)))
		(theorem F con2b ((a b wff)) #"(a <-> ~b) -> (b <-> ~a)"
			'(ibid (con2d Lbi1) (con1d Lbi2)))
		(theorem F con3b ((a b wff)) #"(a <-> b) -> (~a <-> ~b)"
			'(ibid (con3d Lbi2) (con3d Lbi1)))
		(theorem F con4b ((a b wff)) #"(~a <-> ~b) -> (a <-> b)"
			'(ibid (con4d Lbi2) (con4d Lbi1)))
		(theorem F con1bb ((a b wff)) #"(~a <-> b) <-> (~b <-> a)"
			'(ibii con1b con1b))
		(theorem F con2bb ((a b wff)) #"(a <-> ~b) <-> (b <-> ~a)"
			'(ibii con2b con2b))
		(theorem F con3bb ((a b wff)) #"(a <-> b) <-> (~a <-> ~b)"
			'(ibii con3b con4b))
		(theorem F con1bi ((a b wff)) #"(~a -> b) <-> (~b -> a)"
			'(ibii Lcon1 Lcon1))
		(theorem F con2bi ((a b wff)) #"(a -> ~b) <-> (b -> ~a)"
			'(ibii Lcon2 Lcon2))
		(theorem F con3bi ((a b wff)) #"(a -> b) <-> (~b -> ~a)"
			'(ibii con3 ax_3))
		(theorem F notnot ((a wff)) #"a <-> ~~a"
			'(ibii notnot1 dne))
		(theorem F bithd ((a b c wff) (h1 #"a -> b") (h2 #"a -> c")) #"a -> (b <-> c)"
			'(ibid (a1d h2) (a1d h1)))
		(theorem F binthd ((a b c wff) (h1 #"a -> ~b") (h2 #"a -> ~c")) #"a -> (b <-> c)"
			'(Lsyl con4b @ bithd h1 h2))
		(theorem F bith ((a b wff)) #"a -> b -> (a <-> b)"
			'(exp @ bithd anl anr))
		(theorem F binth ((a b wff)) #"~a -> ~b -> (a <-> b)"
			'(exp @ binthd anl anr))
		(theorem F bicom ((a b wff)) #"(a <-> b) -> (b <-> a)"
			'(ibid Lbi2 Lbi1))
		(theorem F bicomb ((a b wff)) #"(a <-> b) <-> (b <-> a)"
			'(ibii bicom bicom))
		(theorem F bicomd ((a b c wff) (h #"a -> (b <-> c)")) #"a -> (c <-> b)"
			'(Lsyl bicom h))
		(theorem F bitrd ((a b c d wff) (h1 #"a -> (b <-> c)") (h2 #"a -> (c <-> d)")) #"a -> (b <-> d)"
			'(ibid (syld (bi1d h1) (bi1d h2)) (syld (bi2d h2) (bi2d h1))))
		(theorem F bitr2d ((a b c d wff) (h1 #"a -> (b <-> c)") (h2 #"a -> (c <-> d)")) #"a -> (d <-> b)"
			'(bicomd (bitrd h1 h2)))
		(theorem F bitr3d ((a b c d wff) (h1 #"a -> (c <-> b)") (h2 #"a -> (c <-> d)")) #"a -> (b <-> d)"
			'(bitrd (bicomd h1) h2))
		(theorem F bitr4d ((a b c d wff) (h1 #"a -> (b <-> c)") (h2 #"a -> (d <-> c)")) #"a -> (b <-> d)"
			'(bitrd h1 (bicomd h2)))
		(theorem F bitr ((a b c wff)) #"(a <-> b) -> (b <-> c) -> (a <-> c)"
			'(exp (bitrd anl anr)))
		(theorem F bitr2 ((a b c wff)) #"(a <-> b) -> (b <-> c) -> (c <-> a)"
			'(exp (bitr2d anl anr)))
		(theorem F bitr3 ((a b c wff)) #"(b <-> a) -> (b <-> c) -> (a <-> c)"
			'(exp (bitr3d anl anr)))
		(theorem F bitr4 ((a b c wff)) #"(a <-> b) -> (c <-> b) -> (a <-> c)"
			'(exp (bitr4d anl anr)))
		(theorem F sylib ((a b c wff) (h1 #"b <-> c") (h2 #"a -> b")) #"a -> c"
			'(Lsyl (bi1i h1) h2))
		(theorem F sylibr ((a b c wff) (h1 #"c <-> b") (h2 #"a -> b")) #"a -> c"
			'(Lsyl (bi2i h1) h2))
		(theorem F sylbi ((a b c wff) (h1 #"a <-> b") (h2 #"b -> c")) #"a -> c"
			'(Lsyl h2 (bi1i h1)))
		(theorem F sylbir ((a b c wff) (h1 #"b <-> a") (h2 #"b -> c")) #"a -> c"
			'(Lsyl h2 (bi2i h1)))
		(theorem F syl5bb ((a b c d wff) (h1 #"b <-> c") (h2 #"a -> (c <-> d)")) #"a -> (b <-> d)"
			'(bitrd (La1i h1) h2))
		(theorem F syl5bbr ((a b c d wff) (h1 #"c <-> b") (h2 #"a -> (c <-> d)")) #"a -> (b <-> d)"
			'(syl5bb (bicom h1) h2))
		(theorem F syl6bb ((a b c d wff) (h1 #"c <-> d") (h2 #"a -> (b <-> c)")) #"a -> (b <-> d)"
			'(bitrd h2 (La1i h1)))
		(theorem F syl6bbr ((a b c d wff) (h1 #"d <-> c") (h2 #"a -> (b <-> c)")) #"a -> (b <-> d)"
			'(syl6bb (bicom h1) h2))
		(theorem F syl5bi ((a b c d wff) (h1 #"b <-> c") (h2 #"a -> c -> d")) #"a -> b -> d"
			'(syl5 (Lbi1 h1) h2))
		(theorem F syl5bir ((a b c d wff) (h1 #"c <-> b") (h2 #"a -> c -> d")) #"a -> b -> d"
			'(syl5bi (bicom h1) h2))
		(theorem F syl6ib ((a b c d wff) (h1 #"c <-> d") (h2 #"a -> b -> c")) #"a -> b -> d"
			'(syl6 (Lbi1 h1) h2))
		(theorem F syl6ibr ((a b c d wff) (h1 #"d <-> c") (h2 #"a -> b -> c")) #"a -> b -> d"
			'(syl6 (Lbi2 h1) h2))
		(theorem F syl5ibrcom ((a b c d wff) (h1 #"c -> (b <-> d)") (h2 #"a -> d")) #"a -> c -> b"
			'(Lcom12 @ syl5 h2 (bi2d h1)))
		(theorem F syl5ibcom ((a b c d wff) (h1 #"c -> (b <-> d)") (h2 #"a -> b")) #"a -> c -> d"
			'(syl5ibrcom (bicomd h1) h2))
		(theorem F sylbid ((a b c d wff) (h1 #"a -> (b <-> c)") (h2 #"a -> c -> d")) #"a -> b -> d"
			'(syld (bi1d h1) h2))
		(theorem F sylibd ((a b c d wff) (h1 #"a -> b -> c") (h2 #"a -> (c <-> d)")) #"a -> b -> d"
			'(syld h1 (bi1d h2)))
		(theorem F sylbird ((a b c d wff) (h1 #"a -> (c <-> b)") (h2 #"a -> c -> d")) #"a -> b -> d"
			'(syld (bi2d h1) h2))
		(theorem F sylibrd ((a b c d wff) (h1 #"a -> b -> c") (h2 #"a -> (d <-> c)")) #"a -> b -> d"
			'(syld h1 (bi2d h2)))
		(theorem F bitr3g ((a b c d e wff) (h1 #"b <-> d") (h2 #"c <-> e") (h #"a -> (b <-> c)"))
			#"a -> (d <-> e)"
			'(syl5bb (bicom h1) @ syl6bb h2 h))
		(theorem F bitr4g ((a b c d e wff) (h1 #"d <-> b") (h2 #"e <-> c") (h #"a -> (b <-> c)"))
			#"a -> (d <-> e)"
			'(syl5bb h1 @ syl6bb (bicom h2) h))
		(theorem F bitr3gi ((a b c d wff) (h1 #"a <-> c") (h2 #"b <-> d") (h #"a <-> b")) #"c <-> d"
			'(bitr3 h1 @ bitr h h2))
		(theorem F bitr4gi ((a b c d wff) (h1 #"c <-> a") (h2 #"d <-> b") (h #"a <-> b")) #"c <-> d"
			'(bitr h1 @ bitr4 h h2))
		(theorem F impbi ((a b c wff) (h #"a -> (b <-> c)")) #"a /\ b -> c"
			'(imp @ bi1d h))
		(theorem F impbir ((a b c wff) (h #"a -> (c <-> b)")) #"a /\ b -> c"
			'(imp @ bi2d h))
		(theorem F ancomb ((a b wff)) #"a /\ b <-> b /\ a"
			'(ibii ancom ancom))
		(theorem F anass ((a b c wff)) #"a /\ b /\ c <-> a /\ (b /\ c)"
			'(ibii (iand anll (anim1 anr)) (iand (anim2 anl) anrr)))
		(theorem F bian2a ((a b wff)) #"(a -> b) -> (a /\ b <-> a)"
			'(ibid (La1i anl) (La2i ian)))
		(theorem F bian1a ((a b wff)) #"(b -> a) -> (a /\ b <-> b)"
			'(syl5bb ancomb bian2a))
		(theorem F bian1 ((a b wff)) #"a -> (a /\ b <-> b)"
			'(Lsyl bian1a ax_1))
		(theorem F bian2 ((a b wff)) #"b -> (a /\ b <-> a)"
			'(Lsyl bian2a ax_1))
		(theorem F bibi1 ((a b wff)) #"a -> ((a <-> b) <-> b)"
			'(ibid (Lcom12 Lbi1) bith))
		(theorem F bibi2 ((a b wff)) #"b -> ((a <-> b) <-> a)"
			'(syl5bb bicomb bibi1))
		(theorem F noteq ((a b wff)) #"(a <-> b) -> (~a <-> ~b)"
			'con3b)
		(theorem F noteqi ((a b wff) (h #"a <-> b")) #"~a <-> ~b"
			'(noteq h))
		(theorem F noteqd ((a b c wff) (h #"a -> (b <-> c)")) #"a -> (~b <-> ~c)"
			'(Lsyl noteq h))
		(theorem F imeqd ((a b c d e wff) (h1 #"a -> (b <-> c)") (h2 #"a -> (d <-> e)"))
			#"a -> (b -> d <-> c -> e)"
			'(ibid (imimd (bi2d h1) (bi1d h2)) (imimd (bi1d h1) (bi2d h2))))
		(theorem F bibin1 ((a b wff)) #"~a -> ((a <-> b) <-> ~b)"
			'(ibid (Lcom12 @ bi1d noteq) binth))
		(theorem F bibin2 ((a b wff)) #"~b -> ((a <-> b) <-> ~a)"
			'(syl5bb bicomb bibin1))
		(theorem F imeq1d ((a b c d wff) (h #"a -> (b <-> c)")) #"a -> (b -> d <-> c -> d)"
			'(imeqd h biidd))
		(theorem F imeq2d ((a b c d wff) (h #"a -> (c <-> d)")) #"a -> (b -> c <-> b -> d)"
			'(imeqd biidd h))
		(theorem F imeq1i ((a b c wff) (h #"a <-> b")) #"a -> c <-> b -> c"
			'(imeq1d Lid h))
		(theorem F imeq2i ((a b c wff) (h #"b <-> c")) #"a -> b <-> a -> c"
			'(imeq2d Lid h))
		(theorem F imeqi ((a b c d wff) (h1 #"a <-> b") (h2 #"c <-> d")) #"a -> c <-> b -> d"
			'(bitr (imeq1i h1) (imeq2i h2)))
		(theorem F aneqd ((a b c d e wff) (h1 #"a -> (b <-> c)") (h2 #"a -> (d <-> e)"))
			#"a -> (b /\ d <-> c /\ e)"
			'(ibid (animd (bi1d h1) (bi1d h2)) (animd (bi2d h1) (bi2d h2))))
		(theorem F imeq2a ((a b c wff)) #"(a -> (b <-> c)) -> (a -> b <-> a -> c)"
			'(ibid (La2d @ imim2i Lbi1) (La2d @ imim2i Lbi2)))
		(theorem F imeq1a ((a b c wff)) #"(~c -> (a <-> b)) -> (a -> c <-> b -> c)"
			'(bitr4g con3bi con3bi @ Lsyl imeq2a @ imim2i noteq))
		(theorem F imeq2da ((G a b c wff) (h #"G /\ a -> (b <-> c)")) #"G -> (a -> b <-> a -> c)"
			'(Lsyl imeq2a @ exp h))
		(theorem F aneq1d ((a b c d wff) (h #"a -> (b <-> c)")) #"a -> (b /\ d <-> c /\ d)"
			'(aneqd h biidd))
		(theorem F aneq2d ((a b c d wff) (h #"a -> (c <-> d)")) #"a -> (b /\ c <-> b /\ d)"
			'(aneqd biidd h))
		(theorem F aneq ((a b c d wff)) #"(a <-> b) -> (c <-> d) -> (a /\ c <-> b /\ d)"
			'(exp @ aneqd anl anr))
		(theorem F aneq1i ((a b c wff) (h #"a <-> b")) #"a /\ c <-> b /\ c"
			'(aneq1d Lid h))
		(theorem F aneq2i ((a b c wff) (h #"b <-> c")) #"a /\ b <-> a /\ c"
			'(aneq2d Lid h))
		(theorem F aneq2a ((a b c wff)) #"(a -> (b <-> c)) -> (a /\ b <-> a /\ c)"
			'(ibid (Lsyl anim2a @ imim2i Lbi1) (Lsyl anim2a @ imim2i Lbi2)))
		(theorem F aneq1a ((a b c wff)) #"(c -> (a <-> b)) -> (a /\ c <-> b /\ c)"
			'(syl5bb ancomb @ syl6bb ancomb aneq2a))
		(theorem F aneq1da ((G a b c wff) (h #"G /\ c -> (a <-> b)")) #"G -> (a /\ c <-> b /\ c)"
			'(Lsyl aneq1a @ exp h))
		(theorem F aneq2da ((G a b c wff) (h #"G /\ a -> (b <-> c)")) #"G -> (a /\ b <-> a /\ c)"
			'(Lsyl aneq2a @ exp h))
		(theorem F anlass ((a b c wff)) #"a /\ (b /\ c) <-> b /\ (a /\ c)"
			'(bitr3 anass @ bitr (aneq1i ancomb) anass))
		(theorem F anrass ((a b c wff)) #"a /\ b /\ c <-> a /\ c /\ b"
			'(bitr anass @ bitr4 (aneq2i ancomb) anass))
		(theorem F an4 ((a b c d wff)) #"(a /\ b) /\ (c /\ d) <-> (a /\ c) /\ (b /\ d)"
			'(bitr4 anass @ bitr4 anass @ aneq2i anlass))
		(theorem F anroti ((a b c d wff) (h #"a -> b /\ d")) #"a /\ c -> b /\ c /\ d"
			'(sylib anrass @ anim1 h))
		(theorem F anrotri ((a b c d wff) (h #"b /\ d -> a")) #"b /\ c /\ d -> a /\ c"
			'(sylbi anrass @ anim1 h))
		(theorem F bian11i ((a b c d wff) (h #"a <-> b /\ c")) #"a /\ d <-> b /\ (c /\ d)"
			'(bitr (aneq1i h) anass))
		(theorem F bian21i ((a b c d wff) (h #"a <-> b /\ c")) #"a /\ d <-> (b /\ d) /\ c"
			'(bitr (aneq1i h) anrass))
		(theorem F bian12i ((a b c d wff) (h #"a <-> b /\ c")) #"d /\ a <-> b /\ (d /\ c)"
			'(bitr (aneq2i h) anlass))
		(theorem F bian22i ((a b c d wff) (h #"a <-> b /\ c")) #"d /\ a <-> (d /\ b) /\ c"
			'(bitr4 (aneq2i h) anass))
		(theorem F bian11d ((G a b c d wff) (h #"G -> (a <-> b /\ c)")) #"G -> (a /\ d <-> b /\ (c /\ d))"
			'(syl6bb anass (aneq1d h)))
		(theorem F bian21d ((G a b c d wff) (h #"G -> (a <-> b /\ c)")) #"G -> (a /\ d <-> (b /\ d) /\ c)"
			'(syl6bb anrass (aneq1d h)))
		(theorem F bian12d ((G a b c d wff) (h #"G -> (a <-> b /\ c)")) #"G -> (d /\ a <-> b /\ (d /\ c))"
			'(syl6bb anlass (aneq2d h)))
		(theorem F bian22d ((G a b c d wff) (h #"G -> (a <-> b /\ c)")) #"G -> (d /\ a <-> (d /\ b) /\ c)"
			'(syl6bbr anass (aneq2d h)))
		(theorem F bian11da ((G a b c d wff) (h #"G /\ d -> (a <-> b /\ c)"))
			#"G -> (a /\ d <-> b /\ (c /\ d))"
			'(syl6bb anass (aneq1da h)))
		(theorem F bian21da ((G a b c d wff) (h #"G /\ d -> (a <-> b /\ c)"))
			#"G -> (a /\ d <-> (b /\ d) /\ c)"
			'(syl6bb anrass (aneq1da h)))
		(theorem F bian12da ((G a b c d wff) (h #"G /\ d -> (a <-> b /\ c)"))
			#"G -> (d /\ a <-> b /\ (d /\ c))"
			'(syl6bb anlass (aneq2da h)))
		(theorem F bian22da ((G a b c d wff) (h #"G /\ d -> (a <-> b /\ c)"))
			#"G -> (d /\ a <-> (d /\ b) /\ c)"
			'(syl6bbr anass (aneq2da h)))
		(theorem F anidm ((a wff)) #"a /\ a <-> a"
			'(ibii anl (iand Lid Lid)))
		(theorem F anandi ((a b c wff)) #"a /\ (b /\ c) <-> (a /\ b) /\ (a /\ c)"
			'(bitr3 (aneq1i anidm) an4))
		(theorem F anandir ((a b c wff)) #"(a /\ b) /\ c <-> (a /\ c) /\ (b /\ c)"
			'(bitr3 (aneq2i anidm) an4))
		(theorem F imandi ((a b c wff)) #"(a -> b /\ c) <-> (a -> b) /\ (a -> c)"
			'(ibii (iand (imim2i anl) (imim2i anr)) (Lcom12 @ animd Lmpcom Lmpcom)))
		(theorem F imancom ((a b c wff)) #"a /\ (b -> c) -> b -> a /\ c"
			'(Lcom12 @ anim2d Lmpcom))
		(theorem F rbida ((a b c d wff) (h1 #"a /\ c -> b") (h2 #"a /\ d -> b") (h #"a /\ b -> (c <-> d)"))
			#"a -> (c <-> d)"
			'(bitr3d (syla bian2a h1) @ bitrd (syla aneq1a h) (syla bian2a h2)))
		(theorem F rbid ((a b c wff) (h1 #"b -> a") (h2 #"c -> a") (h #"a -> (b <-> c)")) #"b <-> c"
			'(bitr3 (bian2a h1) @ bitr (aneq1a h) (bian2a h2)))
		(theorem F bieqd ((a b c d e wff) (h1 #"a -> (b <-> c)") (h2 #"a -> (d <-> e)"))
			#"a -> ((b <-> d) <-> (c <-> e))"
			'(aneqd (imeqd h1 h2) (imeqd h2 h1)))
		(theorem F bieq1d ((a b c d wff) (h #"a -> (b <-> c)")) #"a -> ((b <-> d) <-> (c <-> d))"
			'(bieqd h biidd))
		(theorem F bieq2d ((a b c d wff) (h #"a -> (c <-> d)")) #"a -> ((b <-> c) <-> (b <-> d))"
			'(bieqd biidd h))
		(theorem F bieq ((a b c d wff)) #"(a <-> b) -> (c <-> d) -> ((a <-> c) <-> (b <-> d))"
			'(exp (bieqd anl anr)))
		(theorem F bieq1 ((a b c wff)) #"(a <-> b) -> ((a <-> c) <-> (b <-> c))"
			'(bieq1d Lid))
		(theorem F bieq2 ((a b c wff)) #"(b <-> c) -> ((a <-> b) <-> (a <-> c))"
			'(bieq2d Lid))
		(theorem F impexp ((a b c wff)) #"(a /\ b -> c) <-> (a -> b -> c)"
			'(ibii (exp @ exp @ Lmpd (anim1 anr) anll) (exp @ Lmpd anrr @ Lmpd anrl anl)))
		(theorem F impd ((a b c d wff) (h #"a -> b -> c -> d")) #"a -> b /\ c -> d"
			'(sylibr impexp h))
		(theorem F expd ((a b c d wff) (h #"a -> b /\ c -> d")) #"a -> b -> c -> d"
			'(sylib impexp h))
		(theorem F com12b ((a b c wff)) #"(a -> b -> c) <-> (b -> a -> c)"
			'(ibii (com23 Lid) (com23 Lid)))
		(theorem F orl ((a b wff)) #"a -> a \/ b"
			'absurdr)
		(theorem F orr ((a b wff)) #"b -> a \/ b"
			'ax_1)
		(theorem F eori ((a b c wff) (h1 #"a -> c") (h2 #"b -> c")) #"a \/ b -> c"
			'(casesd (La1i h1) (imim2i h2)))
		(theorem F eord ((a b c d wff) (h1 #"a -> b -> d") (h2 #"a -> c -> d")) #"a -> b \/ c -> d"
			'(Lcom12 (eori (Lcom12 h1) (Lcom12 h2))))
		(theorem F eorda ((a b c d wff) (h1 #"a /\ b -> d") (h2 #"a /\ c -> d")) #"a -> b \/ c -> d"
			'(eord (exp h1) (exp h2)))
		(theorem F orld ((a b c wff) (h #"a -> b")) #"a -> b \/ c"
			'(Lsyl orl h))
		(theorem F orrd ((a b c wff) (h #"a -> c")) #"a -> b \/ c"
			'(Lsyl orr h))
		(theorem F eor ((a b c wff)) #"(a -> c) -> (b -> c) -> a \/ b -> c"
			'(exp (eord anl anr)))
		(theorem F orimd ((a b c d e wff) (h1 #"a -> b -> c") (h2 #"a -> d -> e")) #"a -> b \/ d -> c \/ e"
			'(eord (syl6 orl h1) (syl6 orr h2)))
		(theorem F orim1d ((a b c d wff) (h #"a -> b -> c")) #"a -> b \/ d -> c \/ d"
			'(orimd h idd))
		(theorem F orim2d ((a b c d wff) (h #"a -> c -> d")) #"a -> b \/ c -> b \/ d"
			'(orimd idd h))
		(theorem F orim1 ((a b c wff)) #"(a -> b) -> a \/ c -> b \/ c"
			'(orim1d Lid))
		(theorem F orim2 ((a b c wff)) #"(b -> c) -> a \/ b -> a \/ c"
			'(orim2d Lid))
		(theorem F oreq1d ((G a b c wff) (h #"G -> (a <-> b)")) #"G -> (a \/ c <-> b \/ c)"
			'(imeq1d (noteqd h)))
		(theorem F oreq2d ((G a b c wff) (h #"G -> (a <-> b)")) #"G -> (c \/ a <-> c \/ b)"
			'(imeq2d h))
		(theorem F oreq2 ((a b c wff)) #"(a <-> b) -> (c \/ a <-> c \/ b)"
			'(oreq2d Lid))
		(theorem F oreq1i ((a b c wff) (h #"a <-> b")) #"a \/ c <-> b \/ c"
			'(oreq1d Lid h))
		(theorem F oreq2i ((a b c wff) (h #"b <-> c")) #"a \/ b <-> a \/ c"
			'(oreq2d Lid h))
		(theorem F orim ((a b c d wff)) #"(a -> b) -> (c -> d) -> a \/ c -> b \/ d"
			'(exp @ syld (anwl orim1) (anwr orim2)))
		(theorem F oreqi ((a b c d wff) (h1 #"a <-> b") (h2 #"c <-> d")) #"a \/ c <-> b \/ d"
			'(bitr (oreq1i h1) (oreq2i h2)))
		(theorem F orcom ((a b wff)) #"a \/ b -> b \/ a"
			'Lcon1)
		(theorem F orcomb ((a b wff)) #"a \/ b <-> b \/ a"
			'(ibii orcom orcom))
		(theorem F or12 ((a b c wff)) #"a \/ (b \/ c) <-> b \/ (a \/ c)"
			'(bitr3 impexp @ bitr (imeq1i ancomb) impexp))
		(theorem F orass ((a b c wff)) #"a \/ b \/ c <-> a \/ (b \/ c)"
			'(bitr orcomb @ bitr or12 (oreq2 orcomb)))
		(theorem F or4 ((a b c d wff)) #"(a \/ b) \/ (c \/ d) <-> (a \/ c) \/ (b \/ d)"
			'(bitr4 orass @ bitr4 orass @ oreq2 or12))
		(theorem F oridm ((a wff)) #"a \/ a <-> a"
			'(ibii (eor Lid Lid) orl))
		(theorem F notan2 ((a b wff)) #"~(a /\ b) <-> a -> ~b"
			'(bicom notnot))
		(theorem F notan ((a b wff)) #"~(a /\ b) <-> (~a \/ ~b)"
			'(bitr notan2 (imeq1i notnot)))
		(theorem F notor ((a b wff)) #"~(a \/ b) <-> (~a /\ ~b)"
			'(con1b (bitr4 notan (oreqi notnot notnot))))
		(theorem F iman ((a b wff)) #"a -> b <-> ~(a /\ ~b)"
			'(bitr4 (imeq2i notnot) notan2))
		(theorem F imor ((a b c wff)) #"((a \/ b) -> c) <-> ((a -> c) /\ (b -> c))"
			'(ibii (iand (imim1i orl) (imim1i orr)) (imp eor)))
		(theorem F andi ((a b c wff)) #"a /\ (b \/ c) <-> a /\ b \/ a /\ c"
			'(ibii (imp @ orimd ian ian) @ eor (anim2 orl) (anim2 orr)))
		(theorem F andir ((a b c wff)) #"(a \/ b) /\ c <-> a /\ c \/ b /\ c"
			'(bitr ancomb @ bitr andi @ oreqi ancomb ancomb))
		(theorem F ordi ((a b c wff)) #"a \/ (b /\ c) <-> (a \/ b) /\ (a \/ c)"
			'(ibii (iand (orim2 anl) (orim2 anr)) @ Lcom12 @ animd Lmpcom Lmpcom))
		(theorem F ordir ((a b c wff)) #"(a /\ b) \/ c <-> (a \/ c) /\ (b \/ c)"
			'(bitr orcomb @ bitr ordi @ aneq orcomb orcomb))
		(theorem F oreq2a ((a b c wff)) #"(~a -> (b <-> c)) -> (a \/ b <-> a \/ c)"
			'imeq2a)
		(theorem F oreq1a ((a b c wff)) #"(~c -> (a <-> b)) -> (a \/ c <-> b \/ c)"
			'(syl5bb orcomb @ syl6bb orcomb oreq2a))
		(theorem F biim1a ((a b wff)) #"(~a -> b) -> (a -> b <-> b)"
			'(ibid (exp @ casesd anr anl) (La1i ax_1)))
		(theorem F biim2a ((a b wff)) #"(b -> ~a) -> (a -> b <-> ~a)"
			'(ibid (exp @ Lsyl inot @ imp Limim2) (La1i absurd)))
		(theorem F bior1a ((a b wff)) #"(a -> b) -> (a \/ b <-> b)"
			'(sylbi (imeq1i notnot) biim1a))
		(theorem F bior2a ((a b wff)) #"(b -> a) -> (a \/ b <-> a)"
			'(syl5bb orcomb bior1a))
		(theorem F biim1 ((a b wff)) #"a -> (a -> b <-> b)"
			'(Lsyl biim1a absurdr))
		(theorem F biim2 ((a b wff)) #"~b -> (a -> b <-> ~a)"
			'(Lsyl biim2a absurd))
		(theorem F bior1 ((a b wff)) #"~a -> (a \/ b <-> b)"
			'(Lsyl bior1a absurd))
		(theorem F bior2 ((a b wff)) #"~b -> (a \/ b <-> a)"
			'(Lsyl bior2a absurd))
		(theorem F em ((p wff)) #"p \/ ~p"
			'Lid)
		(theorem F emr ((p wff)) #"~p \/ p"
			'(orcom em))
		(theorem F oriman ((a b wff)) #"(a <-> b) <-> (a \/ b -> a /\ b)"
			'(ibii (eorda (iand anr (imp Lbi1)) (iand (imp Lbi2) anr)) @ ibida (anrd @ imp @ imim1i orl)
				(anld @ imp @ imim1i orr)))
		(theorem F nbioran ((a b wff)) #"~(a <-> b) <-> (a \/ b) /\ ~(a /\ b)"
			'(mpbi con1bb @ bitr2 oriman iman))
		(theorem F alim ((bound x set) (p q (wff x))) #"A. x (p -> q) -> A. x p -> A. x q"
			'ax_4)
		(theorem F ial ((bound x set) (p wff)) #"p -> A. x p"
			'ax_5)
		(theorem F eqtr3 ((a b c set)) #"b =s a -> b =s c -> a =s c"
			'ax_7)
		(theorem F alcom ((bound x y set) (p (wff x y))) #"A. x A. y p -> A. y A. x p"
			'ax_11)
		(theorem F alimi ((bound x set) (a b (wff x)) (h #"a -> b")) #"A. x a -> A. x b"
			'(ax_4 (ax_gen h)))
		(theorem F iald ((bound x set) (a wff) (b (wff x)) (h #"a -> b")) #"a -> A. x b"
			'(Lsyl (alimi h) ax_5))
		(theorem F eex ((bound x set) (a (wff x)) (b wff) (h #"a -> b")) #"E. x a -> b"
			'(Lcon1 @ iald @ con3 h))
		(theorem F eqid ((a set)) #"a =s a"
			'(!! eex x (Limidm ax_7) ax_6))
		(theorem F eqcom ((a b set)) #"a =s b -> b =s a"
			'(mpi eqid ax_7))
		(theorem F eqtr ((a b c set)) #"a =s b -> b =s c -> a =s c"
			'(Lsyl ax_7 eqcom))
		(theorem F eqtr2 ((a b c set)) #"a =s b -> b =s c -> c =s a"
			'(syl6 eqcom eqtr))
		(theorem F eqtr4 ((a b c set)) #"a =s b -> c =s b -> a =s c"
			'(syl5 eqcom eqtr))
		(theorem F eqcomb ((a b set)) #"a =s b <-> b =s a"
			'(ibii eqcom eqcom))
		(theorem F eqeq1 ((a b c set)) #"a =s b -> (a =s c <-> b =s c)"
			'(ibid eqtr3 eqtr))
		(theorem F eqeq2 ((a b c set)) #"b =s c -> (a =s b <-> a =s c)"
			'(ibid (Lcom12 eqtr) (Lcom12 eqtr4)))
		(theorem F eqeq1d ((G wff) (a b c set) (h #"G -> a =s b")) #"G -> (a =s c <-> b =s c)"
			'(Lsyl eqeq1 h))
		(theorem F eqeq2d ((G wff) (a b c set) (h #"G -> b =s c")) #"G -> (a =s b <-> a =s c)"
			'(Lsyl eqeq2 h))
		(theorem F eqeqd ((G wff) (a b c d set) (h1 #"G -> a =s b") (h2 #"G -> c =s d"))
			#"G -> (a =s c <-> b =s d)"
			'(bitrd (eqeq1d h1) (eqeq2d h2)))
		(theorem F eqeq ((a b c d set)) #"a =s b -> c =s d -> (a =s c <-> b =s d)"
			'(exp (eqeqd anl anr)))
		(theorem F eqtr2d ((G wff) (a b c set) (h1 #"G -> a =s b") (h2 #"G -> b =s c")) #"G -> c =s a"
			'(sylc eqtr2 h1 h2))
		(theorem F eqtr3d ((G wff) (a b c set) (h1 #"G -> b =s a") (h2 #"G -> b =s c")) #"G -> a =s c"
			'(sylc eqtr3 h1 h2))
		(theorem F eqidd ((G wff) (a set)) #"G -> a =s a"
			'(La1i eqid))
		(theorem F eqcomi ((a b set) (h #"a =s b")) #"b =s a"
			'(eqcom h))
		(theorem F eqcomd ((G wff) (a b set) (h #"G -> a =s b")) #"G -> b =s a"
			'(Lsyl eqcom h))
		(theorem F eqtrd ((G wff) (a b c set) (h1 #"G -> a =s b") (h2 #"G -> b =s c")) #"G -> a =s c"
			'(sylc eqtr h1 h2))
		(theorem F eqtr4i ((a b c set) (h1 #"a =s b") (h2 #"c =s b")) #"a =s c"
			'(eqtr4 h1 h2))
		(theorem F eqtr4d ((G wff) (a b c set) (h1 #"G -> a =s b") (h2 #"G -> c =s b")) #"G -> a =s c"
			'(sylc eqtr4 h1 h2))
		(theorem F syl5eq ((G wff) (a b c set) (h1 #"a =s b") (h2 #"G -> b =s c")) #"G -> a =s c"
			'(eqtrd (La1i h1) h2))
		(theorem F syl5eqr ((G wff) (a b c set) (h1 #"b =s a") (h2 #"G -> b =s c")) #"G -> a =s c"
			'(eqtr3d (La1i h1) h2))
		(theorem F syl6eq ((G wff) (a b c set) (h1 #"b =s c") (h2 #"G -> a =s b")) #"G -> a =s c"
			'(eqtrd h2 (La1i h1)))
		(theorem F syl6eqr ((G wff) (a b c set) (h1 #"c =s b") (h2 #"G -> a =s b")) #"G -> a =s c"
			'(eqtr4d h2 (La1i h1)))
		(theorem F eqtr3g ((G wff) (a b c d set) (h1 #"a =s c") (h2 #"b =s d") (h #"G -> a =s b"))
			#"G -> c =s d"
			'(syl5eqr h1 @ syl6eq h2 h))
		(theorem F eqtr4g ((G wff) (a b c d set) (h1 #"c =s a") (h2 #"d =s b") (h #"G -> a =s b"))
			#"G -> c =s d"
			'(syl5eq h1 @ syl6eqr h2 h))
		(theorem F aleq ((bound x set) (a b (wff x))) #"A. x (a <-> b) -> (A. x a <-> A. x b)"
			'(ibid (Lsyl ax_4 @ alimi Lbi1) (Lsyl ax_4 @ alimi Lbi2)))
		(theorem F aleqi ((bound x set) (a b (wff x)) (h #"a <-> b")) #"A. x a <-> A. x b"
			'(aleq @ ax_gen h))
		(theorem F alimd ((bound x set) (G wff) (a b (wff x)) (h #"G -> a -> b")) #"G -> A. x a -> A. x b"
			'(Lsyl ax_4 @ Lsyl (alimi h) ax_5))
		(theorem F raleqi ((bound x set) (p a b (wff x)) (h #"a <-> b")) #"A. x (p -> a) <-> A. x (p -> b)"
			'(aleqi @ imeq2i h))
		(theorem F al2imi ((bound x set) (a b c (wff x)) (h #"a -> b -> c")) #"A. x a -> A. x b -> A. x c"
			'(Lsyl alim @ alimi h))
		(theorem F aleqd ((G wff) (bound x set) (a b (wff x)) (h #"G -> (a <-> b)"))
			#"G -> (A. x a <-> A. x b)"
			'(Lsyl aleq @ iald h))
		(theorem F ialda ((bound x set) (G wff) (a b (wff x)) (h #"G /\ a -> b")) #"G -> A. x (a -> b)"
			'(iald @ exp h))
		(theorem F alcomb ((bound x y set) (a (wff x y))) #"A. x A. y a <-> A. y A. x a"
			'(ibii alcom alcom))
		(theorem F alan ((bound x set) (a b (wff x))) #"A. x (a /\ b) <-> A. x a /\ A. x b"
			'(ibii (iand (alimi anl) (alimi anr)) (imp @ al2imi ian)))
		(theorem F ralan ((bound x set) (a b c (wff x)))
			#"A. x (a -> b /\ c) <-> A. x (a -> b) /\ A. x (a -> c)"
			'(bitr (aleqi imandi) alan))
		(theorem F exim ((bound x set) (a b (wff x))) #"A. x (a -> b) -> E. x a -> E. x b"
			'(Lsyl con3 @ al2imi con3))
		(theorem F eximi ((bound x set) (a b (wff x)) (h #"a -> b")) #"E. x a -> E. x b"
			'(exim @ ax_gen h))
		(theorem F exeq ((bound x set) (a b (wff x))) #"A. x (a <-> b) -> (E. x a <-> E. x b)"
			'(noteqd @ Lsyl aleq @ alimi noteq))
		(theorem F exeqd ((G wff) (bound x set) (a b (wff x)) (h #"G -> (a <-> b)"))
			#"G -> (E. x a <-> E. x b)"
			'(Lsyl exeq @ iald h))
		(theorem F exeqi ((bound x set) (a b (wff x)) (h #"a <-> b")) #"E. x a <-> E. x b"
			'(exeq @ ax_gen h))
		(theorem F rexeqi ((bound x set) (p a b (wff x)) (h #"a <-> b")) #"E. x (p /\ a) <-> E. x (p /\ b)"
			'(exeqi @ aneq2i h))
		(theorem F rexeqa ((bound x set) (p a b (wff x)) (h #"p -> (a <-> b)"))
			#"E. x (p /\ a) <-> E. x (p /\ b)"
			'(exeqi @ aneq2a h))
		(theorem F rexeqd ((G wff) (bound x set) (p a b (wff x)) (h #"G -> (a <-> b)"))
			#"G -> (E. x (p /\ a) <-> E. x (p /\ b))"
			'(exeqd @ aneq2d h))
		(theorem F rexeqda ((G wff) (bound x set) (p a b (wff x)) (h #"G /\ p -> (a <-> b)"))
			#"G -> (E. x (p /\ a) <-> E. x (p /\ b))"
			'(exeqd @ aneq2da h))
		(theorem F iex ((bound x set) (a (wff x))) #"a -> E. x a"
			'(!! eex y (rsyl eqcom @ syl6 (mpi ax_6 exim) ax_12) ax_6))
		(theorem F alanex ((bound x set) (a b (wff x))) #"A. x a /\ E. x b -> E. x (a /\ b)"
			'(imp @ Lsyl exim @ alimi ian))
		(theorem F exanal ((bound x set) (a b (wff x))) #"E. x a /\ A. x b -> E. x (a /\ b)"
			'(impcom @ Lsyl exim @ alimi @ Lcom12 ian))
		(theorem F alnex ((bound x set) (a (wff x))) #"A. x ~a <-> ~(E. x a)"
			'notnot)
		(theorem F ngen ((bound x set) (a (wff x)) (h #"~a")) #"~E. x a"
			'(notnot1 (ax_gen h)))
		(theorem F alex ((bound x set) (a (wff x))) #"A. x a <-> ~(E. x ~a)"
			'(bitr (aleqi notnot) alnex))
		(theorem F exnal ((bound x set) (a (wff x))) #"E. x ~a <-> ~(A. x a)"
			'(con2b alex))
		(theorem F eal ((bound x set) (a (wff x))) #"A. x a -> a"
			'(ax_3 @ sylib exnal iex))
		(theorem F albi ((a wff) (bound x set)) #"A. x a <-> a"
			'(ibii eal ial))
		(theorem F exbi ((a wff) (bound x set)) #"E. x a <-> a"
			'(con1b @ bicom albi))
		(theorem F alan1 ((a wff) (bound x set) (b (wff x))) #"A. x (a /\ b) <-> a /\ A. x b"
			'(bitr alan @ aneq1i albi))
		(theorem F alan2 ((b wff) (bound x set) (a (wff x))) #"A. x (a /\ b) <-> A. x a /\ b"
			'(bitr alan @ aneq2i albi))
		(theorem F exor ((bound x set) (a b (wff x))) #"E. x (a \/ b) <-> E. x a \/ E. x b"
			'(bitr (noteqi (bitr (aleqi notor) alan)) notan))
		(theorem F eximd ((bound x set) (G wff) (a b (wff x)) (h #"G -> a -> b")) #"G -> E. x a -> E. x b"
			'(Lsyl exim @ iald h))
		(theorem F excomb ((bound x y set) (a (wff x y))) #"E. x E. y a <-> E. y E. x a"
			'(noteq @ bitr3 (aleqi alnex) @ bitr alcomb (aleqi alnex)))
		(theorem F excom ((bound x y set) (a (wff x y))) #"E. x E. y a -> E. y E. x a"
			'(Lbi1 excomb))
		(theorem F nexi ((bound x set) (a (wff x)) (h #"~a")) #"~E. x a"
			'(mpbi alnex @ ax_gen h))
		(theorem F nexd ((G wff) (bound x set) (a (wff x)) (h #"G -> ~a")) #"G -> ~E. x a"
			'(sylib alnex @ iald h))
		(theorem F exim1 ((bound x set) (a wff) (b (wff x))) #"E. x (a -> b) -> (a -> E. x b)"
			'(Lcom12 @ eximd Lmpcom))))
