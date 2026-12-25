# Histories: none comes after itself, and after a start of a history only 1 event can be the next one
(define-library (frontend lisp source free-history)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(prefix (only (frontend lisp source free-stands) F) frontend/lisp/source/free-stands:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/free-history"))
		(import-unit F frontend/lisp/source/free-stands:F)
		(define (parts p) `(xInjD xSetS xSetS xSetS xSetS ,p))

		(theorem F lfhAdd ((h e k set)) #"k = pr e h -> iterEdge h k io_adds" `(Lsyl (bi2i (!! ioAddAt e1)) (!! xPut e1 (! xSetS e) ,(tr 'anl `(sylc xPairEq ,(sym 'anr) ,refl)))))
		(theorem F lfhMore ((j h e k set)) #"io_chain j io_adds h /\ k = pr e h -> io_chain j io_adds k" '(Lsyl ioRS (anim2 lfhAdd)))
		# from <e, h> on is from h on
		(theorem F lfhFrom ((h e k j set)) #"k = pr e h /\ io_chain k io_adds j -> io_chain h io_adds j"
			`(Lsyl lfmTrans (anim1 (Lsyl ioRS (iand (La1i (ax_mp mEqId ioR0)) lfhAdd)))))
		(theorem F lfhFromC ((a b j set)) #"a = b -> (io_chain a io_adds j <-> io_chain b io_adds j)" '(Lsyl lfmFromC (bi1i mSetEq)))
		(theorem F lfhToC ((j a b set)) #"a = b -> (io_chain j io_adds a <-> io_chain j io_adds b)" '(Lsyl ioRC (bi1i mSetEq)))
		(def F local lfhLast ((R class) (x y set) (dummy v set)) wff #"E. v (io_chain x R v /\ iterEdge v y R)")
		(theorem F lfhTail ((R class) (x y set)) #"io_chain x R y -> y = x \/ lfhLast R x y" '(!! ioInv v))
		# what comes before <e, h>, but that itself, comes before h
		(theorem F lfhBefore ((p h e k set)) #"io_chain p io_adds k /\ k = pr e h -> k = p \/ io_chain p io_adds h"
			(cases* '(Lsyl lfhTail anl)
				'(orld anr)
				(open 'anr
					(list '(v)
						(open `(Lsyl (bi1i (!! ioAddAt d)) ,(snd 'anr))
							(list '(d) `(orrd (mpbid (Lsyl lfhToC ,(snd (parts (tr2 'anr (snd (up 3)))))) ,(fst (at 2 1))))))))))

		(def F local lfhLoop ((h set) (dummy a p set)) wff #"E. p E. a (p = pr a h /\ io_chain p io_adds h)")
		(theorem F lfhLoopIn ((h a p set)) #"p = pr a h /\ io_chain p io_adds h -> lfhLoop h"
			`(!! xPut p1 (! xSetS p) (!! xPut a1 (! xSetS a)
				(iand ,(tr (at 2 1) (tr (fst (up 2)) `(sylc xPairEq ,(sym 'anr) ,refl))) (mpbird (Lsyl lfhFromC ,(at 2 1)) ,(snd (up 2)))))))
		(theorem F lfhLoopC ((v w set)) #"v =s w -> (lfhLoop v <-> lfhLoop w)"
			`(!! exeqd p (!! exeqd a (aneqd (Lsyl Teqeq2 (sylc xPairEq ,refl (bi2i mSetEq))) ioRC))))
		(def F local lfhStraight ((dummy v set)) class #"{v | ~ lfhLoop v}")
		(theorem F lfhStraightAt ((v set) (bound a b set)) #"v ec. lfhStraight <-> ~ lfhLoop v" '(!! lvBeta a b (noteqd lfhLoopC)))
		(define straight '(!! lfhStraightAt a b))
		(theorem F lfhLoop0 ((n set)) #"n = mz /\ lfhLoop n -> mz = u1"
			(open 'anr
				(list '(p a)
					(cases* `(Lsyl lfhTail ,(snd 'anr))
						`(sylc absurd (La1i (xPairNe xSetS)) ,(tr2 (fst (at 2 1)) (tr2 'anr (fst (up 2)))))
						(open 'anr
							(list '(v)
								(open `(Lsyl (bi1i (!! ioAddAt d)) ,(snd 'anr)) (list '(d) `(sylc absurd (La1i (xPairNe xSetS)) ,(tr2 'anr (fst (up 4))))))))))))
		(theorem F lfhLoopOn ((h e k set)) #"k = pr e h /\ lfhLoop k -> lfhLoop h"
			(open 'anr
				(list '(p a)
					(cases* `(Lsyl lfhBefore (iand ,(snd 'anr) ,(fst (up 1))))
						`(Lsyl lfhLoopIn (iand ,(fst (up 2)) (Lsyl ioR0 ,(sym (snd (parts (tr2 (fst (at 2 1)) (tr (sym 'anr) (fst (up 2))))))))))
						`(Lsyl lfhLoopIn (iand ,(fst (up 2)) (Lsyl lfhFrom (iand ,(fst (at 2 1)) anr))))))))
		(theorem F lfhStraightOn ((v w set)) #"v ec. lfhStraight /\ iterEdge v w io_adds -> w ec. lfhStraight"
			(open '(Lsyl (bi1i (!! ioAddAt d)) anr)
				(list '(d) `(Lsyl (bi2i ,straight) (sylc con3 (exp (Lsyl lfhLoopOn (iand ,(at 2 1) anr))) (Lsyl (bi1i ,straight) ,(fst (up 1))))))))
		(theorem F lfhNoLoop ((n h set)) #"n = mz /\ io_chain n io_adds h -> ~ lfhLoop h"
			`(Lsyl (bi1i ,straight) (Lsyl (!! ioInd v w (Lsyl lfhStraightOn (anim1 anr)))
					(iand (iand (La1i tru) (Lsyl (bi2i ,straight) (Lsyl inot (exp (sylc absurd (La1i ,(ne 0 1)) (Lsyl lfhLoop0 (anim1 anl)))))))
						anr))))

		# -- The next event
		(def F local lfhOnly ((p q a b h set)) wff #"io_chain p io_adds h /\ (io_chain q io_adds h -> a = b)")
		(theorem F lfhOnlyC ((p q a b v w set)) #"v =s w -> (lfhOnly p q a b v <-> lfhOnly p q a b w)" '(aneqd ioRC (imeq1d ioRC)))
		(def F local lfhOnlys ((p q a b set) (dummy v set)) class #"{v | lfhOnly p q a b v}")
		(theorem F lfhOnlyAt ((p q a b v set) (bound c d set)) #"v ec. lfhOnlys p q a b <-> lfhOnly p q a b v" '(!! lvBeta c d lfhOnlyC))
		(define only '(!! lfhOnlyAt c d))
		(define next "(~ lfhLoop j /\\ (p = pr a j /\\ q = pr b j))")
		# <b, j> comes before h only if a = b, or it does before what is before h
		(theorem F lfhLoopAt ((a b j p q h set)) (str next #" /\ (io_chain p io_adds h /\ h = j) -> mz = u1")
			`(sylc absurd ,(fst 'anl) (Lsyl lfhLoopIn (iand ,(fst (snd 'anl)) (mpbid (Lsyl lfhToC ,(snd 'anr)) ,(fst 'anr))))))
		(theorem F lfhOnlyOn ((a b j p q v w set)) (str "(" next #" /\ v ec. lfhOnlys p q a b) /\ iterEdge v w io_adds -> w ec. lfhOnlys p q a b")
			(note `(Lsyl (bi1i ,only) ,(snd 'anl))
				(open `(Lsyl (bi1i (!! ioAddAt d1)) ,(snd (up 1)))
					(list '(d1)
						`(Lsyl (bi2i ,only) (iand
							(Lsyl ioRS (iand ,(fst (at 2 1)) ,(snd (up 2))))
							(exp ,(cases* `(Lsyl lfhBefore (iand anr ,(at 2 1)))
								`(sylc absurd (La1i ,(ne 0 1)) (Lsyl lfhLoopAt (iand ,(fst (fst (up 4)))
										(iand ,(fst (at 4 1)) ,(snd (parts (tr2 (at 3 1) (tr 'anr (snd (snd (fst (fst (up 4)))))))))))))
								`(Lmpd anr ,(snd (at 4 1)))))))))))
		(theorem F lfhOne ((a b j p q h n set)) #"((n = mz /\ io_chain n io_adds j) /\ (p = pr a j /\ q = pr b j)) /\ (io_chain p io_adds h /\ io_chain q io_adds h) -> a = b"
			(note `(iand (Lsyl lfhNoLoop ,(fst 'anl)) ,(snd 'anl))
				`(Lmpd ,(snd (snd (up 1))) (Lsyl anr (Lsyl (bi1i ,only) (Lsyl (!! ioInd v w lfhOnlyOn) (iand
					(iand anr (Lsyl (bi2i ,only) (iand (La1i (ax_mp mEqId ioR0))
						(exp ,(cases* `(Lsyl lfhBefore (iand anr ,(fst (snd (at 2 1)))))
							(fst (parts (tr2 (fst (snd (at 3 1))) (tr 'anr (snd (snd (at 3 1)))))))
							`(sylc absurd ,(fst (at 3 1)) (Lsyl lfhLoopIn (iand ,(snd (snd (at 3 1))) anr))))))))
					,(fst (snd (up 1))))))))))
	))
