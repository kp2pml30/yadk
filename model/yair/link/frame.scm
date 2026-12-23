(define-library (model yair link frame)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(model yair link tac)
		(only (model yair link step) V vars inj iands)
		(prefix (only (model yair link step) F) model/yair/link/step:))
	(export F)
	(begin
		(define F (unit "model/yair/link/frame"))
		(import-unit F model/yair/link/step:F)
		(define HIDES "A. o (pr (pr t h) o e. F -> yl_has h o) /\\ A. i (A. o (pr (pr t h) o e. F -> A. x (pr o x e. h <-> pr o x e. i)) -> pr t (pr a i) e. J /\\ A. o (pr (pr t i) o e. F -> pr (pr t h) o e. F))")
		(def F yl_hides ((J F class) (dummy t a h o i x set)) wff
			#"A. t A. a A. h (pr t (pr a h) e. J -> A. o (pr (pr t h) o e. F -> yl_has h o) /\ A. i (A. o (pr (pr t h) o e. F -> A. x (pr o x e. h <-> pr o x e. i)) -> pr t (pr a i) e. J /\ A. o (pr (pr t i) o e. F -> pr (pr t h) o e. F)))")
		(def F yl_only ((F T H I class) (dummy o x set)) wff #"A. o (yl_has H o /\ ~ pr (pr T H) o e. F -> A. x (pr o x e. H <-> pr o x e. I) /\ ~ pr (pr T I) o e. F)")
		(def F yl_apartIn ((F S T H class) (dummy o set)) wff #"A. o ~ (pr (pr S H) o e. F /\ pr (pr T H) o e. F)")
		(def F yl_fresh ((F T H class) (dummy o set)) wff #"A. o (pr (pr T H) o e. F -> ~ yl_has H o)")
		(theorem F ylFreshAt ((F T H class) (bound o set)) #"yl_fresh F T H <-> A. o (pr (pr T H) o e. F -> ~ yl_has H o)" '(ibii Lid Lid))
		(theorem F ylHidesAt ((J F class) (bound t a h o i x set)) (string-append "yl_hides J F <-> A. t A. a A. h (pr t (pr a h) e. J -> " HIDES ")") '(ibii Lid Lid))
		(theorem F ylOnlyAt ((F T H I class) (bound o x set)) #"yl_only F T H I <-> A. o (yl_has H o /\ ~ pr (pr T H) o e. F -> A. x (pr o x e. H <-> pr o x e. I) /\ ~ pr (pr T I) o e. F)" '(ibii Lid Lid))
		(theorem F ylApartInAt ((F S T H class) (bound o set)) #"yl_apartIn F S T H <-> A. o ~ (pr (pr S H) o e. F /\ pr (pr T H) o e. F)" '(ibii Lid Lid))
		(theorem F ylHidesE ((J F class) (bound t a h o i x set)) (string-append "yl_hides J F /\\ pr t (pr a h) e. J -> " HIDES)
			`(Lmpd anr ,(all-of '(t a h) '(Lsyl (bi1i (!! ylHidesAt t a h o i x)) anl))))
		(theorem F ylFreshApart ((J F class) (bound s t a h i o x set)) #"(yl_hides J F /\ pr s (pr a h) e. J) /\ yl_fresh F t h -> yl_apartIn F s t h"
			`(Lsyl (bi2i (!! ylApartInAt o)) (!! iald o (Lmpd
				(exp (sylc absurd (Lmpd (Lsyl anr anr) ,(all-of '(o) '(Lsyl (bi1i (!! ylFreshAt o)) (Lsyl anr anl))))
						(Lmpd (Lsyl anl anr) (Lsyl ,(all-of '(o) (fst '(Lsyl (!! ylHidesE s a h o i x) anl))) anl))))
				(La1i inot)))))
		(theorem F pub yl_freshApart ((J F class) (bound s t a h set)) #"(yl_hides J F /\ pr s (pr a h) e. J) /\ yl_fresh F t h -> yl_apartIn F s t h"
			(named '(!! ylFreshApart s t a h i o x)))
		(theorem F ylFrame ((J F class) (bound s t a h i o x set))
			#"(yl_hides J F /\ pr s (pr a h) e. J) /\ (yl_only F t h i /\ yl_apartIn F s t h) -> pr s (pr a i) e. J /\ yl_apartIn F s t i"
			(let*
				((hid '(Lsyl (!! ylHidesE s a h o i x) anl)) (has (all-of '(o) (fst hid)))
					# for an o that is private to s in h: it is in h, and not private to t there
					(other `(iand (Lmpd anr (Lsyl ,has anl)) (Lmpd (exp (sylc absurd ,(all-of '(o) '(Lsyl (bi1i (!! ylApartInAt o)) (Lsyl (Lsyl anr anr) (Lsyl anl anl)))) (iand (Lsyl anr anl) anr))) (La1i inot))))
					(only `(Lmpd ,other ,(all-of '(o) '(Lsyl (bi1i (!! ylOnlyAt o x)) (Lsyl (Lsyl anl anr) anl)))))
					(moved `(Lmpd (!! iald o (exp ,(fst only))) ,(all-of '(i) (snd hid)))))
				`(iand ,(fst moved)
					(Lsyl (bi2i (!! ylApartInAt o)) (!! iald o
						(Lmpd (exp (sylc absurd
								,(snd `(Lsyl ,only (iand anl (Lmpd ,(fst 'anr) (Lsyl ,(all-of '(o) (snd moved)) anl)))))
								,(snd 'anr))) (La1i inot)))))))
		(theorem F pub yl_frame ((J F class) (bound s t a h i set))
			#"(yl_hides J F /\ pr s (pr a h) e. J) /\ (yl_only F t h i /\ yl_apartIn F s t h) -> pr s (pr a i) e. J /\ yl_apartIn F s t i"
			(named '(!! ylFrame s t a h i o x)))
))
