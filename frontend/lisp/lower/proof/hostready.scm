# On a platform the runtime is ready for every primitive and for `apply`: it gives up, and ends with an error, as the dialect allows
(define-library (frontend lisp lower proof hostready)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof ready) F) frontend/lisp/lower/proof/ready:)
		(prefix (only (frontend lisp lower proof hosts) F) frontend/lisp/lower/proof/hosts:)
		(prefix (only (frontend lisp lower proof exits) F) frontend/lisp/lower/proof/exits:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/hostready"))
		(import-unit F frontend/lisp/lower/proof/ready:F)
		(import-unit F frontend/lisp/lower/proof/hosts:F)
		(import-unit F frontend/lisp/lower/proof/exits:F)

		(define has "lz_hasRuntime P /\\ lz_hosts E0 V0 P")
		(define steps "(lz_callStep E0 W)")
		(define (refuses k) (str has " -> lz_refuses lz_linuxBuffer I " steps " P Y C L W " k))
		(define (every names body) (foldr (λ (x p) `(!! iald ,x ,p)) body names))

		(theorem F lzRefusesI ((U I T P Y C L W J class) (bound s h m z e set))
			(str "A. s A. h A. m A. z A. e ((lz_mayFail W s /\\ lz_world U Y C L h m z) /\\ skv_is e u1 (pr yo_any z) -> lz_goes U I T P Y C L h m e J s) -> "
				"lz_refuses U I T P Y C L W J") 'Lid)
		(define (refused rule)
			`(Lsyl (!! lzRefusesI s h m z e) ,(every '(s h m z e) `(exp (Lsyl (!! ,rule s) (iand
				(iand ,(fst 'anl) (Lsyl (!! lz_hostCanTell s) (iand ,(snd 'anl) ,(pth 'anr 'anl 'anl))))
				(iand ,(pth 'anr 'anl 'anr) ,(snd 'anr))))))))
		(theorem F lzRefuses50 ((I P Y C L W E0 V0 class) (bound s h m z e set)) (refuses "lzb_50") (refused 'lz_inNoProcedure))
		(theorem F lzRefuses51 ((I P Y C L W E0 V0 class) (bound s h m z e set)) (refuses "lzb_51") (refused 'lz_inWrongCount))
		(theorem F lzRefuses52 ((I P Y C L W E0 V0 class) (bound s h m z e set)) (refuses "lzb_52") (refused 'lz_inWrongArgument))
		(theorem F pub lz_hostRefuses ((I P Y C L W E0 V0 class)) (refuses "lzb_50") (named '(!! lzRefuses50 q1 q2 q3 q4 q5)))

		(theorem F lzStopsI ((U I T P Y C L S class) (bound h m e set)) "A. h A. m A. e lz_goes U I T P Y C L h m e lzb_1 S -> lz_stops U I T P Y C L S" 'Lid)
		(theorem F lzReadyI ((U I T P Y C L W class) (bound s set))
			(str "((lz_quiet T W /\\ lz_hasRuntime P) /\\ lz_truthsOf L) /\\ (A. s (lz_mayStop W s -> lz_stops U I T P Y C L s) /\\ "
				"(lz_refuses U I T P Y C L W lzb_51 /\\ lz_refuses U I T P Y C L W lzb_52)) -> lz_ready U I T P Y C L W") 'Lid)
		(define ready (str "(" has ") /\\ lz_linked Y C L -> lz_ready lz_linuxBuffer I " steps " P Y C L W"))
		(theorem F lzLinkedTruths ((Y C L class)) #"lz_linked Y C L -> lz_truthsOf L" (pth 'Lid 'anr 'anr 'anr 'anr 'anr))
		(theorem F lzHostReadyAt ((I P Y C L W E0 V0 class) (bound s h m z e set)) ready
			`(Lsyl (!! lzReadyI s) (iand (iand (iand (La1i lz_quietCalls) ,(fst 'anl)) (Lsyl lzLinkedTruths anr)) (iand
				(!! iald s (exp (Lsyl (!! lzStopsI h m e) ,(every '(h m e) `(Lsyl lz_stopGoes (iand (Lsyl lz_hostEnds ,(pth 'anl 'anl 'anr)) anr))))))
				(iand (Lsyl (!! lzRefuses51 s h m z e) anl) (Lsyl (!! lzRefuses52 s h m z e) anl))))))
		(theorem F pub lz_hostReady ((I P Y C L W E0 V0 class)) ready (named '(!! lzHostReadyAt q1 q2 q3 q4 q5)))
))
