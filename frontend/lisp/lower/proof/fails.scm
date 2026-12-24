# The errors of the runtime on Linux
(define-library (frontend lisp lower proof fails)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof blocks) number-text)
		(prefix (only (frontend lisp lower proof errors) F) frontend/lisp/lower/proof/errors:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/fails"))
		(import-unit F frontend/lisp/lower/proof/errors:F)
		(define V 'xSetS)

		(theorem F lzTellErr ((M L class) (bound s c g h set)) #"pr s (pr (lm_err c) mz) e. M /\ bytes_seq c L -> lz_mayTell (lz_callStep lz_linuxCalls M) s c g"
			`(iand (!! lz_mayWriteErr s c g)
				(!! iald h (exp (Lsyl (lz_exitsWith (xSetP ,(num 1) ,V) ,(num 1) (xPairNe ,(num 1))) (iand ,(fst 'anl) (Lsyl lz_told anr)))))))
		(theorem F pub lz_tellErr ((M L class) (bound s c g set)) #"pr s (pr (lm_err c) mz) e. M /\ bytes_seq c L -> lz_mayTell (lz_callStep lz_linuxCalls M) s c g"
			'(!! lzTellErr s c g h))
		(theorem F lzFailAt ((M class) (s set) (bound c n set)) #"lz_mayFail M s -> bytes_seq c n -> pr s (pr (lm_err c) mz) e. M" (all-of '(c n) 'Lid))
		(theorem F lzTellAny ((M class) (bound s g c n set)) #"lz_mayFail M s -> lz_mayTellAny (lz_callStep lz_linuxCalls M) s g"
			`(!! iald c (!! iald n (exp (Lsyl (!! lz_tellErr s c g) (iand (Lmpd anr (Lsyl (!! lzFailAt c n) anl)) anr))))))
		(theorem F pub lz_tellAny ((M class) (bound s g set)) #"lz_mayFail M s -> lz_mayTellAny (lz_callStep lz_linuxCalls M) s g" '(!! lzTellAny s g c n))
		(theorem F lzIsBufferC ((M class) (m u set)) #"m = M -> ((pr m u e. lz_linuxBuffer -> lz_buffer m u) <-> (pr M u e. lz_linuxBuffer -> lz_buffer M u))" (proof (by congr)))
		(theorem F lzBufferOf ((M class) (u set) (bound m set)) #"xSet M -> pr M u e. lz_linuxBuffer -> lz_buffer M u"
			'(!! opsUse m Lid (mpbid (Lsyl lzIsBufferC anr) (La1i (bi1i lz_linuxBufferAt)))))
		(theorem F lzWorldBuffer ((Y C L H M Z class) (bound u m set)) #"xSet M /\ lz_world lz_linuxBuffer Y C L H M Z -> E. u lz_hasBuffer H M Z u"
			(with-dummies (d1 d2 d3 d4 d5) (map-ex '(u) (pth 'anr 'anr 'anl)
				`(iand ,(pth (up 1) 'anr 'anl) (iand (Lmpd ,(fst 'anr) (Lsyl (!! lzBufferOf m) (Lsyl anl anl))) ,(snd 'anr))))))
		(theorem F pub lz_worldBuffer ((Y C L H M Z class) (bound u set)) #"xSet M /\ lz_world lz_linuxBuffer Y C L H M Z -> E. u lz_hasBuffer H M Z u" '(!! lzWorldBuffer u m))

		(define (goes a k)
			(str "(lz_hasRuntime P /\\ lz_mayFail W s) /\\ (lz_world lz_linuxBuffer Y C L H M z /\\ skv_is G " a
				" (pr yo_any z)) -> lz_goes lz_linuxBuffer I (lz_callStep lz_linuxCalls W) P Y C L H M G " k " s"))
		(define (go-stmt n) (goes "A" (str "(yb_jump " (number-text n) " (sxd_from1 (sxd_cons A mz)))")))
		(define (in-stmt n) (goes "u1" (str "lzb_" n)))
		(define (goes-by rule . hyps)
			`(!! iald g (skr_sets ,(uses '(u) `(Lsyl (!! lz_worldBuffer u) (iand ,(snd 'anr) ,(pth 'anl 'anr 'anl)))
				`(Lsyl (!! ,rule s g ,@hyps) (iand
					(iand ,(pth (up 2) 'anl 'anl) (Lsyl (!! lz_tellAny s g) ,(pth (up 2) 'anl 'anr)))
					(iand anr ,(pth (up 2) 'anr 'anr))))))))
		(theorem F lzInNoProcedure ((I P Y C L H M G W class) (z set) (bound s g u set)) (in-stmt 50) (goes-by 'lz_noProcedureIn))
		(theorem F lzInWrongCount ((I P Y C L H M G W class) (z set) (bound s g u set)) (in-stmt 51) (goes-by 'lz_wrongCountIn))
		(theorem F lzInWrongArgument ((I P Y C L H M G W class) (z set) (bound s g u set)) (in-stmt 52) (goes-by 'lz_wrongArgumentIn))
		(theorem F pub lz_inNoProcedure ((I P Y C L H M G W class) (z set) (bound s set)) (in-stmt 50) '(!! lzInNoProcedure s g u))
		(theorem F pub lz_inWrongCount ((I P Y C L H M G W class) (z set) (bound s set)) (in-stmt 51) '(!! lzInWrongCount s g u))
		(theorem F pub lz_inWrongArgument ((I P Y C L H M G W class) (z set) (bound s set)) (in-stmt 52) '(!! lzInWrongArgument s g u))
		(theorem F lzGoNoProcedure ((I P Y C L H M G W A class) (z set) (bound s g u set) (hA #"xSet A")) (go-stmt 50) (goes-by 'lz_noProcedure 'hA))
		(theorem F lzGoWrongCount ((I P Y C L H M G W A class) (z set) (bound s g u set) (hA #"xSet A")) (go-stmt 51) (goes-by 'lz_wrongCount 'hA))
		(theorem F lzGoWrongArgument ((I P Y C L H M G W A class) (z set) (bound s g u set) (hA #"xSet A")) (go-stmt 52) (goes-by 'lz_wrongArgument 'hA))
		(theorem F pub lz_goNoProcedure ((I P Y C L H M G W A class) (z set) (bound s set) (hA #"xSet A")) (go-stmt 50) '(!! lzGoNoProcedure s g u hA))
		(theorem F pub lz_goWrongCount ((I P Y C L H M G W A class) (z set) (bound s set) (hA #"xSet A")) (go-stmt 51) '(!! lzGoWrongCount s g u hA))
		(theorem F pub lz_goWrongArgument ((I P Y C L H M G W A class) (z set) (bound s set) (hA #"xSet A")) (go-stmt 52) '(!! lzGoWrongArgument s g u hA))
		))
