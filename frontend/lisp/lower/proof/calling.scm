# The writes of a platform, call by call
(define-library (frontend lisp lower proof calling)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof platform) F) frontend/lisp/lower/proof/platform:)
		(prefix (only (frontend lisp lower proof writes) F) frontend/lisp/lower/proof/writes:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/calling"))
		(import-unit F frontend/lisp/lower/proof/platform:F)
		(import-unit F frontend/lisp/lower/proof/writes:F)
		(define V 'xSetS)

		(define fails #"(lk_next S T b n /\ (lz_outcome V F b n r e /\ ~ io_moved n r)) /\ (e = mz /\ H = G \/ ~ e = mz /\ H = pr e G)")
		(def F lz_failsBy ((V F S T G H class) (dummy b n r e set)) wff (str "E. b E. n E. r E. e (" fails ")"))
		(def F lz_tellsBy ((V S G H class) (dummy t g set)) wff
			#"E. t E. g (lk_writes u2 S t G g /\ (t = S /\ H = g \/ lz_failsBy V u2 S t g H))")
		(theorem F lzFailsByI ((V F S T G H class) (bound b n r e set)) (str fails " -> lz_failsBy V F S T G H") (ex '(b n r e) 'Lid))
		(theorem F pub lz_failsByFrom ((V F S T class) (t g h set)) #"io_starts S T /\ lz_failsBy V F T t g h -> lz_failsBy V F S t g h"
			(with-dummies ,(names-of 0)
				(map-ex '(d1 d2 d3 d4) 'anr `(iand (iand (Lsyl lzNextFrom (iand ,(pth (up 1) 'anl) ,(pth 'anr 'anl 'anl))) ,(pth 'anr 'anl 'anr)) ,(snd 'anr)))))
		(theorem F lzTellsByI ((V S class) (g h set) (bound u k set)) #"u = S /\ lk_writes u2 S u g h -> lz_tellsBy V S g h"
			(wits `((k ,V)) (ex '(u k) `(iand (mpbird (Lsyl lzWritesI anr) ,(pth 'anl 'anr)) (orld (iand ,(pth 'anl 'anl) (opsSym anr)))))))
		(theorem F pub lz_tellsAll ((V S class) (g h set)) #"xSet S /\ lk_writes u2 S S g h -> lz_tellsBy V S g h"
			`(!! opsUse u anl (Lsyl (!! lzTellsByI u k) (iand anr (mpbird (Lsyl lzWritesT anr) ,(pth 'anl 'anr))))))
		(theorem F pub lz_tellsFailed ((V S class) (bound t g i h set)) #"lk_writes u2 S t g i /\ lz_failsBy V u2 S t i h -> lz_tellsBy V S g h"
			(with-dummies ,(names-of 0) (ex '(t i) `(iand anl (orrd anr)))))

		(define call #"(((x_seq t /\ lk_writes F S t g h) /\ (lk_next S t b n /\ lz_outcome V F b n r e)) /\ ~ e = mz)")
		(define row "pr (pr s (pr g h)) (pr e (pr s (pr g (pr e h)))) e. T")
		(def F lz_mayPut ((V P T s F S g class) (dummy t h b n r e set)) wff
			(str "lz_canPut V P /\\ A. t A. h A. b A. n A. r A. e (" call " -> " row ")"))
		(define names '(t h b n r e))
		(theorem F lzMayCall ((V P T F S class) (s g set) (bound t h b n r e set)) (str "lz_mayPut V P T s F S g -> " call " -> " row) (all-of names 'anr))
		(theorem F lzMayOp ((V P T F S class) (s g set)) "lz_mayPut V P T s F S g -> lz_canPut V P" (with-dummies (d1 d2 d3 d4 d5 d6) 'anl))
		(theorem F pub lz_mayPutSome ((V P T F S U class) (s g set)) #"io_starts S U /\ lz_mayPut V P T s F S g -> lz_mayPut V P T s F U g"
			`(iand (Lsyl lzMayOp anr)
				,(foldr (λ (x p) `(!! iald ,x ,p))
					`(exp (Lmpd
						(iand (iand
							(iand ,(pth 'anr 'anl 'anl 'anl) (Lsyl lz_writesFrom (iand ,(pth 'anl 'anl) ,(pth 'anr 'anl 'anl 'anr))))
							(iand (Lsyl lzNextFrom (iand ,(pth 'anl 'anl) ,(pth 'anr 'anl 'anr 'anl))) ,(pth 'anr 'anl 'anr 'anr))) ,(snd 'anr))
						(Lsyl (!! lzMayCall ,@names) ,(pth 'anl 'anr))))
					names)))
))
