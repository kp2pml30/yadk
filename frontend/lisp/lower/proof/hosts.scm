# What the proof of the runtime asks of a platform, and that the machine of its calls allows the writes of the blocks
(define-library (frontend lisp lower proof hosts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof fails) F) frontend/lisp/lower/proof/fails:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/hosts"))
		(import-unit F frontend/lisp/lower/proof/fails:F)
		(define F (congr-lemmas F '((lk_writes 5 #t) (lz_failsBy 6 #t))))
		(define V 'xSetS)

		# -- The platform
		(define short #"(lz_outcome V F b u1 r e /\ ~ io_moved u1 r)")
		(def F lz_mayFall ((V F class) (dummy b r e set)) wff (str "A. b E. r E. e " short))
		(define err-row "(lz_tellsBy V (lk_said c) g h -> pr (lm_err c) (pr g (pr (linux_amd64_exitEvent u1) h)) e. K)")
		(define out-row #"(lk_writes u1 c t g h /\ (t = c /\ k = h \/ ~ t = c /\ lz_failsBy V u1 c t h k) -> pr (lm_out c t) (pr g k) e. K)")
		(def F lz_host ((K V class) (dummy c t g h k set)) wff
			(str "lz_hasEnds K /\\ ((A. c A. g A. h " err-row " /\\ A. c A. t A. g A. h A. k " out-row ") /\\ (lz_mayFall V u1 /\\ lz_mayFall V u2))"))
		(def F lz_hosts ((K V P class)) wff #"lz_host K V /\ (lz_canPut V P /\ lz_canGet K P)")
		(theorem F lzHostErr ((K V class) (bound c g h set)) (str "lz_host K V -> " err-row) (with-dummies (d1 d2) (all-of '(c g h) (pth 'anr 'anl 'anl))))
		(theorem F lzHostOut ((K V class) (bound c t g h k set)) (str "lz_host K V -> " out-row) (all-of '(c t g h k) (pth 'anr 'anl 'anr)))
		(theorem F lzHostFall ((K V class)) #"lz_host K V -> lz_mayFall V u1 /\ lz_mayFall V u2" (with-dummies (d1 d2 d3 d4 d5) (snd 'anr)))
		(theorem F lzHostHasEnds ((K V class)) "lz_host K V -> lz_hasEnds K" (with-dummies (d1 d2 d3 d4 d5) 'anl))
		(theorem F pub lz_hostEnds ((K V P class)) "lz_hosts K V P -> lz_hasEnds K" '(Lsyl lzHostHasEnds anl))
		(theorem F pub lz_hostPut ((K V P class)) "lz_hosts K V P -> lz_canPut V P" (fst 'anr))
		(theorem F pub lz_hostGet ((K V P class)) "lz_hosts K V P -> lz_canGet K P" (snd 'anr))

		# -- An event goes on from the calls until now by those until K, and more
		(def F local lzOnTo ((R class) (x set) (dummy y set)) class #"{y | io_chain x R y}")
		(theorem F lzOnToAt ((x y set) (R class)) #"y ec. lzOnTo R x <-> io_chain x R y" '(!! mBeta u ioRC))
		(theorem F lzOnToS ((R class) (x v w set)) #"(T. /\ v ec. lzOnTo R x) /\ iterEdge v w R -> w ec. lzOnTo R x"
			`(Lsyl (bi2i lzOnToAt) (Lsyl ioRS (iand (Lsyl (bi1i lzOnToAt) ,(snd 'anl)) anr))))
		(theorem F lzChainTrans ((R class) (x y z set)) #"io_chain x R y /\ io_chain y R z -> io_chain x R z"
			'(Lsyl (bi1i lzOnToAt) (Lsyl (!! ioInd v w lzOnToS) (iand (iand (La1i tru) (Lsyl (bi2i lzOnToAt) anl)) anr))))

		# the calls of an event that writes S: T is written, the program is told of T, and the calls are those until k then
		(define told #"((io_starts S t /\ lk_writes F S t g h) /\ (t = S /\ k = h \/ ~ t = S /\ lz_failsBy V F S t h k))")
		(define has-event #"E. f E. q E. j ((pr s (pr f q) e. M /\ ~ f = mz) /\ (pr f (pr g j) e. K /\ io_chain k io_adds j))")
		(def F local lzTellsWith ((K M V F S class) (s g set) (dummy t h k f q j set)) wff (str "A. t A. h A. k (" told " -> " has-event ")"))
		(define with "lzTellsWith K M V F S s g")
		(theorem F lzWithAt ((K M V F S class) (s g set) (bound t h k f q j set)) (str with " -> " told " -> " has-event) (all-of '(t h k) 'Lid))
		(define (goes h) (str "pr (pr s (pr g " h ")) (pr e (pr s (pr g i))) e. lz_callStep K M"))
		(theorem F lzWithCall ((K M V F S class) (bound s g t h k f q j d e i set))
			(str "(" with " /\\ " told ") /\\ ((~ e = mz /\\ i = pr e d) /\\ io_chain i io_adds k) -> " (goes "d"))
			(uses '(f q j) `(Lmpd ,(snd 'anl) (Lsyl (!! lzWithAt t h k f q j) ,(fst 'anl)))
				`(Lsyl (!! lz_callDo s f q g d e i j)
					(iand ,(fst 'anr) (iand ,(pth (up 1) 'anr 'anl) (iand ,(pth 'anr 'anr 'anl) (Lsyl lzChainTrans (iand ,(pth (up 1) 'anr 'anr) ,(pth 'anr 'anr 'anr)))))))))

		# -- A write that failed for the next octet, with a call or none
		(theorem F lzFallAt ((V F class) (bound b r e set)) (str "lz_mayFall V F -> E. r E. e " short) '(!! eal b))
		(theorem F lzFallC ((V F class) (b m r e set)) #"m = u1 -> (lz_outcome V F b m r e /\ ~ io_moved m r <-> lz_outcome V F b u1 r e /\ ~ io_moved u1 r)" (proof (by congr)))
		(theorem F lzFalls ((V F S class) (u i o set) (bound k l m r e set))
			#"(word_below word_mod8 o /\ io_starts S (io_cat u (bytes_one o))) /\ lz_mayFall V F -> E. k (lz_failsBy V F S u i k /\ io_chain i io_adds k)"
			(wits `((l (xOneSet ,V)) (m ,(num 1)))
				(uses '(r e) `(Lsyl (!! lzFallAt l r e) ,(snd (up 2)))
					(let*
						((write (λ (d) `(iand (Lsyl lzNextR (iand ,(fst (up d)) (iand ,(at d 1) ,(at d 2)))) (mpbird (Lsyl lzFallC ,(at d 2)) ,(at d 3)))))
							(fails (λ (how) `(Lsyl (!! lzFailsByI l m r e) (iand ,(write 5) ,how)))))
						`(casesd
							(exp ,(put-as 'k V `(iand ,(fails `(orld (iand ,(at 5 4) anr))) (Lsyl ioR0 anr))))
							(exp ,(put-as 'k `(xSetP ,V ,V) `(iand ,(fails `(orrd (iand ,(at 5 4) anr)))
								(Lsyl ioRS (iand (Lsyl ioR0 ,refl) (Lsyl (bi2i (!! ioAddAt e)) (Lsyl (!! iex e) anr))))))))))))

		# -- After a write, with its call e, an event goes on
		(define new #"(~ e = mz /\ i = pr e h)")
		(define after #"(io_starts S u /\ lk_writes F S u g i)")
		(theorem F lzPutStop ((K M V F S class) (bound s g u k h e i a f q j set))
			(str "(" with " /\\ (" after " /\\ ~ u = S)) /\\ (" new " /\\ (lz_failsBy V F S u i k /\\ io_chain i io_adds k)) -> " (goes "h"))
			(with-sets `((a (La1i ,V))) (λ (d lf rl eq)
				(let ((c (up d)))
					`(Lsyl (!! lzWithCall s g u a k f q j h e i)
						(iand
							(iand ,(pth c 'anl 'anl) (iand
								(iand ,(pth c 'anl 'anr 'anl 'anl) ,(rl '(lk_writes F S u g a) (pth c 'anl 'anr 'anl 'anr)))
								(orrd (iand ,(pth c 'anl 'anr 'anr) ,(rl '(lz_failsBy V F S u a k) (pth c 'anr 'anr 'anl))))))
							(iand ,(pth c 'anr 'anl) ,(pth c 'anr 'anr 'anr))))))))
		(theorem F lzPutMoved ((K M V F S L class) (bound s g u h e i a k f q j o l m r1 e1 set))
			(str "(" with " /\\ (bytes_seq S L /\\ lz_mayFall V F)) /\\ (" after " /\\ " new ") -> " (goes "h"))
			`(casesd
				(exp ,(with-sets `((a (La1i ,V)) (k (La1i ,V))) (λ (d lf rl eq)
					(let ((c (up (+ d 1))))
						`(Lsyl (!! lzWithCall s g u a k f q j h e i)
							(iand
								(iand ,(pth c 'anl 'anl) (iand
									(iand ,(pth c 'anr 'anl 'anl) ,(rl '(lk_writes F S u g a) (pth c 'anr 'anl 'anr)))
									(orld (iand ,(at (+ d 1) 1) ,(to (at 2 2) (at 2 1))))))
								(iand ,(pth c 'anr 'anr) (Lsyl ioR0 ,(at 2 2)))))))))
				(exp ,(uses '(o) `(Lsyl (!! lzRest o) (iand (iand ,(pth (up 1) 'anr 'anl 'anl) ,(pth (up 1) 'anl 'anr 'anl)) anr))
					(uses '(k) `(Lsyl (!! lzFalls k l m r1 e1) (iand anr ,(pth (up 2) 'anl 'anr 'anr)))
						`(Lsyl (!! lzPutStop s g u k h e i a f q j)
							(iand (iand ,(pth (up 3) 'anl 'anl) (iand ,(pth (up 3) 'anr 'anl) ,(at 3 1))) (iand ,(pth (up 3) 'anr 'anr) anr))))))))

		(define given (str "(lz_canPut V P /\\ (bytes_seq S L /\\ lz_mayFall V F)) /\\ " with))
		(define call #"(((x_seq t /\ lk_writes F S t g h) /\ (lk_next S t b n /\ lz_outcome V F b n r e)) /\ ~ e = mz)")
		(theorem F lzPutCall ((K M V P F S L class) (bound s g t h b n r e i u a k f q j o l m r1 e1 set) (hF #"xSet F"))
			(str "((" given ") /\\ " call ") /\\ i = pr e h -> " (goes "h"))
			(let*
				((call (λ (d . path) (apply pth `(,(up d) anl anr ,@path)))) (seq (λ (d) (call d 'anl 'anl 'anl))) (writes (λ (d) (call d 'anl 'anl 'anr)))
					(next (λ (d) (call d 'anl 'anr 'anl))) (outcome (λ (d) (call d 'anl 'anr 'anr))) (new (λ (d) `(iand ,(call d 'anr) ,(snd (up d)))))
					(with (λ (d) (pth (up d) 'anl 'anl 'anr))) (octets (λ (d) (pth (up d) 'anl 'anl 'anl 'anr)))
					(took (λ (d p) `(Lsyl ioTakeSeq (iand ,(fst (snd (next d))) ,p)))))
				(split (pth 'anl 'anr 'anl 'anr 'anr 'anr 'anr)
					`(!! opsUse u (Lsyl lzSet (Lsyl ioCatSeq (iand ,(seq 1) ,(took 1 (fst 'anr)))))
						(Lsyl (!! lzPutMoved s g u h e i a k f q j o l m r1 e1) (iand (iand ,(with 2) ,(octets 2)) (iand
							(iand
								(mpbird (Lsyl ioStartsC anr) (Lsyl ioStartsTake (iand (iand ,(snd (snd (next 2))) ,(seq 2)) ,(took 2 (fst (at 2 1))))))
								(mpbird (Lsyl lzWritesI (mEqTrd ,(snd (up 2)) (Lsyl xEq1 ,(snd (at 2 1)))))
									(mpbird (Lsyl lzWritesT anr) (Lsyl (!! lz_wroteTo t b n r g h hF) (iand (iand ,(seq 2) ,(writes 2)) (iand ,(next 2) ,(fst (at 2 1))))))))
							,(new 2)))))
					(with-sets `((a (La1i ,V)) (k (La1i ,V))) (λ (d lf rl eq)
						(let ((c (+ d 1)))
							(lf '(wcel (pr (pr s (pr g a)) (pr e (pr s (pr g i)))) (lz_callStep K M))
								`(Lsyl (!! lzWithCall s g t h k f q j a e i)
									(iand
										(iand ,(with c) (iand
											(iand (Lsyl lzStartsNext (iand ,(seq c) ,(next c))) ,(writes c))
											(orrd (iand (Lsyl lzNotAll (iand (iand ,(seq c) ,(next c)) ,(fst (octets c))))
												,(rl '(lz_failsBy V F S t h k) `(Lsyl (!! lzFailsByI b n r e) (iand (iand ,(next c) (iand ,(outcome c) ,(fst (at c 1)))) (orrd ,(new c)))))))))
										(iand (iand ,(call c 'anr) ,(rl '(= i (pr e a)) (snd (up c)))) (Lsyl ioR0 ,(at 2 2))))))))))))
		(theorem F lzPutToC ((K M class) (s g h e i set)) (str "i = pr e h -> (" (goes "h") " <-> pr (pr s (pr g h)) (pr e (pr s (pr g (pr e h)))) e. lz_callStep K M)") (proof (by congr)))
		(theorem F lzPutBy ((K M V P F S L class) (bound s g t h b n r e i u a k f q j o l m r1 e1 set) (hF #"xSet F"))
			(str given " -> lz_mayPut V P (lz_callStep K M) s F S g")
			`(iand ,(pth 'anl 'anl)
				,(foldr (λ (x p) `(!! iald ,x ,p))
					`(exp ,(wits `((i (xSetP ,V ,V))) '(mpbid (Lsyl lzPutToC anr) (!! lzPutCall s g t h b n r e i u a k f q j o l m r1 e1 hF))))
					'(t h b n r e))))

		# -- The writes of `out` and of a message
		(define (event-ne n) `(mpbird (noteqd (Lsyl Teqeq1 ,(at 4 2))) (La1i (xPairNe ,(num n)))))
		(define (every body) (foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,body) '(t h k)))
		(define writes `(iand ,(pth (at 4 1) 'anl 'anr) ,(snd (at 4 1))))
		(theorem F lzWithOut ((K M V class) (bound s c g t h k f q j set)) #"lz_host K V /\ lz_outs M s c -> lzTellsWith K M V u1 c s g"
			(every (put-as 'f `(xSetP ,(num 2) ,(pS V V))
				(map-ex '(q) `(Lmpd ,(pth (up 1) 'anr 'anl 'anl) (Lsyl (!! eal t) ,(pth (up 1) 'anl 'anr)))
					(put-as 'j V
						`(iand (iand (mpbird (Lsyl lzStepC ,(at 4 2)) ,(at 4 3)) ,(event-ne 2))
							(iand
								(mpbird (Lsyl skrElL ,(cong2 (at 4 2) '(Lsyl xEq2 anr))) (Lmpd ,writes (Lsyl (!! lzHostOut c t g h k) ,(pth (up 4) 'anl))))
								(Lsyl ioR0 anr))))))))
		(theorem F lzTellsOf ((V S class) (g k set) (bound t h set))
			#"lk_writes u2 S t g h /\ (t = S /\ k = h \/ ~ t = S /\ lz_failsBy V u2 S t h k) -> lz_tellsBy V S g k"
			(ex '(t h) `(iand anl (Lmpd anr (orim2d (exp ,(snd 'anr)))))))
		(theorem F lzWithErr ((K M V class) (bound s c g t h k f q j a set)) #"lz_host K V /\ pr s (pr (lm_err c) mz) e. M -> lzTellsWith K M V u2 (lk_said c) s g"
			(every (put-as 'f `(xSetP ,(num 1) ,V) (put-as 'q (num 0) (put-as 'j `(xSetP (xSetP ,(num 60) ,(num 1)) ,V)
				`(iand (iand (mpbird (Lsyl lzErrStepC (iand ,(at 4 2) ,(at 4 3))) ,(pth (up 4) 'anr)) ,(event-ne 1))
					(iand
						(mpbird (Lsyl skrElL ,(cong2 (at 4 2) '(Lsyl xEq2 anr)))
							(Lmpd (Lsyl (!! lzTellsOf t h) ,writes) (Lsyl (!! lzHostErr c g k) ,(pth (up 4) 'anl))))
						(Lsyl ioRS (iand (Lsyl ioR0 ,refl) (Lsyl (bi2i (!! ioAddAt a)) ,(put-as 'a `(xSetP ,(num 60) ,(num 1)) `(mEqTrd ,(at 5 4) (Lsyl xEq1 (opsSym anr))))))))))))))
		(define hosts "lz_hosts K V P")
		(define calls "(lz_callStep K M)")
		(define may-out (str hosts #" /\ (lz_outs M s c /\ bytes_seq c L) -> lz_mayPut V P " calls " s u1 c g"))
		(theorem F lzHostMayOut ((K V P M L class) (bound s c g t h b n r e i u a k f q j o l m r1 e1 set)) may-out
			`(Lsyl (!! lzPutBy s g t h b n r e i u a k f q j o l m r1 e1 ,(num 1))
				(iand (iand (Lsyl lz_hostPut anl) (iand ,(snd 'anr) (Lsyl anl (Lsyl lzHostFall ,(fst 'anl))))) (Lsyl (!! lzWithOut s c g t h k f q j) (iand ,(fst 'anl) ,(fst 'anr))))))
		(define more '(q1 q2 q3 q4 q5 q6 q7 q8 q9 qa qb qc qd qe qf qg qh qi))
		(theorem F pub lz_hostMayOut ((K V P M L class) (bound s c g set)) may-out (named `(!! lzHostMayOut s c g ,@more)))
		(define may-err (str hosts #" /\ (pr s (pr (lm_err c) mz) e. M /\ bytes_seq c L) -> "))
		(theorem F lzHostMayErr ((K V P M L class) (bound s c g t h b n r e i u a k f q j o l m r1 e1 set)) (str may-err "lz_mayPut V P " calls " s u2 (lk_said c) g")
			`(Lsyl (!! lzPutBy s g t h b n r e i u a k f q j o l m r1 e1 ,(num 2))
				(iand (iand (Lsyl lz_hostPut anl) (iand (Lsyl lz_saidSeq ,(snd 'anr)) (Lsyl anr (Lsyl lzHostFall ,(fst 'anl)))))
					(Lsyl (!! lzWithErr s c g t h k f q j a) (iand ,(fst 'anl) ,(fst 'anr))))))
		(define tell (str may-err "lz_mayTell V P " calls " s c g"))
		(theorem F lzHostTell ((K V P M L class) (bound s c g i t h b n r e u a k f q j o l m r1 e1 set)) tell
			`(iand (!! lzHostMayErr s c g t h b n r e i u a k f q j o l m r1 e1)
				(!! iald i (exp (Lsyl (lz_exitsWith (xSetP ,(num 1) ,V) ,(num 1) (xPairNe ,(num 1)))
					(iand ,(pth 'anl 'anr 'anl) (Lmpd anr (Lsyl (!! lzHostErr c g i) ,(pth 'anl 'anl 'anl)))))))))
		(theorem F pub lz_hostTell ((K V P M L class) (bound s c g set)) tell (named `(!! lzHostTell s c g ,@more)))
		(theorem F lzMayFailWith ((M class) (s set) (bound c n set)) #"lz_mayFail M s -> bytes_seq c n -> pr s (pr (lm_err c) mz) e. M" (all-of '(c n) 'Lid))
		(define can-tell (str hosts #" /\ lz_mayFail M s -> lz_canTell V P " calls " s"))
		(theorem F lzHostCanTell ((K V P M class) (bound s g c n set)) can-tell
			`(!! iald g (!! iald c (!! iald n (exp (Lsyl (!! lz_hostTell s c g)
				(iand ,(fst 'anl) (iand (Lmpd anr (Lsyl (!! lzMayFailWith c n) ,(snd 'anl))) anr))))))))
		(theorem F pub lz_hostCanTell ((K V P M class) (bound s set)) can-tell '(!! lzHostCanTell s g c n))
))
