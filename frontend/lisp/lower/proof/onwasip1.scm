# WASIp1 as the platform of the runtime. A count that the program is told is as on Linux; only the errors differ
(define-library (frontend lisp lower proof onwasip1)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-lt)
		(frontend sx baseline proof tac)
		(prefix (only (frontend lisp lower proof onlinux) F) frontend/lisp/lower/proof/onlinux:)
		(prefix (only (frontend lisp lower proof fdsys) F) frontend/lisp/lower/proof/fdsys:)
		(prefix (only (frontend lisp lower proof fdcalls) F) frontend/lisp/lower/proof/fdcalls:)
		(prefix (only (frontend lisp lower proof wasip1ops) F) frontend/lisp/lower/proof/wasip1ops:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/onwasip1"))
		(import-unit F frontend/lisp/lower/proof/onlinux:F)
		(import-unit F frontend/lisp/lower/proof/fdsys:F)
		(import-unit F frontend/lisp/lower/proof/fdcalls:F)
		(import-unit F frontend/lisp/lower/proof/wasip1ops:F)
		(define V 'xSetS)
		(define P2 (pS V V))
		(define P3 (pS V V V))
		(define (every names body) (foldr (λ (x p) `(!! iald ,x ,p)) body names))
		(define (exs names p) (foldr (λ (x p) `(!! exeqd ,x ,p)) p names))
		(define (inj a b c d p) `(xInjD ,a ,b ,c ,d ,p))
		# P is a disjunction, and both sides take names
		(define (split-exs p names1 l names2 r) (el2 p (case-ex names1 l) (case-ex names2 r)))
		(define (absurd p not-p) `(sylc absurdr ,p ,not-p))

		# -- What 1 write may do
		(define (wrote e) (str "E. " e " (wasip1_error R " e #" /\ E = w32_refusedEvent u1 F " e #") \/ E. s E. l (wp1_event u1 F B N s l /\ wasip1_reply s l R E)"))
		(def F lz_wasip1Wrote ((F B N R E class) (dummy s l e set)) wff (wrote "e"))
		(define (row x) (str "E. f E. b E. n E. r E. e (" x #" = pr (pr f (pr b n)) (pr r e) /\ lz_wasip1Wrote f b n r e)"))
		(def F lz_wasip1Writes ((dummy x f b n r e set)) class (str "{x | " (row "x") "}"))
		(theorem F lzvIn ((y set) (bound x f b n r e set)) (str "y ec. lz_wasip1Writes <-> " (row "y"))
			`(!! mBeta x ,(exs '(f b n r e) '(aneq1d (Lsyl Teqeq1 (bi2i mSetEq))))))
		(theorem F lzvWroteC ((f b n r e g c m k d set))
			#"((f = g /\ (b = c /\ n = m)) /\ (r = k /\ e = d)) -> (lz_wasip1Wrote f b n r e <-> lz_wasip1Wrote g c m k d)" (proof (by congr)))
		(theorem F lzvRowTo ((g c m k d y set) (bound f b n r e set)) (str "y = pr (pr g (pr c m)) (pr k d) /\\ " (row "y") " -> lz_wasip1Wrote g c m k d")
			`(imp ,(case-ex '(f b n r e)
				(note (inj P3 P2 P3 P2 `(mEqTrd (opsSym ,(fst 'anr)) anl))
					(note (inj V P2 V P2 (fst 'anr))
						`(mpbid (Lsyl lzvWroteC (iand (iand ,(fst 'anr) ,(inj V V V V (snd 'anr))) ,(inj V V V V (snd (at 2 1))))) ,(snd (at 3 1))))))))
		(theorem F lzvRowFrom ((g c m k d y set) (bound f b n r e set)) (str "lz_wasip1Wrote g c m k d /\\ y = pr (pr g (pr c m)) (pr k d) -> " (row "y"))
			(put-as 'f V (put-as 'b V (put-as 'n V (put-as 'r V (put-as 'e V
				`(iand
					(mEqTrd ,(snd (up 5)) (opsSym ,(cong2 (cong2 (at 5 1) (cong2 (at 5 2) (at 5 3))) (cong2 (at 5 4) (at 5 5)))))
					(mpbird (Lsyl lzvWroteC (iand (iand ,(at 5 1) (iand ,(at 5 2) ,(at 5 3))) (iand ,(at 5 4) ,(at 5 5)))) ,(fst (up 5))))))))))
		(theorem F lzvAt ((g c m k d set) (bound x f b n r e y set)) #"pr (pr g (pr c m)) (pr k d) e. lz_wasip1Writes <-> lz_wasip1Wrote g c m k d"
			`(ibii
				(Lsyl (!! eex y (Lsyl (!! lzvRowTo f b n r e) (iand anl (Lsyl (bi1i (!! lzvIn x f b n r e)) anr)))) (bi1i (!! df_clel y)))
				(!! opsUse y (La1i (xSetP ,P3 ,P2))
					(Lsyl (bi2i (!! df_clel y)) (Lsyl (!! iex y) (iand anr (Lsyl (bi2i (!! lzvIn x f b n r e)) (!! lzvRowFrom f b n r e))))))))
		(theorem F lzvAtC ((F class) (f b n r e set))
			#"f = F -> ((pr (pr f (pr b n)) (pr r e) e. lz_wasip1Writes <-> lz_wasip1Wrote f b n r e) <-> (pr (pr F (pr b n)) (pr r e) e. lz_wasip1Writes <-> lz_wasip1Wrote F b n r e))"
			(proof (by congr)))
		(theorem F lzvAtOf ((F class) (b n r e set) (bound f x f1 b1 n1 r1 e1 y set) (hF #"xSet F"))
			#"T. -> (pr (pr F (pr b n)) (pr r e) e. lz_wasip1Writes <-> lz_wasip1Wrote F b n r e)"
			'(!! opsUse f (La1i hF) (mpbid (Lsyl lzvAtC anr) (La1i (!! lzvAt x f1 b1 n1 r1 e1 y)))))
		(theorem F pub lz_wasip1WritesAt ((F class) (b n r e set) (hF #"xSet F"))
			#"pr (pr F (pr b n)) (pr r e) e. lz_wasip1Writes <-> lz_wasip1Wrote F b n r e" '(ax_mp tru (!! lzvAtOf f x f1 b1 n1 r1 e1 y hF)))

		# -- Errors and events
		(theorem F lzvErrnoLt ((E class)) #"pNat E /\ ~ paLT (pAdd u40 (pAdd u8 u4)) E -> paLT E u1000" (proof (by lia :cert ((0 1)))))
		(define errno (pth 'anr 'anl))
		(define errno-nat (pth errno 'anl 'anl 'anr 'anl))
		(theorem F lzvError ((R X class) (bound e set)) #"wasip1_error R X -> linux_amd64_error R"
			(named `(!! opsUseNat e ,errno-nat
				(Lmpd (mpbird (Lsyl lzfErrorC anrr) anl)
					(exp (iand ,(fst 'anr) ,(let ((of (λ (p) `(Lsyl ,p anr))))
						(ex '(e) `(iand (iand (iand (Lsyl lit_fin ,(of errno-nat)) (Lsyl lzvErrnoLt (iand ,(of errno-nat) ,(of (snd errno))))) ,(of (pth errno 'anl 'anr))) ,(of (pth 'anr 'anr)))))))))))
		(theorem F lz_wasip1Error ((R X class)) #"wasip1_error R X -> linux_amd64_error R" '(!! lzvError e))
		(theorem F lzvEventW ((F W N S L class)) #"wp1_event u1 F W N S L -> linux_amd64_count N S /\ L = linux_amd64_writeEvent F W S"
			`(iand ,(pth 'anl 'anr) (Lmpd anr (eord (exp ,(absurd (fst 'anr) `(La1i ,(ne 1 0)))) (exp ,(snd 'anr))))))
		(theorem F lzvEventR ((F W N S L class)) #"wp1_event mz F W N S L -> linux_amd64_count N S /\ L = linux_amd64_readEvent F N S (bytes_slice W mz S)"
			`(iand ,(pth 'anl 'anr) (Lmpd anr (eord (exp ,(snd 'anr)) (exp ,(absurd (fst 'anr) `(La1i ,(ne 0 1))))))))
		(theorem F lzvReplyE ((S L R E class) (bound c set)) #"wasip1_reply S L R E -> R = S /\ E = L \/ E. c (wasip1_error R c /\ E = w32_failedEvent L c)" 'Lid)
		(theorem F lzvFailedC ((L M X class)) #"L = M -> w32_failedEvent L X = w32_failedEvent M X" (proof (by congr)))
		# not silence, by the event P, whose first number is K
		(define (event-ne k p) `(mpbird (noteqd (Lsyl Teqeq1 ,p)) (La1i (xPairNe ,(num k)))))
		(define after #"(E = mz /\ H = G \/ ~ E = mz /\ H = pr E G)")
		# H is the history behind the event E, which is X
		(define (behind h x) `(mEqTrd ,h (Lsyl xEq1 ,x)))

		# -- The outcomes of a write
		(define few #"(pNat n /\ ~ paLT u10000 n)")
		(theorem F lzvOver ((X wff) (n r set)) (str few #" /\ linux_amd64_error r -> pNat r /\ (io_moved n r /\ X \/ ~ io_moved n r /\ (r = mz \/ paLT n r))")
			`(iand (Lsyl sklErrNat anr) (orrd (iand
				(Lsyl inot (exp ,(absurd (pth 'anl 'anr) (snd 'anr))))
				(orrd (Lsyl sklErrLt (iand (Lsyl lzFewer anl) anr)))))))
		(theorem F lzvCountC ((N S R class)) #"R = S -> (linux_amd64_count N R <-> linux_amd64_count N S)" (proof (by congr)))
		(theorem F lzvWriteC ((F B S R class)) #"R = S -> linux_amd64_writeEvent F B R = linux_amd64_writeEvent F B S" (proof (by congr)))
		(theorem F lzvWroteE ((F B N R E class) (bound s l c set)) (str "lz_wasip1Wrote F B N R E -> " (wrote "c")) 'Lid)
		# the write of an event in the last fact but D, and of its count
		(define (wrote-is k d) (snd `(Lsyl lzvEventW ,(fst (at k d)))))
		(define (wrote-count k d) (fst `(Lsyl lzvEventW ,(fst (at k d)))))
		# the event of the write whose count is told by the fact I of K, behind that of the write
		(define (told-event k i) `(mEqTrd (mEqTrd ,(snd (at k i)) ,(wrote-is k (- i 1))) (opsSym (Lsyl lzvWriteC ,(fst (at k i))))))
		(define (told-count k i) `(mpbird (Lsyl lzvCountC ,(fst (at k i))) ,(wrote-count k (- i 1))))
		(theorem F lzvRest ((f b n r e set) (bound s l c set))
			(str few #" /\ lz_wasip1Wrote f b n r e -> pNat r /\ (io_moved n r /\ e = linux_amd64_writeEvent f b r \/ ~ io_moved n r /\ (r = mz \/ paLT n r))")
			(let ((over (λ (k) `(Lsyl lzvOver (iand ,(fst (up k)) (Lsyl lz_wasip1Error ,(fst 'anr)))))))
				(split-exs '(Lsyl (!! lzvWroteE s l c) anr) '(c) (over 1) '(s l)
					(el2 `(Lsyl (!! lzvReplyE c) ,(snd 'anr))
						`(exp (Lsyl lzLinuxRest (iand ,(fst (up 2)) (iand ,(told-event 2 2) (orld ,(told-count 2 2))))))
						(case-ex '(c) (over 2))))))
		(theorem F lzvWroteBC ((F C N R E class) (b set)) #"b = C -> (lz_wasip1Wrote F b N R E <-> lz_wasip1Wrote F C N R E)" (proof (by congr)))
		(theorem F lzvWroteOf ((M F A N R E class)) #"wasip1_writeRel M F A N R E -> lz_wasip1Wrote F (bytes_slice M A N) N R E" (named 'anr))
		(theorem F lzvReadable ((M F A N R E class)) #"wasip1_writeRel M F A N R E -> mem_raw_readable M A N" (named (snd 'anl)))
		(theorem F lzvOutcome ((f m a n r e set) (bound b s l c set))
			(str few #" /\ wasip1_writeRel m f a n r e -> lz_outcome lz_wasip1Writes f (bytes_slice m a n) n r e")
			`(!! opsUse b (Lsyl abp_scSliceSet (Lsyl lzvReadable anr))
				(mpbid (Lsyl lzOutcomeC anr)
					,(note '(mpbird (Lsyl lzvWroteBC anr) (Lsyl lzvWroteOf (Lsyl anr anl)))
						`(iand (Lsyl (bi2i (lz_wasip1WritesAt ,V)) anr) (Lsyl (!! lzvRest s l c) (iand ,(fst (up 2)) anr)))))))

		# -- The writes that fail
		# their events, as definitions, so that a goal or a context binds none of the names that are taken out of it
		(define lost-write #"E. s (linux_amd64_count N s /\ E = w32_failedEvent (linux_amd64_writeEvent F B s) C)")
		(define bad-write #"E = linux_amd64_writeEvent F B mz \/ E. c (wp1_errno c /\ (E = w32_refusedEvent u1 F c \/ lzvWriteLost F B N c E))")
		(def F local lzvWriteLost ((F B N C E class) (dummy s set)) wff lost-write)
		(theorem F lzvWriteLostE ((F B N C E class) (bound s set)) (str "lzvWriteLost F B N C E -> " lost-write) 'Lid)
		(def F local lzvWriteBad ((F B N E class) (dummy c set)) wff bad-write)
		(theorem F lzvWriteBadE ((F B N E class) (bound c set)) (str "lzvWriteBad F B N E -> " bad-write) 'Lid)
		(theorem F lzvWriteNone ((F B N E class)) #"E = linux_amd64_writeEvent F B mz -> lzvWriteBad F B N E" (named '(orld Lid)))
		(theorem F lzvWriteRefused ((F B N E class) (bound c set)) #"wp1_errno c /\ E = w32_refusedEvent u1 F c -> lzvWriteBad F B N E"
			`(orrd ,(ex '(c) '(iand anl (orld anr)))))
		(theorem F lzvWriteErred ((F B N E class) (bound c s set))
			#"wp1_errno c /\ (linux_amd64_count N s /\ E = w32_failedEvent (linux_amd64_writeEvent F B s) c) -> lzvWriteBad F B N E"
			`(orrd ,(ex '(c) `(iand anl (orrd ,(ex '(s) 'anr))))))
		(theorem F lzvWriteBadNe ((F B N E class) (bound c s set)) #"lzvWriteBad F B N E -> ~ E = mz"
			(el2 '(!! lzvWriteBadE c) `(exp ,(event-ne 1 'anr))
				(case-ex '(c) (split (snd 'anr) (event-ne 3 'anr) (uses '(s) '(Lsyl (!! lzvWriteLostE s) anr) (event-ne 5 (snd 'anr)))))))
		(theorem F lzvWriteBadOf ((F class) (b n r e set) (bound s l c set) (hF #"xSet F"))
			#"lz_outcome lz_wasip1Writes F b n r e /\ ~ io_moved n r -> lzvWriteBad F b n e"
			(note (split (pth 'anl 'anr 'anr) (absurd (fst 'anr) (snd (up 1))) (snd 'anr))
				(split-exs `(Lsyl (!! lzvWroteE s l c) (Lsyl (bi1i (lz_wasip1WritesAt hF)) ,(pth (up 1) 'anl 'anl)))
					'(c) `(Lsyl (!! lzvWriteRefused c) (iand (Lsyl ,errno ,(fst 'anr)) ,(snd 'anr)))
					'(s l) (el2 `(Lsyl (!! lzvReplyE c) ,(snd 'anr))
						`(exp ,(split (at 3 1)
							`(Lsyl lzvWriteNone (mEqTrd ,(told-event 4 3) (Lsyl lzvWriteC anr))) (absurd 'anr (snd (told-count 4 3)))))
						(case-ex '(c) `(Lsyl (!! lzvWriteErred c s) (iand (Lsyl ,errno ,(fst 'anr))
							(iand ,(wrote-count 3 2) (mEqTrd ,(snd 'anr) (Lsyl lzvFailedC ,(wrote-is 3 2)))))))))))
		(theorem F lzvFailsI ((F S T G H E class) (bound b n c s set)) #"(lk_next S T b n /\ lzvWriteBad F b n E) /\ H = pr E G -> lw_fails F S T G H"
			(let*
				((leaf (λ (k p) (ex '(b n) `(iand ,(pth (up k) 'anl 'anl) ,p))))
					(erred (λ (k p) (leaf k `(orrd ,(ex '(c) `(iand ,(fst (at k 1)) ,p)))))) (is (λ (k x) (behind (snd (up k)) x))))
				(named (el2 `(Lsyl (!! lzvWriteBadE c) ,(pth 'anl 'anr)) `(exp ,(leaf 1 `(orld ,(is 1 'anr))))
					(case-ex '(c) (split (snd 'anr) (erred 2 `(orld ,(is 2 'anr)))
						(uses '(s) '(Lsyl (!! lzvWriteLostE s) anr) (erred 3 `(orrd ,(ex '(s) `(iand ,(fst 'anr) ,(is 3 (snd 'anr)))))))))))))
		(theorem F lzvFailsAt ((F S T class) (g h set) (bound b n r e s l c set) (hF #"xSet F")) #"lz_failsBy lz_wasip1Writes F S T g h -> lw_fails F S T g h"
			(uses '(b n r e) 'Lid
				(note `(Lsyl (!! lzvWriteBadOf s l c hF) ,(pth 'anr 'anl 'anr))
					(split (snd (at 2 1)) (absurd (fst 'anr) `(Lsyl (!! lzvWriteBadNe c s) ,(at 3 2)))
						`(Lsyl (!! lzvFailsI b n c s) (iand (iand ,(pth (at 3 1) 'anl 'anl) ,(at 3 2)) ,(snd 'anr)))))))
		(theorem F pub lz_wasip1Fails ((F S T class) (g h set) (hF #"xSet F")) #"lz_failsBy lz_wasip1Writes F S T g h -> lw_fails F S T g h" '(!! lzvFailsAt b n r e s l c hF))
		(theorem F lzvTellsAt ((S class) (g h set) (bound t i set)) #"lz_tellsBy lz_wasip1Writes S g h -> lw_tells S g h"
			(map-ex '(t i) 'Lid `(iand ,(fst 'anr) (Lmpd ,(snd 'anr) (orim2d (exp (Lsyl (lz_wasip1Fails ,(num 2)) anr)))))))
		(theorem F pub lz_wasip1Tells ((S class) (g h set)) #"lz_tellsBy lz_wasip1Writes S g h -> lw_tells S g h" '(!! lzvTellsAt t i))

		# -- The op of `put`
		(theorem F lzvFewLt ((N class)) #"pNat N /\ ~ paLT u10000 N -> paLT N u100000000" (proof (by lia :cert ((0 1)))))
		(theorem F lzvFileLt ((N class)) #"pNat N /\ paLT N u4 -> paLT N u100000000" (proof (by lia :cert ((0 1)))))
		(define few-bits '(Lsyl lzfBits (iand anl lzvFewLt)))
		(define file-bits '(Lsyl lzfBits (iand anl lzvFileLt)))
		(define write "(wasip1_write u1 u2 (Tb1 u1))")
		(theorem F lzvDoes ((P class) (h m g f a n set) (bound v i q e r b s l c set))
			(str "T. -> lz_writeDoes " write " lz_wasip1Writes P h m g f a n")
			(let ((known (λ (p) `(iand (La1i (iani ,V ,V)) (iand ,(pth p 'anl)
						(iand (iand (Lsyl ,file-bits ,(pth p 'anr 'anl 'anl)) ,(pth p 'anr 'anl 'anr)) (iand (Lsyl ,few-bits ,(pth p 'anr 'anr 'anl)) ,(pth p 'anr 'anr 'anr))))))))
				`(exp (iand (Lsyl (!! lz_fdWriteSome v i q e r) ,(known 'anr))
					,(every '(v i q e) `(exp
						,(map-ex '(r) `(Lsyl (!! lz_fdWriteOnly v i q e r) (iand ,(known '(Lsyl anr anl)) anr))
							`(iand (iand ,(fst 'anr) ,(pth 'anr 'anr 'anr))
								(Lsyl (!! lzvOutcome b s l c) (iand ,(pth (at 3 1) 'anr 'anr 'anl) ,(pth 'anr 'anr 'anl)))))))))))
		(theorem F lzvOp ((P class) (bound h m g f a n v i q e r b s l c set)) (str "T. -> lz_writeOp " write " lz_wasip1Writes P")
			(every '(h m g f a n) '(!! lzvDoes v i q e r b s l c)))
		(theorem F lzvIsPut ((P class)) (str "lz_hasWasip1 P -> lz_isPut " write " lz_wasip1Writes P")
			'(iand anr (Lsyl (!! lzvOp h m g f a n v i q e r b s l c) (La1i tru))))
		(theorem F lzvPut ((P class) (bound o set)) #"lz_hasWasip1 P -> lz_canPut lz_wasip1Writes P"
			(put-as 'o (pS (num 16) (num 1) (num 1) (num 2) (num 3)) '(mpbird (Lsyl lzIsPutC anr) (Lsyl lzvIsPut anl))))

		# -- The calls that stand for an event
		(theorem F lzvEventAll ((F G H class) (e g h set)) #"e = F /\ (g = G /\ h = H) -> (lw_event e g h <-> lw_event F G H)" (proof (by congr)))
		(theorem F lzvHasAt ((F G H class) (bound e g h set) (hF #"xSet F") (hG #"xSet G") (hH #"xSet H")) #"lw_event F G H -> pr F (pr G H) e. lz_wasip1Calls"
			(wits '((e hF) (g hG) (h hH))
				(let ((eqs `(iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))))
					`(mpbid (Lsyl skrElL ,(cong2 (at 3 1) (cong2 (at 3 2) (at 3 3)))) (Lsyl (bi2i lz_wasip1CallsAt) (mpbird (Lsyl lzvEventAll ,eqs) ,(up 3)))))))
		(theorem F lzvHas ((F G H class) (hF #"xSet F") (hG #"xSet G") (hH #"xSet H")) #"lw_event F G H -> pr F (pr G H) e. lz_wasip1Calls" '(!! lzvHasAt e g h hF hG hH))
		(theorem F lzvInFailed ((G H class)) #"lw_readFails G H -> lw_event lm_inFailed G H" (named `(orrd (iand ,refl Lid))))
		(theorem F lzvFailedHas ((g h set)) #"lw_readFails g h -> pr lm_inFailed (pr g h) e. lz_wasip1Calls" `(Lsyl (lzvHas ,(pS (num 5) (num 0)) ,V ,V) lzvInFailed))
		(theorem F lzvTellsC ((S T H class) (g k set)) #"S = T /\ k = H -> (lw_tells S g k <-> lw_tells T g H)" (proof (by congr)))
		(theorem F lzvTold((c g h set) (bound m k set)) #"lw_tells (lk_said c) g h -> lw_event (lm_err c) g (pr (linux_amd64_exitEvent u1) h)"
			(with-dummies (d1 d2 d3 d4) (wits `((m ,V) (k ,V))
				(dis 1 6 (ex '(m k) `(iand
					(iand (Lsyl xEq2 (opsSym ,(at 2 1))) (mpbird (Lsyl lzvTellsC (iand (Lsyl lzSaidC ,(at 2 1)) anr)) ,(up 2)))
					(Lsyl xEq2 (opsSym anr))))))))
		(theorem F lzvEventOut ((e g k set) (bound c t h set))
			#"(e = lm_out c t /\ lk_writes u1 c t g h) /\ (t = c /\ k = h \/ ~ t = c /\ lw_fails u1 c t h k) -> lw_event e g k"
			(with-dummies (d1 d2 d3) (dis 3 6 (ex '(c t h) 'Lid))))
		(theorem F lzvEventC1 ((F H class) (f g set)) #"f = F -> (lw_event f g H <-> lw_event F g H)" (proof (by congr)))
		(theorem F lzvOuts ((g k set) (bound c t h e set))
			#"lk_writes u1 c t g h /\ (t = c /\ k = h \/ ~ t = c /\ lz_failsBy lz_wasip1Writes u1 c t h k) -> lw_event (lm_out c t) g k"
			(wits `((e (xSetP ,(num 2) ,P2)))
				`(mpbid (Lsyl lzvEventC1 anr) (Lsyl (!! lzvEventOut c t h) (iand (iand anr ,(fst 'anl))
					(Lmpd ,(snd 'anl) (orim2d (exp (iand ,(fst 'anr) (Lsyl (lz_wasip1Fails ,(num 1)) ,(snd 'anr)))))))))))
		(theorem F lzvOk ((g set)) #"T. -> lw_event lm_ok g (pr (linux_amd64_exitEvent mz) g)" (named (dis 0 6 `(iand ,refl ,refl))))
		(theorem F lzvGaveUp ((t n g h set) (bound a b k set)) #"bytes_seq t n /\ lk_writes u2 t t g h -> lw_event lm_gaveUp g (pr (linux_amd64_exitEvent u2) h)"
			(named (wits `((a ,V) (b ,V) (k ,V))
				(dis 2 6 (ex '(a b k) `(iand
					(iand ,refl (iand
						(mpbird (Lsyl lzSeqC (iand ,(at 3 2) ,(at 3 1))) ,(fst (up 3)))
						(mpbird (Lsyl lzvTellsC (iand ,(at 3 2) anr)) (Lsyl lz_wasip1Tells (Lsyl lz_tellsAll (iand (La1i ,V) ,(snd (up 3))))))))
					(Lsyl xEq2 (opsSym anr))))))))

		# -- The op of `get`
		(define limits #"((pNat n /\ paLT mz n) /\ ~ paLT u10000 n)")
		(define few-of '(iand (Lsyl anl anl) anr))
		(define (is-in m q s) (str #"((io_moved " m " " q #" /\ bytes_seq " s " " q #") \/ (paLT mz " m #" /\ (" q #" = mz /\ " s " = mz)))"))
		(define (in-row d n r m q s)
			(str #"((lm_in " d " = lm_in " s #" /\ pr (linux_amd64_readEvent mz " n " " r " " d ") G = pr (linux_amd64_readEvent mz " m " " q " " s #") G) /\ " (is-in m q s) ")"))
		(theorem F lzvInI ((G E H class) (bound s m q set))
			(str #"(E = lm_in s /\ H = pr (linux_amd64_readEvent mz m q s) G) /\ " (is-in "m" "q" "s") " -> lw_event E G H") (named (dis 4 6 (ex '(s m q) 'Lid))))
		(theorem F lzvInC ((G class) (s m q d n r set)) (str #"s = d /\ (m = n /\ q = r) -> (" (in-row "d" "n" "r" "m" "q" "s") " <-> " (in-row "d" "n" "r" "n" "r" "d") ")") (proof (by congr)))
		(theorem F lzvInEvent ((d g n r set) (bound s m q q1 q2 set))
			#"(pNat n /\ paLT mz n) /\ (~ paLT u10000 n /\ (~ paLT n r /\ bytes_seq d r)) -> lw_event (lm_in d) g (pr (linux_amd64_readEvent mz n r d) g)"
			(wits `((s ,V) (m ,V) (q ,V))
				`(Lsyl (!! lzvInI s m q) (mpbird (Lsyl lzvInC (iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))) (iand (iand ,refl ,refl) (Lsyl (!! lzInHow q1 q2) ,(up 3)))))))
		(theorem F lzvEventC ((F G E class) (e set)) #"e = E -> (lw_event F G (pr e G) <-> lw_event F G (pr E G))" (proof (by congr)))
		(theorem F lzvGot ((g n r e d set) (bound s m q q1 q2 set))
			(str limits #" /\ (e = linux_amd64_readEvent mz n r d /\ (~ paLT n r /\ bytes_seq d r)) -> pr (lm_in d) (pr g (pr e g)) e. lz_wasip1Calls")
			`(Lsyl (lzvHas (xSetP ,(num 3) ,V) ,V (xSetP ,V ,V)) (mpbird (Lsyl lzvEventC ,(fst 'anr))
				(Lsyl (!! lzvInEvent s m q q1 q2) (iand ,(fst 'anl) (iand ,(snd 'anl) ,(snd 'anr)))))))
		(define moved-text #"(bytes_seq w n /\ q = seq_write m a w n)")
		# a read whose count the program is told
		(theorem F lzvReadC ((F N D class) (r d set)) #"d = D -> linux_amd64_readEvent F N r d = linux_amd64_readEvent F N r D" (proof (by congr)))
		(theorem F lzvToldC ((N W E class) (s r set))
			#"r = s -> ((linux_amd64_count N r /\ E = linux_amd64_readEvent mz N r (bytes_slice W mz r)) <-> (linux_amd64_count N s /\ E = linux_amd64_readEvent mz N s (bytes_slice W mz s)))"
			(proof (by congr)))
		(theorem F lzvTookAll ((m a n r q e s l set) (bound w g d s1 m1 x1 x2 x3 set))
			(str limits #" /\ (" moved-text #" /\ (wp1_event mz mz w n s l /\ (r = s /\ e = l))) -> lz_tookIn lz_wasip1Calls m a n r q e")
			(let*
				((event (pth 'anr 'anr 'anl)) (told (pth 'anr 'anr 'anr)) (took (λ (k) (pth (up k) 'anr 'anl))))
				(named (note `(mpbird (Lsyl lzvToldC ,(fst told)) (iand ,(fst `(Lsyl lzvEventR ,event)) (mEqTrd ,(snd told) ,(snd `(Lsyl lzvEventR ,event)))))
					(let ((got (λ (k) `(Lsyl skmTakeSeq (iand ,(fst (took k)) ,(fst (at k 1)))))))
						`(iand ,(pth 'anr 'anl 'anl) (orld (iand ,(pth 'anr 'anl 'anr) (Lsyl (!! iex w) (iand ,(took 1) (iand ,(event-ne 0 (snd 'anr))
							(!! iald g (!! opsUse d (Lsyl lzSet (Lsyl x_seqView ,(got 1)))
								(mpbid (Lsyl skrElL (Lsyl xEq1 (Lsyl xEq2 anr)))
									(Lsyl (!! lzvGot s1 m1 x1 x2 x3) (iand ,(fst (up 2))
										(iand (mEqTrd ,(snd (at 2 1)) (opsSym (Lsyl lzvReadC anr)))
											(iand ,(pth (at 2 1) 'anl 'anr) (mpbird (Lsyl xSeqC anr) ,(got 2))))))))))))))))))))

		# a read that fails
		(define (lost n s d c) (str #"((paLT mz " n #" /\ (linux_amd64_count " n " " s #" /\ bytes_seq " d " " s #")) /\ E = w32_failedEvent (linux_amd64_readEvent mz " n " " s " " d ") " c ")"))
		(define lost-read (str "E. k E. t E. d " (lost "k" "t" "d" "C")))
		(define bad-read #"E. c (wp1_errno c /\ (E = w32_refusedEvent mz mz c \/ lzvReadTook c E))")
		(def F local lzvReadTook ((C E class) (dummy k t d set)) wff lost-read)
		(theorem F lzvReadTookE ((C E class) (bound k t d set)) (str "lzvReadTook C E -> " lost-read) 'Lid)
		(def F local lzvReadBad ((E class) (dummy c set)) wff bad-read)
		(theorem F lzvReadBadE ((E class) (bound c set)) (str "lzvReadBad E -> " bad-read) 'Lid)
		(theorem F lzvReadRefused ((E class) (bound c set)) #"wp1_errno c /\ E = w32_refusedEvent mz mz c -> lzvReadBad E" (named (ex '(c) '(iand anl (orld anr)))))
		(theorem F lzvReadLostI ((E class) (bound c k t d set)) (str #"wp1_errno c /\ " (lost "k" "t" "d" "c") " -> lzvReadBad E") (ex '(c) `(iand anl (orrd ,(ex '(k t d) 'anr)))))
		(theorem F lzvReadLostC ((E D class) (c k t d x n s set))
			(str #"(c = x /\ k = n) /\ (t = s /\ d = D) -> ((wp1_errno c /\ " (lost "k" "t" "d" "c") #") <-> (wp1_errno x /\ " (lost "n" "s" "D" "x") "))") (proof (by congr)))
		(theorem F lzvReadLost ((w n s l x e set) (bound c k t d set))
			#"((bytes_seq w n /\ paLT mz n) /\ wp1_event mz mz w n s l) /\ (wp1_errno x /\ e = w32_failedEvent l x) -> lzvReadBad e"
			(let*
				((event (λ (j) `(Lsyl lzvEventR ,(pth (up j) 'anl 'anr)))) (cut (λ (j) `(Lsyl skmTakeSeq (iand ,(pth (up j) 'anl 'anl 'anl) ,(fst (event j)))))))
				(wits `((c ,V) (k ,V) (t ,V)) `(!! opsUse d (Lsyl lzSet (Lsyl x_seqView ,(cut 3)))
					(Lsyl (!! lzvReadLostI c k t d) (mpbird (Lsyl lzvReadLostC (iand (iand ,(at 4 1) ,(at 4 2)) (iand ,(at 4 3) ,(at 4 4))))
						(iand ,(pth (up 4) 'anr 'anl) (iand (iand ,(pth (up 4) 'anl 'anl 'anr) (iand ,(fst (event 4)) ,(cut 4)))
							(mEqTrd ,(pth (up 4) 'anr 'anr) (Lsyl lzvFailedC ,(snd (event 4))))))))))))
		(theorem F lzvReadBadNe ((E class) (bound c k t d set)) #"lzvReadBad E -> ~ E = mz"
			(uses '(c) '(!! lzvReadBadE c) (split (snd 'anr) (event-ne 3 'anr) (uses '(k t d) '(Lsyl (!! lzvReadTookE k t d) anr) (event-ne 5 (snd 'anr))))))
		(theorem F lzvReadFails ((G H E class) (bound c k t d set)) (str #"lzvReadBad E /\ " after " -> lw_readFails G H")
			(let ((leaf (λ (j p) (ex '(c) `(iand ,(fst (at j 2)) ,p)))) (is (λ (j x) (behind (snd (at j 1)) x))))
				(named (split 'anr (absurd (fst 'anr) `(Lsyl (!! lzvReadBadNe c k t d) ,(fst (up 1))))
					(uses '(c) `(Lsyl (!! lzvReadBadE c) ,(fst (up 1)))
						(split (snd 'anr) (leaf 3 `(orld ,(is 3 'anr)))
							(uses '(k t d) '(Lsyl (!! lzvReadTookE k t d) anr) (leaf 4 `(orrd ,(ex '(k t d) `(iand ,(fst 'anr) ,(is 4 (snd 'anr)))))))))))))
		(theorem F lzvTookFailed ((m a n r q e set) (bound w g h c k t d set))
			(str "(" limits #" /\ linux_amd64_error r) /\ ((q = m \/ E. w " moved-text #") /\ lzvReadBad e) -> lz_tookIn lz_wasip1Calls m a n r q e")
			(let ((err (pth 'anl 'anr)))
				`(iand (Lsyl sklErrNat ,err) (orrd (iand (Lsyl sklErrLt (iand (Lsyl lzFewer (Lsyl ,few-of ,(pth 'anl 'anl))) ,err)) (iand ,(fst 'anr)
					,(every '(g h) `(exp (Lsyl lzvFailedHas (Lsyl (!! lzvReadFails c k t d) (iand ,(pth (up 1) 'anr 'anr) anr)))))))))))
		(theorem F lzvReadE ((M F A N R Q E class) (bound c w s l set))
			#"wasip1_readRel M F A N R Q E -> E. c (wasip1_error R c /\ (Q = M /\ E = w32_refusedEvent mz F c)) \/ E. w E. s E. l ((bytes_seq w N /\ Q = seq_write M A w N) /\ (wp1_event mz F w N s l /\ wasip1_reply s l R E))"
			'anr)
		(theorem F lzvTook ((m a n r q e set) (bound w s l c c1 k t d g h s1 m1 x1 x2 x3 set)) (str limits #" /\ wasip1_readRel m mz a n r q e -> lz_tookIn lz_wasip1Calls m a n r q e")
			(let
				((failed (λ (j moved bad)
						`(Lsyl (!! lzvTookFailed w g h c k t d) (iand (iand ,(fst (up j)) (Lsyl lz_wasip1Error ,(fst 'anr))) (iand ,moved ,bad)))))
					(errno `(Lsyl ,errno ,(fst 'anr))))
				(split-exs '(Lsyl (!! lzvReadE c w s l) anr)
					'(c) (failed 1 `(orld ,(pth 'anr 'anr 'anl)) `(Lsyl (!! lzvReadRefused c) (iand ,errno ,(pth 'anr 'anr 'anr))))
					'(w s l) (el2 `(Lsyl (!! lzvReplyE c) ,(pth 'anr 'anr 'anr))
						`(exp (Lsyl (!! lzvTookAll w g d s1 m1 x1 x2 x3) (iand ,(fst (up 2)) (iand ,(fst (at 2 1)) (iand ,(pth (at 2 1) 'anr 'anl) anr)))))
						(case-ex '(c) (failed 2 `(orrd (Lsyl (!! iex w) ,(fst (at 2 1))))
							`(Lsyl (!! lzvReadLost c1 k t d)
								(iand (iand (iand ,(pth (at 2 1) 'anl 'anl) ,(pth (up 2) 'anl 'anl 'anr)) ,(pth (at 2 1) 'anr 'anl)) (iand ,errno ,(snd 'anr))))))))))
		(define read "(wasip1_read u4 (Tb1 u2) u1)")
		(theorem F lzvReads ((P class) (h m g a n set) (bound v i q e r w s l c c1 k t d g1 h1 s1 m1 x1 x2 x3 set)) (str "T. -> lz_readDoes " read " lz_wasip1Calls P h m g a n")
			(let ((known (λ (p) `(iand (La1i (iani ,V ,V)) (iand ,(pth p 'anl)
						(iand (iand (La1i (ax_mp (iani pZeroNat ,(bkM-lt 0 (expt 2 32))) lzfBits)) ,(pth p 'anr 'anl 'anl))
							(iand (Lsyl ,few-bits (iand ,(pth p 'anr 'anl 'anr 'anl) ,(pth p 'anr 'anr 'anl))) ,(pth p 'anr 'anr 'anr))))))))
				`(exp (iand (Lsyl (!! lz_fdReadSome v i q e r) ,(known 'anr))
					,(every '(v i q e) `(exp
						,(map-ex '(r) `(Lsyl (!! lz_fdReadOnly v i q e r) (iand ,(known '(Lsyl anr anl)) anr))
							`(iand ,(fst 'anr) (Lsyl (!! lzvTook w s l c c1 k t d g1 h1 s1 m1 x1 x2 x3)
								(iand (iand ,(pth (at 3 1) 'anr 'anl 'anr) ,(pth (at 3 1) 'anr 'anr 'anl)) ,(snd 'anr)))))))))))
		(theorem F lzvReadOp ((P class) (bound h m g a n v i q e r w s l c c1 k t d g1 h1 s1 m1 x1 x2 x3 set)) (str "T. -> lz_readOp " read " lz_wasip1Calls P")
			(every '(h m g a n) '(!! lzvReads v i q e r w s l c c1 k t d g1 h1 s1 m1 x1 x2 x3)))
		(theorem F lzvIsGet ((P class)) (str "lz_hasWasip1 P -> lz_isGet " read " lz_wasip1Calls P")
			'(iand anl (Lsyl (!! lzvReadOp h m g a n v i q e r w s l c c1 k t d g1 h1 s1 m1 x1 x2 x3) (La1i tru))))
		(theorem F lzvGet ((P class) (bound o set)) #"lz_hasWasip1 P -> lz_canGet lz_wasip1Calls P"
			(put-as 'o (pS (num 16) (num 0) (num 4) (num 5) (num 1)) '(mpbird (Lsyl lzIsGetC anr) (Lsyl lzvIsGet anl))))

		# -- The host
		(theorem F lzvOne ((N class)) #"N = u1 -> pNat N /\ ~ paLT u10000 N" (proof (by lia :cert (#false ((0 1))))))
		(theorem F lzvRefused ((F B N R E class) (bound c set)) #"wasip1_error R u1 /\ E = w32_refusedEvent u1 F u1 -> lz_wasip1Wrote F B N R E"
			(named (wits `((c ,(num 1))) `(orld ,(ex '(c) '(iand (mpbird (Lsyl lzfErrorC anr) anll) (mEqTrd anlr (opsSym (Lsyl lzfRefusedC anr)))))))))
		(theorem F lzvNone ((f b n r e set) (bound s l c set))
			#"(wasip1_error r u1 /\ n = u1) /\ e = w32_refusedEvent u1 f u1 -> lz_outcome lz_wasip1Writes f b n r e /\ ~ io_moved n r"
			(note `(Lsyl (!! lzvRefused c) (iand ,(pth 'anl 'anl) anr))
				`(iand
					(iand (Lsyl (bi2i (lz_wasip1WritesAt ,V)) anr) (Lsyl (!! lzvRest s l c) (iand (Lsyl lzvOne ,(pth (up 1) 'anl 'anr)) anr)))
					(Lsyl inot (exp ,(absurd `(Lsyl lz_wasip1Error ,(pth (up 2) 'anl 'anl)) (snd 'anr)))))))
		(theorem F lzvFallC ((F class) (f b n r e set))
			#"f = F /\ n = u1 -> (lz_outcome lz_wasip1Writes f b n r e /\ ~ io_moved n r <-> lz_outcome lz_wasip1Writes F b u1 r e /\ ~ io_moved u1 r)" (proof (by congr)))
		(theorem F lzvFall ((F class) (bound b r e f n s l c set) (hF #"xSet F")) #"T. -> lz_mayFall lz_wasip1Writes F"
			`(!! iald b ,(wits `((f hF) (n ,(num 1)))
				(map-ex '(r) '(La1i (ax_mp tru (!! lzfErrEx r))) (put-as 'e (pS (num 3) (num 1) V (num 1))
					`(mpbid (Lsyl lzvFallC (iand ,(at 4 1) ,(at 4 2))) (Lsyl (!! lzvNone s l c) (iand (iand ,(at 4 3) ,(at 4 2)) anr))))))))
		(theorem F lzvHost ((bound c t g h k n b r e f m s l a set)) #"T. -> lz_host lz_wasip1Calls lz_wasip1Writes"
			(let
				((has (λ (event event-set history-set) `(Lsyl (lzvHas ,event-set ,V ,history-set) ,event)))
					(then (λ (n) `(xSetP (xSetP ,(num 60) ,(num n)) ,V))))
				`(iand
					(iand ,(every '(g) (has 'lzvOk (pS (num 0) (num 0)) (then 0)))
						,(every '(t n g h) `(exp ,(has '(Lsyl (!! lzvGaveUp a b k) anr) (pS (num 4) (num 0)) (then 2)))))
					(iand
						(iand ,(every '(c g h) `(exp ,(has '(Lsyl (!! lzvTold m k) (Lsyl lz_wasip1Tells anr)) `(xSetP ,(num 1) ,V) (then 1))))
							,(every '(c t g h k) `(exp ,(has '(Lsyl (!! lzvOuts c t h e) anr) `(xSetP ,(num 2) ,P2) V))))
						(iand (!! lzvFall b r e f n s l c ,(num 1)) (!! lzvFall b r e f n s l c ,(num 2)))))))
		(theorem F pub lz_wasip1Host () #"lz_host lz_wasip1Calls lz_wasip1Writes" '(ax_mp tru (!! lzvHost c t g h k n b r e f m s l a)))
		(theorem F pub lz_wasip1Hosts ((P class)) #"lz_hasWasip1 P -> lz_hosts lz_wasip1Calls lz_wasip1Writes P"
			'(iand (La1i lz_wasip1Host) (iand (!! lzvPut o) (!! lzvGet o))))
	))
