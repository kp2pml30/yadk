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

		# -- What 1 write may do
		(def F lz_wasip1Wrote ((F B N R E class) (dummy s set)) wff #"wasip1_error R /\ E = mz \/ E. s (wp1_event u1 F B N s E /\ wasip1_reply N s R)")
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
		(theorem F lzvError ((R class) (bound e set)) #"wasip1_error R -> linux_amd64_error R"
			(named `(iand anl ,(map-ex '(e) 'anr
				(let ((nat (pth 'anr 'anl 'anl 'anl 'anr 'anl)))
					`(iand (iand (iand (Lsyl lit_fin ,nat) (Lsyl lzvErrnoLt (iand ,nat ,(pth 'anr 'anl 'anr)))) ,(pth 'anr 'anl 'anl 'anr)) ,(snd 'anr)))))))
		(theorem F lz_wasip1Error ((R class)) #"wasip1_error R -> linux_amd64_error R" '(!! lzvError e))
		(theorem F lzvEventW ((F W N S E class)) #"wp1_event u1 F W N S E -> E = linux_amd64_writeEvent F W S /\ (linux_amd64_count N S \/ linux_amd64_error S)"
			`(iand (Lmpd anr (eord (exp (sylc absurdr ,(fst 'anr) (La1i ,(ne 1 0)))) (exp ,(snd 'anr)))) ,(pth 'anl 'anr)))
		(theorem F lzvEventR ((F W N S E class))
			#"wp1_event mz F W N S E -> linux_amd64_count N S /\ E = linux_amd64_readEvent F N S (bytes_slice W mz S) \/ linux_amd64_error S /\ E = linux_amd64_readEvent F N S mz"
			`(Lmpd anr (eord (exp ,(snd 'anr)) (exp (sylc absurdr ,(fst 'anr) (La1i ,(ne 0 1)))))))

		# -- The outcomes of a write
		(define few #"(pNat n /\ ~ paLT u10000 n)")
		(theorem F lzvOver ((X wff) (n r set)) (str few #" /\ linux_amd64_error r -> pNat r /\ (io_moved n r /\ X \/ ~ io_moved n r /\ (r = mz \/ paLT n r))")
			`(iand (Lsyl sklErrNat anr) (orrd (iand
				(Lsyl inot (exp (sylc absurdr ,(pth 'anl 'anr) ,(snd 'anr))))
				(orrd (Lsyl sklErrLt (iand (Lsyl lzFewer anl) anr)))))))
		(theorem F lzvCountC ((n s r set)) #"r = s -> (linux_amd64_count n r <-> linux_amd64_count n s)" (proof (by congr)))
		(theorem F lzvWriteC ((F B class) (s r set)) #"r = s -> linux_amd64_writeEvent F B r = linux_amd64_writeEvent F B s" (proof (by congr)))
		(theorem F lzvWroteE ((F B N R E class) (bound s set))
			#"lz_wasip1Wrote F B N R E -> wasip1_error R /\ E = mz \/ E. s (wp1_event u1 F B N s E /\ wasip1_reply N s R)" 'Lid)
		(theorem F lzvRest ((f b n r e set) (bound s set))
			(str few #" /\ lz_wasip1Wrote f b n r e -> pNat r /\ (io_moved n r /\ e = linux_amd64_writeEvent f b r \/ ~ io_moved n r /\ (r = mz \/ paLT n r))")
			(let ((over (λ (p) `(Lsyl lzvOver (iand ,(fst (up 1)) (Lsyl lz_wasip1Error ,p))))))
				(split-ex '(Lsyl (!! lzvWroteE s) anr) (over (fst 'anr)) '(s)
					(split (pth 'anr 'anr)
						`(Lsyl lzLinuxRest (iand ,(fst (up 2)) (iand
							(mEqTrd (Lsyl anl (Lsyl lzvEventW ,(fst (at 2 1)))) (opsSym (Lsyl lzvWriteC ,(snd 'anr))))
							(orld (mpbird (Lsyl lzvCountC ,(snd 'anr)) ,(fst 'anr))))))
						`(Lsyl lzvOver (iand ,(fst (up 2)) (Lsyl lz_wasip1Error anr)))))))
		(theorem F lzvWroteBC ((F C N R E class) (b set)) #"b = C -> (lz_wasip1Wrote F b N R E <-> lz_wasip1Wrote F C N R E)" (proof (by congr)))
		(theorem F lzvWroteOf ((M F A N R E class)) #"wasip1_writeRel M F A N R E -> lz_wasip1Wrote F (bytes_slice M A N) N R E" (with-dummies (d1) 'anr))
		(theorem F lzvReadable ((M F A N R E class)) #"wasip1_writeRel M F A N R E -> mem_raw_readable M A N" (with-dummies (d1) (snd 'anl)))
		(theorem F lzvOutcome ((f m a n r e set) (bound b s set))
			(str few #" /\ wasip1_writeRel m f a n r e -> lz_outcome lz_wasip1Writes f (bytes_slice m a n) n r e")
			`(!! opsUse b (Lsyl abp_scSliceSet (Lsyl lzvReadable anr))
				(mpbid (Lsyl lzOutcomeC anr)
					,(note '(mpbird (Lsyl lzvWroteBC anr) (Lsyl lzvWroteOf (Lsyl anr anl)))
						`(iand (Lsyl (bi2i (lz_wasip1WritesAt ,V)) anr) (Lsyl (!! lzvRest s) (iand ,(fst (up 2)) anr)))))))

		# -- The writes that fail
		(theorem F lzvFailsI ((F S T G H class) (bound b n r set))
			#"(lk_next S T b n /\ (linux_amd64_count n r \/ linux_amd64_error r)) /\ H = pr (linux_amd64_writeEvent F b r) G -> lw_fails F S T G H"
			`(orrd ,(ex '(b n r) 'Lid)))
		(theorem F lzvNoWrite ((F S T G H class)) #"H = G -> lw_fails F S T G H" (named '(orld Lid)))
		(theorem F lzvNoRead ((G H class)) #"H = G -> lw_readFails G H" (named '(orld Lid)))
		(theorem F lzvFailsAt ((F S T class) (g h set) (bound b n r e s set) (hF #"xSet F")) #"lz_failsBy lz_wasip1Writes F S T g h -> lw_fails F S T g h"
			(uses '(b n r e) 'Lid
				(split (snd 'anr) `(Lsyl lzvNoWrite ,(snd 'anr))
					(split-ex `(Lsyl (!! lzvWroteE s) (Lsyl (bi1i (lz_wasip1WritesAt hF)) ,(pth (at 2 1) 'anl 'anr 'anl 'anl)))
						`(sylc absurdr ,(snd 'anr) ,(fst (at 2 1)))
						'(s)
						(note `(Lsyl lzvEventW ,(fst 'anr))
							`(Lsyl (!! lzvFailsI b n s) (iand (iand ,(pth (at 4 1) 'anl 'anl) ,(snd 'anr)) (mEqTrd ,(snd (at 4 2)) (Lsyl xEq1 ,(fst 'anr))))))))))
		(theorem F pub lz_wasip1Fails ((F S T class) (g h set) (hF #"xSet F")) #"lz_failsBy lz_wasip1Writes F S T g h -> lw_fails F S T g h" '(!! lzvFailsAt b n r e s hF))
		(theorem F lzvTellsAt ((S class) (g h set) (bound t i set)) #"lz_tellsBy lz_wasip1Writes S g h -> lw_tells S g h"
			(map-ex '(t i) 'Lid `(iand ,(fst 'anr) (Lmpd ,(snd 'anr) (orim2d (exp (Lsyl (lz_wasip1Fails ,(num 2)) anr)))))))
		(theorem F pub lz_wasip1Tells ((S class) (g h set)) #"lz_tellsBy lz_wasip1Writes S g h -> lw_tells S g h" '(!! lzvTellsAt t i))

		# -- The op of `put`
		(theorem F lzvFewLt ((N class)) #"pNat N /\ ~ paLT u10000 N -> paLT N u100000000" (proof (by lia :cert ((0 1)))))
		(theorem F lzvFileLt ((N class)) #"pNat N /\ paLT N u4 -> paLT N u100000000" (proof (by lia :cert ((0 1)))))
		(define few-bits '(Lsyl lzfBits (iand anl lzvFewLt)))
		(define file-bits '(Lsyl lzfBits (iand anl lzvFileLt)))
		(define write "(wasip1_write u1 u2 (Tb1 u1))")
		(theorem F lzvDoes ((P class) (h m g f a n set) (bound v i q e r b s set))
			(str "T. -> lz_writeDoes " write " lz_wasip1Writes P h m g f a n")
			(let ((known (λ (p) `(iand (La1i (iani ,V ,V)) (iand ,(pth p 'anl)
						(iand (iand (Lsyl ,file-bits ,(pth p 'anr 'anl 'anl)) ,(pth p 'anr 'anl 'anr)) (iand (Lsyl ,few-bits ,(pth p 'anr 'anr 'anl)) ,(pth p 'anr 'anr 'anr))))))))
				`(exp (iand (Lsyl (!! lz_fdWriteSome v i q e r) ,(known 'anr))
					,(every '(v i q e) `(exp
						,(map-ex '(r) `(Lsyl (!! lz_fdWriteOnly v i q e r) (iand ,(known '(Lsyl anr anl)) anr))
							`(iand (iand ,(fst 'anr) ,(pth 'anr 'anr 'anr))
								(Lsyl (!! lzvOutcome b s) (iand ,(pth (at 3 1) 'anr 'anr 'anl) ,(pth 'anr 'anr 'anl)))))))))))
		(theorem F lzvOp ((P class) (bound h m g f a n v i q e r b s set)) (str "T. -> lz_writeOp " write " lz_wasip1Writes P")
			(every '(h m g f a n) '(!! lzvDoes v i q e r b s)))
		(theorem F lzvIsPut ((P class)) (str "lz_hasWasip1 P -> lz_isPut " write " lz_wasip1Writes P")
			'(iand anr (Lsyl (!! lzvOp h m g f a n v i q e r b s) (La1i tru))))
		(theorem F lzvPut ((P class) (bound o set)) #"lz_hasWasip1 P -> lz_canPut lz_wasip1Writes P"
			(put-as 'o (pS (num 16) (num 1) (num 1) (num 2) (num 3)) '(mpbird (Lsyl lzIsPutC anr) (Lsyl lzvIsPut anl))))

		# -- The calls that stand for an event
		(theorem F lzvEventAll ((F G H class) (e g h set)) #"e = F /\ (g = G /\ h = H) -> (lw_event e g h <-> lw_event F G H)" (proof (by congr)))
		(theorem F lzvHasAt ((F G H class) (bound e g h set) (hF #"xSet F") (hG #"xSet G") (hH #"xSet H")) #"lw_event F G H -> pr F (pr G H) e. lz_wasip1Calls"
			(wits '((e hF) (g hG) (h hH))
				(let ((eqs `(iand ,(at 3 1) (iand ,(at 3 2) ,(at 3 3)))))
					`(mpbid (Lsyl skrElL ,(cong2 (at 3 1) (cong2 (at 3 2) (at 3 3)))) (Lsyl (bi2i lz_wasip1CallsAt) (mpbird (Lsyl lzvEventAll ,eqs) ,(up 3)))))))
		(theorem F lzvHas ((F G H class) (hF #"xSet F") (hG #"xSet G") (hH #"xSet H")) #"lw_event F G H -> pr F (pr G H) e. lz_wasip1Calls" '(!! lzvHasAt e g h hF hG hH))
		(theorem F lzvToo ((X class) (bound e g h set)) #"X e. lz_linuxCalls -> X e. lz_wasip1Calls"
			(uses '(e g h) '(Lsyl (!! lzLinuxRowE e g h) lzLinuxOf)
				`(mpbird (Lsyl skrElL ,(fst 'anr)) (Lsyl (bi2i lz_wasip1CallsAt) (Lsyl lz_eventToo ,(snd 'anr))))))
		(theorem F lz_callsToo ((X class)) #"X e. lz_linuxCalls -> X e. lz_wasip1Calls" '(!! lzvToo e g h))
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

		# -- The op of `get`
		(define limits #"((pNat n /\ paLT mz n) /\ ~ paLT u10000 n)")
		(define few-of '(iand (Lsyl anl anl) anr))
		(theorem F lzvTookToo ((M A N R Q D class) (bound w g h set)) #"lz_tookIn lz_linuxCalls M A N R Q D -> lz_tookIn lz_wasip1Calls M A N R Q D"
			(named `(iand anl (Lsyl (eori
				(Lsyl orl (iand anl (Lsyl (!! eximi w (iand anl (iand ,(fst 'anr) (Lsyl (!! alimi g lz_callsToo) ,(snd 'anr))))) anr)))
				(Lsyl orr (iand anl (iand ,(fst 'anr) (Lsyl (!! alimi g (!! alimi h (imim2i lz_callsToo))) ,(snd 'anr)))))) anr))))
		# a read that the host refuses
		(theorem F lzvTookNone ((m a n r q e set) (bound w g h set))
			(str limits #" /\ (wasip1_error r /\ (q = m /\ e = mz)) -> lz_tookIn lz_wasip1Calls m a n r q e")
			(with-dummies (d1) (let ((err `(Lsyl lz_wasip1Error ,(fst 'anr))))
				`(iand (Lsyl sklErrNat ,err) (orrd (iand (Lsyl sklErrLt (iand (Lsyl lzFewer (Lsyl ,few-of anl)) ,err)) (iand (orld ,(pth 'anr 'anr 'anl))
					,(every '(g h) `(exp (Lsyl lzvFailedHas (Lsyl lzvNoRead ,(split 'anr (snd 'anr) `(sylc absurdr ,(pth (up 2) 'anr 'anr 'anr) ,(fst 'anr))))))))))))))
		# a read that failed after a call
		(theorem F lzvReadC ((F N C class) (s d set)) #"d = C -> linux_amd64_readEvent F N s d = linux_amd64_readEvent F N s C" (proof (by congr)))
		(theorem F lzvFailedEvent ((w n s e g h set) (bound d set))
			#"((bytes_seq w n /\ paLT mz n) /\ wp1_event mz mz w n s e) /\ (e = mz /\ h = g \/ ~ e = mz /\ h = pr e g) -> lw_readFails g h"
			(let*
				((is (λ (k) (snd (at k 1)))) (has (λ (k) (pth (up k) 'anl 'anl)))
					(call (λ (got) `(Lsyl lz_readFailsBy (iand (iand ,(snd (has 3)) ,got) (mEqTrd ,(is 3) (Lsyl xEq1 (mEqTrd ,(snd (at 3 2)) (opsSym (Lsyl lzvReadC anr))))))))))
				(split 'anr `(Lsyl lzvNoRead ,(snd 'anr))
					(split `(Lsyl lzvEventR ,(pth (up 1) 'anl 'anr))
						(let ((seq (λ (k) `(Lsyl skmTakeSeq (iand ,(fst (has k)) ,(fst (at k 2)))))))
							`(!! opsUse d (Lsyl lzSet (Lsyl x_seqView ,(seq 2))) ,(call `(orld (iand ,(fst (at 3 2)) (mpbird (Lsyl xSeqC anr) ,(seq 3)))))))
						`(!! opsUse d (La1i ,(num 0)) ,(call `(orrd (iand ,(fst (at 3 2)) anr))))))))
		(define took-text (str "(" limits #" /\ ((bytes_seq w n /\ q = seq_write m a w n) /\ wp1_event mz mz w n s e)) /\ "))
		(theorem F lzvTookMoved ((m a n r q e s set) (bound w g h d set)) (str took-text "wasip1_error r -> lz_tookIn lz_wasip1Calls m a n r q e")
			(let ((err '(Lsyl lz_wasip1Error anr)))
				`(iand (Lsyl sklErrNat ,err) (orrd (iand (Lsyl sklErrLt (iand (Lsyl lzFewer (Lsyl ,few-of ,(pth 'anl 'anl))) ,err))
					(iand (orrd (Lsyl (!! iex w) ,(pth 'anl 'anr 'anl)))
						,(every '(g h) `(exp (Lsyl lzvFailedHas (Lsyl (!! lzvFailedEvent d)
							(iand (iand (iand ,(pth 'anl 'anl 'anr 'anl 'anl) ,(pth 'anl 'anl 'anl 'anl 'anr)) ,(pth 'anl 'anl 'anr 'anr)) anr)))))))))))
		# a read whose count the program is told, as on Linux
		(theorem F lzvReadRC ((F N D class) (s r set)) #"r = s -> linux_amd64_readEvent F N r D = linux_amd64_readEvent F N s D" (proof (by congr)))
		(theorem F lzvErrorC ((s r set)) #"r = s -> (linux_amd64_error r <-> linux_amd64_error s)" (proof (by congr)))
		(theorem F lzvCutC ((W class) (s r set)) #"r = s -> bytes_slice W mz r = bytes_slice W mz s" (proof (by congr)))
		(theorem F lzvLinuxRead ((M F A N R Q E class) (bound w d set))
			#"mem_raw_writable M A N /\ ((bytes_seq w N /\ Q = seq_write M A w N) /\ (E = linux_amd64_readEvent F N R d /\ (linux_amd64_count N R /\ d = bytes_slice w mz R \/ linux_amd64_error R /\ d = bytes_empty))) -> linux_amd64_readRel M F A N R Q E"
			`(iand anl ,(ex '(w d) 'anr)))
		(theorem F lzvSame ((m a n r q e s set) (bound w d set))
			#"(mem_raw_writable m a n /\ ((bytes_seq w n /\ q = seq_write m a w n) /\ wp1_event mz mz w n s e)) /\ (linux_amd64_count n s /\ r = s) -> linux_amd64_readRel m mz a n r q e"
			(let*
				((r=s (pth (up 2) 'anr 'anr))
					(call (λ (got) `(Lsyl (!! lzvLinuxRead w d) (iand ,(pth (up 2) 'anl 'anl) (iand ,(pth (up 2) 'anl 'anr 'anl)
						(iand (mEqTrd ,(snd (at 2 1)) (opsSym (mEqTrd (Lsyl lzvReadRC ,r=s) (Lsyl lzvReadC anr)))) ,got)))))))
				(split `(Lsyl lzvEventR ,(pth 'anl 'anr 'anr))
					`(!! opsUse d (Lsyl lzSet (Lsyl x_seqView (Lsyl skmTakeSeq (iand ,(pth (up 1) 'anl 'anr 'anl 'anl) ,(fst 'anr)))))
						,(call `(orld (iand (mpbird (Lsyl lzvCountC ,r=s) ,(fst (at 2 1))) (mEqTrd anr (opsSym (Lsyl lzvCutC ,r=s)))))))
					`(!! opsUse d (La1i ,(num 0)) ,(call `(orrd (iand (mpbird (Lsyl lzvErrorC ,r=s) ,(fst (at 2 1))) anr)))))))
		(theorem F lzvWritable ((M F A N R Q E class)) #"wasip1_readRel M F A N R Q E -> mem_raw_writable M A N" (with-dummies (d1 d2) (snd 'anl)))
		(theorem F lzvTook ((m a n r q e set) (bound w s d g h set)) (str limits #" /\ wasip1_readRel m mz a n r q e -> lz_tookIn lz_wasip1Calls m a n r q e")
			(split-ex (snd 'anr) `(Lsyl (!! lzvTookNone w g h) (iand ,(fst (up 1)) anr)) '(w s)
				(split (pth 'anr 'anr 'anr)
					`(Lsyl (!! lzvTookToo w g h) (Lsyl (!! lzLinuxTook w d g h) (iand ,(fst (up 2))
						(Lsyl (!! lzvSame w d) (iand (iand (Lsyl lzvWritable ,(snd (up 2))) (iand ,(fst (at 2 1)) ,(pth (at 2 1) 'anr 'anl))) anr)))))
					`(Lsyl (!! lzvTookMoved w g h d) (iand (iand ,(fst (up 2)) (iand ,(fst (at 2 1)) ,(pth (at 2 1) 'anr 'anl))) anr)))))
		(define read "(wasip1_read u4 (Tb1 u2) u1)")
		(theorem F lzvReads ((P class) (h m g a n set) (bound v i q e r w s d g1 h1 set)) (str "T. -> lz_readDoes " read " lz_wasip1Calls P h m g a n")
			(let ((known (λ (p) `(iand (La1i (iani ,V ,V)) (iand ,(pth p 'anl)
						(iand (iand (La1i (ax_mp (iani pZeroNat ,(bkM-lt 0 (expt 2 32))) lzfBits)) ,(pth p 'anr 'anl 'anl))
							(iand (Lsyl ,few-bits (iand ,(pth p 'anr 'anl 'anr 'anl) ,(pth p 'anr 'anr 'anl))) ,(pth p 'anr 'anr 'anr))))))))
				`(exp (iand (Lsyl (!! lz_fdReadSome v i q e r) ,(known 'anr))
					,(every '(v i q e) `(exp
						,(map-ex '(r) `(Lsyl (!! lz_fdReadOnly v i q e r) (iand ,(known '(Lsyl anr anl)) anr))
							`(iand ,(fst 'anr) (Lsyl (!! lzvTook w s d g1 h1) (iand (iand ,(pth (at 3 1) 'anr 'anl 'anr) ,(pth (at 3 1) 'anr 'anr 'anl)) ,(snd 'anr)))))))))))
		(theorem F lzvReadOp ((P class) (bound h m g a n v i q e r w s d g1 h1 set)) (str "T. -> lz_readOp " read " lz_wasip1Calls P")
			(every '(h m g a n) '(!! lzvReads v i q e r w s d g1 h1)))
		(theorem F lzvIsGet ((P class)) (str "lz_hasWasip1 P -> lz_isGet " read " lz_wasip1Calls P")
			'(iand anl (Lsyl (!! lzvReadOp h m g a n v i q e r w s d g1 h1) (La1i tru))))
		(theorem F lzvGet ((P class) (bound o set)) #"lz_hasWasip1 P -> lz_canGet lz_wasip1Calls P"
			(put-as 'o (pS (num 16) (num 0) (num 4) (num 5) (num 1)) '(mpbird (Lsyl lzIsGetC anr) (Lsyl lzvIsGet anl))))

		# -- The host
		(theorem F lzvOne ((N class)) #"N = u1 -> pNat N /\ ~ paLT u10000 N" (proof (by lia :cert (#false ((0 1))))))
		(theorem F lzvNone ((f b n r e set) (bound s set)) #"(wasip1_error r /\ n = u1) /\ e = mz -> lz_outcome lz_wasip1Writes f b n r e /\ ~ io_moved n r"
			(with-dummies (d1) (note `(orld (iand ,(pth 'anl 'anl) anr))
				`(iand
					(iand (Lsyl (bi2i (lz_wasip1WritesAt ,V)) anr) (Lsyl (!! lzvRest s) (iand (Lsyl lzvOne ,(pth (up 1) 'anl 'anr)) anr)))
					(Lsyl inot (exp (sylc absurdr (Lsyl lz_wasip1Error ,(pth (up 2) 'anl 'anl)) ,(snd 'anr))))))))
		(theorem F lzvFallC ((F class) (f b n r e set))
			#"f = F /\ n = u1 -> (lz_outcome lz_wasip1Writes f b n r e /\ ~ io_moved n r <-> lz_outcome lz_wasip1Writes F b u1 r e /\ ~ io_moved u1 r)" (proof (by congr)))
		(theorem F lzvFall ((F class) (bound b r e f n s set) (hF #"xSet F")) #"T. -> lz_mayFall lz_wasip1Writes F"
			`(!! iald b ,(wits `((f hF) (n ,(num 1)))
				(map-ex '(r) '(La1i (ax_mp tru (!! lzfErrEx r e))) (put-as 'e (num 0)
					`(mpbid (Lsyl lzvFallC (iand ,(at 4 1) ,(at 4 2))) (Lsyl (!! lzvNone s) (iand (iand ,(at 4 3) ,(at 4 2)) anr))))))))
		(theorem F lzvEnds ((bound g t n h set)) #"lz_hasEnds lz_linuxCalls -> lz_hasEnds lz_wasip1Calls"
			(named '(iand (Lsyl (!! alimi g lz_callsToo) anl) (Lsyl (!! alimi t (!! alimi n (!! alimi g (!! alimi h (imim2i lz_callsToo))))) anr))))
		(theorem F lzvHost ((bound c t g h k n b r e f m s set)) #"T. -> lz_host lz_wasip1Calls lz_wasip1Writes"
			(let ((has (λ (event event-set history-set) `(Lsyl (lzvHas ,event-set ,V ,history-set) ,event))))
				`(iand (La1i (ax_mp (ax_mp lz_linuxHost lzHostHasEnds) (!! lzvEnds g t n h)))
					(iand
						(iand ,(every '(c g h) `(exp ,(has '(Lsyl (!! lzvTold m k) (Lsyl lz_wasip1Tells anr)) `(xSetP ,(num 1) ,V) `(xSetP (xSetP ,(num 60) ,(num 1)) ,V))))
							,(every '(c t g h k) `(exp ,(has '(Lsyl (!! lzvOuts c t h e) anr) `(xSetP ,(num 2) ,P2) V))))
						(iand (!! lzvFall b r e f n s ,(num 1)) (!! lzvFall b r e f n s ,(num 2)))))))
		(theorem F pub lz_wasip1Host () #"lz_host lz_wasip1Calls lz_wasip1Writes" '(ax_mp tru (!! lzvHost c t g h k n b r e f m s)))
		(theorem F pub lz_wasip1Hosts ((P class)) #"lz_hasWasip1 P -> lz_hosts lz_wasip1Calls lz_wasip1Writes P"
			'(iand (La1i lz_wasip1Host) (iand (!! lzvPut o) (!! lzvGet o))))
	))
