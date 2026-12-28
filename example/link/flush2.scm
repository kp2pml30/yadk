(define-library (example link flush2)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(only (model amd64 mem sem) bkM-nat)
		(only (frontend sx baseline proof tac) map-ex renamed with-sets uses up at fst snd ex same pS num ne named split wits put-as cong2 to tr2 all-of im-ex)
		(frontend sx baseline proof exec)
		(only (example link stops) ending)
		(only (model yair link tac) el el-ex el-or leaf)
		(only (model yair link step) V vars inj iands state-eq clash)
		(prefix (only (example link sink) F) example/link/sink:)
		(prefix (only (example link ships) F) example/link/ships:)
		(prefix (only (model yair link ends-below) F) model/yair/link/ends-below:))
	(export F)
	(begin
		(define F (unit "example/link/flush2"))
		(import-unit F example/link/sink:F)
		(import-unit F example/link/ships:F)
		(import-unit F model/yair/link/ends-below:F)
		(define (str . xs) (foldr string-append "" xs))
		(define Z '(xSetN pZeroNat))
		(define (sym p) `(opsSym ,p))
		(def F f2_tRet () class #"sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons yo_any mz))")
		(def F f2_t () class #"sxd_from1 (sxd_cons (yb_bv u40) (sxd_cons (yb_bv u40) (sxd_cons yo_any (sxd_cons (yb_code f2_tRet) mz))))")
		(def F f2_first () class #"yb_let (Tb1 u2) (yb_addr (Tb1 u1)) (yb_jump u1 (sxd_from1 (sxd_cons u1 (sxd_cons u2 (sxd_cons (Tb1 u2) (sxd_cons (Tb1 u1) mz))))))")
		(def F f2_more () class #"yb_let (Tb1 (Tb1 u1)) (yb_const u40 mz) (yb_let u8 (yo_readOctets u8 u4 (Tb1 (Tb1 u1))) (yb_let (Tb1 u4) (yb_const u40 u8) (yb_let (Tb0 (Tb1 u2)) (yo_readOctets u8 u4 (Tb1 u4)) (yb_let (Tb1 (Tb1 u2)) (yb_addr u4) (yb_jump u1 (sxd_from1 (sxd_cons u8 (sxd_cons (Tb0 (Tb1 u2)) (sxd_cons (Tb1 (Tb1 u2)) (sxd_cons u4 mz))))))))))")
		(def F f2_second () class #"yb_let (Tb1 u2) (yb_const u40 u1) (yb_let (Tb0 (Tb1 u1)) (yb_eq u1 (Tb1 u2)) (yb_branch (Tb0 (Tb1 u1)) f2_more (yb_jump u4 (sxd_from1 (sxd_cons u1 (sxd_cons u2 (sxd_cons (Tb1 u1) (sxd_cons u4 mz))))))))")
		(def F f2_last () class #"yb_let (Tb1 u2) (yb_const u40 mz) (yb_let (Tb0 (Tb1 u1)) (yo_readSlot u4 (Tb1 u2)) (yb_let (Tb1 (Tb1 u1)) (yo_cast f2_tRet (Tb0 (Tb1 u1))) (yb_jumpInd (Tb1 (Tb1 u1)) (sxd_from1 (sxd_cons u1 (sxd_cons u4 mz))))))")
		(def F f2_prog () class #"yb_set (yb_set (yb_set mz u2 (pr f2_t f2_first)) (Tb1 u1) (pr si_tRet f2_second)) u4 (pr si_tRet f2_last)")
		(def F f2_c () class #"pr (Tb0 (Tb0 (Tb1 u2))) mz")
		(def F f2_call ((S T class)) class #"pr (Tb0 (Tb0 (Tb1 u2))) (pr mz (pr S T))")
		(def F f2_done ((B class)) class #"pr (Tb0 (Tb0 (Tb1 u2))) (pr u1 B)")
		(def F f2_v ((B O class)) class #"sxd_from1 (sxd_cons (pr (yb_bv u40) B) (sxd_cons (pr yo_any O) mz))")
		(def F f2_frame ((H M O W T class) (dummy i k r s d p n set)) wff #"E. i E. k E. r E. s E. d E. p E. n ( (O = yo_ofObj i /\ skv_obj H i r k s d) /\ ((paLT mz r /\ skv_is s mz (yo_ofCode f2_tRet W)) /\ ((mem_raw_loadRel d mz u8 p /\ mem_raw_loadRel d u8 u8 n) /\ si_buf M p n T)))")
		(def F f2_N ((dummy w set)) class #"{w | w = pr u2 (pr f2_t f2_c)}")
		(define q-row "w = pr f2_c (pr (yl_at h m g) (f2_call s t)) /\\ (((yb_at g u1 (yb_bv u40) p /\\ yb_at g u2 (yb_bv u40) n) /\\ (yb_at g (Tb1 u1) yo_any o /\\ yb_at g u4 (yb_code f2_tRet) r)) /\\ (si_buf m p n s /\\ f2_frame h m o r t))")
		(define r-row "w = pr f2_c (pr (yl_at h m g) (pr (f2_done b) (pr u4 (yl_at h m (f2_v b o))))) /\\ (yb_at g (Tb1 u1) yo_any o /\\ (b = u1 \\/ b = mz))")
		(def F f2_Q ((dummy w h m g p n o r s t set)) class (str "{w | E. h E. m E. g E. p E. n E. o E. r E. s E. t (" q-row ")}"))
		(def F f2_R ((dummy w h m g b o set)) class (str "{w | E. h E. m E. g E. b E. o (" r-row ")}"))
		(def F f2_ok ((S T class)) wff #"yl_eventOf f2_Q mz (f2_call S T) /\ (fl_octets S /\ fl_octets T)")
		(def F f2_one ((S class)) class #"pr (fl_done u1 mz) (pr (fl_call S) mz)")
		(def F f2_next ((S T D E class)) wff #"(D = mz /\ E = fl_call S \/ D = pr (fl_call S) mz /\ yl_eventOf mz si_R E) \/ (D = f2_one S /\ E = fl_call T \/ D = pr (fl_call T) (f2_one S) /\ yl_eventOf mz si_R E)")
		(def F f2_end ((S T D E class) (dummy b l set)) wff #"E. l (D = pr (fl_done mz l) (pr (fl_call S) mz) /\ E = f2_done mz) \/ E. b E. l (D = pr (fl_done b l) (pr (fl_call T) (f2_one S)) /\ E = f2_done b)")
		(define c-row "w = pr (f2_call s t) (pr d e) /\\ (f2_ok s t /\\ f2_next s t d e)")
		(define b-row "w = pr (f2_call s t) (pr d e) /\\ (f2_ok s t /\\ (yl_eventOf mz f2_R e /\\ f2_end s t d e))")
		(def F f2_C ((dummy w s t d e set)) class (str "{w | E. s E. t E. d E. e (" c-row ")}"))
		(def F f2_B ((dummy w s t d e set)) class (str "{w | E. s E. t E. d E. e (" b-row ")}"))
		(define F (congr-lemmas F '((f2_frame 5 #t) (f2_v 2 #f) (f2_call 2 #f) (f2_done 1 #f) (f2_one 1 #f) (f2_ok 2 #t) (f2_next 4 #t) (f2_end 4 #t))))

		# The proofs that their parts are sets
		(define TRET (set-of-types (list BV64 ANY)))
		(define FCODE (pS (num 1) TRET))
		(define TYPES (set-of-types (list BV64 BV64 ANY FCODE)))
		(define SRET (set-of-types (list BV64 BV64 BV64 ANY)))
		(define SCODE (pS (num 1) SRET))
		(define TFLUSH (set-of-types (list BV64 BV64 SCODE ANY)))
		(define AT (pS (vars 2) V))
		(define TAG (num 20))
		(define C (pS TAG Z))
		(define CALL (pS TAG Z (vars 2)))
		(define (DONE b) (pS TAG (num 1) b))
		(define TELL (num 18))
		(define SCALL (pS TELL Z V))
		(define (SDONE b l) (pS TELL (num 1) b l))
		(define (values ts) `(skxFromSet ,(foldr (λ (t r) `(skxConsSet ,t ,r)) Z ts)))
		(define VALS (values (list (pS BV64 V) (pS ANY V))))

		(define (apart i j a b p) `(sylc absurd (La1i ,(ne i j)) ,(fst (inj (num i) a (num j) b p))))
		(define (at-of vs) `(!! mBeta y ,(foldr (λ (v k) `(!! exeqd ,v ,k)) '(aneq1d (Lsyl Teqeq1 (bi2i mSetEq))) vs)))
		(define (in-of at vs set) `(!! opsUse w1 (La1i ,set) (Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i ,at) ,(ex vs '(iand anr anl)))))))
		(define (out-of at p) `(Lsyl (bi1i ,at) (Lsyl ylMem ,p)))
		(theorem F f2QAt ((w set) (bound h m g p n o r s t set)) (str "w ec. f2_Q <-> E. h E. m E. g E. p E. n E. o E. r E. s E. t (" q-row ")") (at-of '(h m g p n o r s t)))
		(theorem F f2RAt ((w set) (bound h m g b o set)) (str "w ec. f2_R <-> E. h E. m E. g E. b E. o (" r-row ")") (at-of '(h m g b o)))
		(theorem F f2CAt ((w set) (bound s t d e set)) (str "w ec. f2_C <-> E. s E. t E. d E. e (" c-row ")") (at-of '(s t d e)))
		(theorem F f2BAt ((w set) (bound s t d e set)) (str "w ec. f2_B <-> E. s E. t E. d E. e (" b-row ")") (at-of '(s t d e)))
		(theorem F f2RI ((bound h m g b o set)) #"yb_at g (Tb1 u1) yo_any o /\ (b = u1 \/ b = mz) -> pr f2_c (pr (yl_at h m g) (pr (f2_done b) (pr u4 (yl_at h m (f2_v b o))))) e. f2_R"
			(named (in-of '(!! f2RAt h m g b o) '(h m g b o) (pS C AT (DONE V) (num 4) (vars 2) VALS))))
		(theorem F f2CI ((bound s t d e set)) #"f2_ok s t /\ f2_next s t d e -> pr (f2_call s t) (pr d e) e. f2_C" (named (in-of '(!! f2CAt s t d e) '(s t d e) (pS CALL (vars 2)))))
		(theorem F f2BI ((bound s t d e set)) #"f2_ok s t /\ (yl_eventOf mz f2_R e /\ f2_end s t d e) -> pr (f2_call s t) (pr d e) e. f2_B" (named (in-of '(!! f2BAt s t d e) '(s t d e) (pS CALL (vars 2)))))
		(define (row-in rule set more) (named (with-sets `((s1 (La1i ,V)) (t1 (La1i ,V)) (d1 (La1i hD)) (e1 (La1i hE))) (λ (d lf rl eq)
			(let ((all (rl `(and (and (= a (f2_call s1 t1)) (f2_ok s1 t1)) ,more) (up d))))
				(lf `(wcel (pr a (pr d1 e1)) ,set) `(sylc xElL ,(cong2 (sym (fst (fst all))) same) (Lsyl (!! ,rule s1 t1 d1 e1) (iand ,(snd (fst all)) ,(snd all))))))))))
		(theorem F f2CIn ((D E class) (a s t set) (hD #"xSet D") (hE #"xSet E")) #"(a = f2_call s t /\ f2_ok s t) /\ f2_next s t D E -> pr a (pr D E) e. f2_C" (row-in 'f2CI 'f2_C '(f2_next s1 t1 d1 e1)))
		(theorem F f2BIn ((D E class) (a s t set) (hD #"xSet D") (hE #"xSet E")) #"(a = f2_call s t /\ f2_ok s t) /\ (yl_eventOf mz f2_R E /\ f2_end s t D E) -> pr a (pr D E) e. f2_B"
			(row-in 'f2BI 'f2_B '(and (yl_eventOf zero f2_R e1) (f2_end s1 t1 d1 e1))))
		(theorem F f2MoveQ ((h m g i j k p n o r s t set))
			#"yl_at i j k = yl_at h m g /\ (((yb_at k u1 (yb_bv u40) p /\ yb_at k u2 (yb_bv u40) n) /\ (yb_at k (Tb1 u1) yo_any o /\ yb_at k u4 (yb_code f2_tRet) r)) /\ (si_buf j p n s /\ f2_frame i j o r t)) -> ((yb_at g u1 (yb_bv u40) p /\ yb_at g u2 (yb_bv u40) n) /\ (yb_at g (Tb1 u1) yo_any o /\ yb_at g u4 (yb_code f2_tRet) r)) /\ (si_buf m p n s /\ f2_frame h m o r t)"
			(let* ((a (inj (vars 2) V (vars 2) V 'anl)) (b (inj V V V V (fst a))))
				(renamed `((g . ,(sym (snd a))) (m . ,(sym (snd b))) (h . ,(sym (fst b))))
					(λ (lf rl eq) (rl '(and (and (and (yb_at g u1 bv p) (yb_at g u2 bv n)) (and (yb_at g u3 any o) (yb_at g u4 code r))) (and (si_buf m p n s) (f2_frame h m o r t))) 'anr)))))
		(theorem F f2QOut ((c h m g e set) (bound p n o r s t set))
			#"pr c (pr (yl_at h m g) e) e. f2_Q -> E. p E. n E. o E. r E. s E. t ((c = f2_c /\ e = f2_call s t) /\ (((yb_at g u1 (yb_bv u40) p /\ yb_at g u2 (yb_bv u40) n) /\ (yb_at g (Tb1 u1) yo_any o /\ yb_at g u4 (yb_code f2_tRet) r)) /\ (si_buf m p n s /\ f2_frame h m o r t)))"
			(named (wits `((w1 ,(pS V AT V)))
				(el (out-of '(!! f2QAt h1 m1 g1 p n o r s t) '(iand anr anl))
					(el-ex '(h1 m1 g1) (list 'Lcom12 (im-ex '(p n o r s t)
						(let* ((a (inj V (pS AT V) C (pS AT CALL) (tr2 (at 2 1) (fst 'anr)))) (b (inj AT V AT CALL (snd a))))
							`(iand (iand ,(fst a) ,(snd b)) (Lsyl f2MoveQ (iand ,(sym (fst b)) ,(snd 'anr))))))))))))
		(theorem F f2QE ((c x set)) #"pr c x e. f2_Q -> c = f2_c"
			(named (wits `((w1 ,(vars 2))) (uses '(h1 m1 g1 p1 n1 o1 r1 s1 t1) (out-of '(!! f2QAt h1 m1 g1 p1 n1 o1 r1 s1 t1) '(iand anr anl))
				(fst (inj V V C (pS AT CALL) (tr2 (at 2 1) (fst 'anr))))))))
		(theorem F f2RE ((c x set)) #"pr c x e. f2_R -> c = f2_c"
			(named (wits `((w1 ,(vars 2))) (uses '(h1 m1 g1 b1 o1) (out-of '(!! f2RAt h1 m1 g1 b1 o1) '(iand anr anl))
				(fst (inj V V C (pS AT (DONE V) (num 4) (vars 2) VALS) (tr2 (at 2 1) (fst 'anr))))))))
		(theorem F f2NI () #"pr u2 (pr f2_t f2_c) e. f2_N"
			(named `(ax_mp tru (!! opsUse w1 (La1i ,(pS (num 2) TYPES C)) (Lsyl (!! ylMemR w1) (iand anr (Lsyl (bi2i (!! mBeta x (Lsyl Teqeq1 (bi2i mSetEq)))) anr)))))))
		(theorem F f2NOut ((S class) (b c set) (hS #"xSet S")) #"pr b (pr S c) e. f2_N -> (b = u2 /\ S = f2_t) /\ c = f2_c"
			(named (wits `((w1 ,(pS V 'hS V)))
				(let* ((e (tr2 'anr '(Lsyl (bi1i (!! mBeta x (Lsyl Teqeq1 (bi2i mSetEq)))) (Lsyl ylMem (iand anr anl))))) (a (inj V (pS 'hS V) (num 2) (pS TYPES C) e)) (b (inj 'hS V TYPES C (snd a))))
					`(iand (iand ,(fst a) ,(fst b)) ,(snd b))))))

		# Its events
		(theorem F f2CallE ((e set) (bound s t set)) #"yl_eventOf f2_Q mz e -> E. s E. t e = f2_call s t"
			(named (el 'Lid (el-ex '(c x) (el-or
				(leaf (wits `((w1 ,(vars 3))) (uses '(h1 m1 g1 p1 n1 o1 r1 s1 t1) (out-of '(!! f2QAt h1 m1 g1 p1 n1 o1 r1 s1 t1) `(iand anr ,(at 2 1)))
					(let ((e (snd (inj V V AT CALL (snd (inj V (vars 2) C (pS AT CALL) (tr2 (at 3 2) (fst (at 3 3)))))))))
						(put-as 's V (put-as 't V `(mEqTrd (Lsyl ,e ,(up 2)) (Lsyl congr_f2_call (iand ,(sym (at 2 1)) ,(sym 'anr))))))))))
				(el-ex '(v) (leaf '(Lsyl ylInNone anr))))))))
		(theorem F f2AnsE ((e set) (bound b set)) #"yl_eventOf mz f2_R e -> E. b e = f2_done b"
			(named (el 'Lid (el-ex '(c x) (el-or
				(leaf '(Lsyl ylInNone anr))
				(el-ex '(v) (leaf (wits `((w1 ,(vars 4))) (uses '(h1 m1 g1 b1 o1) (out-of '(!! f2RAt h1 m1 g1 b1 o1) `(iand anr ,(at 2 1)))
					(let* ((rest (pS (num 4) (vars 2) VALS)) (r1 (inj V (vars 3) C (pS AT (DONE V) rest) (tr2 (at 3 2) (fst (at 3 3))))) (r2 (inj V (vars 2) AT (pS (DONE V) rest) (snd r1))))
						(put-as 'b V `(mEqTrd (Lsyl ,(fst (inj V V (DONE V) rest (snd r2))) anl) (Lsyl congr_f2_done ,(sym 'anr))))))))))))))
		(theorem F f2Tag ((e set) (bound x set)) #"yl_eventOf f2_Q f2_R e -> E. x e = pr (Tb0 (Tb0 (Tb1 u2))) x"
			(named (split '(Lsyl rwSplit Lid)
				(uses '(s1 t1) '(Lsyl (!! f2CallE s1 t1) anr) (put-as 'x (pS Z (vars 2)) `(mEqTrd ,(at 2 1) ,(cong2 same (sym 'anr)))))
				(uses '(b1) '(Lsyl (!! f2AnsE b1) anr) (put-as 'x (pS (num 1) V) `(mEqTrd ,(at 2 1) ,(cong2 same (sym 'anr))))))))
		(theorem F f2Split () #"yl_split f2_Q f2_R"
			(named `(!! ax_gen e1 (ax_mp ,(uses '(s1 t1) '(Lsyl (!! f2CallE s1 t1) anl) (uses '(b1) `(Lsyl (!! f2AnsE b1) ,(snd (up 1)))
				(apart 1 0 V (vars 2) (snd (inj TAG (pS (num 1) V) TAG (pS Z (vars 2)) (tr2 'anr (at 2 1))))))) inot))))

		# Its rows. The kinds are what D is made of, the last event first
		(define (row-out by more) (named (wits `((w1 ,(vars 3))) (uses '(s1 t1 d1 e1) (out-of by '(iand anr anl))
			(let* ((a (inj V (vars 2) CALL (vars 2) (tr2 (at 2 1) (fst 'anr)))) (b (inj V V V V (snd a))))
				(put-as 's V (put-as 't V (renamed `((s . ,(at 4 3)) (t . ,(at 4 4)) (d . (Lsyl ,(fst b) ,(up 2))) (e . (Lsyl ,(snd b) ,(up 2)))) (λ (lf rl eq)
					`(iand (iand (mEqTrd (Lsyl ,(fst a) ,(up 2)) ,(eq '(f2_call s t))) ,(rl '(f2_ok s t) (fst (snd (at 4 2))))) ,(rl more (snd (snd (at 4 2))))))))))))))
		(theorem F f2COut ((f d e set) (bound s t set)) #"pr f (pr d e) e. f2_C -> E. s E. t ((f = f2_call s t /\ f2_ok s t) /\ f2_next s t d e)"
			(row-out '(!! f2CAt s1 t1 d1 e1) '(f2_next s t d e)))
		(theorem F f2BOut ((f d e set) (bound s t set)) #"pr f (pr d e) e. f2_B -> E. s E. t ((f = f2_call s t /\ f2_ok s t) /\ (yl_eventOf mz f2_R e /\ f2_end s t d e))"
			(row-out '(!! f2BAt s1 t1 d1 e1) '(and (yl_eventOf zero f2_R e) (f2_end s t d e))))
		(theorem F f2Out ((f d e set) (bound s t set)) #"pr f (pr d e) e. yl_or f2_C f2_B -> E. s E. t ((f = f2_call s t /\ f2_ok s t) /\ (f2_next s t d e \/ f2_end s t d e))"
			(named (el `(Lsyl (bi1i (!! ylOrAt z x ,(vars 3))) Lid) (el-or
				(leaf (map-ex '(s t) '(Lsyl (!! f2COut s t) anr) `(iand ,(fst 'anr) (orld ,(snd 'anr)))))
				(leaf (map-ex '(s t) '(Lsyl (!! f2BOut s t) anr) `(iand ,(fst 'anr) (orrd ,(snd (snd 'anr))))))))))
		(define TOLD1 (SDONE (num 1) Z))
		(define KINDS (list '() (list SCALL) (list TOLD1 SCALL) (list SCALL TOLD1 SCALL) (list (SDONE Z V) SCALL) (list (SDONE V V) SCALL TOLD1 SCALL)))
		(define (kind i) (list-ref KINDS (- i 1)))
		(define (made xs) (foldr (λ (x r) (if (equal? r Z) (list 'xSetP x Z) (list 'xSetP x r))) Z xs))
		# D is of 2 different kinds, by EQ
		(define (no-kind i j eq)
			(let loop ((a (kind i)) (b (kind j)) (eq eq))
				(cond
					((null? a) `(sylc absurd (La1i (xPairNe ,(car b))) ,(sym eq)))
					((null? b) `(sylc absurd (La1i (xPairNe ,(car a))) ,eq))
					((and (memv i '(3 5)) (memv j '(3 5)))
						(let ((tell (λ (k) (pS (num 1) (if (= k 3) (num 1) Z) (if (= k 3) Z V)))) (word (λ (k) (if (= k 3) (pS (num 1) Z) (pS Z V)))))
							(let* ((e (fst (inj (car a) (made (cdr a)) (car b) (made (cdr b)) eq))) (e2 (snd (inj TELL (tell i) TELL (tell j) e))) (e3 (snd (inj (num 1) (word i) (num 1) (word j) e2))))
								(apart (if (= i 3) 1 0) (if (= j 3) 1 0) (if (= i 3) Z V) (if (= j 3) Z V) e3))))
					(else (loop (cdr a) (cdr b) (snd (inj (car a) (made (cdr a)) (car b) (made (cdr b)) eq)))))))
		# K gets the kind, and the case is the last of the context
		(define (each-kind k b l) (el-or
			(el-or (el-or (leaf (k 1)) (leaf (k 2))) (el-or (leaf (k 3)) (leaf (k 4))))
			(el-or (el-ex (list l) (leaf (k 5))) (el-ex (list b l) (leaf (k 6))))))
		(define (next-kind k) (el-or (el-or (leaf (k 1)) (leaf (k 2))) (el-or (leaf (k 3)) (leaf (k 4)))))
		(define (last-bit p) (fst (inj V V V V (snd (inj (num 1) (vars 2) (num 1) (vars 2) (snd (inj TELL (pS (num 1) (vars 2)) TELL (pS (num 1) (vars 2)) p)))))))
		(define KIND "(f2_next s t d e \\/ f2_end s t d e)")
		(theorem F f2Two ((s t d e g set)) (str KIND " /\\ (f2_next s t d g \\/ f2_end s t d g) -> pr e g e. yl_alike \\/ (yl_eventOf mz si_R e /\\ yl_eventOf mz si_R g)")
			(named (el 'anl (each-kind (λ (i)
				(el (snd (up 1)) (each-kind (λ (j)
					(let ((d-is (tr2 (fst (at 2 1)) (fst 'anr))) (e-is (snd (at 2 1))) (g-is (snd 'anr)))
						(cond
							((not (= i j)) (no-kind i j d-is))
							((memv i '(2 4)) `(orrd (iand ,e-is ,g-is)))
							((= i 6) `(orld (Lsyl flAlikeSame (mEqTrd ,e-is (mEqTrd (Lsyl congr_f2_done ,(last-bit (fst (inj (SDONE V V) (made (cdr (kind 6))) (SDONE V V) (made (cdr (kind 6))) d-is)))) ,(sym g-is))))))
							(else `(orld (Lsyl flAlikeSame ,(to e-is g-is))))))) 'b2 'l2))) 'b1 'l1))))
		(theorem F f2KindC ((s t u v d e set)) #"s = u /\ t = v -> (f2_next s t d e \/ f2_end s t d e <-> f2_next u v d e \/ f2_end u v d e)" (proof (by congr)))
		(theorem F f2Fixed () #"yl_fixed (yl_or f2_C f2_B) yl_alike si_R"
			(named `(!! ax_gen f1 (!! ax_gen d1 (!! ax_gen e1 (!! ax_gen g1
				,(uses '(s t) '(Lsyl (!! f2Out s t) anl) (uses '(u v) `(Lsyl (!! f2Out u v) ,(snd (up 1)))
					(let ((same-call (snd (inj Z (vars 2) Z (vars 2) (snd (inj TAG (pS Z (vars 2)) TAG (pS Z (vars 2)) (tr2 (fst (fst (at 2 1))) (fst (fst 'anr)))))))))
						`(Lsyl f2Two (iand ,(snd (at 2 1)) (mpbird (Lsyl f2KindC (iand ,(fst (inj V V V V same-call)) ,(snd (inj V V V V same-call)))) ,(snd 'anr)))))))))))))
		# E1 is the event, as a name
		(define (as-e1 body) (named (wits `((e1 ,V)) body)))
		(define (event-is eq p) `(mpbid (Lsyl congr_yl_eventOf ,(iands same same eq)) ,p))
		(define event1 (event-is (sym 'anr) (fst 'anl)))
		(theorem F f2SCall ((s e set)) #"fl_octets s /\ e = fl_call s -> yl_eventOf si_Q mz e"
			(as-e1 (event-is 'anr `(Lsyl (!! flCallI e1) (iand (La1i si_events) (iand ,(fst 'anl) (mEqTrd anr ,(snd 'anl))))))))
		(theorem F f2NotCall ((e set) (B L class) (Q wff) (hB #"xSet B") (hL #"xSet L")) #"yl_eventOf si_Q mz e /\ e = fl_done B L -> Q"
			(as-e1 (uses '(s1) `(Lsyl (!! flCallE e1 s1) (iand (La1i si_events) ,event1))
				(apart 0 1 V '(xSetP hB hL) (snd (inj TELL (pS Z V) TELL (list 'xSetP (num 1) '(xSetP hB hL)) (tr2 'anr `(mEqTrd ,(at 2 1) ,(snd (up 2))))))))))
		(theorem F f2NotAns ((e s set) (Q wff)) #"yl_eventOf mz si_R e /\ e = fl_call s -> Q"
			(as-e1 (uses '(b1 l1) `(Lsyl (!! flAnsE e1 b1 l1) (iand (La1i si_events) ,event1))
				(apart 1 0 (vars 2) V (snd (inj TELL (pS (num 1) (vars 2)) TELL (pS Z V) (tr2 'anr `(mEqTrd ,(at 2 1) ,(snd (up 2))))))))))
		(theorem F f2NotDone ((e set) (B class) (Q wff) (hB #"xSet B")) #"yl_eventOf mz si_R e /\ e = f2_done B -> Q"
			(as-e1 (uses '(x1) `(Lsyl (!! flTag e1 x1) (iand (La1i si_events) (Lsyl ylEvAns ,event1))) (clash 18 20 'anr `(mEqTrd ,(at 2 1) ,(snd (up 2)))))))
		(theorem F f2Turn ((s t d e set) (bound n k set)) (str "(fl_octets s /\\ fl_octets t) /\\ " KIND " -> (yl_eventOf mz si_R e <-> E. n E. k (d = pr n k /\\ yl_eventOf si_Q mz n))")
			(named (el 'anr (each-kind (λ (i)
				(let* ((d-is (fst 'anr)) (e-is (snd 'anr)) (later (λ (p) (list 'Lsyl p 'anl))) (never (λ (head) `(Lcom12 ,(el-ex '(n k) (leaf (head (tr2 (fst 'anr) (later d-is))))))))
						(told (λ (b l) (λ (d2) `(Lsyl (f2NotCall ,b ,l) (iand ,(snd 'anr) ,(fst (inj V V (car (kind i)) (made (cdr (kind i))) d2))))))))
					(case i
						((2 4) `(ibid (exp ,(put-as 'n SCALL (put-as 'k (made (cdr (kind i)))
									`(iand (mEqTrd ,(list 'Lsyl d-is (up 3)) ,(sym (cong2 (at 2 1) 'anr))) (Lsyl f2SCall (iand ,(list 'Lsyl ((if (= i 2) fst snd) (fst 'anl)) (up 3)) ,(at 2 1)))))))
							(exp ,(later e-is))))
						((1) `(ibid (exp (Lsyl f2NotAns (iand anr ,(later e-is)))) ,(never (λ (d2) `(sylc absurd (La1i (xPairNe ,V)) ,d2)))))
						((3) `(ibid (exp (Lsyl f2NotAns (iand anr ,(later e-is)))) ,(never (told (num 1) Z))))
						((5) `(ibid (exp (Lsyl (f2NotDone ,Z) (iand anr ,(later e-is)))) ,(never (told Z V))))
						((6) `(ibid (exp (Lsyl (f2NotDone ,V) (iand anr ,(later e-is)))) ,(never (told V V))))))) 'b1 'l1))))
		(theorem F f2RowsTurns () #"yl_rowsTurns (yl_or f2_C f2_B) si_Q si_R"
			(named `(!! ax_gen f1 (!! ax_gen d1 (!! ax_gen e1 ,(uses '(s t) '(!! f2Out s t) `(Lsyl (!! f2Turn n k) (iand ,(snd (snd (fst 'anr))) ,(snd 'anr)))))))))
		(theorem F f2Rows () #"yl_rowsFor f2_Q f2_R f2_C f2_B"
			(let ((call `(mpbird (Lsyl congr_yl_eventOf ,(iands same same (fst (fst 'anr)))) ,(fst (snd (fst 'anr))))))
				(named `(!! ax_gen f1 (!! ax_gen d1 (!! ax_gen e1 (iani
					,(uses '(s t) '(!! f2COut s t) `(iand ,call (inotda ,(uses '(x2) '(Lsyl (!! f2Tag x2) anr)
						(let ((sent (clash 18 20 (snd 'anr) (at 4 3))) (told (uses '(x1) `(Lsyl (!! flTag e1 x1) (iand (La1i si_events) (Lsyl ylEvAns ,(snd 'anr)))) (clash 18 20 'anr (at 5 3)))))
							(el (snd (at 3 1)) (next-kind (λ (i) (if (memv i '(1 3)) sent told)))))))))
					,(uses '(s t) '(!! f2BOut s t) `(iand ,call ,(fst (snd 'anr)))))))))))
		(theorem F f2NotWrite ((f d e g set)) #"pr f (pr d e) e. fl_C g -> ~ yl_eventOf f2_Q f2_R e"
			(named (wits `((w1 ,(vars 3))) (uses '(s2 d2 l2 r2) (out-of '(!! flCAt s2 d2 l2 r2) '(iand anr anl))
				(let* ((write (pS (num 1) (vars 3))) (e (inj V (vars 2) SCALL (pS V write) (tr2 (at 2 1) (fst 'anr)))))
					`(inotda ,(uses '(x1) '(Lsyl (!! f2Tag x1) anr) (clash 1 20 (list 'Lsyl (snd (inj V V V write (snd e))) (up 2)) 'anr))))))))
		(theorem F f2FileC ((G H class)) #"G = H -> fl_C G = fl_C H" (proof (by congr)))
		(theorem F f2Apart ((bound f d e set)) #"A. f A. d A. e (pr f (pr d e) e. fl_C u1 -> ~ yl_eventOf f2_Q f2_R e)"
			(named `(ax_mp tru ,(wits `((g1 ,(num 1))) `(!! iald f (!! iald d (!! iald e (exp (Lsyl f2NotWrite (sylc xElR (Lsyl f2FileC ,(sym (at 2 1))) anr)))))))))) 

		# What `yl_names` asks of it, and what linking does
		(theorem F f2Own () #"yl_own f2_N mz f2_Q f2_R"
			(let ((from (λ (rule) (uses '(x) '(Lsyl (!! ylHasE x) Lid) `(Lsyl ,rule anr)))))
				(named `(!! ax_gen c (iani
					(Lsyl ,(put-as 'b (num 2) (put-as 's TYPES `(sylc xElL ,(cong2 (sym (at 2 1)) (cong2 '(opsSym anr) (sym (up 2)))) (La1i f2NI))))
						(eori (eori maInNone ,(from 'f2QE)) ,(from 'f2RE)))
					(ax_mp (Lsyl maInNone anl) inot))))))
		(theorem F f2OwnEvents () #"yl_ownEvents f2_Q f2_R si_Q si_R"
			(named `(!! ax_gen e ,(uses '(x) '(!! f2Tag x)
				`(inotda ,(split 'anr `(Lsyl (maSys ,TAG ,(ne 20 0) ,(ne 20 1) ,(ne 20 3) ,(ne 20 5) ,(ne 20 60) ,(ne 20 8) ,(ne 20 217)) (iand ,(at 3 1) anr))
					(uses '(y) '(Lsyl (!! flTag e y) (iand (La1i si_events) anr)) (clash 18 20 'anr (at 4 1)))))))))
		(theorem F f2NoRow ((Q wff) (bound b d s r c set)) #"E. b E. d E. s E. r E. c (pr b (pr s c) e. f2_N /\ pr d (pr r c) e. si_N) -> Q"
			(named (el-ex '(b d s r c) (clash 20 18 (snd `(Lsyl (f2NOut ,V) anl)) (snd `(Lsyl (siNOut ,V) anr))))))
		(theorem F f2Contracts () #"yl_apart f2_N si_N" (named `(mt (!! f2NoRow b d s r c) ,(ne 1 0))))

		# The blocks
		(define first '(oLet 5 (oAddr 3) (oJump 1 (1 2 5 3))))
		(define more '(oLet 7 (bConst 64 0) (oLet 8 (oLoad 8 4 7) (oLet 9 (bConst 64 8) (oLet 10 (oLoad 8 4 9) (oLet 11 (oAddr 4) (oJump 1 (8 10 11 4))))))))
		(define again '(oJump 4 (1 2 3 4)))
		(define second `(oLet 5 (bConst 64 1) (oLet 6 (bEq 1 5) (oBranch 6 ,more ,again))))
		(define last '(oLet 5 (bConst 64 0) (oLet 6 (oGet 4 5) (oLet 7 (oCast ((bv 64) oAny) 6) (oJumpInd 7 (1 4))))))
		(define BLOCKS (list (list 4 SRET last) (list 3 SRET second) (list 2 TYPES first)))
		(define PROG (map (λ (b) (list (car b) `(La1i ,(pS (cadr b) (set-of-body (caddr b)))) #t)) BLOCKS))
		(define SI-BODY (set-of-body '(oLet 5 (bConst 64 0) (oLet 6 (bEq 2 5) (oBranch 6 (oLet 7 (bConst 64 1) (oJumpInd 3 (7 1 2 4)))
			(oLet 7 (bConst 64 1) (oLet 8 (bWrite 7 1 2) (oLet 9 (bConst 64 9223372036854775808) (oLet 10 (bLtu 8 9) (oBranch 10
				(oLet 11 (bEq 8 5) (oBranch 11 (oJumpInd 3 (5 1 2 4)) (oLet 12 (bAdd 64 1 8) (oLet 13 (bSub 64 2 8) (oJump 1 (12 13 3 4))))))
				(oJumpInd 3 (5 1 2 4))))))))))))
		(define SI-PROG (list (list 1 `(La1i ,(pS TFLUSH SI-BODY)) #t)))
		(define (has-names ms)
			(if (null? (cdr ms)) '(Lsyl (eori Lid maHasNone) (!! maSetE x xSetS))
				`(Lsyl (eori orl (Lsyl orr ,(has-names (cdr ms)))) (!! maSetE x xSetS))))
		(theorem F f2Names ((b set)) #"yl_has f2_prog b -> b = u4 \/ (b = Tb1 u1 \/ b = u2)" (has-names '(4 3 2)))
		(theorem F f2SiNames ((b set)) #"yl_has si_prog b -> b = u1" (has-names '(1)))
		(theorem F f2SiNamed ((b set)) #"yl_has si_N b -> b = u1"
			(named (uses '(x) '(Lsyl (!! ylHasE x) Lid) (wits `((w1 ,(vars 2)))
				(fst (inj V V (num 1) (pS TFLUSH (pS TELL Z)) (tr2 'anr `(Lsyl (bi1i (!! mBeta x1 (Lsyl Teqeq1 (bi2i mSetEq)))) (Lsyl ylMem (iand anr ,(at 2 1)))))))))))
		(define (cases ns arm) (if (null? (cdr ns)) (arm (car ns)) (el-or (arm (car ns)) (cases (cdr ns) arm))))
		(define (under p) (list 'Lsyl p 'anl))
		(define (no-names mine names-1 yours names-2) (named (el `(Lsyl ,names-1 anl) (cases mine (λ (n) (leaf
			(el `(Lsyl ,names-2 (Lsyl anr anl)) (cases yours (λ (m) (leaf `(sylc absurd (La1i ,(ne n m)) ,(tr2 (at 2 1) 'anr))))))))))))
		(theorem F f2NoBoth ((b set) (Q wff)) #"yl_has f2_prog b /\ yl_has si_prog b -> Q" (no-names '(4 3 2) 'f2Names '(1) 'f2SiNames))
		(theorem F f2Named ((b set)) #"yl_has si_N b -> yl_has si_prog b"
			(named `(Lsyl (yoHasI ,(pS TFLUSH SI-BODY)) (sylc xElL ,(cong2 (sym 'f2SiNamed) same) (La1i (ax_mp tru (Lsyl skv_val ,(look SI-PROG 1))))))))
		(theorem F f2Fun () #"yl_fun f2_prog" '(ax_mp (ax_mp (ax_mp ac_funNil yl_funSet) yl_funSet) yl_funSet))
		(theorem F f2SiFun () #"yl_fun si_prog" '(ax_mp ac_funNil yl_funSet))
		(define (block-row out n prog body) (named (put-as 'k body `(sylc xElL ,(cong2 (sym (under (fst (fst out)))) (cong2 (sym (under (snd (fst out)))) '(opsSym anr))) (Lsyl skv_val ,(look prog n))))))
		(theorem F f2BlockRows ((b s c set) (bound k set)) #"pr b (pr s c) e. f2_N -> E. k pr b (pr s k) e. f2_prog" (block-row `(f2NOut ,V) 2 PROG (set-of-body first)))
		(theorem F f2SiRows ((b s c set) (bound k set)) #"pr b (pr s c) e. si_N -> E. k pr b (pr s k) e. si_prog" (block-row `(siNOut ,V) 1 SI-PROG SI-BODY))
		(theorem F f2OpenRows ((bound b s c set)) #"A. b (yl_has si_N b -> E. s E. c pr b (pr s c) e. si_N)"
			(named `(!! ax_gen b ,(put-as 's TFLUSH (put-as 'c (pS TELL Z) `(sylc xElL ,(cong2 (sym '(Lsyl f2SiNamed (Lsyl anl anl))) (cong2 (sym (at 2 1)) (sym 'anr))) (La1i siNI)))))))
		# The names of a client that fits the 2 libraries as 1 fit one after the other
		(define (fits-by b1 b2 fun rows start)
			(named `(ax_mp tru (Lsyl (bi2i (!! ylFitsAt b s c k)) (iand
				(iand (!! iald b (iand (La1i (ax_mp ,b1 inot)) (La1i (ax_mp ,b2 inot)))) (La1i ,fun))
				(iand (!! iald b (!! iald s (!! iald c (exp (Lsyl ,rows anr))))) (La1i ,start)))))))
		(define (client-has side p) `(Lmpd (Lsyl (!! ylHasMono x (!! ax_gen x (Lsyl (bi2i ylOrC) ,side))) ,p) (sylc ylFits12 (La1i fits) ,(fst 'anl))))
		(theorem F f2Fits ((P1 class) (fits #"yl_fits P1 (yl_or f2_prog si_prog) f2_N mz")) #"yl_fits P1 f2_prog f2_N si_N"
			(fits-by (split 'anr (client-has 'orl 'anr) (client-has 'orr '(Lsyl f2Named anr))) '(Lsyl f2NoBoth (iand anl (Lsyl f2Named anr))) 'f2Fun '(!! f2BlockRows k) '(ax_mp fits (!! ylFits0 k))))
		(theorem F f2LoFits ((P1 class) (fits #"yl_fits P1 (yl_or f2_prog si_prog) f2_N mz")) #"yl_fits (yl_or P1 f2_prog) si_prog si_N mz"
			(fits-by
				(split 'anr (split '(Lsyl ylHasOr (Lsyl anl anl))
						`(Lmpd (Lsyl (!! ylHasMono x (!! ax_gen x (Lsyl (bi2i ylOrC) orr))) (Lsyl anr anl)) (sylc ylFits12 (La1i fits) anr))
						'(Lsyl f2NoBoth (iand anr (Lsyl anr anl))))
					'(Lsyl maHasNone anr))
				'(Lsyl maHasNone anr) 'f2SiFun '(!! f2SiRows k)
				`(ax_mp (ax_mp fits (!! ylFits0 k)) (!! eximi k (!! ylSubE x (!! ax_gen x (Lsyl (bi2i ylOrC) orl)) ,(pS Z Z V))))))
		(define NIL-FITS '(ax_mp twOrNil twFitsC))
		(theorem F f2UpFits ((P1 class) (fits #"yl_fits P1 (yl_or f2_prog si_prog) f2_N mz")) #"yl_fits (yl_or P1 (yl_private si_prog si_N)) f2_prog f2_N (yl_or si_N mz)"
			(named `(!! yl_belowFits b s c (!! f2OpenRows b s c) (ax_mp (f2Fits fits) (bi2i ,NIL-FITS)) (f2LoFits fits))))

		# No body is a call by itself. The library below has no block but the one that is named
		(theorem F f2Hidden () #"yl_plain (yl_private si_prog si_N)"
			(named (let ((has `(yoHasI ,(vars 2))))
				`(!! ax_gen b1 (!! ax_gen s1 (!! ax_gen k1 (sylc absurd (Lsyl ylPrivateN ,has) (Lsyl (ax_mp (!! f2OpenRows b s c) ylNamedAt) (Lsyl (yoHasI ,(pS TFLUSH TELL Z))
					(sylc xElL ,(cong2 (sym `(Lsyl f2SiNames (Lsyl (!! ylHasMono x (!! ax_gen x ylPrivateP)) ,has))) same) (La1i siNI)))))))))))
		(def F local f2Sub ((k j i set) (dummy v set)) class #"{v | v = k \/ (io_chain j yl_sub v \/ io_chain i yl_sub v)}")
		(theorem F f2SubAt ((k j i v set)) #"v ec. f2Sub k j i <-> v = k \/ (io_chain j yl_sub v \/ io_chain i yl_sub v)" (named '(!! mBeta x (oreqd (Lsyl Teqeq1 (bi2i mSetEq)) (oreqd ioRC ioRC)))))
		(theorem F f2SubS ((A class) (k j i set) (bound v w set) (hA #"xSet A")) #"(k = yb_branch A j i /\ v ec. f2Sub k j i) /\ iterEdge v w yl_sub -> w ec. f2Sub k j i"
			(named (el '(Lsyl (bi1i f2SubAt) (Lsyl anr anl)) (el-or
				(leaf (uses '(a f i1) `(Lsyl (bi1i (!! yoSubAt a f i1)) ,(snd (up 1)))
					(let*
						((k-is `(mEqTrd ,(at 3 1) ,(fst (fst (up 3))))) (no (λ (n set) (leaf (apart 7 n '(xSetP hA (xSetP xSetS xSetS)) set (tr2 k-is 'anr)))))
							(arms (snd (inj 'hA (vars 2) V (vars 2) (snd (inj (num 7) (list 'xSetP 'hA (vars 2)) (num 7) (vars 3) (tr2 k-is 'anr)))))) (two (inj V V V V arms)))
						(el 'anr (el-or (el-or (el-or (no 5 (vars 3)) (no 6 (vars 2)))
							(leaf `(Lsyl (bi2i f2SubAt) (orrd (orld (Lsyl ioR0 ,(sym (fst two)))))))) (leaf `(Lsyl (bi2i f2SubAt) (orrd (orrd (Lsyl ioR0 ,(sym (snd two)))))))))))) 
				(el-or (leaf `(Lsyl (bi2i f2SubAt) (orrd (orld (Lsyl ioRS (iand anr ,(snd (up 1))))))))
					(leaf `(Lsyl (bi2i f2SubAt) (orrd (orrd (Lsyl ioRS (iand anr ,(snd (up 1))))))))))))) 
		(theorem F f2NoCall7 ((c i set) (B class) (hB #"xSet B")) #"i = pr (Tb1 (Tb1 u1)) B -> ~ (i = yl_out c \/ i = yl_wait c)"
			(let ((no (λ (m) (apart 7 m 'hB V (tr2 (up 2) 'anr))))) `(Lmpd (exp ,(split 'anr (no 13) (no 14))) (La1i inot))))
		(theorem F f2BodyBranch ((A class) (k j i set) (hA #"xSet A")) #"(yl_body j /\ yl_body i) /\ k = yb_branch A j i -> yl_body k"
			(named `(Lsyl (!! maBodyI i1 c1) (!! iald i1 (!! iald c1 (exp
				,(let ((of (λ (body) (leaf `(Lmpd anr ,(all-of '(i1 c1) `(Lsyl (!! maBodyE i1 c1) ,(list 'Lsyl body (fst (up 2))))))))))
					(el `(Lsyl (bi1i f2SubAt) (Lsyl (!! ioInd v w (f2SubS hA)) (iand (iand ,(snd (up 1)) (Lsyl (bi2i f2SubAt) (orld ,same))) anr)))
						(el-or (leaf `(Lsyl (f2NoCall7 ,(list 'xSetP 'hA (vars 2))) (mEqTrd anr ,(snd (up 2))))) (el-or (of 'anl) (of 'anr)))))))))))
		(define (body-is k eq names)
			(define rest (caddr (set-of-body k)))
			(define (in p) `(Lsyl xEq2 ,p))
			(case (car k)
				((oLet) (wits `((,(car names) ,(set-of-body (cadddr k))))
					`(Lsyl (maBodyLet ,(num (cadr k)) ,(set-of-op (caddr k))) (iand ,(body-is (cadddr k) 'anr (cdr names)) (mEqTrd (Lsyl ,eq anl) ,(in (in (in '(opsSym anr)))))))))
				((oBranch) (wits `((,(car names) ,(set-of-body (caddr k))) (,(cadr names) ,(set-of-body (cadddr k))))
					`(Lsyl (f2BodyBranch ,(num (cadr k))) (iand (iand ,(body-is (caddr k) (at 2 1) (cddr names)) ,(body-is (cadddr k) 'anr (cddr names)))
						(mEqTrd (Lsyl ,eq ,(up 2)) ,(in (in (cong2 (sym (at 2 1)) '(opsSym anr)))))))))
				((oJump) `(Lsyl (maBodyEnd8 ,rest) ,eq))
				((oJumpInd) `(Lsyl (twBodyEnd9 ,rest) ,eq))))
		(theorem F f2Plain () #"yl_plain f2_prog"
			(named `(!! ax_gen b (!! ax_gen s (!! ax_gen k ,(foldr (λ (b rest)
				`(Lsyl (eori (Lsyl ,(body-is (caddr b) 'Lid '(j1 j2 j3 j4 j5 j6 j7 j8 j9)) ,(snd (inj V V (cadr b) (set-of-body (caddr b)) 'anr))) (Lsyl ,rest anr)) (ylSetE ,V ,(vars 2))))
				'(Lsyl xNone (iand (La1i mEqId) Lid)) BLOCKS))))))

		# What it knows of its call `a`, made with the environment `b`: `w` is `ret` and `x` the frame
		(define ROWS "(yl_rowsAt f2_Q f2_R f2_C f2_B)")
		(define K "(yl_rows f2_Q f2_R f2_C f2_B)")
		(define PP "(yl_or P1 f2_prog)")
		(define LO (str "(yl_open " PP " si_N)"))
		(define T (str "(yl_step " PP " si_N mz si_Q si_R)"))
		(define (run kind l g j) (str kind " " PP " si_N mz si_Q si_R " K " (yl_answers " LO " f2_R " K " c h m b (pr a u)) (pr a u) " l " h m " g " " j))
		(def F local f2Fx ((P class) (c h m b a w x s t set)) wff
			#"((c = f2_c /\ yl_ready P f2_R c (pr h m) b) /\ (a = f2_call s t /\ f2_ok s t)) /\ ((skv_is b (Tb1 u1) (pr yo_any x) /\ skv_is b u4 (pr (yb_code f2_tRet) w)) /\ f2_frame h m x w t)")
		(theorem F f2In ((U L D class) (hU #"xSet U") (hL #"xSet L") (hD #"xSet D")) (str "pr (pr U L) D e. " ROWS " -> pr U L e. " K)
			(named (wits '((u1 hU) (l1 hL) (d1 hD)) `(sylc xElL ,(cong2 (at 3 1) (at 3 2)) (Lsyl yl_rowsIn (sylc xElL ,(sym (cong2 (cong2 (at 3 1) (at 3 2)) (at 3 3))) ,(up 3)))))))
		(define stores `(La1i (iani ,V ,V)))
		(define BIT (pS (num 0) (num 1)))
		(define (go-let . xs) (ending (apply run-let xs)))
		(define (under-k p k) (if (= k 0) p `(Lsyl ,p ,(up k))))
		(define (branch n arm yes no env go) `(,(if (= arm 1) 'en_branch1 'en_branch0) ,(num n) ,(set-of-body yes) ,(set-of-body no) ,(look env n) ,go))
		(define (set-is k set) (list k `(La1i ,set) #t))
		(define (is-value set) (cons (car set) `(La1i ,(cdr set))))
		(define (block-at n s body) `(ax_mp (iani fits (ax_mp tru ,(look PROG n))) (acBlock ,(num n) ,s ,(set-of-body body))))

		# The answer `B`, from the name 4
		(theorem F f2RIn ((B class) (h m g o set) (hB #"xSet B")) #"yb_at g (Tb1 u1) yo_any o /\ (B = u1 \/ B = mz) -> pr f2_c (pr (yl_at h m g) (pr (f2_done B) (pr u4 (yl_at h m (f2_v B o))))) e. f2_R"
			(named (with-sets `((h1 (La1i ,V)) (m1 (La1i ,V)) (g1 (La1i ,V)) (b1 (La1i hB)) (o1 (La1i ,V))) (λ (d lf rl eq)
				(lf '(wcel (pr c (pr (yl_at h1 m1 g1) (pr (f2_done b1) (pr four (yl_at h1 m1 (f2_v b1 o1)))))) f2_R)
					`(Lsyl (!! f2RI h1 m1 g1 b1 o1) ,(rl '(and (yb_at g1 three any o1) (or (= b1 one) (= b1 zero))) (up d))))))))
		(theorem F f2EvOf ((B class) (g o set) (hB #"xSet B")) #"yb_at g (Tb1 u1) yo_any o /\ (B = u1 \/ B = mz) -> yl_eventOf mz f2_R (f2_done B)"
			(named (wits `((c1 ,C) (e1 ,(DONE 'hB))) `(mpbid (Lsyl congr_yl_eventOf ,(iands same same 'anr))
				(Lsyl (ylEvR0 ,AT ,(pS (num 4) (vars 2) (values (list (pS BV64 'hB) (pS ANY V)))))
					(sylc xElL ,(cong2 (sym (at 2 1)) (cong2 same (cong2 '(opsSym anr) same))) (Lsyl (f2RIn hB) ,(up 2))))))))
		(theorem F f2LastRun ((Q wff) (P1 G B class) (c h m b a w x s t u l d set) (hB #"xSet B")
				(fx #"Q -> f2Fx (yl_open (yl_or P1 f2_prog) si_N) c h m b a w x s t") (e1 #"Q -> skv_is G u1 (pr (yb_bv u40) B)") (e4 #"Q -> skv_is G u4 (pr yo_any x)")
				(is #"Q -> B = u1 \/ B = mz") (row #"Q -> pr (pr (pr a u) l) d e. yl_rowsAt f2_Q f2_R f2_C f2_B") (end #"Q -> f2_end s t d (f2_done B)"))
			(str "Q -> " (run "en_run" "l" "G" "f2_last"))
			(named (uses '(i k r o d1 p n) (snd (snd 'fx))
				(let*
					((q (λ (p) (list 'Lsyl p 'anl))) (OFCODE (pS (num 0) TRET V)) (ans (list 'iand `(Lsyl skv_val ,(fst (fst (snd 'fx)))) 'is))
						(env5 (cons (set-is 5 (pS BV64 Z)) (list (list 1 (q 'e1) #f) (list 4 (q 'e4) #f)))) (env6 (cons (set-is 6 (pS ANY OFCODE)) env5)) (env7 (cons (set-is 7 (pS FCODE V)) env6))
						(slot (snd (fst (snd 'anr)))) (x-is `(sylc skv_isEq (iand (iand ,same ,same) (Lsyl xEq2 ,(fst (fst 'anr)))) ,(look env5 4)))
						(new `(Lsyl (yl_rowsAnswer ,(DONE 'hB)) (iand row (iand (Lsyl (f2EvOf hB) ,ans) (Lsyl (f2BIn ,V ,(DONE 'hB)) (iand ,(snd (fst 'fx)) (iand (Lsyl (f2EvOf hB) ,ans) end)))))))
						(args (list 1 4)))
					(go-let last BV64 (const-op stores 0)
						(go-let (cadddr last) ANY `(Lsyl (skv_opReadSlot ,(num 4) ,(num 5)) (iand ,stores (iand (iand ,x-is ,(snd (fst 'anr))) (iand (iand ,(look env5 5) ,(fst (fst (snd 'anr)))) (iand (La1i ,Z) ,slot)))))
							(go-let (cadddr (cadddr last)) FCODE `(Lsyl (skv_opCast ,(num 6) ,TRET) (iand ,stores (iand (La1i ,V) ,(look env6 6))))
								`(en_answer ,(DONE 'hB) ,(num 4) ,(num 7) ,(set-of-args args) (La1i ,(values (list (pS BV64 'hB) (pS ANY V))))
									(Lsyl skv_okFrom ,(args-ok env7 args)) ,(from1 'skv_argsFrom (args-are env7 args)) ,(look env7 7)
									,(q (snd (fst (snd 'fx)))) ,(q (snd (fst (fst 'fx))))
									,(q `(sylc xElL (Lsyl xEq1 (opsSym ,(fst (fst (fst 'fx))))) (Lsyl (f2RIn hB) ,ans)))
									,(q `(Lsyl (f2In ,(vars 2) ,V ,V) row)) ,(q `(Lsyl (f2In ,(pS (DONE 'hB) (vars 2)) ,V ,Z) ,new))))))))))

		(define OUT1 (pS (num 13) (num 1)))
		(define (svals b) (values (list (pS BV64 b) (pS BV64 V) (pS BV64 V) (pS ANY V))))
		(theorem F f2SiTypes ((s c set)) #"pr u1 (pr s c) e. si_N -> s = si_tFlush"
			(named (wits `((w1 ,(pS (num 1) (vars 2)))) (fst (inj V V TFLUSH (pS TELL Z) (snd (inj (num 1) (vars 2) (num 1) (pS TFLUSH (pS TELL Z))
				(tr2 'anr `(Lsyl (bi1i (!! mBeta x (Lsyl Teqeq1 (bi2i mSetEq)))) (Lsyl ylMem (iand anr anl)))))))))))
		(theorem F f2Same ((g x y set) (N T class) (hN #"xSet N") (hT #"xSet T")) #"skv_is g N (pr T x) /\ pr N (pr T y) e. g -> y = x"
			(named (wits `((w1 (xSetP hT ,V))) (snd (inj 'hT V 'hT V (tr2 'anr `(Lsyl skv_only (iand ,(fst 'anl) (sylc xElL ,(cong2 same '(opsSym anr)) ,(snd 'anl))))))))))

		# A flush of the octets `s` at `p`, answered to the block `B` with the body `J`
		(theorem F f2CallAt ((P1 class) (fits #"yl_fits P1 f2_prog f2_N si_N")) #"skv_is (yl_open (yl_or P1 f2_prog) si_N) u1 (pr si_tFlush (yl_out u1))"
			(named (let ((one-name (all-of '(b) '(La1i (ax_mp (ax_mp fits (bi1i (!! ylFitsAt b s c k))) anll)))) (back (λ (p) `(sylc xElL (Lsyl xEq1 ,(at 2 1)) ,p))))
				`(ax_mp tru (!! lkIsI w1 ,(num 1) ,(pS TFLUSH OUT1)
					,(wits `((b ,(num 1)) (c1 ,(pS TELL Z)))
						`(sylc xElL ,(cong2 (at 2 1) (cong2 same `(Lsyl xEq2 ,(at 2 1))))
							(Lsyl (ylOpenR ,TFLUSH) (sylc xElL ,(cong2 `(opsSym ,(at 2 1)) (cong2 same `(opsSym ,(at 2 2)))) (La1i siNI)))))
					,(wits `((b ,(num 1)))
						(el `(Lsyl (ylOpenE ,V) (sylc xElL (Lsyl xEq1 (opsSym anr)) (Lsyl anr anl))) (el-or
							(leaf (let ((here `(mpbird (Lsyl congr_yl_has (iand ,same ,(at 2 1))) (La1i (ax_mp siNI (yoHasI ,(pS TFLUSH TELL Z))))))) (split `(Lsyl ylHasOr (Lsyl (yoHasI ,V) anr))
								`(sylc absurd ,(fst one-name) (iand anr (orrd ,(under-k here 1))))
								`(sylc absurd ,(snd one-name) (iand anr ,(under-k here 1))))))
							(el-ex '(s c) (leaf `(mEqTrd ,(fst 'anr) ,(cong2 `(Lsyl f2SiTypes ,(back (snd 'anr))) `(Lsyl xEq2 ,(at 2 1))))))))))))))
		(theorem F f2Calls ((h m g p n s set)) #"(yb_at g u1 (yb_bv u40) p /\ yb_at g u2 (yb_bv u40) n) /\ si_buf m p n s -> pr si_c (pr (yl_at h m g) (fl_call s)) e. si_Q"
			(named (with-sets (map (λ (x) (list x `(La1i ,V))) '(h1 m1 g1 p1 n1 s1)) (λ (d lf rl eq)
				(lf '(wcel (pr si_c (pr (yl_at h1 m1 g1) (fl_call s1))) si_Q) `(Lsyl (!! siQI h1 m1 g1 p1 n1 s1) ,(rl '(and (and (yb_at g1 u1 bv p1) (yb_at g1 u2 bv n1)) (si_buf m1 p1 n1 s1)) (up d))))))))
		(theorem F f2SameBuf ((m g p n s p2 n2 s2 set))
			#"((skv_is g u1 (pr (yb_bv u40) p) /\ skv_is g u2 (pr (yb_bv u40) n)) /\ si_buf m p n s) /\ ((yb_at g u1 (yb_bv u40) p2 /\ yb_at g u2 (yb_bv u40) n2) /\ si_buf m p2 n2 s2) -> s2 = s"
			(let ((word (λ (side) `(Lsyl (f2Same ,(num (if (equal? side fst) 1 2)) ,BV64) (iand ,(side (fst 'anl)) ,(side (fst 'anr)))))))
				(to `(mEqTrd ,(snd (snd (snd 'anr))) (Lsyl congr_bytes_slice ,(iands same (word fst) (word snd)))) (snd (snd (snd 'anl))))))
		(define (until-at eq p) `(mpbird (Lsyl congr_en_until ,(iands same same same same eq)) ,p))
		(theorem F f2FT ((b p n x set)) #"yb_types (si_v b p n x) = si_tRet" `(ax_mp tru ,(from1 'skv_typesFrom (types-are (map is-value (list (cons BV64 V) (cons BV64 V) (cons BV64 V) (cons ANY V)))))))
		(define (fun-of n) `(ax_mp ,(foldr (λ (_ p) `(ax_mp ,p ac_funCons)) 'ac_funNil (iota 0 1 n)) ac_funFrom))
		(theorem F f2FF ((b p n x set)) #"yl_fun (si_v b p n x)" (fun-of 4))
		(theorem F f2CallIs ((c h m g e p n s set))
			#"((skv_is g u1 (pr (yb_bv u40) p) /\ skv_is g u2 (pr (yb_bv u40) n)) /\ si_buf m p n s) /\ pr c (pr (yl_at h m g) e) e. si_Q -> e = fl_call s"
			(named (uses '(p2 n2 s2) '(Lsyl (!! siQOut p2 n2 s2) anr) `(mEqTrd ,(snd (fst 'anr)) (Lsyl congr_fl_call (Lsyl f2SameBuf (iand ,(fst 'anl) ,(snd 'anr))))))))
		(theorem F f2AnsOut ((c h m g f k i n a set) (bound b p q x l set))
			#"pr c (pr (yl_at h m g) (pr f (pr k (yl_at i n a)))) e. si_R -> E. b E. p E. q E. x E. l (((f = fl_done b l /\ k = Tb1 u1) /\ ((i = h /\ n = m) /\ a = si_v b p q x)) /\ (yb_at g u4 yo_any x /\ (b = u1 /\ l = mz \/ b = mz)))"
			(named (wits `((w1 ,(pS V AT V V AT)))
				(el (out-of '(!! siRAt h1 m1 g1 b p q x l) '(iand anr anl)) (el-ex '(h1 m1 g1) (list 'Lcom12 (im-ex '(b p q x l)
					(let*
						((a (inj V (pS AT V V AT) (pS TELL Z) (pS AT (SDONE V V) (num 3) (vars 2) (svals V)) (tr2 (at 2 1) (fst 'anr)))) (b (inj AT (pS V V AT) AT (pS (SDONE V V) (num 3) (vars 2) (svals V)) (snd a)))
							(hmg (inj (vars 2) V (vars 2) V (fst b))) (hm (inj V V V V (fst hmg))) (d (inj V (pS V AT) (SDONE V V) (pS (num 3) (vars 2) (svals V)) (snd b))) (r (inj V AT (num 3) (pS (vars 2) (svals V)) (snd d)))
							(ina (inj (vars 2) V (vars 2) (svals V) (snd r))) (in (inj V V V V (fst ina))))
						`(iand (iand (iand ,(fst d) ,(fst r)) (iand (iand ,(to (fst in) (fst hm)) ,(to (snd in) (snd hm))) ,(snd ina)))
							(iand (sylc xElR (opsSym ,(snd hmg)) ,(fst (snd 'anr))) ,(fst (snd (snd 'anr)))))))))))))
		(theorem F f2Twice ((a u l d s f set))
			(str "pr (pr (pr a u) l) d e. " ROWS " /\\ (pr a (pr d (fl_call s)) e. f2_C /\\ pr a (pr (pr (fl_call s) d) f) e. f2_C) -> pr (pr (pr a u) (pr f (pr (fl_call s) l))) (pr f (pr (fl_call s) d)) e. " ROWS)
			(named (with-sets `((l1 (La1i ,(pS SCALL V))) (d1 (La1i ,(pS SCALL V)))) (λ (k lf rl eq)
				(lf '(wcel (pr (pr (pr a u) (pr f l1)) (pr f d1)) rows) `(Lsyl (yl_rowsMore ,V) (iand
					,(rl '(wcel (pr (pr (pr a u) l1) d1) rows) `(Lsyl (yl_rowsMore ,SCALL) (iand ,(fst (up k)) ,(fst (snd (up k))))))
					,(rl '(wcel (pr a (pr d1 f)) f2_C) (snd (snd (up k)))))))))))
		(theorem F f2Enter ((P N X Q1 R K Z V E J class) (h m i n a q l x set))
			#"(((i = h /\ n = m) /\ (a = E /\ q = J)) /\ x = pr (yo_state i n a q) l) /\ (pr V l e. K /\ en_run P N X Q1 R K Z V l h m E J) -> en_until (yl_step P N X Q1 R) K Z V x"
			(let ((is (fst 'anl)))
				`(Lsyl enRuns (iand (iand ,(fst 'anr) (mpbird (Lsyl congr_en_run ,(iands same same same same same same same same same (fst (fst is)) (snd (fst is)) (fst (snd is)) (snd (snd is)))) ,(snd 'anr))) ,(snd 'anl)))))
		(define ASKED "(((yb_types g = si_tFlush /\\ yl_fun g) /\\ ((skv_is g u1 (pr (yb_bv u40) p) /\\ skv_is g u2 (pr (yb_bv u40) n)) /\\ (skv_is g (Tb1 u1) (pr (yb_code si_tRet) B) /\\ skv_is g u4 (pr yo_any o)))) /\\ x = pr (yo_state h m g (yl_out u1)) l)")
		(theorem F f2Ask ((Q wff) (P1 B J class) (c h m b a u l d g x p n s o set) (bound f b1 l1 p1 n2 d2 l2 set) (hB #"xSet B") (hJ #"xSet J")
				(row #"Q -> pr (pr (pr a u) l) d e. yl_rowsAt f2_Q f2_R f2_C f2_B") (call #"Q -> pr a (pr d (fl_call s)) e. f2_C")
				(ans #"Q /\ yl_eventOf mz si_R f -> pr a (pr (pr (fl_call s) d) f) e. f2_C") (buf #"Q -> si_buf m p n s") (block #"Q -> skv_is (yl_open (yl_or P1 f2_prog) si_N) B (pr si_tRet J)")
				(go #"(Q /\ (f = fl_done b1 l1 /\ (b1 = u1 /\ l1 = mz \/ b1 = mz))) /\ ((l2 = pr f (pr (fl_call s) l) /\ d2 = pr f (pr (fl_call s) d)) /\ pr (pr (pr a u) l2) d2 e. yl_rowsAt f2_Q f2_R f2_C f2_B) -> en_run (yl_or P1 f2_prog) si_N mz si_Q si_R (yl_rows f2_Q f2_R f2_C f2_B) (yl_answers (yl_open (yl_or P1 f2_prog) si_N) f2_R (yl_rows f2_Q f2_R f2_C f2_B) c h m b (pr a u)) (pr a u) l2 h m (si_v b1 p1 n2 o) J"))
			(str "Q /\\ " ASKED " -> en_until " T " " K " (yl_answers " LO " f2_R " K " c h m b (pr a u)) (pr a u) x")
			(named (wits `((b0 ,(num 1)) (c0 ,(pS TELL Z)))
				(let*
					((q (λ (k p) (list 'Lsyl p (fst (up k))))) (known (λ (k) (fst (snd (up k))))) (regs (λ (k) (snd (known k)))) (reg4 (λ (k) (snd (regs k)))) (name (λ (d) `(opsSym ,(at d 1)))) (key (λ (d) `(opsSym ,(at d 2))))
						(types (λ (k) `(opsSym ,(fst (fst (known k))))))
						(called (λ (k) `(Lsyl (yl_rowsMore ,SCALL) (iand ,(q k 'row) ,(q k 'call)))))
						(called-as (λ (k q-row) `(Lsyl f2CallIs (iand (iand ,(fst (regs k)) ,(q k 'buf)) ,q-row)))))
					`(!! en_ask e d0 f k1 i1 n1 a1 j1 q1
						(sylc xElL ,(cong2 (name 2) (cong2 (types 2) (key 2))) (La1i siNI))
						,(to (snd `(Lsyl (siNOut (yoTypesSetC ,V)) ,(at 4 3))) (at 4 2))
						(La1i (ax_mp lkNoneS inot))
						,(put-as 'e SCALL `(sylc xElL ,(cong2 (key 3) '(Lsyl xEq2 (opsSym anr)))
							(Lsyl f2Calls (iand (iand (Lsyl skv_val ,(fst (fst (regs 3)))) (Lsyl skv_val ,(snd (fst (regs 3))))) ,(q 3 'buf)))))
						(iand (Lsyl (f2In ,(vars 2) ,V ,V) ,(q 2 'row)) (mEqTrd ,(snd (snd (up 2))) (Lsyl xEq1 ,(state-eq same same same `(Lsyl xEq2 ,(name 2))))))
						,(let ((e-is (called-as 3 'anr)))
							`(iand (inotda (sylc absurd (La1i (xPairNe ,TELL)) (mEqTrd (opsSym (Lsyl ,e-is anl)) anr)))
								(sylc xElL (Lsyl xEq2 (Lsyl xEq1 (opsSym ,e-is))) (Lsyl (f2In ,(vars 2) ,(pS SCALL V) ,(pS SCALL V)) ,(called 3)))))
						,(let ((is (λ (i) `(opsSym ,(at 7 i)))))
							(foldr (λ (x p) (put-as (car x) (cadr x) p))
								`(sylc xElL ,(cong2 (key 7) `(Lsyl xEq2 ,(cong2 (is 3) (cong2 (is 4) (cong2 (cong2 (is 5) (is 6)) (is 7))))))
									(Lsyl (siRI ,Z) (iand (Lsyl skv_val ,(snd (reg4 7))) (iand (orrd ,same) ,(q 7 'buf)))))
								`((f ,(SDONE Z V)) (k1 ,(num 3)) (i1 ,V) (n1 ,V) (a1 ,(svals Z)))))
						,(uses '(b1 p1 n2 x1 l1) `(Lsyl (!! f2AnsOut b1 p1 n2 x1 l1) anr)
							(let*
								((shape (fst 'anr)) (f-is (fst (fst shape))) (k-is (snd (fst shape))) (i-is (fst (fst (snd shape)))) (n-is (snd (fst (snd shape)))) (o-is `(Lsyl (f2Same ,(num 4) ,ANY) (iand ,(snd (reg4 5)) ,(fst (snd 'anr)))))
									(a-is `(mEqTrd ,(snd (snd shape)) (Lsyl congr_si_v ,(iands same same same o-is)))) (told `(Lsyl (ylEvR0 ,AT ,(pS V AT)) ,(at 5 4)))
									(e-is (called-as 4 (at 2 1)))
									(more `(Lsyl f2Twice (iand ,(q 5 'row) (iand ,(q 5 'call) (Lsyl ans (iand ,(q 5 'Lid) ,told)))))))
								`(iand (inotda (sylc absurd (La1i (xPairNe ,TELL)) (mEqTrd (opsSym (Lsyl ,f-is anl)) anr)))
									,(put-as 'j1 'hB (put-as 'q1 'hJ (wits `((l2 ,(pS V SCALL V)) (d2 ,(pS V SCALL V)) (x2 ,(pS (vars 4) V SCALL V)))
										(let*
											((l (λ (p) (list 'Lsyl p (up 5)))) (row2 `(sylc xElL ,(cong2 (cong2 same `(opsSym ,(at 10 8))) `(opsSym ,(at 10 9))) ,(l more))))
											`(iand
												(Lsyl maTo (iand (iand (iand (iand ,(l a-is) ,(l k-is)) (iand ,(at 10 6) ,(at 10 7))) (La1i f2FT)) (iand (La1i f2FF) (iand ,(fst (reg4 10)) ,(q 10 'block)))))
												,(until-at `(mEqTrd (Lsyl xEq2 (Lsyl xEq2 (Lsyl xEq1 ,(list 'Lsyl e-is (up 6))))) (opsSym anr))
													`(Lsyl f2Enter (iand
														(iand (iand (iand ,(l i-is) ,(l n-is)) (iand ,(l a-is) ,(at 10 7))) (mEqTrd ,(at 10 10) (Lsyl xEq2 (opsSym ,(at 10 8)))))
														(iand (Lsyl (f2In ,(vars 2) ,V ,V) ,row2)
															(Lsyl go (iand (iand ,(q 10 'Lid) ,(l `(iand ,f-is ,(snd (snd 'anr))))) (iand (iand ,(at 10 8) ,(at 10 9)) ,row2))))))))))))))))))))

		# The blocks, from the last one
		(define VALS4 (list (cons BV64 V) (cons BV64 V) (cons BV64 V) (cons ANY V)))
		(define after (enter (map is-value VALS4)))
		(theorem F f2At4 ((P1 class) (fits #"yl_fits P1 f2_prog f2_N si_N")) #"skv_is (yl_open (yl_or P1 f2_prog) si_N) u4 (pr si_tRet f2_last)" (block-at 4 SRET last))
		(theorem F f2At3 ((P1 class) (fits #"yl_fits P1 f2_prog f2_N si_N")) #"skv_is (yl_open (yl_or P1 f2_prog) si_N) (Tb1 u1) (pr si_tRet f2_second)" (block-at 3 SRET second))
		# the jump to `flush` with the block K for the answer. ASK is `f2Ask`
		(define (flush-call env xs k ask)
			(let* ((vals (map is-value (list (cons BV64 V) (cons BV64 V) (cons SCODE (num k)) (cons ANY V)))) (args (enter vals)))
				(ending (run-jump 1 env xs vals TFLUSH OUT1 '(La1i (f2CallAt fits))
					`(!! en_stops z7 ,OUT1 ,(with-sets `((g ,(snd (snd (fst 'Lid))))) (λ (d lf rl eq)
						(let ((arg (λ (i) (rl `(skv_is g ,i v) `(La1i (ax_mp tru ,(look args i)))))))
							`(Lsyl ,ask (iand ,(fst (fst (up d))) (iand
								(iand (iand ,(rl '(= (yb_types g) t) `(La1i (ax_mp tru ,(from1 'skv_typesFrom (types-are vals))))) ,(rl '(yl_fun g) `(La1i ,(fun-of 4))))
									(iand (iand ,(arg 1) ,(arg 2)) (iand ,(arg 3) ,(arg 4))))
								(mEqTrd ,(snd (up d)) (Lsyl xEq1 ,(eq '(yo_state h m g (yl_out one))))))))))))))))
		(define addr-op (λ (n s body at) `(Lsyl (skv_opAddr ,(num n) ,s ,(set-of-body body)) (iand ,stores (La1i ,at)))))
		(define call-row (λ (fx d e next) `(Lsyl (f2CIn ,d ,e) (iand ,(snd (fst fx)) ,next))))
		(define (tail k n) (if (= n 0) k (tail (cadddr k) (- n 1))))
		(theorem F f2EndAt ((S T D E class) (bound b l set)) #"f2_end S T D E <-> E. l (D = pr (fl_done mz l) (pr (fl_call S) mz) /\ E = f2_done mz) \/ E. b E. l (D = pr (fl_done b l) (pr (fl_call T) (f2_one S)) /\ E = f2_done b)" '(ibii Lid Lid))
		(theorem F f2NatC ((A B class)) #"A = B -> (pNat A <-> pNat B)" (proof (by congr)))
		(theorem F f2Second ((P1 class) (c h m b a w x s t u l d b1 l1 p n set) (fits #"yl_fits P1 f2_prog f2_N si_N"))
			(str "(f2Fx " LO " c h m b a w x s t /\\ (b1 = u1 /\\ l1 = mz \\/ b1 = mz)) /\\ (d = pr (fl_done b1 l1) (pr (fl_call s) mz) /\\ pr (pr (pr a u) l) d e. " ROWS ") -> "
				(run "en_run" "l" "(si_v b1 p n x)" "f2_second"))
			(let* ((fx (λ (k) (fst (fst (up k))))) (d-is (λ (k) (fst (snd (up k))))) (row (λ (k) (snd (snd (up k))))) (env5 (cons (set-is 5 (pS BV64 (num 1))) after))
					(start (λ (bit nat case arm go)
						(let ((env6 (cons (set-is 6 (pS BIT (num bit))) env5)))
							(go-let second BV64 (const-op stores 1)
								(go-let (cadddr second) BIT (test-op 'skv_opEq stores (look env5 1) (look env5 5) nat `(La1i ,(bkM-nat 1)) case) (branch 6 bit more again env6 (go env6)))))))
					(b-is (λ (k) (under-k (fst 'anr) k)))
					(one (λ (k) `(mEqTrd ,(d-is (+ k 1)) ,(cong2 `(Lsyl congr_fl_done (iand ,(b-is k) ,(under-k (snd 'anr) k))) same)))))
				(split (snd (fst 'Lid))
					(start 1 `(mpbird (Lsyl f2NatC ,(fst 'anr)) (La1i ,(bkM-nat 1))) `(orld (iand ,(fst 'anr) ,same)) more (λ (env6)
						(uses '(i k r o d1 p2 n2) (snd (snd (fx 1)))
							(let*
								((part (λ (n) (tail more n))) (put (λ (k set env) (cons (set-is k set) env))) (env7 (put 7 (pS BV64 Z) env6)) (env8 (put 8 (pS BV64 V) env7)) (env9 (put 9 (pS BV64 (num 8)) env8)) (env10 (put 10 (pS BV64 V) env9)) (env11 (put 11 (pS SCODE (num 4)) env10))
									(loads (fst (snd (snd 'anr)))) (x-is (λ (env) `(sylc skv_isEq (iand (iand ,same ,same) (Lsyl xEq2 ,(fst (fst 'anr)))) ,(look env 4))))
									(read (λ (env n at load) `(Lsyl (skv_opReadOctets ,(num 4) ,(num n) ,(num 8) ,(num 64) skv64) (iand ,stores (iand (iand (iand ,(x-is env) ,(snd (fst 'anr))) (iand ,(look env n) ,load)) (La1i (iani ,at ,V)))))))
									(at4 '(La1i (f2At4 fits))))
								(go-let (part 0) BV64 (const-op stores 0) (go-let (part 1) BV64 (read env7 7 Z (fst loads)) (go-let (part 2) BV64 (const-op stores 8)
									(go-let (part 3) BV64 (read env9 9 (num 8) (snd loads)) (go-let (part 4) SCODE (addr-op 4 SRET last '(f2At4 fits))
										(flush-call env11 '(8 10 11 4) 4
											`(!! f2Ask f b2 l2 p3 n3 d4 l4 ,(num 4) ,(set-of-body last) ,(row 2)
												,(call-row (fx 2) V SCALL `(orrd (orld (iand ,(one 1) ,same))))
												,(call-row (fx 3) (pS SCALL V) V `(orrd (orrd (iand ,(cong2 same (one 2)) anr))))
												,(snd (snd (snd 'anr))) ,at4
												(f2LastRun ,V ,(fx 4) (La1i (ax_mp tru ,(look after 1))) (La1i (ax_mp tru ,(look after 4)))
													,(split (snd (snd (fst 'Lid))) `(orld ,(fst 'anr)) '(orrd anr)) ,(snd 'anr)
													(orrd ,(put-as 'b3 V (put-as 'l3 V
														`(iand (mEqTrd ,(under-k (snd (fst 'anr)) 2) ,(cong2 `(mEqTrd ,(under-k (fst (snd 'anl)) 2) (Lsyl congr_fl_done (iand ,(sym (at 2 1)) ,(sym 'anr)))) (cong2 same (one 5))))
															(Lsyl congr_f2_done ,(sym (at 2 1)))))))))))))))))))
					(start 0 `(mpbird (Lsyl f2NatC anr) (La1i pZeroNat)) `(orrd (iand (inotda (sylc absurd (La1i ,(ne 0 1)) ,(tr2 (at 2 1) 'anr))) ,same)) again (λ (env6)
						(ending (run-jump 4 env6 '(1 2 3 4) (map is-value VALS4) SRET (set-of-body last) '(La1i (f2At4 fits))
							`(f2LastRun ,V ,(fx 1) ,(look after 1) ,(look after 4) (orrd anr) ,(row 1)
								(Lsyl (bi2i (!! f2EndAt b3 l3)) (orld ,(put-as 'l3 V `(iand (mEqTrd ,(d-is 2) ,(cong2 `(Lsyl congr_fl_done (iand ,(at 2 1) ,(sym 'anr))) same)) (Lsyl congr_f2_done ,(at 2 1))))))))))))))
		(theorem F f2First ((P1 class) (c h m b a w x s t p n u l d set) (fits #"yl_fits P1 f2_prog f2_N si_N"))
			(str "(f2Fx " LO " c h m b a w x s t /\\ ((skv_is b u1 (pr (yb_bv u40) p) /\\ skv_is b u2 (pr (yb_bv u40) n)) /\\ si_buf m p n s)) /\\ (d = mz /\\ pr (pr (pr a u) l) d e. " ROWS ") -> "
				(run "en_first" "l" "b" "f2_first"))
			(let* ((fx (λ (k) (fst (fst (up k))))) (words (fst (snd (fst 'Lid)))) (env (list (set-is 5 (pS SCODE (num 3))) (list 1 (fst words) #f) (list 2 (snd words) #f) (list 3 (fst (fst (snd (fx 0)))) #f))) (nil (λ (k) (fst (snd (up k))))))
				(cons 'en_letFirst (cdr (go-let first SCODE (addr-op 3 SRET second '(f2At3 fits))
					(flush-call env '(1 2 5 3) 3
						`(!! f2Ask f5 b5 l6 p5 n5 d5 l5 ,(num 3) ,(set-of-body second) ,(snd (snd (up 0)))
							,(call-row (fx 0) V SCALL `(orld (orld (iand ,(nil 0) ,same)))) ,(call-row (fx 1) (pS SCALL V) V `(orld (orrd (iand ,(cong2 same (nil 1)) anr))))
							,(snd (snd (fst (up 0)))) (La1i (f2At3 fits))
							(Lsyl (f2Second fits)
								(iand (iand ,(fx 2) ,(snd (snd 'anl))) (iand (mEqTrd ,(snd (fst 'anr)) ,(cong2 (fst (snd 'anl)) (cong2 same (nil 2)))) ,(snd 'anr)))))))))))

		# A call
		(define ANSWERS (str "(yl_answers " LO " f2_R " K " c h m g (pr e u))"))
		(define BOTH (str "((~ run_ub " T " s /\\ A. x A. y (x = pr s l /\\ iterEdge x y (run_step " T ") -> yl_until " T " " K " " ANSWERS " (pr e u) y)) /\\ en_ends " T " " ANSWERS " (pr s l))"))
		(define CALL0 (str "(((pr b (pr (yb_types g) c) e. f2_N /\\ (yl_fun g /\\ yo_enters f2_prog b g j)) /\\ (pr c (pr (yl_at h m g) e) e. f2_Q /\\ yl_ready " LO " f2_R c (pr h m) g)) /\\ pr u l e. " K ") /\\ s = yo_state h m g j"))
		(theorem F f2RowsOut ((u l set) (bound d set)) (str "pr u l e. " K " -> E. d pr (pr u l) d e. " ROWS)
			(named (wits `((w1 ,(vars 2))) (uses '(d1 y1) '(Lsyl (bi1i (!! rwPairAt d1 y1)) (Lsyl ylMem (iand anr anl)))
				(put-as 'd V `(Lsyl (!! ylMemR y1) (iand (mEqTrd ,(fst (at 3 2)) ,(cong2 (at 3 1) (sym 'anr))) ,(snd (at 3 2)))))))))
		(theorem F f2BodyIs ((b g j set)) #"yo_enters f2_prog b g j /\ (b = u2 /\ yb_types g = f2_t) -> j = f2_first"
			(named (wits `((w1 ,(pS `(yoTypesSetC ,V) V)))
				(snd (inj `(yoTypesSetC ,V) V TYPES (set-of-body first) (tr2 'anr `(Lsyl skv_only (iand ,(look PROG 2) (sylc xElL ,(cong2 (fst (snd (up 1))) '(opsSym anr)) ,(fst (up 1)))))))))))
		(theorem F f2Entry ((P1 class) (b c h m g j e u l s set) (bound x y set)
				(fits #"yl_fits P1 f2_prog f2_N si_N"))
			(str CALL0 " -> " BOTH)
			(named (uses '(p n o w s2 t) `(Lsyl (!! f2QOut p n o w s2 t) ,(fst (snd (fst (fst 'Lid))))) (uses '(d) `(Lsyl (!! f2RowsOut d) ,(snd (fst 'anl)))
				(wits `((d6 ,Z)) (let*
					((from (at 3 1)) (c0 (fst (up 3))) (q (fst (snd (fst c0)))) (fun (fst (snd (fst (fst c0))))) (names `(Lsyl (f2NOut (yoTypesSetC ,V)) ,(fst (fst (fst c0))))) (e-is (snd (fst from))) (regs (fst (snd from))) (buf (fst (snd (snd from)))) (frame (snd (snd (snd from))))
						(is (λ (k type p) `(Lsyl (acGives ,(num k) ,(pS type V)) (iand ,fun ,p))))
						(ok `(iand (mpbid (Lsyl congr_yl_eventOf ,(iands same same e-is)) (Lsyl (ylEvQ0 ,AT) ,q)) (iand (Lsyl siOctets ,buf) ,(uses '(i k r o1 d1 p2 n2) frame `(Lsyl siOctets ,(snd (snd (snd 'anr))))))))
						(fx `(iand (iand (iand ,(fst (fst from)) ,(snd (snd (fst c0)))) (iand ,e-is ,ok)) (iand (iand ,(is 3 ANY (fst (snd regs))) ,(is 4 FCODE (snd (snd regs)))) ,frame)))
						(row `(Lsyl (yl_rowsCall ,V) (iand ,(at 3 2) (Lsyl (ylEvQ0 ,AT) ,q)))))
					`(Lsyl (!! enFirst x y) (iand
						(mpbird (Lsyl acEnFirstC (Lsyl f2BodyIs (iand ,(snd (snd (fst (fst c0)))) ,(fst names))))
							(Lsyl (f2First fits)
								(iand (iand ,fx (iand (iand ,(is 1 BV64 (fst (fst regs))) ,(is 2 BV64 (snd (fst regs)))) ,buf)) (iand anr (sylc xElL ,(cong2 same '(opsSym anr)) ,row)))))
						(iand (Lsyl (f2In ,(vars 2) ,V ,Z) ,row) ,(snd (up 3)))))))))))
		(define VS '(b c h m g j e u l s))
		(define (entry x) `(!! f2Entry ,x y fits))
		(define FOR "(yl_lo P1 f2_prog si_N) (yl_loStep P1 f2_prog si_N mz si_Q si_R) f2_prog f2_N f2_Q f2_R (yl_rows f2_Q f2_R f2_C f2_B)")
		(theorem F f2Does ((P1 class) (fits #"yl_fits P1 f2_prog f2_N si_N")) (str "yl_does " FOR) (named (foldr (λ (v p) `(!! ax_gen ,v ,p)) (fst (entry 'x)) VS)))
		(theorem F f2Returns ((P1 H class) (fits #"yl_fits P1 f2_prog f2_N si_N")) (str "yl_returns " FOR " H")
			(named (foldr (λ (v p) `(!! ax_gen ,v ,p))
				`(Lsyl en_held (mpbird (Lsyl congr_en_ends ,(iands same same (snd 'anr))) (Lsyl ,(snd (entry 'x0)) (iand anl ,(fst 'anr)))))
				(append VS '(x)))))

		# Over `sink`, whose names stay hidden
		(define nil2 '(iani twOrNil twOrNil))
		(define nil4 (list 'iani nil2 nil2))
		(define lo-nil `(iani (ax_mp twOrNil twOpenC) (ax_mp ,nil4 twStepC)))
		(define up-fits `(ax_mp (f2UpFits (ax_mp names ,(fst (fst 'Lid)))) (bi1i ,NIL-FITS)))
		(define lo-fits `(f2LoFits (ax_mp names ,(fst (fst 'Lid)))))
		(theorem F f2Upper ((P1 class) (names #"yl_names P1 (yl_or f2_prog si_prog) f2_N mz f2_Q f2_R mz mz mz mz"))
			#"yl_linksRows (yl_or P1 (yl_private si_prog si_N)) f2_prog f2_N mz f2_Q f2_R f2_C f2_B (yl_or si_N mz) (yl_or mz mz) (yl_or si_Q mz) (yl_or si_R mz)"
			`(iani (ax_mp (iani (iani ,up-fits (ax_mp (iani (ax_mp names ,(snd (fst 'Lid))) f2Hidden) ylPlainOr)) (iani f2Contracts (iani f2Own si_own))) (bi2i (ax_mp ,nil4 twNamesC)))
				(iani (ax_mp f2OwnEvents (bi2i (ax_mp ,nil2 twEventsC))) (ax_mp (f2Does ,up-fits) (bi2i (ax_mp ,lo-nil ylDoesPT))))))
		(theorem F f2Lower ((P1 class) (names #"yl_names P1 (yl_or f2_prog si_prog) f2_N mz f2_Q f2_R mz mz mz mz"))
			#"yl_linksRows (yl_or P1 f2_prog) si_prog si_N mz si_Q si_R (fl_C u1) (fl_B u1) mz mz mz mz"
			(named `(si_links (iani (iani ,lo-fits (ax_mp (iani (ax_mp names ,(snd (fst 'Lid))) f2Plain) ylPlainOr)) (iani maApart (iani si_own maOwn0))) si_ownEvents)))
		(define rules `((ax_mp si_events flSplit) (ax_mp si_events (flRowsOf ,(num 1)))))
		(theorem F pub f2_links ((P1 class) (names #"yl_names P1 (yl_or f2_prog si_prog) f2_N mz f2_Q f2_R mz mz mz mz"))
			#"yl_linksRows P1 (yl_or f2_prog si_prog) f2_N mz f2_Q f2_R (yl_overRows f2_C si_Q si_R (fl_C u1) (fl_B u1)) (yl_viaRows f2_B f2_C si_Q si_R (fl_C u1) (fl_B u1)) mz mz mz mz"
			`(yl_linksRowsBelow (f2Upper names) (f2Lower names) f2Split f2Rows ,@rules))
		(theorem F pub f2_fixed () #"yl_fixed (yl_or (yl_overRows f2_C si_Q si_R (fl_C u1) (fl_B u1)) (yl_viaRows f2_B f2_C si_Q si_R (fl_C u1) (fl_B u1))) yl_alike mz"
			`(yl_fixedBelow f2Fixed f2RowsTurns ,(car rules) (ax_mp si_events flExact) ,(cadr rules) (fl_fixed ,(num 1))))
		(theorem F pub f2_rowsFor () #"yl_rowsFor f2_Q f2_R (yl_overRows f2_C si_Q si_R (fl_C u1) (fl_B u1)) (yl_viaRows f2_B f2_C si_Q si_R (fl_C u1) (fl_B u1))"
			'(!! yl_rowsForBelow f d e f2Rows (!! f2Apart f d e)))
		(theorem F pub f2_returns ((P1 H class) (names #"yl_names P1 (yl_or f2_prog si_prog) f2_N mz f2_Q f2_R mz mz mz mz") (early #"yl_early H"))
			#"yl_returns (yl_lo P1 (yl_or f2_prog si_prog) mz) (yl_loStep P1 (yl_or f2_prog si_prog) mz mz mz mz) (yl_or f2_prog si_prog) f2_N f2_Q f2_R (yl_rows f2_Q f2_R (yl_overRows f2_C si_Q si_R (fl_C u1) (fl_B u1)) (yl_viaRows f2_B f2_C si_Q si_R (fl_C u1) (fl_B u1))) H"
			`(yl_returnsRowsBelow (f2Upper names) (f2Lower names) f2Split f2Rows ,@rules (ax_mp (f2Returns ,up-fits) (bi2i (ax_mp ,lo-nil ebReturnsPT))) (si_returns ,lo-fits) (!! yl_baseRowsAll l0) (!! yl_baseBothAll l0) early))
))
