# The system calls as ops: what they ask for, and that there is an outcome
(define-library (frontend sx baseline proof sys)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt bkM-add)
		(frontend sx baseline proof tac)
		(only (backend object proof opinv) el-ex el-and el-or leaf inj)
		(prefix (only (backend amd64-bootstrap proof scmem) F) backend/amd64-bootstrap/proof/scmem:)
		(prefix (only (frontend sx baseline proof values) F) frontend/sx/baseline/proof/values:))
	(export F)
	(begin
		(define F (unit "frontend/sx/baseline/proof/sys"))
		(import-unit F frontend/sx/baseline/proof/values:F)
		(import-unit F backend/amd64-bootstrap/proof/scmem:F)
		(define V 'xSetS)
		(define BV64 `(xSetP ,(num 0) ,(num 64)))
		(define TRIPLE (pS V V V))
		# From an outcome of the call WANT: ARM in its case. The context has what is known, the length and the value, then the 2 other
		# operands but for mmap, and the case
		(define (sys-inv want want-set arm)
			(let ((case
						(λ (k k-set)
							(leaf
								(if (= k want) arm
									`(xTag ,(num want) ,(num k) ,(ne want k) ,same
										,(snd (inj (num 4) `(xSetP ,(num want) ,want-set) (num 4) `(xSetP ,(num k) ,k-set) (fst 'anr)))))))))
				(el-ex '(n1 c1 r1) (el-and (el-or
					(el-ex '(f1 a1 x1 p1) (el-and (el-or
						(el-or (case 0 TRIPLE) (case 1 TRIPLE))
						(el-or (case 5 TRIPLE) (el-ex '(k1 j1 y1) (el-and (case 4 (pS V V V V V))))))))
					(case 2 V))))))
		(define (rest want want-set) (snd (inj (num want) want-set (num want) want-set (snd (inj (num 4) `(xSetP ,(num want) ,want-set) (num 4) `(xSetP ,(num want) ,want-set) (fst 'anr))))))
		# the word at a name known to have the value AT, for the name that a proof P gives
		(define (word-of at p) (snd `(Lsyl (skvTyped ,BV64 ,V ,BV64 ,V) (iand ,at ,p))))

		(theorem F skvMmapE ((G M W M2 E class) (n c set) (bound r n1 c1 r1 f1 a1 x1 p1 set))
			#"linux_amd64_op (linux_amd64_mmap n) G M W M2 E -> skv_is G n (pr (yb_bv u40) c) -> E. r ((W = pr (yb_bv u40) r /\ linux_amd64_mmapRel M c r M2) /\ E = mz)"
			(sys-inv 2 V
				(put-as 'r V
					(renamed (list (cons 'n1 `(Lsyl (opsSym ,(rest 2 V)) anl)))
						(λ (lf rl eq)
							(renamed `((c1 . ,(word-of (up 3) (lf '(yb_at G n1 (yb_bv u40) c1) (fst (at 3 1))))) (r1 . (opsSym anr)))
								(λ (lf rl eq)
									`(iand (iand ,(lf '(= W (pr (yb_bv u40) r1)) (snd (at 3 1))) ,(lf '(linux_amd64_mmapRel M c1 r1 M2) (fst (snd (at 3 2)))))
										,(snd (snd (at 3 2)))))))))))
		(theorem F skvReadE ((G M W M2 E class) (f a n x p c set) (bound r n1 c1 r1 f1 a1 x1 p1 set))
			#"linux_amd64_op (linux_amd64_read f a n) G M W M2 E -> (skv_is G f (pr (yb_bv u40) x) /\ skv_is G a (pr (yb_bv u40) p)) /\ skv_is G n (pr (yb_bv u40) c) -> E. r (W = pr (yb_bv u40) r /\ linux_amd64_readRel M x p c r M2 E)"
			(sys-inv 0 TRIPLE
				(let* ((ops (inj V (pS V V) V (pS V V) (rest 0 TRIPLE))) (ops2 (inj V V V V (snd ops))) (name (λ (p) `(Lsyl (opsSym ,p) anl))))
					(put-as 'r V
						(renamed `((n1 . ,(name (snd ops2))) (f1 . ,(name (fst ops))) (a1 . ,(name (fst ops2))))
							(λ (lf rl eq)
								(renamed `((c1 . ,(word-of `(Lsyl anr ,(up 4)) (lf '(yb_at G n1 (yb_bv u40) c1) (fst (at 4 1)))))
										(x1 . ,(word-of (pth (up 4) 'anl 'anl) (lf '(yb_at G f1 (yb_bv u40) x1) (fst (at 4 2)))))
										(p1 . ,(word-of (pth (up 4) 'anl 'anr) (lf '(yb_at G a1 (yb_bv u40) p1) (snd (at 4 2))))) (r1 . (opsSym anr)))
									(λ (lf rl eq)
										`(iand ,(lf '(= W (pr (yb_bv u40) r1)) (snd (at 4 1))) ,(lf '(linux_amd64_readRel M x1 p1 c1 r1 M2 E) (snd (at 4 3))))))))))))

		# The outcomes of the calls, and that there is always 1: they may fail
		(define (sys-op at-n rel)
			(named
				(put-names '() (map (λ (x) (list x V)) '(n1 c1 r1)) (λ (lf eq)
					`(iand (iand ,(lf '(yb_at G n1 (yb_bv u40) c1) `(Lsyl skv_val ,at-n)) ,(eq #f '(pr (yb_bv u40) r1))) ,(rel lf eq))))))
		(theorem F skvMmapI ((G M N class) (n c r set)) #"skv_is G n (pr (yb_bv u40) c) /\ linux_amd64_mmapRel M c r N -> linux_amd64_op (linux_amd64_mmap n) G M (pr (yb_bv u40) r) N mz"
			(sys-op 'anl (λ (lf eq) `(orrd (iand ,(eq #f '(linux_amd64_mmap n1)) (iand ,(lf '(linux_amd64_mmapRel M c1 r1 N) 'anr) ,refl))))))
		(define top (- (expt 2 64) 1))
		(define (lit-nat k) `(La1i ,(bkM-nat k)))
		(theorem F skvErrEx ((bound r e set)) #"T. -> E. r linux_amd64_error r"
			(put-as 'r (num top)
				`(iand (mpbird (Lsyl bNatCong anr) ,(lit-nat top))
					,(put-as 'e (num 1)
						`(iand (iand (iand (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) ,(lit-nat 1))) (mpbird (Lsyl word_ltCongL anr) (La1i ,(bkM-lt 1 4096))))
								(mpbird (Lsyl ordLtCongR anr) (La1i ,(bkM-lt 0 1))))
							(mEqTrd (mEqTrd (Lsyl Taddeq1 anlr) (Lsyl Taddeq2 anr)) (La1i ,(bkM-add top 1))))))))
		(theorem F skvReadI ((G M N E class) (f a n x p c r set))
			#"((skv_is G f (pr (yb_bv u40) x) /\ skv_is G a (pr (yb_bv u40) p)) /\ skv_is G n (pr (yb_bv u40) c)) /\ linux_amd64_readRel M x p c r N E -> linux_amd64_op (linux_amd64_read f a n) G M (pr (yb_bv u40) r) N E"
			(let ((known (λ (p d) `(Lsyl skv_val (Lsyl ,p ,(up d))))))
				(sys-op (pth 'anl 'anr)
					(λ (lf eq)
						`(orld ,(put-names (map (λ (x) (cons x (eq x #f))) '(n1 c1 r1)) (map (λ (x) (list x V)) '(f1 a1 x1 p1))
							(λ (lf2 eq2)
								`(iand (iand ,(lf2 '(yb_at G f1 (yb_bv u40) x1) (known (pth 'anl 'anl 'anl) 3)) ,(lf2 '(yb_at G a1 (yb_bv u40) p1) (known (pth 'anl 'anl 'anr) 3)))
									(orld (orld (iand ,(eq2 #f '(linux_amd64_read f1 a1 n1)) ,(lf2 '(linux_amd64_readRel M x1 p1 c1 r1 N E) `(Lsyl anr ,(up 3))))))))))))))
		# A read may fail and leave the buffer as it was
		(theorem F skvReadEx ((m x p c set) (bound r q e w d i b set))
			#"mem_raw_writable m p c /\ pNat p -> E. r E. q E. e linux_amd64_readRel m x p c r q e"
			(let ((finite `(!! iald i @ !! iald b @ exp @ Lsyl anl @ Lsyl (bi1i seq_octetsAt) @ Lsyl anr @ sylc seq_bound (Lsyl (bi1i seq_bytes) ,(fst 'anl)) anr)))
				`(!! opsUse w (Lsyl abp_scSliceSet anl) @ !! opsUse d (La1i ,(num 0))
					,(map-ex '(r) '(La1i (ax_mp tru (!! skvErrEx r e)))
						(map-ex '(q) `(Lsyl (Lmpd ,finite (Lsyl (abp_writeSet ,V) anr)) ,(up 3))
							(put-as 'e (pS (num 0) V V V V)
								(renamed `((w . ,(at 5 1)))
									(λ (lf rl eq)
										`(iand ,(fst (up 5)) ,(ex '(w d)
											`(iand (iand ,(rl '(bytes_seq w c) (fst (up 5))) ,(rl '(= q (seq_write m p w c)) (at 5 4)))
												(iand ,(at 5 5) (orrd (iand ,(at 5 3) ,(at 5 2)))))))))))))))

		# The ops at classes: an outcome, and what each outcome is. SPECS are sets for the names h, m and those of the op TERM
		(define store-specs `((h ,(pth 'anl 'anl)) (m ,(pth 'anl 'anr))))
		(define (name-of . path) `(Lsyl skv_name ,(apply pth (cons 'Lid path))))
		(define (nat-of . path) `(Lsyl abpD_natSet ,(apply pth (cons 'Lid path))))
		(define VALUE `(xSetP ,BV64 ,V))
		(define (outcome-is specs more term v i q e does)
			(renamed (append (sets-given specs more) `((v . ,v) (i . ,i) (q . ,q) (e . ,e)))
				(λ (lf rl eq) (lf `(yo_op P ,term h m G v i q e) `(Lsyl obp_opSys ,does)))))
		(theorem F skvMmapErr ((M C R class)) #"linux_amd64_error R -> linux_amd64_mmapRel M C R M" (named `(orld (iand Lid ,refl))))
		(define mmap-names `((n ,(name-of 'anr 'anl)) (c ,(nat-of 'anr 'anr))))
		(theorem F skvMmapSome ((P H M G N C class) (bound v i q e r set))
			#"(xSet H /\ xSet M) /\ (skv_is G N (pr (yb_bv u40) C) /\ pNat C) -> E. v E. i E. q E. e yo_op P (linux_amd64_mmap N) H M G v i q e"
			(let ((specs (append store-specs mmap-names)))
				(with-sets specs
					(λ (d lf rl eq)
						(uses '(r) '(La1i (ax_mp tru (!! skvErrEx r e)))
							(put-as 'v VALUE (put-as 'i V (put-as 'q V (put-as 'e (num 0)
								(outcome-is specs 5 '(linux_amd64_mmap n) `(opsSym ,(at 5 2)) `(opsSym ,(at 5 3)) `(opsSym ,(at 5 4)) `(opsSym ,(at 5 5))
									`(Lsyl skvMmapI
										(iand ,(renamed (sets-given specs 5) (λ (lf rl eq) (rl '(skv_is G n (pr (yb_bv u40) c)) (pth (up (+ d 5)) 'anr 'anl))))
											(Lsyl skvMmapErr ,(at 5 1))))))))))))))
		(theorem F skvOpSysE ((P H M G V H2 M2 E X class)) #"yo_op P (pr u4 X) H M G V H2 M2 E -> linux_amd64_op (pr u4 X) G M V M2 E /\ H2 = H"
			'(ax_mp mEqId obp_opSysE))
		(theorem F skvMmapOnly ((P H M G N C class) (bound v i q e r r1 n1 c1 f1 a1 x1 p1 set))
			#"((xSet H /\ xSet M) /\ (skv_is G N (pr (yb_bv u40) C) /\ pNat C)) /\ yo_op P (linux_amd64_mmap N) H M G v i q e -> E. r ((v = pr (yb_bv u40) r /\ i = H) /\ (linux_amd64_mmapRel M C r q /\ e = mz))"
			(let ((specs `((n ,(name-of 'anl 'anr 'anl)) (c ,(nat-of 'anl 'anr 'anr)))))
				(with-sets specs
					(λ (d lf rl eq)
						(note `(Lsyl skvOpSysE ,(rl '(yo_op P (linux_amd64_mmap n) H M G v i q e) (snd (up d))))
							(map-ex '(r) `(sylc (!! skvMmapE r n1 c1 r1 f1 a1 x1 p1) ,(fst 'anr)
									,(renamed (sets-given specs 1) (λ (lf rl eq) (rl '(skv_is G n (pr (yb_bv u40) c)) (pth (up (+ d 1)) 'anl 'anr 'anl)))))
								(renamed (sets-given specs 2)
									(λ (lf rl eq)
										`(iand (iand ,(fst (fst 'anr)) ,(snd (at 2 1))) (iand ,(lf '(linux_amd64_mmapRel M c r q) (snd (fst 'anr))) ,(snd 'anr)))))))))))
		(theorem F pub skr_letMmap ((Q wff) (I T P R H M G B X N C J class) (bound r m v i e d set) (hX #"xSet X") (hN #"xSet N") (hJ #"xSet J")
				(at #"Q -> skv_is G N (pr (yb_bv u40) C) /\ pNat C")
				(go #"Q /\ linux_amd64_mmapRel M C r m -> skr_run I T P R H m (yb_set G X (pr (yb_bv u40) r)) J B"))
			#"Q -> skr_run I T P R H M G (yb_let X (linux_amd64_mmap N) J) B"
			(let ((known `(iand anr (Lsyl at anl))))
				`(skr_sets (!! skr_letAny v i m e d hX (xSetP ,(num 4) (xSetP ,(num 2) hN)) hJ
					(Lsyl (!! skvMmapSome v i m e r) ,known)
					,(uses '(r) `(Lsyl (!! skvMmapOnly v i m e r r1 n1 c1 f1 a1 x1 p1) (iand (Lsyl ,known anl) anr))
						(renamed `((v . ,(fst (fst 'anr))) (i . ,(snd (fst 'anr))))
							(λ (lf rl eq)
								`(iand ,(rl '(not (= v mz)) `(La1i (xPairNe ,BV64)))
									(orld (iand ,(snd (snd 'anr))
										,(rl '(skr_run I T P R i m (yb_set G X v) J B) `(Lsyl go (iand ,(fst (up 2)) ,(fst (snd 'anr)))))))))))))))

		(define read-names
			`((f ,(name-of 'anr 'anl 'anl 'anl)) (a ,(name-of 'anr 'anl 'anl 'anr)) (n ,(name-of 'anr 'anl 'anr)) (x ,(nat-of 'anr 'anr 'anl 'anl))
				(p ,(nat-of 'anr 'anr 'anl 'anr)) (c ,(nat-of 'anr 'anr 'anr 'anl))))
		(define read-at '(and (and (skv_is G f (pr (yb_bv u40) x)) (skv_is G a (pr (yb_bv u40) p))) (skv_is G n (pr (yb_bv u40) c))))
		(theorem F skvReadSome ((P H M G F A N Y U C class) (bound v i q e r q1 e1 w d j b set))
			#"(xSet H /\ xSet M) /\ (((skv_is G F (pr (yb_bv u40) Y) /\ skv_is G A (pr (yb_bv u40) U)) /\ skv_is G N (pr (yb_bv u40) C)) /\ ((pNat Y /\ pNat U) /\ (pNat C /\ mem_raw_writable M U C))) -> E. v E. i E. q E. e yo_op P (linux_amd64_read F A N) H M G v i q e"
			(let ((specs (append store-specs read-names)))
				(with-sets specs
					(λ (d lf rl eq)
						(uses '(r q1 e1) `(Lsyl (!! skvReadEx r q1 e1 w d j b)
								(iand ,(rl '(mem_raw_writable m p c) (pth (up d) 'anr 'anr 'anr 'anr)) ,(rl '(pNat p) (pth (up d) 'anr 'anr 'anl 'anr))))
							(put-as 'v VALUE (put-as 'i V (put-as 'q V (put-as 'e V
								(outcome-is specs 5 '(linux_amd64_read f a n) `(opsSym ,(at 5 2)) `(opsSym ,(at 5 3)) `(opsSym ,(at 5 4)) `(opsSym ,(at 5 5))
									`(Lsyl skvReadI
										(iand ,(renamed (sets-given specs 5) (λ (lf rl eq) (rl read-at (pth (up (+ d 5)) 'anr 'anl)))) ,(at 5 1)))))))))))))
		(theorem F skvReadOnly ((P H M G F A N Y U C class) (bound v i q e r r1 n1 c1 f1 a1 x1 p1 set))
			#"((xSet H /\ xSet M) /\ (((skv_is G F (pr (yb_bv u40) Y) /\ skv_is G A (pr (yb_bv u40) U)) /\ skv_is G N (pr (yb_bv u40) C)) /\ ((pNat Y /\ pNat U) /\ (pNat C /\ mem_raw_writable M U C)))) /\ yo_op P (linux_amd64_read F A N) H M G v i q e -> E. r ((v = pr (yb_bv u40) r /\ i = H) /\ linux_amd64_readRel M Y U C r q e)"
			(let ((specs (map (λ (s) (list (car s) `(Lsyl ,(cadr s) anl))) read-names)))
				(with-sets specs
					(λ (d lf rl eq)
						(note `(Lsyl skvOpSysE ,(rl '(yo_op P (linux_amd64_read f a n) H M G v i q e) (snd (up d))))
							(map-ex '(r) `(sylc (!! skvReadE r n1 c1 r1 f1 a1 x1 p1) ,(fst 'anr)
									,(renamed (sets-given specs 1) (λ (lf rl eq) (rl read-at (pth (up (+ d 1)) 'anl 'anr 'anl)))))
								(renamed (sets-given specs 2)
									(λ (lf rl eq) `(iand (iand ,(fst 'anr) ,(snd (at 2 1))) ,(lf '(linux_amd64_readRel M x p c r q e) (snd 'anr)))))))))))
		(theorem F pub skr_letRead ((Q wff) (I T P R H M G B X F A N Y U C J class) (bound r m v i e d set) (hX #"xSet X") (hF #"xSet F")
				(hA #"xSet A") (hN #"xSet N") (hJ #"xSet J")
				(at #"Q -> (skv_is G F (pr (yb_bv u40) Y) /\ skv_is G A (pr (yb_bv u40) U)) /\ skv_is G N (pr (yb_bv u40) C)")
				(buf #"Q -> (pNat Y /\ pNat U) /\ (pNat C /\ mem_raw_writable M U C)")
				(go #"Q /\ linux_amd64_readRel M Y U C r m e -> E. d (pr B (pr e d) e. T /\ skr_run I T P R H m (yb_set G X (pr (yb_bv u40) r)) J d)"))
			#"Q -> skr_run I T P R H M G (yb_let X (linux_amd64_read F A N) J) B"
			(let ((known `(iand anr (iand (Lsyl at anl) (Lsyl buf anl)))))
				`(skr_sets (!! skr_letAny v i m e d hX (xSetP ,(num 4) (xSetP ,(num 0) (xSetP hF (xSetP hA hN)))) hJ
					(Lsyl (!! skvReadSome v i m e r q1 e1 w1 d1 j1 b1) ,known)
					,(uses '(r) `(Lsyl (!! skvReadOnly v i m e r r1 n1 c1 f1 a1 x1 p1) (iand (Lsyl ,known anl) anr))
						(renamed `((v . ,(fst (fst 'anr))) (i . ,(snd (fst 'anr))))
							(λ (lf rl eq)
								`(iand ,(rl '(not (= v mz)) `(La1i (xPairNe ,BV64)))
									(orrd ,(map-ex '(d) `(Lsyl go (iand ,(fst (up 2)) ,(snd 'anr)))
										(renamed `((v . ,(fst (fst (at 2 1)))) (i . ,(snd (fst (at 2 1)))))
											(λ (lf rl eq) `(iand ,(fst 'anr) ,(rl '(skr_run I T P R i m (yb_set G X v) J d) (snd 'anr)))))))))))))))

		# A write: the memory stays
		(theorem F skvWriteE ((G M W M2 E class) (f a n x p c set) (bound r n1 c1 r1 f1 a1 x1 p1 set))
			#"linux_amd64_op (linux_amd64_write f a n) G M W M2 E -> (skv_is G f (pr (yb_bv u40) x) /\ skv_is G a (pr (yb_bv u40) p)) /\ skv_is G n (pr (yb_bv u40) c) -> E. r (W = pr (yb_bv u40) r /\ (linux_amd64_writeRel M x p c r E /\ M2 = M))"
			(sys-inv 1 TRIPLE
				(let* ((ops (inj V (pS V V) V (pS V V) (rest 1 TRIPLE))) (ops2 (inj V V V V (snd ops))) (name (λ (p) `(Lsyl (opsSym ,p) anl))))
					(put-as 'r V
						(renamed `((n1 . ,(name (snd ops2))) (f1 . ,(name (fst ops))) (a1 . ,(name (fst ops2))))
							(λ (lf rl eq)
								(renamed `((c1 . ,(word-of `(Lsyl anr ,(up 4)) (lf '(yb_at G n1 (yb_bv u40) c1) (fst (at 4 1)))))
										(x1 . ,(word-of (pth (up 4) 'anl 'anl) (lf '(yb_at G f1 (yb_bv u40) x1) (fst (at 4 2)))))
										(p1 . ,(word-of (pth (up 4) 'anl 'anr) (lf '(yb_at G a1 (yb_bv u40) p1) (snd (at 4 2))))) (r1 . (opsSym anr)))
									(λ (lf rl eq)
										`(iand ,(lf '(= W (pr (yb_bv u40) r1)) (snd (at 4 1)))
											(iand ,(lf '(linux_amd64_writeRel M x1 p1 c1 r1 E) (fst (snd (at 4 3)))) ,(snd (snd (at 4 3)))))))))))))
		(theorem F skvWriteI ((G M E class) (f a n x p c r set))
			#"((skv_is G f (pr (yb_bv u40) x) /\ skv_is G a (pr (yb_bv u40) p)) /\ skv_is G n (pr (yb_bv u40) c)) /\ linux_amd64_writeRel M x p c r E -> linux_amd64_op (linux_amd64_write f a n) G M (pr (yb_bv u40) r) M E"
			(let ((known (λ (p d) `(Lsyl skv_val (Lsyl ,p ,(up d))))))
				(sys-op (pth 'anl 'anr)
					(λ (lf eq)
						`(orld ,(put-names (map (λ (x) (cons x (eq x #f))) '(n1 c1 r1)) (map (λ (x) (list x V)) '(f1 a1 x1 p1))
							(λ (lf2 eq2)
								`(iand (iand ,(lf2 '(yb_at G f1 (yb_bv u40) x1) (known (pth 'anl 'anl 'anl) 3)) ,(lf2 '(yb_at G a1 (yb_bv u40) p1) (known (pth 'anl 'anl 'anr) 3)))
									(orld (orrd (iand ,(eq2 #f '(linux_amd64_write f1 a1 n1)) (iand ,(lf2 '(linux_amd64_writeRel M x1 p1 c1 r1 E) `(Lsyl anr ,(up 3))) ,refl))))))))))))
		(theorem F skvWriteEx ((m x p c set) (bound r e w set)) #"mem_raw_readable m p c -> E. r E. e linux_amd64_writeRel m x p c r e"
			`(!! opsUse w (Lsyl abp_scSliceSet Lid)
				,(map-ex '(r) '(La1i (ax_mp tru (!! skvErrEx r e)))
					(put-as 'e (pS (num 1) V V V)
						`(iand ,(up 3) (iand (mEqTrd anr (Lsyl xEq2 (Lsyl xEq2 ,(cong2 (at 3 1) refl)))) (orrd ,(at 3 2))))))))
		(define write-known "(xSet H /\\ xSet M) /\\ (((skv_is G F (pr (yb_bv u40) Y) /\\ skv_is G A (pr (yb_bv u40) U)) /\\ skv_is G N (pr (yb_bv u40) C)) /\\ ((pNat Y /\\ pNat U) /\\ (pNat C /\\ mem_raw_readable M U C)))")
		(theorem F skvWriteSome ((P H M G F A N Y U C class) (bound v i q e r e1 w e2 set))
			(string-append write-known " -> E. v E. i E. q E. e yo_op P (linux_amd64_write F A N) H M G v i q e")
			(let ((specs (append store-specs read-names)))
				(with-sets specs
					(λ (d lf rl eq)
						(uses '(r e1) `(Lsyl (!! skvWriteEx r e1 w) ,(rl '(mem_raw_readable m p c) (pth (up d) 'anr 'anr 'anr 'anr)))
							(put-as 'v VALUE (put-as 'i V (put-as 'q V (put-as 'e V
								(outcome-is specs 5 '(linux_amd64_write f a n) `(opsSym ,(at 5 2)) `(opsSym ,(at 5 3)) `(opsSym ,(at 5 4)) `(opsSym ,(at 5 5))
									`(Lsyl skvWriteI
										(iand ,(renamed (sets-given specs 5) (λ (lf rl eq) (rl read-at (pth (up (+ d 5)) 'anr 'anl)))) ,(at 5 1)))))))))))))
		(theorem F skvWriteOnly ((P H M G F A N Y U C class) (bound v i q e r r1 n1 c1 f1 a1 x1 p1 set))
			(string-append "(" write-known ") /\\ yo_op P (linux_amd64_write F A N) H M G v i q e -> E. r ((v = pr (yb_bv u40) r /\\ i = H) /\\ (linux_amd64_writeRel M Y U C r e /\\ q = M))")
			(let ((specs (map (λ (s) (list (car s) `(Lsyl ,(cadr s) anl))) read-names)))
				(with-sets specs
					(λ (d lf rl eq)
						(note `(Lsyl skvOpSysE ,(rl '(yo_op P (linux_amd64_write f a n) H M G v i q e) (snd (up d))))
							(map-ex '(r) `(sylc (!! skvWriteE r n1 c1 r1 f1 a1 x1 p1) ,(fst 'anr)
									,(renamed (sets-given specs 1) (λ (lf rl eq) (rl read-at (pth (up (+ d 1)) 'anl 'anr 'anl)))))
								(renamed (sets-given specs 2)
									(λ (lf rl eq) `(iand (iand ,(fst 'anr) ,(snd (at 2 1))) (iand ,(lf '(linux_amd64_writeRel M x p c r e) (fst (snd 'anr))) ,(snd (snd 'anr))))))))))))
		(theorem F pub skr_letWrite ((Q wff) (I T P R H M G B X F A N Y U C J class) (bound r m v i e d set) (hX #"xSet X") (hF #"xSet F")
				(hA #"xSet A") (hN #"xSet N") (hJ #"xSet J")
				(at #"Q -> (skv_is G F (pr (yb_bv u40) Y) /\ skv_is G A (pr (yb_bv u40) U)) /\ skv_is G N (pr (yb_bv u40) C)")
				(buf #"Q -> (pNat Y /\ pNat U) /\ (pNat C /\ mem_raw_readable M U C)")
				(go #"Q /\ linux_amd64_writeRel M Y U C r e -> E. d (pr B (pr e d) e. T /\ skr_run I T P R H M (yb_set G X (pr (yb_bv u40) r)) J d)"))
			#"Q -> skr_run I T P R H M G (yb_let X (linux_amd64_write F A N) J) B"
			(let ((known `(iand anr (iand (Lsyl at anl) (Lsyl buf anl)))))
				`(skr_sets (!! skr_letAny v i m e d hX (xSetP ,(num 4) (xSetP ,(num 1) (xSetP hF (xSetP hA hN)))) hJ
					(Lsyl (!! skvWriteSome v i m e r q1 e1 w1) ,known)
					,(uses '(r) `(Lsyl (!! skvWriteOnly v i m e r r1 n1 c1 f1 a1 x1 p1) (iand (Lsyl ,known anl) anr))
						(renamed `((v . ,(fst (fst 'anr))) (i . ,(snd (fst 'anr))))
							(λ (lf rl eq)
								`(iand ,(rl '(not (= v mz)) `(La1i (xPairNe ,BV64)))
									(orrd ,(map-ex '(d) `(Lsyl go (iand ,(fst (up 2)) ,(fst (snd 'anr))))
										(renamed `((v . ,(fst (fst (at 2 1)))) (i . ,(snd (fst (at 2 1)))) (m . ,(snd (snd (at 2 1)))))
											(λ (lf rl eq) `(iand ,(fst 'anr) ,(rl '(skr_run I T P R i m (yb_set G X v) J d) (snd 'anr)))))))))))))))
))
