# What the ops on memory and the system calls ask for, in the output and in the program
(define-library (backend object proof memops)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(prefix (only (backend object proof syscalls) F) backend/object/proof/syscalls:))
	(export F)
	(begin
		(define F (unit "backend/object/proof/memops"))
		(import-unit F backend/object/proof/syscalls:F)

		# --Operands, of a word type whose size is only known to be a number
		(theorem F obl_storeAt ((N M H L A P Q class) (bound w k set))
			#"obl_store N M H L A P Q -> E. w E. k ((obl_split N M w /\ obl_under w) /\ (obl_heap w L A H P k /\ (pAdd P k = Q /\ ~ paLT u800000000000 Q)))"
			(named 'Lid))
		(define (at-size eq) (congr 'congr_yb_at same same `(sylc xPairEq ,same ,eq) same))
		(define (size-is d) (pth (up d) 'anr 'anr))
		(theorem F obl_operand ((L A G P Q N X Y class) (t set) (bound n3 set) (hX #"xSet X") (hY #"xSet Y"))
			#"pNat N -> obl_env L A G t P Q -> yb_at G Y (yb_bv N) X -> yb_at t (ms (ms Y)) (yb_bv N) X"
			`(!! opsUseNat n3 Lid (exp (exp (mpbid ,(at-size (size-is 2)) ,(mps `(obl_wordUp ,V hX hY) 'anlr `(mpbird ,(at-size (size-is 2)) anr)))))))
		(theorem F obl_oneAt ((G I T X Y class) (hI #"xSet I") (hT #"xSet T") (hX #"xSet X") (hY #"xSet Y"))
			#"abp_ybMap G -> yb_at G I T X -> yb_at G I T Y -> X = Y"
			`(exp (exp ,(snd `(xInjD hT hX hT hY ,(mps
				(of-names '((i1 hI) (v1 (xSetP hT hX)) (u1 (xSetP hT hY))) '(imp MAP (imp (wcel (pr i1 v1) G) (imp (wcel (pr i1 u1) G) (= v1 u1)))) '(!! obl_mapAt i1 v1 u1))
				'anll 'anlr 'anr))))))
		(theorem F obl_oneWord ((L A G P Q N I X Y class) (t set) (bound n3 set) (hI #"xSet I") (hX #"xSet X") (hY #"xSet Y"))
			#"pNat N -> obl_env L A G t P Q -> yb_at t I (yb_bv N) X -> yb_at t I (yb_bv N) Y -> X = Y"
			(named `(!! opsUseNat n3 Lid (exp (exp (exp ,(mps `(obl_oneAt hI ,(pS (num 0) V) hX hY) (pth (up 2) 'anr 'anl 'anl 'anl)
				`(mpbird ,(at-size (size-is 3)) anlr) `(mpbird ,(at-size (size-is 3)) anr))))))))
		(theorem F obl_fitsAll ((G class) (bound y v n x set)) #"obl_fitsEnv G -> pr y v e. G -> v = pr (yb_bv n) x -> yb_bits n x"
			(named '(exp (Lsyl (Lsyl (!! eal x) (!! eal n)) (Lmpd anr (Lsyl (Lsyl (!! eal v) (!! eal y)) anl))))))
		(theorem F obl_fitsAt ((G A X class) (hA #"xSet A") (hX #"xSet X")) #"obl_fitsEnv G -> yb_at G A (yb_bv u40) X -> yb_bits u40 X"
			`(exp ,(mps (of-names `((y1 hA) (v1 (xSetP ,(pS (num 0) (num 64)) hX)) (n1 ,(num 64)) (x1 hX))
				'(imp (obl_fitsEnv G) (imp (wcel (pr y1 v1) G) (imp (= v1 (pr (yb_bv n1) x1)) (yb_bits n1 x1)))) '(!! obl_fitsAll y1 v1 n1 x1)) 'anl 'anr same)))
		(theorem F obl_storeSet ((M A K X M2 class) (hM #"xSet M")) #"pNat A -> mem_raw_storeRel M A K X M2 -> xSet M2"
			(named '(exp (sylc obl_isSet (Lsyl anr anrr) (sylc (!! abp_writeSet j b hM) anl (La1i (!! abp_leFin j b)))))))
		(theorem F obl_callI ((G wff) (P D Q L F O class) (t m g h n v p q set) (bound w u n3 n4 e set)
				(h1 #"G -> E. w E. n3 E. e yb_op P D F t m (pr (yb_bv u40) w) n3 e")
				(h2 #"G -> yb_op P D F t m u n3 e -> E. w E. n4 ((u = pr (yb_bv u40) w /\ yb_bits u40 w) /\ (yo_op Q O h n g (pr (yb_bv u40) w) h n4 e /\ obl_store n3 n4 h L v p q))"))
			#"G -> obl_callDoes P D Q L F O t m g h n v p q"
			(named '(iand h1 (!! iald u (!! iald n3 (!! iald e h2))))))
		(theorem F obl_doI ((G wff) (P D Q L F O class) (t m g h n v p q set) (bound u n3 n4 e set)
				(h1 #"G -> E. n3 yb_op P D F t m mz n3 mz")
				(h2 #"G -> yb_op P D F t m u n3 e -> E. n4 (e = mz /\ (yo_op Q O h n g mz h n4 mz /\ obl_store n3 n4 h L v p q))"))
			#"G -> obl_doDoes P D Q L F O t m g h n v p q"
			(named '(iand h1 (!! iald u (!! iald n3 (!! iald e h2))))))

		# --What the ops ask for, with names that are any sets, in the output and in the program
		(define xan '((f1 hX) (a1 hA) (n1 hN)))
		(define call-at '(and (and (yb_at G f1 T x) (yb_at G a1 T p)) (yb_at G n1 T c)))
		(define (exs names t) (foldr (λ (x t) `(ex ,x ,t)) t names))
		(theorem F obl_readOf ((P D G M V M2 E X A N class) (bound x p c r set) (hX #"xSet X") (hA #"xSet A") (hN #"xSet N"))
			#"yb_op P D (linux_amd64_read X A N) G M V M2 E -> E. x E. p E. c E. r ((((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ linux_amd64_readRel M x p c r M2 E) /\ V = pr (yb_bv u40) r)"
			(of-names xan `(imp (yb_op P D (linux_amd64_read f1 a1 n1) G M V M2 E) ,(exs '(x p c r) `(and (and ,call-at REL) VALUE))) '(!! abp_opReadE x p c r)))
		(theorem F obl_writeOf ((P D G M V M2 E X A N class) (bound x p c r set) (hX #"xSet X") (hA #"xSet A") (hN #"xSet N"))
			#"yb_op P D (linux_amd64_write X A N) G M V M2 E -> M2 = M /\ E. x E. p E. c E. r ((((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ linux_amd64_writeRel M x p c r E) /\ V = pr (yb_bv u40) r)"
			(of-names xan `(imp (yb_op P D (linux_amd64_write f1 a1 n1) G M V M2 E) (and SAME ,(exs '(x p c r) `(and (and ,call-at REL) VALUE)))) '(!! abp_opWriteE x p c r)))
		(theorem F obl_listOf ((P D G M V M2 E X A N class) (bound x p c r set) (hX #"xSet X") (hA #"xSet A") (hN #"xSet N"))
			#"yb_op P D (linux_amd64_list X A N) G M V M2 E -> E. x E. p E. c E. r ((((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ linux_amd64_listRel M x p c r M2 E) /\ V = pr (yb_bv u40) r)"
			(of-names xan `(imp (yb_op P D (linux_amd64_list f1 a1 n1) G M V M2 E) ,(exs '(x p c r) `(and (and ,call-at REL) VALUE))) '(!! abp_opListE x p c r)))
		(define kxanj `((k1 hK) ,@xan (j1 hJ)))
		(define ask-at `(and ,call-at (yb_at G j1 T y)))
		(theorem F obl_askOf ((P D G M V M2 E K X A N J class) (bound x p c y r set) (hK #"xSet K") (hX #"xSet X") (hA #"xSet A") (hN #"xSet N") (hJ #"xSet J"))
			#"yb_op P D (linux_amd64_ask K X A N J) G M V M2 E -> M2 = M /\ E. x E. p E. c E. y E. r (((((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ yb_at G J (yb_bv u40) y) /\ linux_amd64_askRel M K x p c y r E) /\ V = pr (yb_bv u40) r)"
			(of-names kxanj `(imp (yb_op P D (linux_amd64_ask k1 f1 a1 n1 j1) G M V M2 E) (and SAME ,(exs '(x p c y r) `(and (and ,ask-at (linux_amd64_askRel M k1 x p c y r E)) VALUE)))) '(!! abp_opAskE x p c y r)))
		(theorem F obl_fdReadOf ((P D G M V M2 E X A N class) (bound x p c r set) (hX #"xSet X") (hA #"xSet A") (hN #"xSet N"))
			#"yb_op P D (wasip1_read X A N) G M V M2 E -> E. x E. p E. c E. r ((((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ wasip1_readRel M x p c r M2 E) /\ V = pr (yb_bv u40) r)"
			(of-names xan `(imp (yb_op P D (wasip1_read f1 a1 n1) G M V M2 E) ,(exs '(x p c r) `(and (and ,call-at REL) VALUE))) '(!! abp_opFdReadE x p c r)))
		(theorem F obl_fdWriteOf ((P D G M V M2 E X A N class) (bound x p c r set) (hX #"xSet X") (hA #"xSet A") (hN #"xSet N"))
			#"yb_op P D (wasip1_write X A N) G M V M2 E -> M2 = M /\ E. x E. p E. c E. r ((((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ wasip1_writeRel M x p c r E) /\ V = pr (yb_bv u40) r)"
			(of-names xan `(imp (yb_op P D (wasip1_write f1 a1 n1) G M V M2 E) (and SAME ,(exs '(x p c r) `(and (and ,call-at REL) VALUE)))) '(!! abp_opFdWriteE x p c r)))
		(theorem F obl_mmapOf ((P D G M V M2 E N class) (bound c r set) (hN #"xSet N"))
			#"yb_op P D (linux_amd64_mmap N) G M V M2 E -> E = mz /\ E. c E. r ((yb_at G N (yb_bv u40) c /\ linux_amd64_mmapRel M c r M2) /\ V = pr (yb_bv u40) r)"
			(of-names '((n1 hN)) '(imp (yb_op P D (linux_amd64_mmap n1) G M V M2 E) (and NONE (ex c (ex r (and (and (yb_at G n1 T c) REL) VALUE))))) '(!! abp_opMmapE c r)))
		(theorem F obl_forgetOf ((P D G M V M2 E A N class) (bound p x set) (hA #"xSet A") (hN #"xSet N"))
			#"yb_op P D (mem_raw_forget A N) G M V M2 E -> (V = mz /\ E = mz) /\ E. p E. x (yb_at G A (yb_bv u40) p /\ (yb_at G N (yb_bv u40) x /\ mem_raw_forgetRel M p x M2))"
			(of-names '((a1 hA) (n1 hN)) '(imp (yb_op P D (mem_raw_forget a1 n1) G M V M2 E) (and NONE (ex p (ex x (and (yb_at G a1 T p) (and (yb_at G n1 T x) REL)))))) '(!! abp_opForgetE p x)))
		(theorem F obl_storeOf ((P D G M V M2 E A K B class) (bound p x set) (hA #"xSet A") (hK #"xSet K") (hB #"xSet B"))
			#"yb_op P D (mem_raw_store A K B) G M V M2 E -> (V = mz /\ E = mz) /\ E. p E. x (yb_at G A (yb_bv u40) p /\ (yb_at G B (yb_bv (pMul u8 K)) x /\ mem_raw_storeRel M p K x M2))"
			(of-names '((a1 hA) (k1 hK) (b1 hB)) '(imp (yb_op P D (mem_raw_store a1 k1 b1) G M V M2 E) (and NONE (ex p (ex x (and (yb_at G a1 T p) (and (yb_at G b1 (yb_bv (pMul (u8) k1)) x) (mem_raw_storeRel M p k1 x M2))))))) '(!! abp_opStoreE p x)))
		(theorem F obl_loadOf ((P D G M V M2 E A K class) (bound p x set) (hA #"xSet A") (hK #"xSet K"))
			#"yb_op P D (mem_raw_load A K) G M V M2 E -> (M2 = M /\ E = mz) /\ E. p E. x ((yb_at G A (yb_bv u40) p /\ mem_raw_loadRel M p K x) /\ V = pr (yb_bv (pMul u8 K)) x)"
			(of-names '((a1 hA) (k1 hK)) '(imp (yb_op P D (mem_raw_load a1 k1) G M V M2 E) (and SAME (ex p (ex x (and (and (yb_at G a1 T p) (mem_raw_loadRel M p k1 x)) (= V (pr (yb_bv (pMul (u8) k1)) x))))))) '(!! abp_opLoadE p x)))

		(theorem F obl_ybRead ((P D G M M2 E X A N class) (x p c r set) (hX #"xSet X") (hA #"xSet A") (hN #"xSet N"))
			#"((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ linux_amd64_readRel M x p c r M2 E -> yb_op P D (linux_amd64_read X A N) G M (pr (yb_bv u40) r) M2 E"
			(of-names xan `(imp (and ,call-at REL) (yb_op P D (linux_amd64_read f1 a1 n1) G M V M2 E)) 'abp_opRead))
		(theorem F obl_ybWrite ((P D G M E X A N class) (x p c r set) (hX #"xSet X") (hA #"xSet A") (hN #"xSet N"))
			#"((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ linux_amd64_writeRel M x p c r E -> yb_op P D (linux_amd64_write X A N) G M (pr (yb_bv u40) r) M E"
			(of-names xan `(imp (and ,call-at REL) (yb_op P D (linux_amd64_write f1 a1 n1) G M V M E)) 'abp_opWrite))
		(theorem F obl_ybList ((P D G M M2 E X A N class) (x p c r set) (hX #"xSet X") (hA #"xSet A") (hN #"xSet N"))
			#"((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ linux_amd64_listRel M x p c r M2 E -> yb_op P D (linux_amd64_list X A N) G M (pr (yb_bv u40) r) M2 E"
			(of-names xan `(imp (and ,call-at REL) (yb_op P D (linux_amd64_list f1 a1 n1) G M V M2 E)) 'abp_opList))
		(theorem F obl_askOp ((P L G M E class) (k f a n j x p c y r set))
			#"(((yb_at G f (yb_bv u40) x /\ yb_at G a (yb_bv u40) p) /\ yb_at G n (yb_bv u40) c) /\ yb_at G j (yb_bv u40) y) /\ linux_amd64_askRel M k x p c y r E -> yb_op P L (linux_amd64_ask k f a n j) G M (pr (yb_bv u40) r) M E"
			'(Lsyl abp_opAsk (iand anll (iand anlr anr))))
		(theorem F obl_ybAsk ((P D G M E K X A N J class) (x p c y r set) (hK #"xSet K") (hX #"xSet X") (hA #"xSet A") (hN #"xSet N") (hJ #"xSet J"))
			#"(((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ yb_at G J (yb_bv u40) y) /\ linux_amd64_askRel M K x p c y r E -> yb_op P D (linux_amd64_ask K X A N J) G M (pr (yb_bv u40) r) M E"
			(of-names kxanj `(imp (and ,ask-at (linux_amd64_askRel M k1 x p c y r E)) (yb_op P D (linux_amd64_ask k1 f1 a1 n1 j1) G M V M E)) 'obl_askOp))
		(theorem F obl_ybFdRead ((P D G M M2 E X A N class) (x p c r set) (hX #"xSet X") (hA #"xSet A") (hN #"xSet N"))
			#"((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ wasip1_readRel M x p c r M2 E -> yb_op P D (wasip1_read X A N) G M (pr (yb_bv u40) r) M2 E"
			(of-names xan `(imp (and ,call-at REL) (yb_op P D (wasip1_read f1 a1 n1) G M V M2 E)) 'abp_opFdRead))
		(theorem F obl_ybFdWrite ((P D G M E X A N class) (x p c r set) (hX #"xSet X") (hA #"xSet A") (hN #"xSet N"))
			#"((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ wasip1_writeRel M x p c r E -> yb_op P D (wasip1_write X A N) G M (pr (yb_bv u40) r) M E"
			(of-names xan `(imp (and ,call-at REL) (yb_op P D (wasip1_write f1 a1 n1) G M V M E)) 'abp_opFdWrite))
		(theorem F obl_ybMmap ((P D G M M2 N class) (c r set) (hN #"xSet N"))
			#"yb_at G N (yb_bv u40) c /\ linux_amd64_mmapRel M c r M2 -> yb_op P D (linux_amd64_mmap N) G M (pr (yb_bv u40) r) M2 mz"
			(of-names '((n1 hN)) '(imp (and (yb_at G n1 T c) REL) (yb_op P D (linux_amd64_mmap n1) G M V M2 E)) 'abp_opMmap))
		(theorem F obl_ybForget ((P D G M M2 A N class) (p x set) (hA #"xSet A") (hN #"xSet N"))
			#"yb_at G A (yb_bv u40) p /\ (yb_at G N (yb_bv u40) x /\ mem_raw_forgetRel M p x M2) -> yb_op P D (mem_raw_forget A N) G M mz M2 mz"
			(of-names '((a1 hA) (n1 hN)) '(imp (and (yb_at G a1 T p) (and (yb_at G n1 T x) REL)) (yb_op P D (mem_raw_forget a1 n1) G M V M2 E)) 'abp_opForget))

		# the op of the program: that of a system call, I of read and write, and that of mem_raw, I of the 3
		(define (yo-call ats body)
			(named `(Lsyl obp_opSys ,(put-names '() `((n1 hN) (c1 ,V) (r1 ,V)) (λ (lf eq)
				`(iand (iand ,(lf '(yb_at G n1 (yb_bv (u40)) c1) (snd ats)) ,(eq #f '(pr (yb_bv (u40)) r1)))
					(orld ,(put-names `((n1 . ,(at 3 1)) (c1 . ,(at 3 2)) (r1 . ,(at 3 3))) `((f1 hX) (a1 hA) (x1 ,V) (p1 ,V)) (λ (lf eq)
						`(iand ,(lf '(and (yb_at G f1 (yb_bv (u40)) x1) (yb_at G a1 (yb_bv (u40)) p1)) `(Lsyl ,(fst ats) ,(up 3))) ,(body lf eq)))))))))))
		(theorem F obl_yoRead ((Q H G M M2 E X A N class) (x p c r set) (hX #"xSet X") (hA #"xSet A") (hN #"xSet N"))
			#"((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ linux_amd64_readRel M x p c r M2 E -> yo_op Q (linux_amd64_read X A N) H M G (pr (yb_bv u40) r) H M2 E"
			(yo-call 'anl (λ (lf eq) `(orld (orld (iand ,(eq #f '(linux_amd64_read f1 a1 n1)) ,(lf '(linux_amd64_readRel M x1 p1 c1 r1 M2 E) (snd (up 3)))))))))
		(theorem F obl_yoWrite ((Q H G M E X A N class) (x p c r set) (hX #"xSet X") (hA #"xSet A") (hN #"xSet N"))
			#"((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ linux_amd64_writeRel M x p c r E -> yo_op Q (linux_amd64_write X A N) H M G (pr (yb_bv u40) r) H M E"
			(yo-call 'anl (λ (lf eq) `(orld (orrd (iand ,(eq #f '(linux_amd64_write f1 a1 n1)) (iand ,(lf '(linux_amd64_writeRel M x1 p1 c1 r1 E) (snd (up 3))) ,same)))))))
		(theorem F obl_yoList ((Q H G M M2 E X A N class) (x p c r set) (hX #"xSet X") (hA #"xSet A") (hN #"xSet N"))
			#"((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ linux_amd64_listRel M x p c r M2 E -> yo_op Q (linux_amd64_list X A N) H M G (pr (yb_bv u40) r) H M2 E"
			(yo-call 'anl (λ (lf eq) `(orrd (orld (iand ,(eq #f '(linux_amd64_list f1 a1 n1)) ,(lf '(linux_amd64_listRel M x1 p1 c1 r1 M2 E) (snd (up 3)))))))))
		(theorem F obl_yoAsk ((Q H G M E K X A N J class) (x p c y r set) (hK #"xSet K") (hX #"xSet X") (hA #"xSet A") (hN #"xSet N") (hJ #"xSet J"))
			#"(((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ yb_at G J (yb_bv u40) y) /\ linux_amd64_askRel M K x p c y r E -> yo_op Q (linux_amd64_ask K X A N J) H M G (pr (yb_bv u40) r) H M E"
			(yo-call (fst 'anl) (λ (lf eq) `(orrd (orrd ,(put-names (zip (λ (n i) (cons n (at 7 i))) '(n1 c1 r1 f1 a1 x1 p1) '(1 2 3 4 5 6 7)) `((k1 hK) (j1 hJ) (y1 ,V)) (λ (lf eq)
				`(iand ,(lf '(yb_at G j1 (yb_bv (u40)) y1) (pth (up 7) 'anl 'anr))
					(iand ,(eq #f '(linux_amd64_ask k1 f1 a1 n1 j1)) (iand ,(lf '(linux_amd64_askRel M k1 x1 p1 c1 y1 r1 E) (snd (up 7))) ,same))))))))))
		(define (yo-fd body)
			(named `(Lsyl obp_opFd ,(put-names '() `((f1 hX) (a1 hA) (n1 hN) (x1 ,V) (p1 ,V) (c1 ,V) (r1 ,V)) (λ (lf eq)
				`(iand
					(iand ,(lf '(and (yb_at G f1 (yb_bv (u40)) x1) (yb_at G a1 (yb_bv (u40)) p1)) (fst 'anl))
						(iand ,(lf '(yb_at G n1 (yb_bv (u40)) c1) 'anlr) ,(eq #f '(pr (yb_bv (u40)) r1))))
					,(body lf eq)))))))
		(theorem F obl_yoFdRead ((Q H G M M2 E X A N class) (x p c r set) (hX #"xSet X") (hA #"xSet A") (hN #"xSet N"))
			#"((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ wasip1_readRel M x p c r M2 E -> yo_op Q (wasip1_read X A N) H M G (pr (yb_bv u40) r) H M2 E"
			(yo-fd (λ (lf eq) `(orld (iand ,(eq #f '(wasip1_read f1 a1 n1)) ,(lf '(wasip1_readRel M x1 p1 c1 r1 M2 E) 'anr))))))
		(theorem F obl_yoFdWrite ((Q H G M E X A N class) (x p c r set) (hX #"xSet X") (hA #"xSet A") (hN #"xSet N"))
			#"((yb_at G X (yb_bv u40) x /\ yb_at G A (yb_bv u40) p) /\ yb_at G N (yb_bv u40) c) /\ wasip1_writeRel M x p c r E -> yo_op Q (wasip1_write X A N) H M G (pr (yb_bv u40) r) H M E"
			(yo-fd (λ (lf eq) `(orrd (iand ,(eq #f '(wasip1_write f1 a1 n1)) (iand ,(lf '(wasip1_writeRel M x1 p1 c1 r1 E) 'anr) ,same))))))
		(theorem F obl_yoMmap ((Q H G M M2 N class) (c r set) (hN #"xSet N"))
			#"yb_at G N (yb_bv u40) c /\ linux_amd64_mmapRel M c r M2 -> yo_op Q (linux_amd64_mmap N) H M G (pr (yb_bv u40) r) H M2 mz"
			(named `(Lsyl obp_opSys ,(put-names '() `((n1 hN) (c1 ,V) (r1 ,V)) (λ (lf eq)
				`(iand (iand ,(lf '(yb_at G n1 (yb_bv (u40)) c1) 'anl) ,(eq #f '(pr (yb_bv (u40)) r1)))
					(orrd (iand ,(eq #f '(linux_amd64_mmap n1)) (iand ,(lf '(linux_amd64_mmapRel M c1 r1 M2) 'anr) ,same)))))))))
		(define (yo-mem i b k body)
			(named `(Lsyl obp_opMem ,(put-names '() `((a1 hA) (p1 ,V) (k1 ,k) (b1 ,b) (x1 ,V)) (λ (lf eq)
				`(iand ,(lf '(yb_at G a1 (yb_bv (u40)) p1) 'anl) ,(dis i 3 (body lf eq))))))))
		(theorem F obl_yoForget ((Q H G M M2 A N class) (p x set) (hA #"xSet A") (hN #"xSet N"))
			#"yb_at G A (yb_bv u40) p /\ (yb_at G N (yb_bv u40) x /\ mem_raw_forgetRel M p x M2) -> yo_op Q (mem_raw_forget A N) H M G mz H M2 mz"
			(yo-mem 2 'hN (num 0) (λ (lf eq) `(iand ,(eq #f '(mem_raw_forget a1 b1)) (iand ,(lf '(yb_at G b1 (yb_bv (u40)) x1) 'anrl)
				(iand ,(lf '(mem_raw_forgetRel M p1 x1 M2) 'anrr) ,same))))))
		(theorem F obl_yoStore ((Q H G M M2 A K B class) (p x set) (hA #"xSet A") (hK #"xSet K") (hB #"xSet B"))
			#"yb_at G A (yb_bv u40) p /\ (yb_at G B (yb_bv (pMul u8 K)) x /\ mem_raw_storeRel M p K x M2) -> yo_op Q (mem_raw_store A K B) H M G mz H M2 mz"
			(yo-mem 1 'hB 'hK (λ (lf eq) `(iand ,(eq #f '(mem_raw_store a1 k1 b1)) (iand ,(lf '(yb_at G b1 (yb_bv (pMul (u8) k1)) x1) 'anrl)
				(iand ,(lf '(mem_raw_storeRel M p1 k1 x1 M2) 'anrr) ,same))))))
		))
