# Writes to stdout and stderr that the machine of 1 call at a time allows
(define-library (frontend lisp lower proof writes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx text terms) nth-or)
		(only (model amd64 mem sem) bkM-lt bkM-nat)
		(prefix (only (frontend lisp lower proof linked) F) frontend/lisp/lower/proof/linked:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/writes"))
		(import-unit F frontend/lisp/lower/proof/linked:F)
		(define V 'xSetS)
		(define Z (num 0))
		(define P3 (pS V V V))
		(define EV (pS (num 1) V V V))

		# -- The octets of a start
		(theorem F lzStartsHas ((S A class) (bound i b set)) #"io_starts S A -> A. i A. b (bytes_at A i b -> bytes_at S i b)" 'anr)
		(theorem F lzStartsTrans ((S T A class)) #"io_starts S T /\ io_starts T A -> io_starts S A"
			`(iand (Lsyl lzStartsSeq anr) (!! iald i (!! iald b (exp
				(Lmpd (Lmpd anr (Lsyl (!! eal b) (Lsyl (!! eal i) (Lsyl (!! lzStartsHas i b) ,(pth 'anl 'anr)))))
					(Lsyl (!! eal b) (Lsyl (!! eal i) (Lsyl (!! lzStartsHas i b) ,(pth 'anl 'anl))))))))))
		(theorem F lzNextFrom ((S T C B N class)) #"io_starts S T /\ lk_next T C B N -> lk_next S C B N"
			`(iand ,(pth 'anr 'anl) (iand ,(pth 'anr 'anr 'anl) (Lsyl lzStartsTrans (iand anl ,(pth 'anr 'anr 'anr))))))
		(theorem F lzStep1From ((F S T class) (x y set) (bound t b n r g set)) #"io_starts S T /\ lzWriteP F T x y -> lzWriteP F S x y"
			(with-dummies ,(names-of 0)
				(map-ex '(t b n r g) 'anr `(iand (iand (Lsyl lzNextFrom (iand ,(pth (up 1) 'anl) ,(pth 'anr 'anl 'anl))) ,(pth 'anr 'anl 'anr)) ,(pth 'anr 'anr)))))
		(def F local lzTo ((x set) (R class) (dummy y set)) class #"{y | io_chain x R y}")
		(theorem F lzToAt ((x y set) (R class)) #"y ec. lzTo x R <-> io_chain x R y" '(!! mBeta u ioRC))
		(theorem F lzToS ((F S T class) (x v w set)) #"(io_starts S T /\ v ec. lzTo x (lk_write F S)) /\ iterEdge v w (lk_write F T) -> w ec. lzTo x (lk_write F S)"
			`(Lsyl (bi2i lzToAt) (Lsyl ioRS (iand (Lsyl (bi1i lzToAt) ,(pth 'anl 'anr))
				(Lsyl (bi2i lzWriteAt) (Lsyl (!! lzStep1From t b n r g) (iand ,(pth 'anl 'anl) (Lsyl (bi1i lzWriteAt) anr))))))))
		(theorem F lzChainFrom ((F S T class) (x y set)) #"io_starts S T /\ io_chain x (lk_write F T) y -> io_chain x (lk_write F S) y"
			'(Lsyl (bi1i lzToAt) (Lsyl (!! ioInd v w lzToS) (iand (iand anl (Lsyl (bi2i lzToAt) (La1i (ax_mp mEqId ioR0)))) anr))))
		(theorem F pub lz_writesFrom ((F S T class) (t g h set)) #"io_starts S T /\ lk_writes F T t g h -> lk_writes F S t g h"
			(with-dummies ,(names-of 0)
				(map-ex '(d1 d2) 'anr `(iand ,(fst 'anr) (Lsyl lzChainFrom (iand ,(pth (up 1) 'anl) ,(snd 'anr)))))))
		(theorem F pub lz_failsFrom ((F S T class) (t g h set)) #"io_starts S T /\ lk_fails F T t g h -> lk_fails F S t g h"
			(with-dummies ,(names-of 0)
				(map-ex '(d1 d2 d3) 'anr `(iand (iand (Lsyl lzNextFrom (iand ,(pth (up 1) 'anl) ,(pth 'anr 'anl 'anl))) ,(pth 'anr 'anl 'anr)) ,(snd 'anr)))))
		(theorem F pub lz_wroteTo ((F S class) (bound t b n r g h set) (hF #"xSet F"))
			#"(x_seq t /\ lk_writes F S t g h) /\ (lk_next S t b n /\ io_moved n r) -> lk_writes F S (io_cat t (seq_take b r)) g (pr (linux_amd64_writeEvent F b r) h)"
			`(!! opsUse u (Lsyl lzSet (Lsyl ioCatSeq (iand ,(fst 'anl) (Lsyl ioTakeSeq (iand ,(pth 'anr 'anl 'anr 'anl) ,(snd 'anr))))))
				,(uses '(x y) (pth (up 1) 'anl 'anr)
					(wits `((z (xSetP ,V (xSetP ,(pS (num 1) 'hF V V) ,V))))
						(ex '(x z)
							`(iand (iand ,(pth (at 3 2) 'anl 'anl) (mEqTrd ,(at 3 3) (Lsyl xEq1 ,(at 3 1))))
								(Lsyl ioRS (iand ,(snd (at 3 2)) (Lsyl (bi2i lzWriteAt)
									,(ex '(t b n r h) `(iand ,(snd (up 3)) (iand ,(pth (at 3 2) 'anl 'anr) (mEqTrd ,(at 3 3) (Lsyl xEq1 ,(at 3 1)))))))))))))))

		(define seq-octets (λ (p) `(Lsyl (bi1i seq_bytes) ,p)))
		(theorem F lzAssocAt ((A N B M C K V class) (i b set))
			#"(pNat N /\ pNat M) /\ seq_of C K V -> (bytes_at (bytes_cat (bytes_cat A N B) (pAdd N M) C) i b <-> bytes_at (bytes_cat A N (bytes_cat B M C)) i b)"
			(let ((nn (λ (d) (pth (up d) 'anl 'anl))) (nm (λ (d) (pth (up d) 'anl 'anr))) (index (λ (d p) `(word_belowNat ,(fst `(sylc seq_bound ,(pth (up d) 'anr) ,p))))))
				`(ibid
					(exp (!! bytes_catCases j anr
						(!! bytes_catCases k anr (Lsyl bytes_catL anr) (sylc bytes_catR (Lsyl bytes_catL ,(fst 'anr)) ,(snd 'anr)))
						(!! opsUseNat m (sylc pAddNat ,(nm 2) ,(index 2 (fst 'anr)))
							(sylc bytes_catR (sylc bytes_catR ,(fst (at 2 1)) (opsSym ,(snd 'anr)))
								(mEqTrd (Taddeq2d ,(snd 'anr)) (mEqTrd (opsSym (Daddass ,(nn 3) ,(nm 3) ,(index 3 (fst (at 2 1))))) ,(snd (at 2 1))))))))
					(exp (!! bytes_catCases j anr (Lsyl bytes_catL (Lsyl bytes_catL anr))
						(!! bytes_catCases k ,(fst 'anr) (Lsyl bytes_catL (sylc bytes_catR anr ,(snd (at 2 1))))
							(sylc bytes_catR ,(fst 'anr)
								(mEqTrd (Daddass ,(nn 3) ,(nm 3) ,(index 3 (fst 'anr))) (mEqTrd (Taddeq2d ,(snd 'anr)) ,(snd (at 2 1)))))))))))
		(theorem F lzCatLenC ((A N M B class)) #"N = M -> bytes_cat A N B = bytes_cat A M B" (proof (by congr)))
		(theorem F pub lz_catAssoc ((A B C M N class)) #"(x_seq A /\ bytes_seq B M) /\ bytes_seq C N -> io_cat (io_cat A B) C = io_cat A (io_cat B C)"
			(let ((a (seq-octets (pth 'anl 'anl))) (b (seq-octets (pth 'anl 'anr))) (c (seq-octets 'anr)))
				`(mEqTrd (Lsyl lzCatLenC (Lsyl x_seqLength (sylc bytes_catSeq ,(pth 'anl 'anl) ,(pth 'anl 'anr))))
					(mEqTrd
						(Lmpd (!! iald i (!! iald b (Lsyl lzAssocAt (iand (iand (Lsyl seq_nat ,a) (Lsyl seq_nat ,b)) ,c))))
							(sylc seq_ext (sylc seq_catSeq (sylc seq_catSeq ,a ,b) ,c) (sylc seq_catSeq ,a (sylc seq_catSeq ,b ,c))))
						(Lsyl ioCatC (iand ,refl (Lsyl lzCatLenC (opsSym (Lsyl x_seqLength ,(pth 'anl 'anr))))))))))

		# -- What the machine allows
		(define call #"((x_seq t /\ lk_writes F S t g h) /\ (lk_next S t b n /\ (io_moved n r \/ (r = mz \/ linux_amd64_error r))))")
		(define row "pr (pr s (pr g h)) (pr (linux_amd64_writeEvent F b r) (pr s (pr g (pr (linux_amd64_writeEvent F b r) h)))) e. T")
		(def F lz_mayWrite ((T s F S g class) (dummy t h b n r set)) wff (str "A. t A. h A. b A. n A. r (" call " -> " row ")"))
		(define names '(t h b n r))
		(theorem F lzMayAt ((T F S class) (s g set) (bound t h b n r set)) (str "lz_mayWrite T s F S g -> " call " -> " row) (all-of names 'Lid))
		(define (may-by p) (foldr (λ (x p) `(!! iald ,x ,p)) `(exp ,p) names))
		(theorem F pub lz_mayWriteSome ((T F S U class) (s g set)) #"io_starts S U /\ lz_mayWrite T s F S g -> lz_mayWrite T s F U g"
			(may-by `(Lmpd
				(iand (iand ,(pth 'anr 'anl 'anl) (Lsyl lz_writesFrom (iand ,(pth 'anl 'anl) ,(pth 'anr 'anl 'anr))))
					(iand (Lsyl lzNextFrom (iand ,(pth 'anl 'anl) ,(pth 'anr 'anr 'anl))) ,(pth 'anr 'anr 'anr)))
				(Lsyl (!! lzMayAt ,@names) ,(pth 'anl 'anr)))))

		# what is left of S is not nothing
		(theorem F lzAtEnd ((L class) (i set)) #"finiteNat i /\ i = L -> ~ paLT i L" (proof (by lia :cert ((0 -1)))))
		(theorem F lzStartsLen ((S A L class)) #"io_starts S A /\ bytes_seq S L -> ~ paLT L (x_len A)"
			`(Lsyl inot (exp (!! opsUseNat i (Lsyl bytes_nat ,(pth 'anl 'anr))
				,(uses '(b) `(Lmpd (iand ,(fst 'anr) (mpbird (Lsyl word_ltCongL ,(snd 'anr)) ,(at 2 1))) (Lsyl bytes_total (Lsyl lzStartsSeq ,(pth (up 2) 'anl))))
					`(sylc absurd (Lsyl lzAtEnd ,(at 3 2))
						,(snd (fst `(sylc bytes_bound ,(pth (up 3) 'anr)
							(Lmpd anr (Lsyl (!! eal b) (Lsyl (!! eal i) (Lsyl (!! lzStartsHas i b) ,(pth (up 3) 'anl))))))))))))))
		(theorem F lzFullLt ((T N L class)) #"((pNat T /\ pNat N) /\ paLT mz N) /\ T = L -> paLT L (pAdd T N)" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F lzLtC ((L A B class)) #"A = B -> (paLT L A <-> paLT L B)" (proof (by congr)))
		(theorem F lzNotAll ((S T B N L class)) #"(x_seq T /\ lk_next S T B N) /\ bytes_seq S L -> ~ T = S"
			`(Lsyl inot (exp (sylc absurdr
				(mpbird (Lsyl lzLtC (Lsyl x_seqLength (sylc bytes_catSeq ,(pth 'anl 'anl 'anl) ,(pth 'anl 'anl 'anr 'anr 'anl))))
					(Lsyl lzFullLt (iand
						(iand (iand (Lsyl lzNat ,(pth 'anl 'anl 'anl)) (Lsyl bytes_nat ,(pth 'anl 'anl 'anr 'anr 'anl))) ,(pth 'anl 'anl 'anr 'anl))
						(mEqTrd (Lsyl ioLenC anr) (Lsyl x_seqLength ,(pth 'anl 'anr))))))
				(Lsyl lzStartsLen (iand ,(pth 'anl 'anl 'anr 'anr 'anr) ,(pth 'anl 'anr)))))))
		(theorem F lzStartsCut ((S T B class)) #"x_seq T /\ io_starts S (io_cat T B) -> io_starts S T"
			`(iand anl (!! iald i (!! iald b (exp
				(Lmpd (Lsyl bytes_catL anr) (Lsyl (!! eal b) (Lsyl (!! eal i) (Lsyl (!! lzStartsHas i b) ,(pth 'anl 'anr))))))))))
		(theorem F lzStartsNext ((S T B N class)) #"x_seq T /\ lk_next S T B N -> io_starts S T" `(Lsyl lzStartsCut (iand anl ,(pth 'anr 'anr 'anr))))

		(theorem F lzMadeC ((M E I class) (s g h e i set))
			#"e = E /\ i = I -> (pr (pr s (pr g h)) (pr e (pr s (pr g i))) e. lz_callStep lz_linuxCalls M <-> pr (pr s (pr g h)) (pr E (pr s (pr g I))) e. lz_callStep lz_linuxCalls M)" (proof (by congr)))
		# E and the history after it as sets e and i, for a write to the file N
		(define (as-call n body)
			(wits `((e ,(pS (num 1) (num n) V V)) (i (xSetP ,(pS (num 1) (num n) V V) ,V)))
				`(mpbid (Lsyl lzMadeC (iand ,(at 2 1) ,(at 2 2))) ,body)))
		(define did `(iand ,(at 2 1) (mEqTrd ,(at 2 2) (Lsyl xEq1 (opsSym ,(at 2 1))))))
		(theorem F pub lz_mayWriteOut ((M L class) (bound s c g set)) #"lz_outs M s c /\ bytes_seq c L -> lz_mayWrite (lz_callStep lz_linuxCalls M) s u1 c g"
			(may-by (as-call 1
				`(Lsyl (!! lz_callWrite s c t b n r g h e i)
					(iand
						(iand (iand ,(pth (up 2) 'anl) (iand (Lsyl lzStartsNext (iand ,(pth (up 2) 'anr 'anl 'anl) ,(pth (up 2) 'anr 'anr 'anl))) ,(pth (up 2) 'anr 'anl 'anr)))
							(iand ,(pth (up 2) 'anr 'anr 'anl)
								(Lsyl lzNotAll (iand (iand ,(pth (up 2) 'anr 'anl 'anl) ,(pth (up 2) 'anr 'anr 'anl)) ,(pth (up 2) 'anl 'anr)))))
						(iand ,did ,(pth (up 2) 'anr 'anr 'anr)))))))

		# -- Messages
		(theorem F lzConsN ((A S N class)) #"(pNat A /\ paLT A word_mod8) /\ seq_of S N seq_octets -> seq_of (seq_cons A S) (ms N) seq_octets"
			`(!! opsUseNat x ,(pth 'anl 'anl)
				(mpbid (Lsyl seq_ofCong (Lsyl seq_consCongX ,(snd 'anr)))
					(sylc seq_consSeq ,(pth 'anl 'anr)
						(Lsyl (bi2i seq_octetsAt) (iand ,(fst 'anr) (mpbird (Lsyl word_ltCongL ,(snd 'anr)) ,(pth 'anl 'anl 'anr))))))))
		(define (octet n) `(iani ,(bkM-nat n) ,(bkM-lt n 256)))
		(define (one-of n) `(ax_mp ,(bkM-lt n 256) (ax_mp ,(bkM-nat n) bytes_oneSeqC)))
		(theorem F lzSaidHead () #"x_seq (seq_cons sxt_e (seq_cons lt_r (seq_cons lt_r (seq_cons sxt_o (seq_cons lt_r (seq_cons lr_colon (bytes_one sxt_space)))))))"
			`(ax_mp (ax_mp ,(foldr (λ (n p) `(ax_mp (iani ,(octet n) ,p) lzConsN)) `(ax_mp ,(one-of 32) (bi1i seq_bytes)) '(101 114 114 111 114 58)) (bi2i seq_bytes)) x_seqView))
		(theorem F lzSaidSeq ((C L class)) #"bytes_seq C L -> x_seq (lk_said C)"
			`(Lsyl ioCatSeq (iand (Lsyl ioCatSeq (iand (La1i lzSaidHead) Lid)) (La1i ,(one-of 10)))))

		(theorem F lzWritesT ((F S U K class) (u g set)) #"u = U -> (lk_writes F S u g K <-> lk_writes F S U g K)" (proof (by congr)))
		(theorem F lzWritesI ((F S U K class) (g i set)) #"i = K -> (lk_writes F S U g i <-> lk_writes F S U g K)" (proof (by congr)))
		(theorem F lzTellsAll ((S class) (g h set) (bound u k set)) #"u = S /\ lk_writes u2 S u g h -> lk_tells S g h"
			(wits `((k ,V)) (ex '(u k) `(iand (mpbird (Lsyl lzWritesI anr) ,(pth 'anl 'anr)) (orld (iand ,(pth 'anl 'anl) (opsSym anr)))))))
		(theorem F pub lz_toldAll ((S class) (g h set)) #"xSet S /\ lk_writes u2 S S g h -> lk_tells S g h"
			`(!! opsUse u anl (Lsyl (!! lzTellsAll u k) (iand anr (mpbird (Lsyl lzWritesT anr) ,(pth 'anl 'anr))))))
		(theorem F pub lz_toldFailed ((S class) (bound t g i h set)) #"lk_writes u2 S t g i /\ lk_fails u2 S t i h -> lk_tells S g h"
			(with-dummies ,(names-of 0) (ex '(t i) `(iand anl (orrd anr)))))
		(theorem F lzTellsC ((S T H class) (g k set)) #"S = T /\ k = H -> (lk_tells S g k <-> lk_tells T g H)" (proof (by congr)))
		(theorem F lzSaidC ((M N class)) #"M = N -> lk_said M = lk_said N" (proof (by congr)))
		(theorem F pub lz_told ((c g h set)) #"lk_tells (lk_said c) g h -> lk_event (lm_err c) g (pr (linux_amd64_exitEvent u1) h)"
			(with-dummies (d1 d2 d3 d4) (wits `((m ,V) (k ,V))
				(nth-or 1 6 (ex '(m k) `(iand
					(iand (Lsyl xEq2 (opsSym ,(at 2 1))) (mpbird (Lsyl lzTellsC (iand (Lsyl lzSaidC ,(at 2 1)) anr)) ,(up 2)))
					(Lsyl xEq2 (opsSym anr))))))))
		(theorem F pub lz_gaveUpAfter ((N class) (t g h set)) #"bytes_seq t N /\ lk_writes u2 t t g h -> lk_event lm_gaveUp g (pr (linux_amd64_exitEvent u2) h)"
			(with-dummies (d1 d2 d3)
				`(!! opsUseNat n (Lsyl bytes_nat anl) ,(wits `((u ,V) (k ,V))
					(nth-or 2 6 (ex '(n u k) `(iand
						(iand ,refl (iand
							(mpbird (Lsyl lzSeqC (iand ,(at 3 2) ,(snd (at 3 1)))) ,(pth (up 3) 'anl))
							(mpbird (Lsyl lzTellsC (iand ,(at 3 2) anr)) (Lsyl lz_toldAll (iand (La1i ,V) ,(pth (up 3) 'anr))))))
						(Lsyl xEq2 (opsSym anr)))))))))

		(theorem F lzErrC ((K C class) (f k g set)) #"f = K /\ k = C -> (lk_event f g k <-> lk_event K g C)" (proof (by congr)))
		(theorem F lzErrStepC ((M K class) (s f t set)) #"f = K /\ t = mz -> (pr s (pr f t) e. M <-> pr s (pr K mz) e. M)" (proof (by congr)))
		(theorem F lzErrDo ((M class) (bound s c g h e i j set))
			#"pr s (pr (lm_err c) mz) e. M /\ ((~ e = mz /\ i = pr e h) /\ (lk_tells (lk_said c) g j /\ io_chain i io_adds j)) -> pr (pr s (pr g h)) (pr e (pr s (pr g i))) e. lz_callStep lz_linuxCalls M"
			(wits `((f (xSetP ,(num 1) ,V)) (t ,Z) (k (xSetP (xSetP ,(num 60) ,(num 1)) ,V)))
				`(Lsyl (!! lz_callDo s f t g h e i k)
					(iand (iand (mpbird (Lsyl lzErrStepC (iand ,(at 3 1) ,(at 3 2))) ,(pth (up 3) 'anl)) (mpbird (noteqd (Lsyl Teqeq1 ,(at 3 1))) (La1i (xPairNe ,(num 1)))))
						(iand ,(pth (up 3) 'anr 'anl)
							(iand (Lsyl (bi2i lz_linuxCallsAt) (mpbird (Lsyl lzErrC (iand ,(at 3 1) ,(at 3 3))) (Lsyl lz_told ,(pth (up 3) 'anr 'anr 'anl))))
								(Lsyl ioRS (iand ,(pth (up 3) 'anr 'anr 'anr) (Lsyl (bi2i (!! ioAddAt l)) ,(put-as 'l `(xSetP ,(num 60) ,(num 1)) `(mEqTrd ,(at 4 3) (Lsyl xEq1 (opsSym anr)))))))))))))
		(theorem F lzFailsI ((F S T H class) (k set) (bound b n r set))
			#"(lk_next S T b n /\ (r = mz \/ linux_amd64_error r)) /\ k = pr (linux_amd64_writeEvent F b r) H -> lk_fails F S T H k" (ex '(b n r) 'Lid))
		(theorem F lzErrFailed ((M class) (bound s c t b n r g h e i set))
			#"(pr s (pr (lm_err c) mz) e. M /\ lk_writes u2 (lk_said c) t g h) /\ ((lk_next (lk_said c) t b n /\ (r = mz \/ linux_amd64_error r)) /\ (e = linux_amd64_writeEvent u2 b r /\ i = pr e h)) -> pr (pr s (pr g h)) (pr e (pr s (pr g i))) e. lz_callStep lz_linuxCalls M"
			(wits `((j ,V))
				`(Lsyl (!! lzErrDo s c g h e i j) (iand ,(pth (up 1) 'anl 'anl) (iand
					(iand (mpbird (noteqd (Lsyl Teqeq1 ,(pth (up 1) 'anr 'anr 'anl))) (La1i (xPairNe ,(num 1)))) ,(pth (up 1) 'anr 'anr 'anr))
					(iand
						(Lsyl (!! lz_toldFailed t g h j) (iand ,(pth (up 1) 'anl 'anr)
							(Lsyl (!! lzFailsI b n r) (iand ,(pth (up 1) 'anr 'anl) (mEqTrd anr (mEqTrd ,(pth (up 1) 'anr 'anr 'anr) (Lsyl xEq1 ,(pth (up 1) 'anr 'anr 'anl))))))))
						(Lsyl ioR0 anr)))))))
		(theorem F lzErrSome ((M L class) (bound s c t b n r g h e i u set))
			#"(((pr s (pr (lm_err c) mz) e. M /\ bytes_seq c L) /\ (x_seq t /\ lk_writes u2 (lk_said c) t g h)) /\ ((lk_next (lk_said c) t b n /\ io_moved n r) /\ (e = linux_amd64_writeEvent u2 b r /\ i = pr e h))) /\ u = io_cat t (seq_take b r) -> pr (pr s (pr g h)) (pr e (pr s (pr g i))) e. lz_callStep lz_linuxCalls M"
			(let*
				((of (λ (d . steps) (apply pth (cons (up (+ d 1)) steps))))
					(next (λ (d) (of d 'anr 'anl 'anl))) (moved (λ (d) (of d 'anr 'anl 'anr))) (is-e (λ (d) (of d 'anr 'anr 'anl))) (is-i (λ (d) (of d 'anr 'anr 'anr))))
				(note `(mpbird (Lsyl ioStartsC anr)
						(Lsyl ioStartsTake (iand (iand (Lsyl anr (Lsyl anr ,(next 0))) ,(of 0 'anl 'anr 'anl)) (Lsyl ioTakeSeq (iand (Lsyl anl (Lsyl anr ,(next 0))) ,(moved 0))))))
					(note `(mpbird (Lsyl lzWritesI (mEqTrd ,(is-i 1) (Lsyl xEq1 ,(is-e 1)))) (mpbird (Lsyl lzWritesT ,(at 2 1))
							(Lsyl (!! lz_wroteTo t b n r g h ,(num 2)) (iand ,(of 1 'anl 'anr) (iand ,(next 1) ,(moved 1))))))
						(let ((did (λ (d) `(iand (mpbird (noteqd (Lsyl Teqeq1 ,(is-e d))) (La1i (xPairNe ,(num 1)))) ,(is-i d))))
								(has (λ (d) (of d 'anl 'anl 'anl))))
							`(casesd
								(exp ,(wits `((j ,V))
									`(Lsyl (!! lzErrDo s c g h e i j) (iand ,(has 4) (iand ,(did 4)
										(iand (Lsyl (!! lzTellsAll u k) (iand ,(at 4 3) (mpbird (Lsyl lzWritesI anr) ,(at 4 2)))) (Lsyl ioR0 anr)))))))
								(exp ,(uses '(o) `(Lsyl (!! lzRest o) (iand (iand ,(at 3 1) (Lsyl lzSaidSeq ,(of 3 'anl 'anl 'anr))) anr))
									(wits `((l (xOneSet ,V)) (m ,(num 1)) (z ,Z) (v ,(pS (num 1) (num 2) V V)) (j (xSetP ,V ,V)))
										`(Lsyl (!! lzErrDo s c g h e i j) (iand ,(has 9) (iand ,(did 9)
											(iand
												(Lsyl (!! lz_toldFailed u g i j) (iand ,(at 9 2)
													(Lsyl (!! lzFailsI l m z) (iand
														(iand (Lsyl lzNextR (iand ,(at 9 4) (iand ,(at 9 5) ,(at 9 6)))) (orld ,(at 9 7)))
														(mEqTrd ,(at 9 9) (Lsyl xEq1 ,(at 9 8)))))))
												(Lsyl ioRS (iand (Lsyl ioR0 ,refl) (Lsyl (bi2i (!! ioAddAt v)) (Lsyl (!! iex v) ,(at 9 9))))))))))))))))))
		(theorem F pub lz_mayWriteErr ((M L class) (bound s c g set)) #"pr s (pr (lm_err c) mz) e. M /\ bytes_seq c L -> lz_mayWrite (lz_callStep lz_linuxCalls M) s u2 (lk_said c) g"
			(may-by (as-call 2 (split (pth (up 2) 'anr 'anr 'anr)
				`(!! opsUse u (Lsyl lzSet (Lsyl ioCatSeq (iand ,(pth (up 3) 'anr 'anl 'anl) (Lsyl ioTakeSeq (iand ,(pth (up 3) 'anr 'anr 'anl 'anr 'anl) anr)))))
					(Lsyl (!! lzErrSome s c t b n r g h e i u) (iand
						(iand (iand ,(pth (up 4) 'anl) ,(pth (up 4) 'anr 'anl))
							(iand (iand ,(pth (up 4) 'anr 'anr 'anl) ,(at 4 3)) (iand ,(at 4 1) (mEqTrd ,(at 4 2) (Lsyl xEq1 (opsSym ,(at 4 1)))))))
						anr)))
				`(Lsyl (!! lzErrFailed s c t b n r g h e i) (iand (iand ,(pth (up 3) 'anl 'anl) ,(pth (up 3) 'anr 'anl 'anr))
					(iand (iand ,(pth (up 3) 'anr 'anr 'anl) anr) (iand ,(at 3 1) (mEqTrd ,(at 3 2) (Lsyl xEq1 (opsSym ,(at 3 1))))))))))))
		))
