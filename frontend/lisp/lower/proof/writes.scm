# Writes to stdout and stderr that the machine of 1 call at a time allows
(define-library (frontend lisp lower proof writes)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx baseline proof tac)
		(only (frontend sx text terms) nth-or)
		(prefix (only (frontend lisp lower proof linked) F) frontend/lisp/lower/proof/linked:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/writes"))
		(import-unit F frontend/lisp/lower/proof/linked:F)
		(define V 'xSetS)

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

		# -- What is left of S is not nothing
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

		# -- Messages
		(theorem F lzConsN ((A S N class)) #"(pNat A /\ paLT A word_mod8) /\ seq_of S N seq_octets -> seq_of (seq_cons A S) (ms N) seq_octets"
			`(!! opsUseNat x ,(pth 'anl 'anl)
				(mpbid (Lsyl seq_ofCong (Lsyl seq_consCongX ,(snd 'anr)))
					(sylc seq_consSeq ,(pth 'anl 'anr)
						(Lsyl (bi2i seq_octetsAt) (iand ,(fst 'anr) (mpbird (Lsyl word_ltCongL ,(snd 'anr)) ,(pth 'anl 'anl 'anr))))))))

		(theorem F lzWritesT ((F S U K class) (u g set)) #"u = U -> (lk_writes F S u g K <-> lk_writes F S U g K)" (proof (by congr)))
		(theorem F lzWritesI ((F S U K class) (g i set)) #"i = K -> (lk_writes F S U g i <-> lk_writes F S U g K)" (proof (by congr)))
		(theorem F lzTellsAll ((S class) (g h set) (bound u k set)) #"u = S /\ lk_writes u2 S u g h -> lk_tells S g h"
			(wits `((k ,V)) (ex '(u k) `(iand (mpbird (Lsyl lzWritesI anr) ,(pth 'anl 'anr)) (orld (iand ,(pth 'anl 'anl) (opsSym anr)))))))
		(theorem F pub lz_toldAll ((S class) (g h set)) #"xSet S /\ lk_writes u2 S S g h -> lk_tells S g h"
			`(!! opsUse u anl (Lsyl (!! lzTellsAll u k) (iand anr (mpbird (Lsyl lzWritesT anr) ,(pth 'anl 'anr))))))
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

		(theorem F lzErrStepC ((M K class) (s f t set)) #"f = K /\ t = mz -> (pr s (pr f t) e. M <-> pr s (pr K mz) e. M)" (proof (by congr)))
		(theorem F lzFailsI ((F S T H class) (k set) (bound b n r set))
			#"(lk_next S T b n /\ (r = mz \/ linux_amd64_error r)) /\ k = pr (linux_amd64_writeEvent F b r) H -> lk_fails F S T H k" (ex '(b n r) 'Lid))
		))
