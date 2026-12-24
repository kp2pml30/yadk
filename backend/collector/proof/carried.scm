# The arguments of a target behind a collection, for the ghost and in the memory
(define-library (backend collector proof carried)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst sym any-set halves)
		(prefix (only (backend collector proof renames) F) backend/collector/proof/renames:)
		(prefix (only (backend collector proof filled) F) backend/collector/proof/filled:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/carried"))
		(import-unit F backend/collector/proof/renames:F)
		(import-unit F backend/collector/proof/filled:F)
		(define F (congr-lemmas F '((cgf_env 3 #t))))
		(define str string-append)

		# --Each argument has a new value
		(define given (str #"((((cgf_heap F I V /\ cgc_addrs V A) /\ (cgc_sent W L F X Z R /\ cgc_fills Z R)) /\ "
			#"((cgr_rooted Z J G E /\ cgr_covers T G) /\ cgr_shown L B E H)) /\ ((abp_ybMap E /\ yb_types E = T) /\ cgc_fills T N))"))
		(define (part . path) (λ (d) (apply pth (cons (up d) path))))
		(define heap (part 'anl 'anl 'anl))
		(define sent (part 'anl 'anl 'anr 'anl))
		(define fills (part 'anl 'anl 'anr 'anr))
		(define rooted (part 'anl 'anr 'anl 'anl))
		(define covers (part 'anl 'anr 'anl 'anr))
		(define shown (part 'anl 'anr 'anr))
		(define is-map (part 'anr 'anl 'anl))
		(define types (part 'anr 'anl 'anr))
		(define filled (part 'anr 'anr))
		(theorem F cgrf_newRoot ((F I V A W L X Z R J G B H E T N class) (bound i v x k n w y z set))
			(str #"((" given #" /\ (pr i (pr yo_any x) e. E /\ v = pr yo_any x)) /\ pr i k e. G) /\ n = pAdd J k -> E. w cgf_val F v w")
			(let* ((root `(sylc xElL (Lsyl xEq1 (opsSym anr)) ,(mps '(!! cgr_rootedAt i x k) (rooted 3) `(iand ,(pth 'anl 'anl 'anr 'anl) anlr))))
					(below (mps '(!! cgs_fillsBelow n x) (fills 3) root)))
				`(Lmpd ,(mps '(!! cgr_sentAt n x y) (sent 3) `(iand ,root (Lsyl cgr_belowLt ,below))) ,(elim '(y)
					`(Lmpd (Lsyl (!! cge_newOf x y z) (iand ,(heap 4) ,(fst 'anr))) ,(elim '(z)
						`(!! xPut w ,(pS any-set V) (Lsyl (!! cgf_valAny x z) (iand (Lsyl anl anlr) (iand ,(pth (up 3) 'anl 'anl 'anr 'anr) anr))))))))))
		(theorem F cgrf_newOf ((F I V A W L X Z R J G B H E T N class) (bound i v x k n w y z t set)) (str given #" /\ pr i v e. E -> E. w cgf_val F v w")
			(let ((mem '(sylc xElL (Lsyl xEq2 anr) anlr)))
				`(casesd
					,(elim '(x) `(Lmpd ,(mps '(!! cgr_coverAny i t k) (covers 2) (mps '(!! cgr_typeHasAny i t x) (types 2) mem)) ,(elim '(k)
						`(!! opsUse n (La1i cge_sumSet) (Lsyl (!! cgrf_newRoot i v x k n w y z)
							(iand (iand (iand ,(up 4) (Lsyl (iand ,mem anr) ,(up 2))) anlr) anr))))))
					(exp (!! xPut w ,V (Lsyl (!! cgf_valSame x) (iand anlr anr)))))))
		(theorem F cgrf_shownAt ((L A E H class) (bound j v w set)) #"cgr_shown L A E H -> pr j v e. E -> E. w (obl_val L A v w /\ pr j w e. H)" (named `(Lsyl ,(inst '(j v)) anl)))
		(theorem F cgrf_below ((F I V A W L X Z R J G B H E T N class) (bound i v w t x u y set)) (str given #" /\ pr i v e. E -> word_below N i")
			`(Lmpd ,(mps '(!! cgrf_shownAt i v w) (shown 1) 'anr) ,(elim '(w) `(Lmpd (Lsyl (!! obl_valPair t x u y) ,(fst 'anr)) ,(elim '(t x u y)
				(mps '(!! cgs_fillsBelow i t) (filled 3) (mps '(!! cgr_typeHas i t x) (types 3) `(sylc xElL (Lsyl xEq2 ,(pth 'anr 'anl 'anl)) ,(at 3 1)))))))))

		# --All of them, as 1 set
		(define image #"E. v (pr i v e. E /\ cgf_val F v w)")
		(def F local cgrf_image ((F E class) (dummy i w v set)) class (str "relationClass i w (" image ")"))
		(theorem F cgrf_imageC ((F E class) (a b i w set) (bound v set)) (str #"a = i /\ b = w -> (E. v (pr a v e. E /\ cgf_val F v b) <-> " image ")") (proof (by congr)))
		(theorem F cgrf_imageAt ((F E class) (i w set) (bound v set)) (str "pr i w e. cgrf_image F E <-> " image)
			(named '(ax_mp (!! relationAt a b (exp (Lsyl (!! cgrf_imageC v) (iand (Lsyl (bi2i mSetEq) anl) (Lsyl (bi2i mSetEq) anr))))) (ax_mp (ax_mp xEdge bicom) bitr))))
		(theorem F cgrf_imageSome ((F I V A W L X Z R J G B H E T N class) (bound i v x k n w y z t set))
			(str given #" -> A. i (word_below N i -> E. w pr i w e. cgrf_image F E)")
			(all '(i) `(exp (Lmpd (mpbird (Lsyl (!! cge_fillsAt i t) ,(filled 1)) anr) ,(elim '(t)
				`(Lmpd ,(mps '(!! cgr_hasType i t v x) (types 2) 'anr) ,(elim '(v)
					`(Lmpd (Lsyl (!! cgrf_newOf i v x k n w y z t) (iand ,(up 3) anr)) (!! eximd w (exp
						(mpbird (La1i (!! cgrf_imageAt v)) (Lsyl (!! iex v) (iand anlr anr)))))))))))))
		(theorem F cgrf_imageEnv ((F I V A W L X Z R J G B H E T N Y class))
			(str given #" /\ (cgc_fills Y N /\ obl_more Y (cgrf_image F E)) -> cgf_env F E Y")
			(let ((of (λ (u d p) `(Lsyl (bi1i (!! cgrf_imageAt ,u)) ,(mps '(!! obl_moreAt i w) (pth (up d) 'anr 'anr) p)))))
				(named (halves 'i 'v 'w
					`(Lmpd (mpbird (Lsyl (!! cge_fillsAt i w) ,(pth (up 1) 'anr 'anl)) (Lsyl (!! cgrf_below i v s t x j y) (iand (Lsyl anl anl) anr))) (!! eximd w (exp
						(iand (Lmpd ,(of 'u 2 'anr) ,(elim '(u) `(mpbird ,(congr 'congr_cgf_val same (mps `(abpD_mapAt ,V ,V ,V) (pth (up 3) 'anl 'anr 'anl 'anl) (at 3 1) '(Lsyl anl anr)) same) anrr))) anr))))
					`(Lmpd ,(of 'v 1 'anr) (!! eximd v(exp (iand anrr anrl))))))))
		(theorem F pub cgrf_moved ((F I V A W L X Z R J G B H E T N class) (bound e set))
			(str given #" -> E. e (cgf_env F E e /\ (abp_ybMap e /\ yb_types e = T))")
			(named `(Lmpd (Lsyl (!! cge_picks i w e) (!! cgrf_imageSome i v x k n w y z t)) (!! eximd e (exp
				(iand cgrf_imageEnv (iand (Lsyl cgr_fillsMap anrl) (mEqTrd (opsSym (Lsyl cgf_envTypes cgrf_imageEnv)) ,(types 1)))))))))

		# --What the block that loads them finds
		(theorem F pub cgrf_carried ((F I V A W L X Z R J G B H E T N P D M U O K class) (bound e h set))
			(str given #" /\ ((obl_split U M W /\ cgr_values P D T H) /\ (((cgr_rank cgr_isAny T G /\ cgr_rank cgr_notAny T K) /\ (pNat X /\ pNat J)) /\ "
				#"(cgr_spots (pAdd X (pMul u8 J)) G /\ (cgr_spots O K /\ cgr_filed W O cgr_notAny T K H)))) -> "
				#"E. e E. h ((cgf_env F E e /\ (abp_ybMap e /\ yb_types e = T)) /\ (cgr_stored P D U (pAdd X (pMul u8 J)) O T G K h /\ cgr_shown L A e h))")
			(let* ((more (λ path (apply pth (cons (up 2) (cons 'anr path))))) (old (λ (p) (p 3))) (ranks (more 'anr 'anl 'anl)) (nats (more 'anr 'anl 'anr))
					(spots (more 'anr 'anr 'anl)) (rest (more 'anr 'anr 'anr)) (env '(Lsyl anl anlr)))
				(named `(Lmpd (Lsyl (!! cgrf_moved e) anl) (!! eximd e (exp
					(Lmpd (Lsyl (!! cgr_rootsNew z) (iand (iand ,(sent 2) ,(fills 2)) ,(heap 2))) ,(elim '(z)
						`(Lmpd (Lsyl (!! cgr_rootsStored h) (iand
								(iand (iand ,(more 'anl 'anl) ,(more 'anl 'anr)) (iand ,ranks (iand ,(snd 'anlr) ,(filled 3))))
								(iand (iand (iand ,(pth 'anr 'anr 'anl) ,(pth 'anr 'anr 'anr)) (iand ,nats (iand (iand ,spots ,(covers 3))
										(Lsyl cgr_rootedNew (iand (iand ,(fst (heap 3)) ,(fst 'anr)) (iand ,env ,(rooted 3)))))))
									(iand ,rest (Lsyl cgr_othersNew (iand ,(shown 3) ,env))))))
							(!! eximd h (exp (iand ,(pth (up 2) 'anr) anr))))))))))))
		))
