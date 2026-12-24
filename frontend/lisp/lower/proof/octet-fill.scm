# The blocks `made-octets` and `fill`: a new object gets the octets of a list
(define-library (frontend lisp lower proof octet-fill)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 enter run-let run-do word-op const-op look put-word)
		(only (frontend lisp dialect every) every induct)
		(only (frontend lisp lower proof makes) body-of)
		(only (frontend lisp lower proof answers) run-to)
		(only (frontend lisp lower proof lets) const equal shr shl trunc sum branch after seen then else-of put-val lit stores)
		(prefix (only (frontend lisp lower proof octet) F) frontend/lisp/lower/proof/octet:)
		(prefix (only (frontend lisp lower proof tails) F) frontend/lisp/lower/proof/tails:)
		(prefix (only (frontend lisp lower proof partly) F) frontend/lisp/lower/proof/partly:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/octet-fill"))
		(import-unit F frontend/lisp/lower/proof/octet:F)
		(import-unit F frontend/lisp/lower/proof/tails:F)
		(import-unit F frontend/lisp/lower/proof/partly:F)
		(define V 'xSetS)
		(define OBJ (pS (num 1) V))
		(define NAT (pS (num 8) V))
		(define BYTES (pS (num 4) V))
		(define SUM (cons BV64 '(La1i ldrAddSet)))
		(define (known h) (cons ANY `(La1i ,h)))
		(define (nat n) `(La1i ,(bkM-nat n)))

		# -- What the list has

		(theorem F lzRepOther ((Y C H X Z U class)) #"X = Z -> (lz_rep Y C H X U <-> lz_rep Y C H Z U)" (proof (by congr)))
		(theorem F lzDivOther ((X Z M Q class)) #"X = Z -> (word_div X M Q <-> word_div Z M Q)" (proof (by congr)))
		(theorem F lzPairHead ((A B L class)) #"A = B -> lm_pair A L = lm_pair B L" (proof (by congr)))
		(theorem F lzRepInAs ((Y C H X P A B class)) #"A = B -> (lz_repIn Y C H X P A <-> lz_repIn Y C H X P B)" (proof (by congr)))
		(theorem F lzHeadTail ((Y C H Z class) (x t l set) (bound v set) (hZ #"xSet Z"))
			#"lz_rep Y C H x t /\ t = lm_pair Z l -> lz_repIn Y C H x mz Z /\ lz_repIn Y C H x u1 l"
			`(!! opsUse v (La1i hZ) ,(note `(Lsyl lz_pairAt (mpbid (Lsyl lzRepBytes (mEqTrd ,(snd 'anl) (opsSym (Lsyl lzPairHead anr)))) ,(fst 'anl)))
				`(iand (mpbid (Lsyl lzRepInAs anlr) ,(pth 'anr 'anr 'anl)) ,(pth 'anr 'anr 'anr)))))
		(theorem F lzOctetOf ((Y C H class) (x set) (bound b w v n q r set))
			#"(lz_storeOnce H /\ word_below word_mod8 b) /\ lz_rep Y C H x (lp_nat b) -> E. w (w = pMul u2 b /\ lz_word H x w)"
			`(!! opsUse v (La1i ,NAT) ,(note `(mpbird (Lsyl lzRepBytes anr) ,(snd 'anl))
				(map-ex '(w) `(Lsyl (!! lz_hasWord w) anr)
					`(iand ,(uses '(n) `(Lsyl (!! lzNumberE n) (Lsyl lz_wordNumber (iand (iand ,(pth (up 3) 'anl 'anl) (iand ,(at 3 2) anr))
								(Lsyl (!! lzNatInt b q r) (iand (word_belowNat ,(pth (up 3) 'anl 'anr)) ,(at 3 1))))))
						(split (snd 'anr)
							`(mEqTrd ,(snd 'anr) (Lsyl lzTwiceC (Lsyl lzNatOnce (iand ,(fst 'anr) ,(at 5 1)))))
							`(sylc absurd (La1i ,(ne 0 1)) (Lsyl lzNegNo (iand ,(fst 'anr) ,(at 5 1)))))) anr)))))

		# -- The numbers

		(theorem F lzConsCount ((M class) (b r s set)) #"((word_below word_mod8 b /\ x_seq s) /\ r = seq_cons b s) /\ bytes_seq r M -> M = pAdd (ms mz) (x_len s)"
			`(mEqTrd (opsSym (Lsyl x_seqLength anr)) (Lsyl x_seqLength (mpbird (Lsyl xSeqC ,(snd 'anl)) (sylc bytes_catSeq (sylc bytes_oneSeq ,(pth 'anl 'anl 'anl) ,refl) ,(pth 'anl 'anl 'anr))))))
		(theorem F lzCatCount ((N M class) (p r y set)) #"(x_seq p /\ bytes_seq r M) /\ (y = io_cat p r /\ bytes_seq y N) -> N = pAdd (x_len p) M"
			`(mEqTrd (opsSym (Lsyl x_seqLength ,(snd 'anr))) (Lsyl x_seqLength (mpbird (Lsyl xSeqC ,(fst 'anr)) (sylc bytes_catSeq ,(fst 'anl) ,(snd 'anl))))))
		(theorem F lzLastCount ((K L class)) #"(pNat K /\ pNat L) /\ ms K = pAdd (ms mz) L -> L = K" (proof (by lia :cert ((0 -1)))))
		(theorem F lzNoCount1 ((L class)) #"pNat L -> ~ mz = pAdd (ms mz) L" (proof (by lia)))
		(theorem F lzNoCount ((L class) (Q wff)) #"pNat L /\ mz = pAdd (ms mz) L -> Q" '(sylc absurd (Lsyl lzNoCount1 anl) anr))
		(theorem F lzNoneSuc1 ((K class)) #"pNat K -> ~ ms K = mz" (proof (by lia)))
		(theorem F lzNoneSuc ((K class) (Q wff)) #"pNat K /\ ms K = mz -> Q" '(sylc absurd (Lsyl lzNoneSuc1 anl) anr))
		(theorem F lzNoneCount ((K class) (r set) (Q wff)) #"(pNat K /\ r = bytes_empty) /\ bytes_seq r (ms K) -> Q"
			`(Lsyl lzNoneSuc (iand ,(fst 'anl) (mEqTrd (opsSym (Lsyl x_seqLength anr)) (mEqTrd (Lsyl ioLenC ,(snd 'anl)) (La1i lzNoLen))))))
		(theorem F lzFillRoom ((L K N class)) #"((pNat L /\ pNat K) /\ N = pAdd L (ms K)) /\ paLT N u8000000 -> paLT L N /\ paLT (pAdd u8 (pAdd L (ms mz))) word_mod64"
			(proof (by lia :cert (((0 -1)) ((0 -1) (1 1))))))
		(theorem F lzPlaceNext ((L Q class)) #"pNat L /\ Q = pAdd L (ms mz) -> pAdd (pAdd u8 L) u1 = pAdd u8 Q" (proof (by lia :cert ((0 -1)))))
		(theorem F lzPlaceLow ((L Q class)) #"Q = pAdd L (ms mz) -> (paLT (pAdd u8 (pAdd L (ms mz))) word_mod64 <-> paLT (pAdd u8 Q) word_mod64)" (proof (by congr)))
		(theorem F lzTwiceDiv ((B class) (bound r set)) #"pNat B -> word_div (pMul u2 B) u2 B"
			`(!! opsUse r (La1i ,(num 0)) (Lsyl lz_cutDiv (iand
				(iand ,(nat 2) (iand anl (Lsyl lit_fin (mpbird (Lsyl bNatCong anr) ,(nat 0)))))
				(iand (mEqTrd (opsSym (Dadd02 (sylc pMulNat ,(nat 2) anl))) (opsSym (Lsyl Taddeq2 anr))) (mpbird (Lsyl word_ltCongL anr) (La1i ,(bkM-lt 0 2))))))))
		(theorem F lzTwiceHalf ((B class)) #"pNat B -> word_div (pMul u2 B) u2 B" (named 'lzTwiceDiv))
		(theorem F lzOctetSmall ((B class)) #"pNat B /\ paLT B word_mod8 -> paLT B word_mod64" (proof (by lia :cert ((0 1)))))
		(theorem F lzOctetRem ((B class)) #"pNat B /\ paLT B word_mod8 -> paRem B u100 B" `(Lmpd anr (Lmpd anl (La1i (ax_mp ,(bkM-nat 256) word_remSmall)))))
		(theorem F lzNextCat ((p b s set)) #"(x_seq p /\ word_below word_mod8 b) /\ x_seq s -> io_cat p (seq_cons b s) = io_cat (io_cat p (bytes_one b)) s"
			(let ((one `(sylc bytes_oneSeq ,(snd 'anl) ,refl)))
				`(mEqTrd (Lsyl ioCatC (iand ,refl (opsSym (Lsyl lzCatLenC (Lsyl x_seqLength ,one)))))
					(opsSym (Lsyl lz_catAssoc (iand (iand ,(fst 'anl) ,one) anr))))))

		# -- The object as the value of a name

		(def F local lzPartlyAt ((H G N D X class) (dummy o set)) wff #"E. o (X = yo_ofObj o /\ lz_partly H G N D o)")
		(theorem F lzPartlyAtE ((H G N D X class) (bound o set)) #"lzPartlyAt H G N D X -> E. o (X = yo_ofObj o /\ lz_partly H G N D o)" 'Lid)
		(theorem F lzPartlyAtI ((H G N D X class) (bound o set)) #"E. o (X = yo_ofObj o /\ lz_partly H G N D o) -> lzPartlyAt H G N D X" 'Lid)
		(theorem F lzPartlyAs ((H G N D Q class) (o set)) #"D = Q -> (lz_partly H G N D o <-> lz_partly H G N Q o)" (proof (by congr)))
		(theorem F lzObjIs ((G A X Q class)) #"X = Q -> (skv_is G A (pr yo_any X) <-> skv_is G A (pr yo_any Q))" (proof (by congr)))

		# -- `fill`

		(define fixed '(U I T P Y C L H M S V Z N D X))
		(define (any x) (str "(pr yo_any " x ")"))
		(define (word x) (str "(pr (yb_bv u40) " x ")"))
		(define (env-of . xs) (str "(sxd_from1 " (foldr (λ (x r) (str "(sxd_cons " x " " r ")")) "mz" xs) ")"))
		(define (env29 x w obj) (env-of (any x) (word w) (any obj) (any "V") (any "Z")))
		(define (goes j env n) (str "lz_goes U I T P Y C L " j " M " env " lzb_" (number->string n) " S"))
		(define (body n d) (λ (k t r j p x)
			(str "((lp_octets " t " " r " /\\ bytes_seq " r " " k ") /\\ (lz_rep Y C H " x " " t " /\\ (lzPartlyAt H " j " " n " " p " X /\\ " d " = io_cat " p " " r "))) -> "
				(goes j (env29 x (str "(pAdd u8 (x_len " p "))") "X") 29))))
		(define F (every F 'lzFill fixed '(t r j p x) (body "N" "D")))
		(define given "((lz_ready U I T P Y C L W /\\ lz_asks W S E R) /\\ (lz_world U Y C L H M Z /\\ lz_cont Y C H V E)) /\\ ((lp_bytes y e. R /\\ bytes_seq y n) /\\ paLT n u8000000)")
		(define all-k "lzFillAll U I T P Y C L H M S V Z n y X k")
		(define at-y (body "n" "y"))
		(define classes '(U I T P Y C L H M W S E R V Z class))
		(define set-hyps '((hS #"xSet S") (hE #"xSet E") (hV #"xSet V") (hZ #"xSet Z")))

		(define k29 (body-of 29))
		(define (rows env) (map (λ (e) (list (car e) (λ (d) (cadr e)) (caddr e))) env))
		(define env5 (rows (enter (list (known V) SUM (known 'hX) (known 'hV) (known 'hZ)))))
		# the parts of the context at depth D, where GIVEN is the path of the first ones
		(define (part . path) (λ (d) (apply pth (cons (up d) path))))
		(define (runtime ready) `(Lsyl anr (Lsyl lz_readyHas ,(fst ready))))
		# behind the base are the sets, `o`, what its store is, the word of the list and its first element
		(define rep-x (part 'anr 'anr 'anl))
		(define octets (part 'anr 'anl))
		(define split-y (part 'anr 'anr 'anr 'anr))
		(define (partly d) (snd (at d 2)))
		(define (whole d) (fst (at d 3)))
		(define (grown d) (snd (at d 3)))
		(define (first d) (at d 5))
		# reads of the word NAT and of a slot; IS says in the store H that they are there
		(define (load-word nat is n-set)
			(λ (k d env go) (let ((o (caddr k)))
				(run-let k BV64
					`(Lsyl (lz_opWord ,(num (caddr o)) ,(num (cadddr o)) ,n-set)
						(iand (iand ,(stores d) ,(whole d)) (iand (iand ,((seen env (caddr o)) d) ,((seen env (cadddr o)) d)) (Lmpd ,(is d) (Lsyl lzWordKeep ,(grown d))))))
					(go (put-val (cadr k) 64 nat env))))))
		(define (read-slot v sets whole grown is)
			(λ (k d env go) (let ((o (caddr k)))
				(run-let k ANY
					`(Lsyl (lz_opSlot ,(num (cadr o)) ,(num (caddr o)) ,(num v))
						(iand (iand ,(sets d) ,(whole d)) (iand (iand ,((seen env (cadr o)) d) ,((seen env (caddr o)) d)) (Lmpd ,(is d) (Lsyl lzSlotKeep ,(grown d))))))
					(go (cons (list (cadr k) (λ (d) `(La1i ,(pS ANY V))) #t) env))))))
		(define (nat-w d) `(Lsyl lz_wordNat ,(at d 4)))
		# from the start to the branch on whether the list is `()`, where BIT is by IS that its word is 5
		(define (start d once bit is go)
			((const 64 0) k29 d env5 (λ (env) ((const 64 1) (after 1 k29) d env (λ (env)
				((load-word nat-w (λ (d) (at d 4)) V) (after 2 k29) d env (λ (env) ((const 64 5) (after 3 k29) d env (λ (env)
					((equal 64 bit nat-w (lit 5) (λ (d) (is `(Lsyl lz_wordNil (iand ,(once d) (iand ,(rep-x d) ,(at d 4))))))) (after 4 k29) d env (λ (env)
						(let ((k (after 5 k29))) (branch k d env bit (go ((if (= bit 1) then else-of) k) d env))))))))))))))
		# the facts before the block, and BODY by the first element of the list
		(define (opened body)
			`(exp (!! iald g (skr_sets ,(uses '(o) `(Lsyl (!! lzPartlyAtE o) ,(pth (up 1) 'anr 'anr 'anr 'anl))
				(note `(Lsyl lz_partlyStore ,(snd 'anr)) (uses '(w) `(Lsyl (!! lz_hasWord w) ,(rep-x 3))
					`(Lmpd (Lsyl (!! lz_octetsCase b l s) ,(fst (octets 4))) ,body))))))))
		(define (seq-s d) `(Lsyl lz_listedSeq ,(pth (first d) 'anl 'anl)))
		(define (count d) `(Lsyl lzConsCount (iand (iand (iand ,(pth (first d) 'anl 'anr) ,(seq-s d)) ,(pth (first d) 'anr 'anr)) ,(snd (octets d)))))
		(define (nat-of seq) `(Lsyl bytes_nat ,seq))

		(define binders `(,classes (y n set) (X class) ,@set-hyps (hX #"xSet X")))
		(define ns '(g o w b l s))

		(theorem F lzFill0 ((U I T P Y C L H M W S E R V Z class) (y n t r h p x set) (X class) (bound g o w b l s set)
				(hS #"xSet S") (hE #"xSet E") (hV #"xSet V") (hZ #"xSet Z") (hX #"xSet X")) (str given " -> (" (at-y "mz" "t" "r" "h" "p" "x") ")")
			(let*
				((ready (part 'anl 'anl 'anl)) (state (part 'anl 'anl 'anr)) (value (part 'anl 'anr)) (once (λ (d) `(Lsyl anl (Lsyl anl (Lsyl lzWorldE ,(fst (state d)))))))
					(all-in (λ (d) `(opsSym (mEqTrd ,(split-y d) (Lsyl ioCatNil (iand (Lsyl lz_partlySeq ,(partly d)) ,(snd (first d))))))))
					(end (λ (k d env)
						(all-of '(g) `(Lsyl (lz_asksGoes hS ,BYTES hE) (iand (iand ,(ready d) ,(pth (value d) 'anl 'anl))
							(Lsyl (lz_toReturn ,(num 3) ,(num 4) ,(num 5) hX hV hZ ,BYTES hE) (iand ,(runtime (ready d))
								(iand
									(iand (Lsyl lz_worldKeep (iand (iand ,(fst (state d)) ,(grown d)) ,(whole d)))
										(iand
											(mpbird (Lsyl lzRepOther ,(fst (at d 2)))
												(Lsyl (lz_partlyWhole ,V ,V) (iand (iand (mpbid (Lsyl lzPartlyAs ,(all-in d)) ,(partly d)) ,(snd (value d))) ,(pth (value d) 'anl 'anr))))
											(Lmpd ,(snd (state d)) (Lsyl lz_contKeep ,(grown d)))))
									(iand (iand ,((seen env 3) d) ,((seen env 4) d)) ,((seen env 5) d)))))))))))
				(opened `(eord (exp ,(start 5 once 1 (λ (iff) `(mpbird ,iff ,(fst 'anr))) end))
					,(case-ex '(b l s) `(Lsyl lzNoCount (iand ,(nat-of (seq-s 5)) ,(count 5))))))))

		(define (fill-at p) `(!! lzFillAt t1 r1 h1 p1 x1 ,V ,V ,V ,p ,V))
		(define step-names '(a c e q z i t1 r1 h1 p1 x1))
		(theorem F lzFillS ((U I T P Y C L H M W S E R V Z class) (y n t r h p x k set) (X class) (bound g o w b l s a c e q z i t1 r1 h1 p1 x1 set)
				(hS #"xSet S") (hE #"xSet E") (hV #"xSet V") (hZ #"xSet Z") (hX #"xSet X"))
			(str "(" given " /\\ pNat k) /\\ " all-k " -> (" (at-y "(ms k)" "t" "r" "h" "p" "x") ")")
			(let*
				((ready (part 'anl 'anl 'anl 'anl 'anl)) (state (part 'anl 'anl 'anl 'anl 'anr)) (value (part 'anl 'anl 'anl 'anr)) (nat-k (part 'anl 'anl 'anr))
					(once (λ (d) `(Lsyl anl (Lsyl anl (Lsyl lzWorldE ,(fst (state d)))))))
					(byte (λ (d) (pth (first d) 'anl 'anr))) (pair (λ (d) (pth (first d) 'anr 'anl))) (cons-r (λ (d) (pth (first d) 'anr 'anr)))
					(nat-b (λ (d) `(word_belowNat ,(byte d)))) (low-b (λ (d) `(iand ,(nat-b d) ,(snd (byte d))))) (nat-e (λ (d) `(mpbird (Lsyl bNatCong ,(fst (at d 9))) (sylc pMulNat ,(nat 2) ,(nat-b d)))))
					(seq-p (λ (d) `(Lsyl lz_partlySeq ,(partly d)))) (nat-p (λ (d) (nat-of (seq-p d)))) (nat1 '(La1i (ax_mp pZeroNat pSuccNat)))
					(one (λ (d) `(sylc bytes_oneSeq ,(byte d) ,refl))) (seq-q (λ (d) `(sylc bytes_catSeq ,(seq-p d) ,(one d)))) (is-q (λ (d) (at d 12))) (len-q (λ (d) (at d 13)))
					(place (λ (d) `(sylc pAddNat ,(nat 8) ,(nat-p d))))
					(place2 (λ (d) `(sylc pAddNat ,(nat 8) (mpbird (Lsyl bNatCong ,(len-q d)) (sylc pAddNat ,(nat-p d) ,nat1)))))
					(low2 (λ (d) `(mpbid (Lsyl lzPlaceLow ,(len-q d)) ,(snd (at d 11)))))
					(vals (list (known V) SUM (known 'hX) (known 'hV) (known 'hZ)))
					(cond-at (λ (d) `(iand (iand ,(pth (first d) 'anl 'anl) ,(at d 10))
						(iand ,(snd (at d 8)) (iand
							(Lsyl (!! lzPartlyAtI o) ,(ex '(o) `(iand ,(fst (at d 2)) (mpbird (Lsyl lzPartlyAs ,(is-q d)) ,(snd (at d 14))))))
							(mEqTrd ,(split-y d) (mEqTrd (Lsyl ioCatC (iand ,refl ,(cons-r d))) (mEqTrd (Lsyl lzNextCat (iand (iand ,(seq-p d) ,(byte d)) ,(seq-s d)))
								(Lsyl ioCatC (iand (opsSym ,(is-q d)) ,refl))))))))))
					# behind the store of the octet
					(next (λ (k env)
						((read-slot 1 (λ (d) (at d 15)) (λ (d) (fst (at d 16))) (λ (d) (snd (at d 16))) (λ (d) (fst (at d 8)))) k 16 env (λ (env) (let ((k (after 1 k)))
							(run-let k BV64
								(word-op 'skv_opAdd (at 16 15) ((seen env 2) 16) ((seen env 7) 16) (place 16) (nat 1) (place2 16) (low2 16)
									`(mpbird (Lsyl skxRemC (Lsyl lzPlaceNext (iand ,(nat-p 16) ,(len-q 16)))) (Lsyl skxRemSelf (iand ,(place2 16) ,(low2 16)))))
								(let ((env (cons (list 16 (λ (d) `(La1i ,(pS BV64 'ldrAddSet))) #t) env)))
									(run-to 29 (map num '(15 16 3 4 5)) (map (λ (x) ((seen env x) 16)) '(15 16 3 4 5)) vals (runtime (ready 16))
										(all-of '(g) `(Lmpd ,(cond-at 16) (Lsyl ,(fill-at V) ,((part 'anl 'anr) 16))))))))))))
					(put (λ (k d env)
						((read-slot 0 stores whole grown (λ (d) (fst (at d 7)))) k d env (λ (env)
							((load-word nat-e (λ (d) (snd (at d 9))) V) (after 1 k) d env (λ (env)
								((shr nat-e nat-b (λ (d) `(Lsyl lzOctetSmall ,(low-b d))) (λ (d) `(mpbird (Lsyl lzDivOther ,(fst (at d 9))) (Lsyl lzTwiceHalf ,(nat-b d))))) (after 2 k) d env (λ (env)
									((trunc 64 nat-b nat-b (λ (d) (snd (byte d))) (λ (d) `(Lsyl lzOctetRem ,(low-b d)))) (after 3 k) d env (λ (env)
										(uses '(i) `(Lsyl (!! lz_partlyNext i ,(num 3) ,(num 2) ,(num 14)) (iand
												(iand ,(partly d) (iand ,(stores d) (iand ,(byte d) ,(fst (at d 11)))))
												(iand (iand (mpbid (Lsyl lzObjIs ,(fst (at d 2))) ,((seen env 3) d)) ,((seen env 2) d)) ,((seen env 14) d))))
											(run-do (after 4 k) (fst 'anr)
												`(skr_sets ,(note `(Lsyl lz_partlyStore ,(snd (at 15 14))) (next (after 5 k) env))))))))))))))))
				(opened `(eord (exp (Lsyl lzNoneCount (iand (iand ,(nat-k 5) ,(snd 'anr)) ,(snd (octets 5)))))
					,(case-ex '(b l s)
						(note `(Lsyl (!! lzHeadTail z ,NAT) (iand ,(rep-x 5) ,(pair 5)))
							(uses '(a) `(Lsyl (!! lzRepInE a) ,(fst 'anr)) (uses '(c) `(Lsyl (!! lzRepInE c) ,(snd (at 7 6)))
								(uses '(e) `(Lsyl (!! lzOctetOf b e t1 r1 h1 p1) (iand (iand ,(once 8) ,(byte 8)) ,(snd (at 8 7))))
									(note `(mpbid (Lsyl ioLenEq (Lsyl lzLastCount (iand (iand ,(nat-k 9) ,(nat-of (seq-s 9))) ,(count 9)))) ,(seq-s 9))
										(note `(Lsyl lzFillRoom (iand
												(iand (iand ,(nat-p 10) ,(nat-k 10)) (Lsyl lzCatCount (iand (iand ,(seq-p 10) ,(snd (octets 10))) (iand ,(split-y 10) ,(pth (value 10) 'anl 'anr)))))
												,(snd (value 10))))
											`(!! opsUse q (Lsyl (!! lzSeqIsSet z) ,(seq-q 11))
												,(note `(mEqTrd (Lsyl ioLenC anr) (Lsyl x_seqLength ,(seq-q 12)))
													(start 13 once 0 (λ (iff) `(mpbird (noteqd ,iff) (mtd (La1i ,(ne 0 1)) (exp (Lsyl lzTailNil (iand ,(pair 14) anr))))))
														put))))))))))))))
		(define F (induct F 'lzFill binders '(U I T P Y C L H M S V Z n y X) '(t r h p x) `(,@ns ,@step-names) given
			`(!! lzFill0 ,@ns hS hE hV hZ hX) `(!! lzFillS ,@ns ,@step-names hS hE hV hZ hX)))
		(theorem F lzFillHas ((U I T P Y C L H M W S E R V Z class) (y n set) (X K class)
				(hS #"xSet S") (hE #"xSet E") (hV #"xSet V") (hZ #"xSet Z") (hX #"xSet X")) (str given " -> pNat K -> lzFillAll U I T P Y C L H M S V Z n y X K")
			(with-dummies (d1 d2 d3 d4 d5 d6 d7 d8 d9 e1 e2 e3 e4 e5 e6 e7 e8 e9 f1 f2 f3 f4 f5 f6)
				'(lzFillOf hS hE hV hZ hX)))

		# -- `made-octets`

		(define kind (+ (expt 2 31) 5))
		(define heap "(pAdd u80000000 (pAdd (pMul u10 N) (Tb1 u2)))")
		(theorem F lzHeapNat ((N class)) (str "pNat N -> pNat " heap) (proof (by lia)))
		(theorem F lzHeapLow ((N class)) (str "pNat N /\\ paLT N u8000000 -> paLT " heap " word_mod64") (proof (by lia :cert ((0 16)))))
		(theorem F lzHeapSum ((N class)) (str "pNat N -> pAdd (Tb1 (Tb0 (Tb1 u10000000))) (pMul u10 N) = " heap) (proof (by lia)))
		(theorem F lzCellsLow ((N class)) #"pNat N /\ paLT N u8000000 -> paLT (pMul u10 N) word_mod64" (proof (by lia :cert ((0 16)))))
		(theorem F lzFillEnvC ((U I T P Y C L M S V Z A B Q class) (i x set))
			(str "Q = B -> (" (goes "i" (env29 "x" "Q" "A") 29) " <-> " (goes "i" (env29 "x" "B" "A") 29) ")") (proof (by congr)))
		(theorem F lzEightNone () #"pAdd u8 (x_len mz) = u8" '(Teqtr (ax_mp lzNoLen Taddeq2) lzEight0))
		(define made-text
			(str given " /\\ ((lp_octets t y /\\ lz_rep Y C H x t) /\\ (yo_makes H mz Q o j /\\ (pNat Q /\\ ~ paLT Q (pAdd u8 n)))) -> "
				(goes "j" (env-of (any "(yo_ofObj o)") (word "n") (any "x") (any "V") (any "Z")) 28)))
		(theorem F lzPartlyOther ((H G N D class) (o v set)) #"v = o -> ((yo_ofObj o = yo_ofObj v /\ lz_partly H G N D v) <-> (yo_ofObj o = yo_ofObj o /\ lz_partly H G N D o))" (proof (by congr)))
		(theorem F lzPartlyHere ((H G N D class) (o set) (bound v set)) #"lz_partly H G N D o -> lzPartlyAt H G N D (yo_ofObj o)"
			`(Lsyl (!! lzPartlyAtI v) ,(put-as 'v V `(mpbird (Lsyl lzPartlyOther anr) (iand ,refl anl)))))
		(theorem F lzMadeOctets ((U I T P Y C L H M W S E R V Z class) (Q class) (y n t x j o set) (bound g i v t1 r1 h1 p1 x1 set)
				(hS #"xSet S") (hE #"xSet E") (hV #"xSet V") (hZ #"xSet Z")) made-text
			(let*
				((k28 (body-of 28)) (ready (part 'anl 'anl 'anl)) (state (part 'anl 'anl 'anr)) (value (part 'anl 'anr)) (make (part 'anr 'anr))
					(seq-y (λ (d) (pth (value d) 'anl 'anr))) (nat-n (λ (d) (nat-of (seq-y d)))) (low-n (λ (d) `(iand ,(nat-n d) ,(snd (value d)))))
					(cells (λ (d) `(sylc pMulNat ,(nat 16) ,(nat-n d)))) (nat-w (λ (d) `(Lsyl lzHeapNat ,(nat-n d)))) (low-w (λ (d) `(Lsyl lzHeapLow ,(low-n d))))
					(env0 (rows (enter (list (known OBJ) (cons BV64 '(La1i xSetS)) (known V) (known 'hV) (known 'hZ)))))
					(vals (list (known V) (cons BV64 `(La1i ,(num 8))) (known OBJ) (known 'hV) (known 'hZ)))
					(end (λ (k env)
						(run-to 29 (map num '(3 7 1 4 5)) (map (λ (x) ((seen env x) 2)) '(3 7 1 4 5)) vals (runtime (ready 2))
							(all-of '(g) `(mpbid (La1i (ax_mp lzEightNone lzFillEnvC))
								(Lmpd
									(iand (iand ,(pth (up 2) 'anr 'anl 'anl) ,(seq-y 2)) (iand ,(pth (up 2) 'anr 'anl 'anr)
										(iand (Lsyl (!! lzPartlyHere v) ,(snd (at 2 2))) (opsSym (Lsyl ioCatNilL ,(seq-y 2))))))
									(Lsyl ,(fill-at (num 0)) (Lmpd ,(nat-n 2) (Lsyl (lzFillHas hS hE hV hZ ,OBJ) ,(pth (up 2) 'anl)))))))))))
				`(!! iald g (skr_sets
					,((const 64 0) k28 1 env0 (λ (env) ((const 64 8) (after 1 k28) 1 env (λ (env) ((const 64 kind) (after 2 k28) 1 env (λ (env)
						((shl nat-n cells (λ (d) `(Lsyl lzCellsLow ,(low-n d))) (λ (d) `(Dmulcom ,(nat-n d) ,(nat 16)))) (after 3 k28) 1 env (λ (env)
							((sum 64 (lit kind) cells nat-w low-w
									(λ (d) `(mpbird (Lsyl skxRemC (Lsyl lzHeapSum ,(nat-n d))) (Lsyl skxRemSelf (iand ,(nat-w d) ,(low-w d)))))) (after 4 k28) 1 env (λ (env)
								(uses '(i) `(Lsyl (!! lz_partlyStart i ,(num 1) ,(num 6) ,(num 10)) (iand
										(iand (iand ,(stores 1) (iand (Lsyl anl (Lsyl lzWorldE ,(fst (state 1)))) ,(fst (make 1))))
											(iand (iand ,(nat-n 1) ,(pth (make 1) 'anr 'anl)) (iand ,(pth (make 1) 'anr 'anr) (Lsyl skxBits (iand ,(nat-w 1) ,(low-w 1))))))
										(iand (iand ,((seen env 1) 1) ,((seen env 6) 1)) ,((seen env 10) 1))))
									(run-do (after 5 k28) (fst 'anr) (end (after 6 k28) env)))))))))))))))))
		(theorem F pub lz_madeOctets ((U I T P Y C L H M W S E R V Z Q class) (y n t x j o set)
				(hS #"xSet S") (hE #"xSet E") (hV #"xSet V") (hZ #"xSet Z")) made-text
			(named '(!! lzMadeOctets q1 q2 q3 q4 q5 q6 q7 q8 hS hE hV hZ)))
))
