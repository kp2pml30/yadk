# The blocks `got` and `got-fill`: the octets that a read put into the buffer become an object
(define-library (frontend lisp lower proof gets)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(frontend sx baseline proof tac)
		(only (frontend sx baseline proof exec) ANY BV64 look put-word put-test run-let run-do enter const-op test-op word-op set-of-body)
		(only (frontend lisp source machine) flat)
		(only (frontend lisp lower proof makes) run-make body-of has)
		(only (frontend lisp lower proof answers) run-to BIT pow)
		(frontend lisp dialect every)
		(prefix (only (frontend lisp lower proof oklist) F) frontend/lisp/lower/proof/oklist:)
		(prefix (only (frontend lisp lower proof partly) F) frontend/lisp/lower/proof/partly:)
		(prefix (only (frontend lisp lower proof copied) F) frontend/lisp/lower/proof/copied:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/lower/proof/gets"))
		(import-unit F frontend/lisp/lower/proof/oklist:F)
		(import-unit F frontend/lisp/lower/proof/partly:F)
		(import-unit F frontend/lisp/lower/proof/copied:F)
		(define V 'xSetS)
		(define ADD 'ldrAddSet)
		(define BV8 (pS (num 0) (num 8)))
		(define OBJ (cons ANY `(La1i ,(pS (num 1) V))))
		(define WORD (cons BV64 `(La1i ,V)))
		(define SET (cons ANY `(La1i ,V)))
		(define (after n k) (if (= n 0) k (after (- n 1) (if (eq? (car k) 'oDo) (caddr k) (cadddr k)))))
		(define (base d) (λ path (apply pth (cons (up d) path))))

		# -- The octets that the object has

		(define fits "pNat i /\\ (pNat n /\\ paLT i n)")
		(theorem F lzGetsFit ((i n set)) (str fits " -> ~ paLT n i") (proof (by lia :cert ((0 1)))))
		(theorem F lzGetsLen ((s n i set)) #"bytes_seq s n /\ (pNat i /\ paLT i n) -> x_len (seq_take s i) = i"
			'(Lsyl x_seqLength (Lsyl skmTakeSeq (iand anl (iand (Lsyl anl anr) (Lsyl lzGetsFit (iand (Lsyl anl anr) (iand (Lsyl bytes_nat anl) (Lsyl anr anr)))))))))
		(define (writes b) (str "skv_is G B (pr (yb_bv u40) (pAdd u8 " b "))"))
		(theorem F lzGetsAtC ((G B X Y class)) (str "X = Y -> (" (writes "X") " <-> " (writes "Y") ")") (proof (by congr)))
		(theorem F lzGetsLessC ((X Y N class)) #"X = Y -> (paLT X N <-> paLT Y N)" (proof (by congr)))
		(theorem F lzGetsHasC ((H G N D E class) (o set)) #"D = E -> (lz_partly H G N D o <-> lz_partly H G N E o)" (proof (by congr)))
		(define next-text
			(flat #"(lz_partly H J n (seq_take s i) o /\ ((bytes_seq s n /\ (pNat i /\ paLT i n)) /\ (xSet J /\ xSet M))) /\
				(((skv_is G A (pr yo_any (yo_ofObj o)) /\ skv_is G B (pr (yb_bv u40) (pAdd u8 i))) /\ skv_is G C (pr (yb_bv u8) b)) /\
				(bytes_at s i b /\ io_cat (seq_take s i) (mem_raw_le u1 b) = seq_take s (pAdd i u1))) ->
				E. h (skv_op P (yo_writeOctets u1 A B C) J M G mz h M /\ lz_partly H h n (seq_take s (pAdd i u1)) o)"))
		(theorem F lzGetsNext ((P H J M G A B C class) (n s i b o set) (bound h set) (hA #"xSet A") (hB #"xSet B") (hC #"xSet C")) next-text
			(let*
				((len '(Lsyl lzGetsLen (Lsyl anl (Lsyl anr anl)))) (below `(Lsyl anr (Lsyl sknBound (iand ,(pth 'anl 'anr 'anl 'anl) ,(pth 'anr 'anr 'anl))))))
				(map-ex '(h)
					`(Lsyl (!! lz_partlyNext h hA hB hC)
						(iand
							(iand ,(pth 'anl 'anl) (iand ,(pth 'anl 'anr 'anr) (iand ,below (mpbird (Lsyl lzGetsLessC ,len) ,(pth 'anl 'anr 'anl 'anr 'anr)))))
							(iand (iand ,(pth 'anr 'anl 'anl 'anl) (mpbird (Lsyl lzGetsAtC ,len) ,(pth 'anr 'anl 'anl 'anr))) ,(pth 'anr 'anl 'anr))))
					`(iand ,(fst 'anr) (mpbid (Lsyl lzGetsHasC (mEqTrd (Lsyl ioCatC (iand ,refl (opsSym (Lsyl sknLe1 (Lsyl ,below anl))))) ,(pth 'anl 'anr 'anr 'anr))) ,(snd 'anr))))))

		# -- Numbers

		(define (step k) (str "(pNat i /\\ pNat k) /\\ (pNat n /\\ pAdd i (ms k) = n) -> " k))
		(theorem F lzGetsStep ((i k n set)) (step #"(paLT i n /\ ~ i = n) /\ (pNat (pAdd i u1) /\ pAdd (pAdd i u1) k = n)") (proof (by lia :cert ((((0 1)) (lt ((0 1)))) (#false ((0 1)))))))
		(define below-n "(pNat i /\\ pNat n) /\\ (paLT i n /\\ paLT n u8000000) -> ")
		(theorem F lzGetsWide8 ((i n set)) (str below-n "paLT (pAdd u8 i) word_mod64") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzGetsWide1 ((i n set)) (str below-n "paLT (pAdd i u1) word_mod64") (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzGetsWideA ((i n a set)) #"((pNat i /\ pNat n) /\ pNat a) /\ (paLT i n /\ paLT (pAdd a n) word_mod64) -> paLT (pAdd a i) word_mod64" (proof (by lia :cert ((0 1) (1 1)))))
		(theorem F lzGetsWords ((i n a set))
			#"((pNat i /\ (pNat n /\ pNat a)) /\ paLT i n) /\ (paLT n u8000000 /\ paLT (pAdd a n) word_mod64) -> ((pNat (pAdd a i) /\ paLT (pAdd a i) word_mod64) /\ (pNat (pAdd u8 i) /\ paLT (pAdd u8 i) word_mod64)) /\ paLT (pAdd i u1) word_mod64"
			(let* ((ni (pth 'anl 'anl 'anl)) (nn (pth 'anl 'anl 'anr 'anl)) (na (pth 'anl 'anl 'anr 'anr)) (two `(iand ,ni ,nn)) (low `(iand ,two (iand ,(snd 'anl) ,(fst 'anr)))))
				`(iand (iand (iand (sylc pAddNat ,na ,ni) (Lsyl lzGetsWideA (iand (iand ,two ,na) (iand ,(snd 'anl) ,(snd 'anr)))))
						(iand (sylc pAddNat (La1i ,(bkM-nat 8)) ,ni) (Lsyl lzGetsWide8 ,low))) (Lsyl lzGetsWide1 ,low))))
		(theorem F lzGetsTurn ((i set)) #"pNat i -> pAdd i u8 = pAdd u8 i" (proof (by lia)))
		(theorem F lzGetsEnd ((i n set)) #"pNat i /\ pAdd i mz = n -> i = n" (proof (by lia :cert ((0 1)))))

		# -- `got-fill`

		(define (env-of . xs) (str "(sxd_from1 " (foldr (λ (x r) (str "(sxd_cons (pr " x ") " r ")")) "mz" xs) ")"))
		(define (word x) (str "(yb_bv u40) " x))
		(define (any x) (str "yo_any " x))
		(define (goes s c g env k) (str "lz_goes U I T P Y C L " g " M " env " " k " (lm_rt (lm_one (lp_ok (lp_bytes " s "))) " c ")"))
		(define (env47 i o n a w z) (env-of (word i) (any (str "(yo_ofObj " o ")")) (word n) (word a) (any w) (any z)))
		(define given
			(flat #"((lz_hasRuntime P /\ lz_linked Y C L) /\ lz_stops U I T P Y C L (lm_rt (lm_one (lp_ok (lp_bytes s))) c)) /\
				(((lz_world U Y C L H M z /\ lz_cont Y C H w c) /\ (bytes_seq s n /\ skm_buf M a X s)) /\ (paLT n u8000000 /\ paLT (pAdd a n) word_mod64))"))
		# `every` takes classes only, but `lz_partly` has its object as a set
		(def F local lzGetsPart ((H G N D O class) (dummy o set)) wff #"E. o (o = O /\ lz_partly H G N D o)")
		(theorem F lzGetsObjC ((H G N D class) (o p set)) #"p = o -> (lz_partly H G N D p <-> lz_partly H G N D o)" (proof (by congr)))
		(theorem F lzGetsFrom ((H G N D class) (o set) (bound p set)) #"lzGetsPart H G N D o -> lz_partly H G N D o" (uses '(p) 'Lid '(mpbid (Lsyl lzGetsObjC (Lsyl anl anr)) (Lsyl anr anr))))
		(theorem F lzGetsTo ((H G N D class) (o set) (bound p set)) #"lz_partly H G N D o -> lzGetsPart H G N D o"
			(put-as 'p V '(iand anr (mpbird (Lsyl lzGetsObjC anr) anl))))
		(define (body-text n s a w z c o)
			(λ (k g i) (str "(lzGetsPart H " g " " n " (seq_take " s " " i ") " o " /\\ (pNat " i " /\\ pAdd " i " " k " = " n ")) -> " (goes s c g (env47 i o n a w z) "lzb_47"))))
		(define fixed '(U I T P Y C L H M N S A W Z E O))
		(define F (every F 'lzGets fixed '(g i) (body-text "N" "S" "A" "W" "Z" "E" "O")))
		(define body (body-text "n" "s" "a" "w" "z" "c" "o"))
		(define k47 (body-of 47))
		(define vals47 (list WORD OBJ WORD WORD SET SET))
		(define (env8 yes?) (put-word 8 `(La1i ,(bkM-nat 8)) (put-test 7 (if yes? 1 0) (enter vals47))))
		(define (branch yes?)
			(let ((k (after 2 k47)))
				`(,(if yes? 'skr_branch1 'skr_branch0) ,(num (cadr k)) ,(set-of-body (caddr k)) ,(set-of-body (cadddr k)) ,(look (env8 yes?) 7))))
		(define (world p) (λ path (apply pth (append (list p 'anr 'anl) path))))
		(define (nat-n p) `(Lsyl bytes_nat ,((world p) 'anr 'anl)))
		(define (nat-a p) ((world p) 'anr 'anr 'anl 'anl 'anl))
		(theorem F lzGetsWhole ((s n i set) (bound q1 q2 q3 q4 set)) #"bytes_seq s n /\ i = n -> seq_take s i = s"
			`(mEqTrd (Lsyl skmSliceLenC anr) (Lsyl (Lsyl anr (!! sklWhole q1 q2 q3 q4)) anl)))
		(theorem F lzGets0 ((U I T P Y C L H M X class) (n s a w z c o g i set) (bound q p y q1 q2 q3 q4 set)) (str given " -> (" (body "mz" "g" "i") ")")
			(let*
				((k (caddr (after 2 k47))) (e (env8 #true)) (is (λ (p) `(Lsyl lzGetsEnd ,(snd p)))) (st (λ (d) `(Lsyl lz_partlyStore (Lsyl (!! lzGetsFrom q1) ,(fst (snd (up d))))))) (gv (λ (d) (fst (up d)))))
				`(exp (!! iald q (skr_sets
					,(run-let k47 BIT (test-op 'skv_opEq 'anr (look (enter vals47) 1) (look (enter vals47) 3) (pth (up 1) 'anr 'anr 'anl) (nat-n (gv 1)) `(orld (iand ,(is '(Lsyl anr anl)) ,refl)))
						(run-let (after 1 k47) BV64 (const-op 'anr 8)
							`(,@(branch #true)
								,(run-let k BV64 (const-op 'anr 2)
									(run-make 'p 'y (after 1 k) (put-word 9 `(La1i ,(bkM-nat 2)) e) (num 2) (num 8) (list OBJ SET SET) (set-of-body (body-of 48))
										(has 48 (pth (gv 1) 'anl 'anl 'anl)) (has 1 (pth (gv 1) 'anl 'anl 'anl))
										(all-of '(q) `(Lsyl lz_stopsAt ,(pth (gv 1) 'anl 'anr)))
										(all-of '(q) `(Lsyl (lz_okList ,(pS (num 1) V) ,(pS (num 4) V)) (iand ,(pth (gv 2) 'anl)
											(iand
												(iand (Lsyl lz_worldKeep (iand (iand ,((world (gv 2)) 'anl 'anl) ,(snd (st 2))) ,(fst (st 2)))) anr)
												(iand (Lmpd ,((world (gv 2)) 'anl 'anr) (Lsyl lz_contKeep ,(snd (st 2))))
													(Lsyl (lz_partlyWhole ,V ,V) (iand
														(iand (mpbid (Lsyl lzGetsHasC (Lsyl (!! lzGetsWhole q1 q2 q3 q4) (iand ,((world (gv 2)) 'anr 'anl) ,(is (snd (up 2)))))) (Lsyl (!! lzGetsFrom q1) ,(fst (snd (up 2))))) ,(pth (gv 2) 'anr 'anr 'anl))
														,((world (gv 2)) 'anr 'anl))))))))))))))))))
		(theorem F lzGetsS ((U I T P Y C L H M X class) (n s a w z c o g i k set) (bound q b h g1 i1 q1 set)) (str "(" given " /\\ pNat k) /\\ " "lzGetsAll U I T P Y C L H M n s a w z c o k" " -> (" (body "(ms k)" "g" "i") ")")
			(let*
				((else (cadddr (after 2 k47))) (gv (λ (d) (pth (up d) 'anl 'anl 'anl))) (ant (λ (d . path) (apply pth (append (list (up d) 'anr) path))))
					(seq (λ (d) ((world (gv d)) 'anr 'anl))) (nat-i (λ (d) (ant d 'anr 'anl)))
					(steps (λ (d . path) (apply pth (cons (at d 1) path)))) (wide (λ (d . path) (apply pth (cons (at d 2) path)))) (octet (λ (d . path) (apply pth (cons (at d 3) path))))
					(e8 (env8 #false)) (sum (λ (n set env) (cons (list n `(La1i ,(pS BV64 set)) #t) env)))
					(e9 (sum 9 ADD e8)) (e10 (cons (list 10 `(La1i ,(pS BV8 V)) #t) e9)) (e11 (sum 11 ADD e10)) (e13 (sum 13 ADD (put-word 12 `(La1i ,(bkM-nat 1)) e11)))
					(self (λ (p) `(Lsyl skxRemSelf ,p))))
				`(exp ,(note `(Lsyl lzGetsStep (iand (iand ,(nat-i 0) ,(pth (up 0) 'anl 'anl 'anr)) (iand ,(nat-n (gv 0)) ,(ant 0 'anr 'anr))))
					(note `(Lsyl lzGetsWords (iand (iand (iand ,(nat-i 1) (iand ,(nat-n (gv 1)) ,(nat-a (gv 1)))) ,(steps 1 'anl 'anl)) ,(pth (gv 1) 'anr 'anr)))
						(uses '(b) `(Lsyl (!! lz_octetNext b) (iand ,(seq 2) (iand ,(nat-i 2) ,(steps 2 'anl 'anl))))
							`(!! iald q (skr_sets
								,(run-let k47 BIT (test-op 'skv_opEq (at 4 4) (look (enter vals47) 1) (look (enter vals47) 3) (nat-i 4) (nat-n (gv 4)) `(orrd (iand ,(steps 4 'anl 'anr) ,refl)))
									(run-let (after 1 k47) BV64 (const-op (at 4 4) 8)
										`(,@(branch #false)
											,(run-let else BV64
												(word-op 'skv_opAdd (at 4 4) (look e8 4) (look e8 1) (nat-a (gv 4)) (nat-i 4) (wide 4 'anl 'anl 'anl) (wide 4 'anl 'anl 'anr) (self (wide 4 'anl 'anl)))
												(run-let (after 1 else) BV8
													`(Lsyl (skv_opLoad ,(num 9) ,(num 1) ,(num 8) skn8Is) (iand ,(at 4 4)
														(iand (iand ,(look e9 9) (Lsyl skn_load (iand ,((world (gv 4)) 'anr 'anr) ,(octet 4 'anl 'anl)))) (iand (La1i ,ADD) (La1i ,V)))))
													(run-let (after 2 else) BV64
														(word-op 'skv_opAdd (at 4 4) (look e10 1) (look e10 8) (nat-i 4) `(La1i ,(bkM-nat 8)) (wide 4 'anl 'anr 'anl) (wide 4 'anl 'anr 'anr)
															`(mpbird (Lsyl skxRemC (Lsyl lzGetsTurn ,(nat-i 4))) ,(self (wide 4 'anl 'anr))))
														(uses '(h) `(Lsyl (!! lzGetsNext h ,(num 2) ,(num 11) ,(num 10))
																(iand
																	(iand (Lsyl (!! lzGetsFrom q1) ,(ant 4 (quote anl))) (iand (iand ,(seq 4) (iand ,(nat-i 4) ,(steps 4 'anl 'anl))) ,(at 4 4)))
																	(iand (iand (iand ,(look e11 2) ,(look e11 11)) ,(look e11 10)) (iand ,(octet 4 'anl 'anl) ,(octet 4 'anr)))))
															(run-do (after 3 else) (fst (at 5 5))
																`(skr_sets ,(run-let (after 4 else) BV64 (const-op (at 6 6) 1)
																	(run-let (after 5 else) BV64
																		(word-op 'skv_opAdd (at 6 6) (look (cdr e13) 1) (look (cdr e13) 12) (nat-i 6) `(La1i ,(bkM-nat 1)) (steps 6 'anr 'anl) (wide 6 'anr)
																			(self `(iand ,(steps 6 'anr 'anl) ,(wide 6 'anr))))
																		(run-to 47 (map num '(13 2 3 4 5 6)) (map (λ (x) (look e13 x)) '(13 2 3 4 5 6)) (cons (cons BV64 `(La1i ,ADD)) (cdr vals47))
																			(pth (gv 6) 'anl 'anl 'anl)
																			(all-of '(q) `(Lmpd (iand (Lsyl (!! lzGetsTo q1) ,(snd (at 6 5))) ,(steps 6 'anr))
																				(Lsyl (!! lzGetsAt g1 i1 ,V ,ADD) ,(pth (up 6) 'anl 'anr))))))))))))))))))))))))
		(define F (induct F 'lzGets '((U I T P Y C L H M X class) (n s a w z c o set)) '(U I T P Y C L H M n s a w z c o) '(g i) '(q p y q1 q2 q3 q4 b h g1 i1) given
			'(!! lzGets0 q p y q1 q2 q3 q4) '(!! lzGetsS q b h g1 i1 q1)))

		# -- `got`

		(define kind (+ (expt 2 31) 5))
		(theorem F lzGetsNone ((s n set) (bound q1 q2 set)) #"bytes_seq s n -> mz = seq_take s mz"
			`(opsSym (Lsyl (!! skmNil q1 q2) (Lsyl skmTakeSeq (iand Lid (iand (La1i ,(bkM-nat 0)) (Lsyl lzNoneBelow bytes_nat)))))))
		(theorem F lzGetsShl ((T class) (n set)) #"pMul n u10 = T /\ (pNat T /\ paLT T word_mod64) -> paRem (pMul n (pow2 u4)) (pow2 u40) T"
			`(mpbird (Lsyl skxRemC (mEqTrd (La1i (Tmuleq2 ,(pow 4))) anl)) (Lsyl skxRemSelf anr)))
		(define bytes-word "pAdd u80000000 (pAdd (pMul u10 n) (Tb1 u2))")
		(theorem F lzGetsWord16 ((n set)) #"pNat n /\ paLT n u8000000 -> paLT (pMul n u10) word_mod64" (proof (by lia :cert ((0 16)))))
		(theorem F lzGetsWordLow ((n set)) (str "pNat n /\\ paLT n u8000000 -> paLT (" bytes-word ") word_mod64") (proof (by lia :cert ((0 16)))))
		(theorem F lzGetsWordIs ((n set)) (str "pNat n -> pAdd (Tb1 (Tb0 (Tb1 u10000000))) (pMul n u10) = " bytes-word) (proof (by lia)))
		(theorem F lzGetsWord ((n set))
			(str "pNat n /\\ paLT n u8000000 -> ((pNat (pMul n u10) /\\ paLT (pMul n u10) word_mod64) /\\ (pNat (" bytes-word ") /\\ paLT (" bytes-word ") word_mod64)) /\\ pAdd (Tb1 (Tb0 (Tb1 u10000000))) (pMul n u10) = " bytes-word)
			(let ((nat (λ (x) `(La1i ,(bkM-nat x)))))
				`(iand (iand (iand (sylc pMulNat anl ,(nat 16)) lzGetsWord16)
						(iand (sylc pAddNat ,(nat (expt 2 31)) (sylc pAddNat (sylc pMulNat ,(nat 16) anl) ,(nat 5))) lzGetsWordLow)) (Lsyl lzGetsWordIs anl))))
		(define got-given (str "(" given ") /\\ ((pNat Q /\\ ~ paLT Q (pAdd u8 n)) /\\ yo_makes H mz Q o j)"))
		(define env46 (env-of (any "(yo_ofObj o)") (word "n") (word "a") (any "w") (any "z")))
		(define got-text (str got-given " -> " (goes "s" "c" "j" env46 "lzb_46")))
		(define k46 (body-of 46))
		(theorem F lzGetsHas ((U I T P Y C L H M X class) (n s a w z c o k set)) (str given " -> pNat k -> lzGetsAll U I T P Y C L H M n s a w z c o k") (named (quote lzGetsOf)))
		(theorem F lzGets ((U I T P Y C L H M X Q class) (j o n s a w z c set) (bound r h q1 q2 g1 i1 set)) got-text
			(let*
				((gv (λ (d) (pth (up d) 'anl))) (new (λ (d . path) (apply pth (append (list (up d) 'anr) path)))) (nw (λ (d . path) (apply pth (cons (at d 1) path))))
					(e7 (put-word 7 `(La1i ,(bkM-nat kind)) (put-word 6 `(La1i ,(bkM-nat 0)) (enter (list OBJ WORD WORD SET SET)))))
					(e8 (λ (d) (put-word 8 (nw d 'anl 'anl 'anl) e7))) (e9 (λ (d) (put-word 9 (nw d 'anl 'anr 'anl) (e8 d)))))
				(note `(Lsyl lzGetsWord (iand ,(nat-n (gv 0)) ,(pth (gv 0) 'anr 'anr 'anl)))
					`(!! iald r (skr_sets
						,(run-let k46 BV64 (const-op (at 2 2) 0) (run-let (after 1 k46) BV64 (const-op (at 2 2) kind)
							(run-let (after 2 k46) BV64
								`(Lsyl (skv_opShl ,(num 4) ,(num 64)) (iand ,(at 2 2) (iand (iand ,(look e7 2) ,(nat-n (gv 2))) (iand (Lsyl skxBits ,(nw 2 'anl 'anl)) (Lsyl lzGetsShl (iand ,refl ,(nw 2 'anl 'anl)))))))
								(run-let (after 3 k46) BV64
									(word-op 'skv_opAdd (at 2 2) (look (e8 2) 7) (look (e8 2) 8) `(La1i ,(bkM-nat kind)) (nw 2 'anl 'anl 'anl) (nw 2 'anl 'anr 'anl) (nw 2 'anl 'anr 'anr)
										`(mpbird (Lsyl skxRemC ,(nw 2 'anr)) (Lsyl skxRemSelf ,(nw 2 'anl 'anr))))
									(uses '(h) `(Lsyl (!! lz_partlyStart h ,(num 1) ,(num 6) ,(num 9))
											(iand
												(iand (iand ,(at 2 2) (iand (Lsyl anl (Lsyl lzWorldE ,((world (gv 2)) 'anl 'anl))) ,(new 2 'anr)))
													(iand (iand ,(nat-n (gv 2)) ,(new 2 'anl 'anl)) (iand ,(new 2 'anl 'anr) (Lsyl skxBits ,(nw 2 'anl 'anr)))))
												(iand (iand ,(look (e9 2) 1) ,(look (e9 2) 6)) ,(look (e9 2) 9))))
										(run-do (after 4 k46) (fst (at 3 3))
											(run-to 47 (map num '(6 1 2 3 4 5)) (map (λ (x) (look (e9 3) x)) '(6 1 2 3 4 5)) (cons (cons BV64 `(La1i ,(num 0))) (cdr vals47))
												(pth (gv 3) 'anl 'anl 'anl)
												(all-of '(r) `(Lmpd
														(iand (Lsyl (!! lzGetsTo q1) (mpbid (Lsyl lzGetsHasC (Lsyl (!! lzGetsNone q1 q2) ,((world (gv 3)) 'anr 'anl))) ,(snd (at 3 3))))
															(iand (La1i ,(bkM-nat 0)) (Lsyl lzCopyZero ,(nat-n (gv 3)))))
														(Lsyl (!! lzGetsAt g1 i1 ,V ,(num 0)) (Lmpd ,(nat-n (gv 3)) (Lsyl lzGetsHas ,(gv 3))))))))))))))))))
		(theorem F pub lz_got ((U I T P Y C L H M X Q class) (j o n s a w z c set)) got-text (named 'lzGets))
))
