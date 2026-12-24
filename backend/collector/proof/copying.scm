# The loop that copies the octets of an object keeps its invariant, and makes the copy whole
(define-library (backend collector proof copying)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (model amd64 mem sem) bkM-nat)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) all inst)
		(prefix (only (backend collector proof both) F) backend/collector/proof/both:)
		(prefix (only (backend collector proof turned) F) backend/collector/proof/turned:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/copying"))
		(import-unit F backend/collector/proof/both:F)
		(import-unit F backend/collector/proof/turned:F)
		(define str string-append)
		(define eight `(La1i ,(bkM-nat 8)))
		(define zero '(La1i pZeroNat))
		(define (note p body) `(Lmpd ,p (exp ,body)))
		(define (uses names p body) `(Lmpd ,p ,(elim names body)))

		# --Tuples and folded parts
		(define params "M W L C A I F O P T E X Y S G J V N H Q R K Z")
		(define copying (str "cgm_copying " params))
		(define (copy-at u x y n) (str "cgm_copyAt " params " " u " " x " " y " " n))
		(theorem F cgv_copyC ((M W L C A I F O P T E X Y S G J V N H Q R K Z U class) (u x y n set)) (str "n = U -> (" (copy-at "u" "x" "y" "n") " <-> " (copy-at "u" "x" "y" "U") ")") (proof (by congr)))
		(theorem F cgv_copyTuple ((M W L C A I F O P T E X Y S G J V N H Q R K Z U class) (u x y set) (bound n set) (hK #"xSet U"))
			(str "pr u (pr x (pr y U)) e. " copying " -> " (copy-at "u" "x" "y" "U"))
			`(Lsyl (!! eex n (imp (bi1d cgv_copyC))) (bi1i (!! cgm_copyIn n hK))))
		(theorem F cgv_copyBack ((M W L C A I F O P T E X Y S G J V N H Q R K Z class) (u x y n set) (bound m set))
			(str (copy-at "u" "x" "y" "n") " -> pr u (pr x (pr y n)) e. " copying)
			`(Lsyl (bi2i (!! cgm_copyIn m ,V)) (!! xPut m ,V (iand anr (mpbird (Lsyl cgv_copyC anr) anl)))))
		(define (state u w x y n)
			(str "(cgm_going M W L C A I F O P T E X Y S G J V N " u " " w #" /\ cgc_hole I F X Y H Q R K Z) /\ ((cgc_sent " w #" L F X Z R /\ cgc_word " w
				#" (pAdd X (pMul u8 R)) H) /\ cgm_octets (cgm_behind Q R) (cgm_behind X R) K " w " " x " " y " " n ")"))
		(theorem F cgv_copyE ((M W L C A I F O P T E X Y S G J V N H Q R K Z u x y n class) (bound w set)) (str (copy-at "u" "x" "y" "n") " -> E. w (" (state "u" "w" "x" "y" "n") ")") 'Lid)
		(theorem F cgv_copyI ((M W L C A I F O P T E X Y S G J V N H Q R K Z u x y n class) (bound w set)) (str "E. w (" (state "u" "w" "x" "y" "n") ") -> " (copy-at "u" "x" "y" "n")) 'Lid)
		(define copied #"E. j ((pNat j /\ bytes_slice w Q j = bytes_slice w D j) /\ ((pAdd Q j = x /\ pAdd D j = y) /\ pAdd j (pMul u8 n) = K))")
		(theorem F cgv_octetsE ((Q D K w x y n class) (bound j set)) (str "cgm_octets Q D K w x y n -> " copied) 'Lid)
		(theorem F cgv_octetsI ((Q D K w x y n class) (bound j set)) (str copied " -> cgm_octets Q D K w x y n") 'Lid)
		(define hole-parts
			#"((pr v n e. F /\ cgc_obj I v R b s d) /\ ((cgc_head R b H /\ cgc_round b K) /\ ((obl_region v R K Q Y /\ obl_region n R K X Y) /\ Z = cgc_turned R s)))")
		(theorem F cgv_holeE ((I F X Y H Q R K Z class) (bound v n b s d set)) (str "cgc_hole I F X Y H Q R K Z -> E. v E. n E. b E. s E. d " hole-parts) 'Lid)

		# --Where the object and its copy are
		(theorem F cgv_apartIn ((I O P R Q Y class) (bound v b s d set)) #"cgc_apart I O P -> cgc_obj I v R b s d /\ cgc_tile v R b Q Y -> ~ paLT Q O /\ ~ paLT P (pAdd Q Y)"
			(let ((nat (λ (d . path) (apply pth (cons `(Lsyl cgi_tileNat ,(pth (up d) 'anr 'anr)) path)))) (eq (λ (i) (snd (at 3 i)))))
				(named `(exp (!! opsUseNat r0 ,(nat 0 'anl 'anr) (!! opsUseNat q0 ,(nat 1 'anr 'anl) (!! opsUseNat m0 ,(nat 2 'anr 'anr)
					(mpbid (aneqd (noteqd ,(congr 'congr_paLT (eq 2) same)) (noteqd ,(congr 'congr_paLT same (congr 'congr_pAdd (eq 2) (eq 3)))))
						,(mps '(!! cgi_apartIn v r0 b s d q0 m0) (pth (up 3) 'anl) `(iand
							(mpbird ,(congr 'congr_cgc_obj same same (eq 1) same same same) ,(pth (up 3) 'anr 'anl))
							(mpbird ,(congr 'congr_cgc_tile same (eq 1) same (eq 2) (eq 3)) ,(pth (up 3) 'anr 'anr))))))))))))
		(theorem F cgv_objFills ((I R class) (bound v b s d set)) #"cgc_sound I -> cgc_obj I v R b s d /\ pNat R -> cgc_fills s R"
			(named `(exp (!! opsUseNat r0 anrr (mpbid ,(congr 'congr_cgc_fills same '(Lsyl anr anr))
				,(fst (mps '(!! cgs_objSome v r0 b s d) 'anll `(mpbird ,(congr 'congr_cgc_obj same same '(Lsyl anr anr) same same same) ,(pth (up 1) 'anr 'anl)))))))))
		(theorem F cgv_tileI ((V R B K Q N class)) #"cgc_round B K /\ obl_region V R K Q N -> cgc_tile V R B Q N"
			(let ((eq '(Lsyl anr anr)))
				(named `(!! opsUseNat c0 (Lsyl cgi_roundNat anl) (Lsyl (!! cgi_tileI c0) (iand (mpbird ,(congr 'congr_cgc_round same eq) anll)
					(mpbird ,(congr 'congr_obl_region same same eq same same) anlr)))))))
		(define held #"cgc_inv U L C A I F O P T E X Y S G /\ cgc_hole I F X Y H Q R K Z")
		(define places
			#"((pNat R /\ pNat K) /\ (pNat Q /\ (pNat X /\ pNat Y))) /\ ((~ paLT Q O /\ ~ paLT P (pAdd Q Y)) /\ ((~ paLT X T /\ ~ paLT E (pAdd X Y)) /\ Y = pAdd (pAdd (pMul u8 R) u8) K))")
		(define ends #"((pNat O /\ pNat P) /\ (pNat T /\ pNat E))")
		(theorem F cgv_newEnd ((X Y S G T E class)) #"((pNat X /\ pNat Y) /\ (pAdd X Y = S /\ (~ paLT X T /\ ~ paLT G S))) /\ ((pNat G /\ ~ paLT E G) /\ pNat E) -> ~ paLT E (pAdd X Y)" (proof (by lia :cert ((0 1) (2 1) (3 1)))))
		(theorem F cgv_regionLen ((V R K X Y class)) #"obl_region V R K X Y -> Y = pAdd (pAdd (pMul u8 R) u8) K" (proof (by lia :cert ((0 -1) (1 1)))))
		(theorem F cgv_places ((U L C A I F O P T E X Y S G H Q R K Z class)) (str held " -> " places)
			(let* ((hole (λ path (apply pth (cons (at 1 1) path)))) (inv (λ (what) `(Lsyl ,what (Lsyl anl ,(up 1))))) (regs (λ path (apply hole (append '(anr anr anl) path)))))
				(named (uses '(v n b s d) '(Lsyl (!! cgv_holeE v n b s d) anr) `(iand
					(iand (iand ,(regs 'anl 'anl 'anl 'anr) ,(regs 'anl 'anl 'anr 'anl)) (iand (Lsyl anl (Lsyl obl_regionNat ,(regs 'anl))) (Lsyl obl_regionNat ,(regs 'anr))))
					(iand ,(mps '(!! cgv_apartIn v b s d) (inv '(Lsyl cgi_apart cgi_facts)) `(iand ,(hole 'anl 'anr) (Lsyl cgv_tileI (iand ,(hole 'anr 'anl 'anr) ,(regs 'anl)))))
						(iand (iand ,(inv '(Lsyl anl (Lsyl anr (Lsyl anr cgi_places))))
								(Lsyl cgv_newEnd (iand ,(inv 'cgi_places) (iand ,(inv '(Lsyl (!! cgk_room k) (!! cgi_free k))) ,(inv '(Lsyl anr (Lsyl anr (Lsyl cgk_ends cgi_halves))))))))
							(Lsyl cgv_regionLen ,(regs 'anr)))))))))
		(theorem F cgv_holeFills ((U L C A I F O P T E X Y S G H Q R K Z class)) (str held " -> cgc_fills Z R")
			(let ((hole (λ path (apply pth (cons (at 1 1) path)))))
				(named (uses '(v n b s d) '(Lsyl (!! cgv_holeE v n b s d) anr) `(mpbird ,(congr 'congr_cgc_fills (hole 'anr 'anr 'anr) same)
					(Lsyl cgv_turnedFills (iand ,(mps '(!! cgv_objFills v b s d) `(Lsyl (Lsyl cgi_sound cgi_facts) (Lsyl anl ,(up 1))) `(iand ,(hole 'anl 'anr) ,(hole 'anr 'anr 'anl 'anl 'anl 'anl 'anr)))
						,(hole 'anr 'anr 'anl 'anl 'anl 'anl 'anr))))))))

		# --The windows behind the counts, `a` in the object and `b` in the copy
		(define (behind q) (str "(pAdd (pAdd " q #" (pMul u8 R)) u8)"))
		(define a (behind "Q"))
		(define b (behind "X"))
		(define slots #"(pAdd X (pMul u8 R))")
		(theorem F cgv_behindNat ((Q X R class)) (str #"pNat R /\ (pNat Q /\ pNat X) -> (pNat " a #" /\ pNat " b #") /\ pNat " slots) (proof (by lia)))
		(theorem F cgv_behindIn ((O P T E X Y Q R K class))
			(str ends #" /\ (" places #") -> (~ paLT " a #" O /\ ~ paLT P (pAdd " a #" K)) /\ (~ paLT " b #" T /\ ~ paLT E (pAdd " b " K))")
			(proof (by lia :cert ((((1 1)) ((0 -1) (2 1))) (((3 1)) ((4 1) (0 -1)))))))
		(theorem F cgv_nextNum ((A B J N X Y K class))
			(str #"((pNat A /\ pNat B) /\ (pNat J /\ pNat N)) /\ ((pAdd A J = X /\ pAdd B J = Y) /\ pAdd J (pMul u8 (ms N)) = K) -> "
				#"((~ X = pAdd A K /\ (pNat X /\ pNat Y)) /\ ((~ paLT X A /\ ~ paLT (pAdd A K) (pAdd X u8)) /\ (~ paLT Y B /\ ~ paLT (pAdd B K) (pAdd Y u8)))) /\ "
				#"((pAdd A (pAdd J u8) = pAdd X u8 /\ pAdd B (pAdd J u8) = pAdd Y u8) /\ pAdd (pAdd J u8) (pMul u8 N) = K)")
			(proof (by lia :cert ((((lt ((0 -1) (2 1))) #false) ((((0 1)) ((0 -1) (2 1))) (((1 1)) ((1 -1) (2 1))))) ((((0 1)) ((1 1))) ((2 1)))))))
		# a word of a window that is in a half
		(theorem F cgv_inHalf ((O P A K X class)) #"((pNat O /\ pNat P) /\ (pNat A /\ pNat K)) /\ ((pNat X /\ (~ paLT X A /\ ~ paLT (pAdd A K) (pAdd X u8))) /\ (~ paLT A O /\ ~ paLT P (pAdd A K))) -> ~ paLT X O /\ ~ paLT P (pAdd X u8)"
			(proof (by lia :cert (((2 1) (0 1)) ((1 1) (3 1))))))
		(theorem F cgv_nextBits ((P X class)) #"(pNat X /\ pNat P) /\ (~ paLT P (pAdd X u8) /\ ~ paLT u800000000000 P) -> pNat (pAdd X u8) /\ paLT (pAdd X u8) u1000000000000" (proof (by lia :cert (#false ((0 1) (1 1))))))
		(theorem F cgv_nextSum ((P X Z class)) #"Z = pAdd X u8 -> (pNat X /\ pNat P) /\ (~ paLT P (pAdd X u8) /\ ~ paLT u800000000000 P) -> cgr_sum X u8 Z"
			`(exp (iand (opsSym anl) (Lsyl obl_bits48 (mpbird (aneqd (Lsyl bNatCong anl) ,(congr 'congr_paLT 'anl same)) (Lsyl cgv_nextBits anr))))))
		(theorem F cgv_inCopy_ ((X Y R K D class))
			(str #"((pNat R /\ pNat K) /\ (pNat X /\ (pNat Y /\ Y = pAdd (pAdd (pMul u8 R) u8) K))) /\ (pNat D /\ (~ paLT D " b #" /\ ~ paLT (pAdd " b #" K) (pAdd D u8))) -> "
				#"((pNat D /\ pNat u8) /\ (~ paLT D X /\ ~ paLT (pAdd X Y) (pAdd D u8))) /\ (~ paLT D " slots #" /\ ~ paLT D (pAdd " slots " u8))")
			(proof (by lia :cert ((#false (((1 1)) ((2 1) (0 -1)))) (((1 1)) ((1 1)))))))
		(theorem F cgv_inCopy ((X Y R K D class))
			(str #"((pNat R /\ pNat K) /\ (pNat X /\ (pNat Y /\ Y = pAdd (pAdd (pMul u8 R) u8) K))) /\ (pNat D /\ (~ paLT D " b #" /\ ~ paLT (pAdd " b #" K) (pAdd D u8))) -> "
				#"obl_within D u8 X Y /\ (obl_clear X (pMul u8 R) D u8 /\ obl_clear D u8 " slots " u8)")
			'(Lsyl (iand anl (iand (orld anrl) (orrd anrr))) cgv_inCopy_))
		(theorem F cgv_offRoots ((B J N T D class)) #"((pNat T /\ pNat D) /\ (pNat B /\ pNat N)) /\ (obl_within J (pMul u8 N) B u10000 /\ (~ paLT T (pAdd B u10000) /\ ~ paLT D T)) -> ~ paLT D (pAdd J (pMul u8 N))" (proof (by lia :cert ((1 1) (2 1) (3 1)))))
		(theorem F cgv_oldFirst ((O E A Y class)) #"((pNat O /\ pNat E) /\ (pNat A /\ pNat Y)) /\ (~ paLT O E /\ (~ paLT A O /\ ~ paLT E (pAdd Y u8))) -> ~ paLT A (pAdd Y u8)" (proof (by lia :cert ((2 1) (0 1) (1 1)))))
		(theorem F cgv_newFirst ((T P A K Y class)) #"((pNat T /\ pNat P) /\ (pNat Y /\ (pNat A /\ pNat K))) /\ (~ paLT T P /\ (~ paLT P (pAdd A K) /\ ~ paLT Y T)) -> ~ paLT Y (pAdd A K)" (proof (by lia :cert ((1 1) (0 1) (2 1)))))
		(theorem F cgv_halvesApart ((O P T E A K Y class))
			(str "((" ends #" /\ (pNat Y /\ (pNat A /\ pNat K))) /\ (~ paLT O E \/ ~ paLT T P)) /\ ((~ paLT A O /\ ~ paLT P (pAdd A K)) /\ (~ paLT Y T /\ ~ paLT E (pAdd Y u8))) -> obl_clear Y u8 A K")
			(let ((nat (λ path (apply pth (append '(anl anl anl) path)))) (old (λ (s) (pth 'anl 'anr 'anl s))) (new (λ (s) (pth 'anl 'anr 'anr s))))
				`(Lmpd (Lsyl anr anl) (eord
					(exp (orld (Lsyl cgv_oldFirst (iand (iand (iand ,(nat 'anl 'anl 'anl) ,(nat 'anl 'anr 'anr)) (iand ,(nat 'anr 'anr 'anl) ,(nat 'anr 'anl))) (iand anr (iand ,(old 'anl) ,(new 'anr)))))))
					(exp (orrd (Lsyl cgv_newFirst (iand (iand (iand ,(nat 'anl 'anr 'anl) ,(nat 'anl 'anl 'anr)) ,(nat 'anr)) (iand anr (iand ,(old 'anr) ,(new 'anl)))))))))))

		# --Reads
		(theorem F cgv_loadSome ((U Q class) (bound c set)) #"mem_raw_readable U Q u8 -> E. c (yb_bits u40 c /\ mem_raw_loadRel U Q u8 c)"
			`(Lmpd (!! obl_wordOf c) (!! eximd c (exp (iand anrl (iand (iand (orrd ,same) anl) (iand (Lsyl cgw_bits anrl) anrr)))))))
		(define halves #"E. n E. m (((pNat O /\ pNat n) /\ (pNat T /\ pNat m)) /\ (((pAdd O n = P /\ pAdd T m = E) /\ (~ paLT m n /\ cgc_off O n T E)) /\ ((mem_raw_readable U O n /\ mem_raw_readable U T m) /\ (~ paLT T C /\ ~ paLT u800000000000 E))))")
		(theorem F cgv_halvesE ((U C O P T E class) (bound n m set)) (str "cgc_halves U C O P T E -> " halves) 'Lid)
		(define (read-in s)
			(let ((part (λ path (apply pth (cons (at 1 1) path)))))
				`(exp ,(uses '(n m) '(Lsyl (!! cgv_halvesE n m) anl) (mps 'abp_winRead (part 'anl s 'anl) (pth (up 1) 'anr 'anl 'anl) (pth (up 1) 'anr 'anl 'anr) (pth (up 1) 'anr 'anr 'anl)
					`(mpbird (noteqd ,(congr 'congr_paLT (part 'anr 'anl 'anl s) same)) ,(pth (up 1) 'anr 'anr 'anr)) (part 'anr 'anr 'anl s))))))
		(theorem F cgv_readOld ((U C O P T E D N class)) #"cgc_halves U C O P T E -> (pNat D /\ pNat N) /\ (~ paLT D O /\ ~ paLT P (pAdd D N)) -> mem_raw_readable U D N" (named (read-in 'anl)))
		(theorem F cgv_readNew ((U C O P T E D N class)) #"cgc_halves U C O P T E -> (pNat D /\ pNat N) /\ (~ paLT D T /\ ~ paLT E (pAdd D N)) -> mem_raw_readable U D N" (named (read-in 'anr)))

		# --1 word more is the same
		(theorem F cgv_sliceC ((U A B K class)) #"A = B -> bytes_slice U A K = bytes_slice U B K" (proof (by congr)))
		(theorem F cgv_sliceC2 ((U V A B J K class)) #"J = K -> (bytes_slice U A J = bytes_slice V B J <-> bytes_slice U A K = bytes_slice V B K)" (proof (by congr)))
		(theorem F cgv_firstIn_ ((A J class)) #"pNat A /\ pNat J -> (pNat A /\ pNat J) /\ (~ paLT A A /\ ~ paLT (pAdd A (pAdd J u8)) (pAdd A J))" (proof (by lia)))
		(theorem F cgv_firstIn ((A J class)) #"pNat A /\ pNat J -> obl_within A J A (pAdd J u8)" 'cgv_firstIn_)
		(theorem F cgv_lastIn_ ((A J X class)) #"(pNat A /\ pNat J) /\ (pNat X /\ pAdd A J = X) -> (pNat X /\ pNat u8) /\ (~ paLT X A /\ ~ paLT (pAdd A (pAdd J u8)) (pAdd X u8))" (proof (by lia :cert (#false (((0 1)) ((0 -1)))))))
		(theorem F cgv_lastIn ((A J X class)) #"(pNat A /\ pNat J) /\ (pNat X /\ pAdd A J = X) -> obl_within X u8 A (pAdd J u8)" 'cgv_lastIn_)
		(theorem F cgv_behindIt ((B J Y class)) #"(pNat B /\ pNat J) /\ pAdd B J = Y -> ~ paLT Y (pAdd B J)" (proof (by lia :cert ((0 1)))))
		(theorem F cgv_octetsNext ((U W A B J X Y C class))
			(str #"(((pNat A /\ pNat B) /\ (pNat J /\ (pNat X /\ pNat Y))) /\ (bytes_slice U A J = bytes_slice U B J /\ (pAdd A J = X /\ pAdd B J = Y))) /\ "
				#"((mem_raw_loadRel U X u8 C /\ mem_raw_storeRel U Y u8 C W) /\ obl_clear Y u8 A (pAdd J u8)) -> bytes_slice W A (pAdd J u8) = bytes_slice W B (pAdd J u8)")
			(let* ((nat (λ path (apply pth (append '(anl anl) path)))) (na (nat 'anl 'anl)) (nb (nat 'anl 'anr)) (nj (nat 'anr 'anl)) (nx (nat 'anr 'anr 'anl)) (ny (nat 'anr 'anr 'anr))
					(sum-a (pth 'anl 'anr 'anr 'anl)) (sum-b (pth 'anl 'anr 'anr 'anr)) (load (pth 'anr 'anl 'anl)) (store (pth 'anr 'anl 'anr))
					(kept (λ (n clear) `(Lsyl cgc_storeSlice (iand ,store (iand (iand ,ny ,n) ,clear)))))
					(clear (λ (in) (mps 'obl_clearIn `(iand (iand ,ny ,eight) (iand ,na (sylc pAddNat ,nj ,eight))) `(Lsyl obl_withinAll (iand ,ny ,eight)) in (snd 'anr)))))
				`(Lsyl cgc_join (iand (iand (iand ,na ,nb) (iand ,nj ,eight)) (iand
					(mEqTrd ,(kept na (clear `(Lsyl cgv_firstIn (iand ,na ,nj)))) (mEqTrd ,(pth 'anl 'anr 'anl)
						(opsSym ,(kept nb `(orrd (Lsyl cgv_behindIt (iand (iand ,nb ,nj) ,sum-b)))))))
					(mEqTrd (Lsyl cgv_sliceC ,sum-a) (mEqTrd ,(kept nx (clear `(Lsyl cgv_lastIn (iand (iand ,na ,nj) (iand ,nx ,sum-a))))) (mEqTrd (Lsyl anr (Lsyl anr ,load))
						(mEqTrd (opsSym (Lsyl cgc_storedSlice (iand ,ny ,store))) (opsSym (Lsyl cgv_sliceC ,sum-b)))))))))))

		# --A round
		(define steps (str #"E. c E. v E. z E. p (((mem_raw_loadRel u x u8 c /\ mem_raw_storeRel u y u8 c v) /\ (cgr_sum x u8 z /\ cgr_sum y u8 p)) /\ " (copy-at "v" "z" "p" "n") ")"))
		# folded, so that its names can be those of the proof
		(def F local cgv_copyNext ((M W L C A I F O P T E X Y S G J V N H Q R K Z u x y n class) (dummy c v z p set)) wff steps)
		(theorem F cgv_copyNextE ((M W L C A I F O P T E X Y S G J V N H Q R K Z u x y n class) (bound c v z p set)) (str "cgv_copyNext " params " u x y n -> " steps) 'Lid)
		(theorem F cgv_copyNextI ((M W L C A I F O P T E X Y S G J V N H Q R K Z u x y n class) (bound c v z p set)) (str steps " -> cgv_copyNext " params " u x y n") 'Lid)
		(define sides #"cgm_sides B O P T E /\ ((pNat N /\ cgc_fills V N) /\ obl_within J (pMul u8 N) B u10000)")
		(define end "(pAdd (cgm_behind Q R) K)")
		# 1 has the store w, 2 the count j of octets copied, 3 and 4 the places, 5 the numbers, 6 where x and y are, 7 to 9 the content c and the 2 stores,
		# 10 and 11 the next addresses z and p, and 12 the next count q
		(theorem F cgv_copyRound ((M W L C A I F B O P T E X Y S G J V N H Q R K Z class) (u x y n set) (bound w j c t v z p q set))
			(str "(" sides #") /\ (pNat n /\ " (copy-at "u" "x" "y" "(ms n)") ") -> ~ x = " end #" /\ cgv_copyNext " params " u x y n")
			(let*
				((side (λ (d . path) (apply pth (append (list (up d) 'anl 'anl) path)))) (root (λ (d . path) (apply pth (append (list (up d) 'anl 'anr) path))))
					(ends (λ (d) `(iand ,(side d 'anl 'anl 'anr) ,(side d 'anl 'anr))))
					(it (λ (d . path) (apply pth (cons (at d 1) path)))) (oc (λ (d . path) (apply pth (cons (at d 2) path)))) (pl (λ (d . path) (apply pth (cons (at d 3) path))))
					(in (λ (d . path) (apply pth (cons (at d 4) path)))) (num (λ (d . path) (apply pth (cons (at d 5) path)))) (half (λ (d . path) (apply pth (cons (at d 6) path))))
					(inv (λ (d) (it d 'anl 'anl 'anr 'anl))) (held (λ (d) `(iand ,(inv d) ,(it d 'anl 'anr))))
					(nats (λ (d . path) (apply pth (cons `(Lsyl cgv_behindNat (iand ,(pl d 'anl 'anl 'anl) (iand ,(pl d 'anl 'anr 'anl) ,(pl d 'anl 'anr 'anr 'anl)))) path))))
					(nat-k (λ (d) (pl d 'anl 'anl 'anr))) (nat-j (λ (d) (oc d 'anl 'anl))) (nx (λ (d) (num d 'anl 'anl 'anr 'anl))) (ny (λ (d) (num d 'anl 'anl 'anr 'anr)))
					(word-in (λ (d side s) `(Lsyl cgv_inHalf (iand (iand ,side (iand ,(nats d 'anl s) ,(nat-k d))) (iand (iand ,(num d 'anl 'anl 'anr s) ,(num d 'anl 'anr s)) ,(in d s))))))
					(halves (λ (d) `(Lsyl cgi_halves ,(inv d))))
					(in-copy (λ (d . path) (apply pth (cons `(Lsyl cgv_inCopy (iand (iand ,(pl d 'anl 'anl) (iand ,(pl d 'anl 'anr 'anr 'anl) (iand ,(pl d 'anl 'anr 'anr 'anr) ,(pl d 'anr 'anr 'anr)))) (iand ,(ny d) ,(num d 'anl 'anr 'anr)))) path))))
					(store (λ (d) (at d 8))) (z-is (snd (at 12 10))) (p-is (snd (at 12 11))) (q-is (snd (at 12 12)))
					(sum (λ (is nat side-nat top side-top) (mps 'cgv_nextSum is `(iand (iand ,nat ,side-nat) (iand ,top ,side-top)))))
					(sent (λ (sent fills nats clear) (mps 'cgm_sentStore `(iand ,sent ,fills) `(iand (iand ,nats ,(ny 12)) ,clear) (store 12)))))
				(uses '(w) '(Lsyl (!! cgv_copyE w) (Lsyl anr anr)) (uses '(j) `(Lsyl (!! cgv_octetsE j) ,(it 1 'anr 'anr))
					(note `(Lsyl cgv_places ,(held 2)) (note `(Lsyl cgv_behindIn (iand ,(ends 3) ,(at 3 3)))
						(note `(Lsyl cgv_nextNum (iand (iand ,(nats 4 'anl) (iand ,(nat-j 4) ,(pth (up 4) 'anr 'anl))) ,(oc 4 'anr)))
							(note `(iand ,(word-in 5 (side 5 'anl 'anl 'anr) 'anl) ,(word-in 5 (side 5 'anl 'anr) 'anr))
								(uses '(c) `(Lsyl (!! cgv_loadSome c) ,(mps 'cgv_readOld (halves 6) `(iand (iand ,(nx 6) ,eight) ,(half 6 'anl))))
									(uses '(t) (mps '(!! cgm_storeSome t) `(iand ,(ny 7) ,(mps 'cgv_readNew (halves 7) `(iand (iand ,(ny 7) ,eight) ,(half 7 'anr)))) 'anrl)
										(uses '(v) (mps '(!! cgm_bothStore v) (it 8 'anl 'anl 'anl) `(iand (iand ,(ends 8) (iand ,zero ,zero)) (iand ,(ny 8) (orrd (orrd ,(half 8 'anr))))) 'anr)
											`(iand ,(num 9 'anl 'anl 'anl) (!! opsUseNat z (sylc pAddNat ,(nx 9) ,eight) (!! opsUseNat p (sylc pAddNat ,(ny 10) ,eight) (!! opsUseNat q (sylc pAddNat ,(nat-j 11) ,eight)
												(Lsyl (!! cgv_copyNextI c v z p) ,(ex '(c v z p) `(iand
													(iand (iand ,(mps 'obl_loaded (fst (it 12 'anl 'anl 'anl)) `(iand ,(nx 12) ,(snd (at 12 7)))) ,(fst (at 12 9)))
														(iand ,(sum z-is (nx 12) (side 12 'anl 'anl 'anr 'anr) (half 12 'anl 'anr) (side 12 'anr 'anr 'anl))
															,(sum p-is (ny 12) (side 12 'anl 'anr 'anr) (half 12 'anr 'anr) (side 12 'anr 'anr 'anr))))
													(Lsyl (!! cgv_copyI t) (Lsyl (!! iex t) (iand
														(iand (iand ,(snd (at 12 9)) (iand
																,(mps 'cgc_invStore (inv 12) `(iand ,(ny 12) (orld ,(in-copy 12 'anl))) (store 12))
																,(sent (it 12 'anl 'anl 'anr 'anr) (root 12 'anl 'anr) `(iand ,(pth (root 12 'anr) 'anl 'anl) ,(root 12 'anl 'anl))
																	`(orld (Lsyl cgv_offRoots (iand (iand (iand ,(side 12 'anl 'anr 'anl) ,(ny 12)) (iand ,(side 12 'anl 'anl 'anl) ,(root 12 'anl 'anl))) (iand ,(root 12 'anr) (iand ,(side 12 'anr 'anl 'anr 'anr) ,(half 12 'anr 'anl)))))))))
															,(it 12 'anl 'anr))
														(iand (iand ,(sent (it 12 'anr 'anl 'anl) `(Lsyl cgv_holeFills ,(held 12)) `(iand ,(pl 12 'anl 'anr 'anr 'anl) ,(pl 12 'anl 'anl 'anl)) (in-copy 12 'anr 'anl))
																,(mps 'cgs_wordKeep `(iand (iand (iand ,(ny 12) ,(nats 12 'anr)) ,(in-copy 12 'anr 'anr)) ,(store 12)) (it 12 'anr 'anl 'anr)))
															(Lsyl (!! cgv_octetsI q) (Lsyl (!! iex q) (iand
																(iand (mpbird (Lsyl obl_natC ,q-is) (sylc pAddNat ,(nat-j 12) ,eight)) (mpbird (Lsyl cgv_sliceC2 ,q-is)
																	(Lsyl cgv_octetsNext (iand (iand (iand ,(nats 12 'anl) (iand ,(nat-j 12) ,(num 12 'anl 'anl 'anr))) (iand ,(oc 12 'anl 'anr) ,(oc 12 'anr 'anl)))
																		(iand (iand ,(snd (at 12 7)) ,(store 12)) (Lsyl cgv_halvesApart (iand
																			(iand (iand ,(ends 12) (iand ,(ny 12) (iand ,(nats 12 'anl 'anl) (sylc pAddNat ,(nat-j 12) ,eight)))) ,(side 12 'anr 'anl 'anl))
																			(iand (iand ,(in 12 'anl 'anl) (mpbird (noteqd ,(congr 'congr_paLT same (num 12 'anr 'anl 'anl))) ,(half 12 'anl 'anr))) ,(half 12 'anr)))))))))
																(iand (iand (mEqTrd ,(congr 'congr_pAdd same q-is) (mEqTrd ,(num 12 'anr 'anl 'anl) (opsSym ,z-is)))
																		(mEqTrd ,(congr 'congr_pAdd same q-is) (mEqTrd ,(num 12 'anr 'anl 'anr) (opsSym ,p-is))))
																	(mEqTrd ,(congr 'congr_pAdd q-is same) ,(num 12 'anr 'anr))))))))))))))))))))))))))))
		(theorem F cgv_copyTurns ((M W L C A I F B O P T E X Y S G J V N H Q R K Z class) (bound u x y n c v z p w j t q m set))
			(str sides " -> A. u A. x A. y A. n (pNat n /\\ pr u (pr x (pr y (ms n))) e. " copying " -> ~ x = " end
				#" /\ E. c E. v E. z E. p (((mem_raw_loadRel u x u8 c /\ mem_raw_storeRel u y u8 c v) /\ (cgr_sum x u8 z /\ cgr_sum y u8 p)) /\ pr v (pr z (pr p n)) e. " copying "))")
			(all '(u x y n) `(exp (Lsyl (anim2 (Lsyl (!! eximi c (!! eximi v (!! eximi z (!! eximi p (anim2 (!! cgv_copyBack m)))))) (!! cgv_copyNextE c v z p)))
				(Lsyl (!! cgv_copyRound w j c t v z p q) (iand anl (iand (Lsyl anl anr) (Lsyl (!! cgv_copyTuple m (obl_msSetC ,V)) (Lsyl anr anr)))))))))
		(theorem F pub cgm_octetsTurns ((M W L C A I F B O P T E X Y S G J V N H Q R K Z class))
			(str sides " -> cgr_octetsTurns " end " (" copying ")") (named 'cgv_copyTurns))

		# --The copy of the object when all its octets are there
		(theorem F cgv_prefixLt ((I J K class)) #"(pNat J /\ (pNat K /\ pNat I)) /\ (~ paLT J K /\ paLT I K) -> paLT I J" (proof (by lia :cert ((1 1) (0 1)))))
		(theorem F cgv_prefix ((U V Q D J K class) (bound t i b j l q set))
			#"((pNat Q /\ pNat D) /\ (pNat J /\ pNat K)) /\ (~ paLT J K /\ bytes_slice U Q J = bytes_slice V D J) -> bytes_slice U Q K = bytes_slice V D K"
			(let* ((guard '(La1i (Lsyl anl (bi1i (!! bytes_sliceAt q))))) (nat (λ (d . path) (apply pth (cons (up d) (cons 'anl path))))) (i-nat (λ (d) `(word_belowNat ,(at d 1)))) (is (λ (d k) `(opsSym (Lsyl anr ,(at d k))))))
				`(!! mAbsCond t @ !! exeqd i @ !! exeqd b @ aneq2d @ bitrd (La1i (bicom (!! bytes_sliceAt q))) @ bitrd
					(seq_guardIff ,guard ,guard (exp
						(!! opsUseNat j (sylc pAddNat ,(nat 1 'anl 'anl) ,(i-nat 1)) (!! opsUseNat l (sylc pAddNat ,(nat 2 'anl 'anr) ,(i-nat 2))
							(bitrd (abp_ix ,(at 3 1) ,(is 3 2)) (bitrd
								(Lsyl (!! cgc_same j l) (iand ,(pth (up 3) 'anr 'anr) (iand
									(iand (Lsyl anl ,(at 3 1)) (Lsyl cgv_prefixLt (iand (iand ,(nat 3 'anr 'anl) (iand ,(nat 3 'anr 'anr) ,(i-nat 3))) (iand ,(pth (up 3) 'anr 'anl) (Lsyl anr ,(at 3 1))))))
									(iand ,(is 3 2) ,(is 3 3)))))
								(Lsyl bicom (abp_ix ,(at 3 1) ,(is 3 3)))))))))
					(La1i (!! bytes_sliceAt q)))))
		(theorem F cgv_objParts ((U L A I F R class) (bound v b s d set)) #"cgc_olds U L A I F -> cgc_obj I v R b s d /\ pNat R -> pNat b /\ bytes_slice U v b = d"
			(let ((obj `(mpbird ,(congr 'congr_cgc_obj same same '(Lsyl anr anr) same same same) ,(pth (up 1) 'anr 'anl))))
				(named `(exp (!! opsUseNat r0 anrr (iand ,(snd (mps '(!! cgs_objNat v r0 b s d q0 m0 h0 n0) 'anll obj)) ,(pth (mps '(!! cgi_oldAt v r0 b s d h0 n0) 'anll obj) 'anl 'anr 'anr)))))))
		(theorem F cgv_slotSum ((V R K X Y I J Q class))
			#"obl_region V R K X Y /\ (obl_slotAt V I Q /\ (pNat J /\ pAdd (ms I) J = R)) -> (pAdd (ms J) I = R /\ paLT J R) /\ pAdd X (pMul u8 J) = Q" (proof (by lia :cert ((((3 1)) ((3 1))) ((2 -1) (0 1) (3 8))))))
		(theorem F cgv_wholeSlots ((U L F R K X Y class) (n s set)) #"obl_region n R K X Y /\ cgc_sent U L F X (cgc_turned R s) R -> obl_slots U L F n R s"
			(let* ((nat-r (pth (up 3) 'anl 'anl 'anl 'anr)) (nat-i (pth (at 3 3) 'anl 'anl)) (sum `(Lsyl cgv_slotSum (iand ,(pth (up 4) 'anl) (iand ,(at 4 3) ,(at 4 4))))))
				(named (all '(i x q) `(exp (exp (exp ,(uses '(j) `(Lsyl (!! cgw_diff j k) (iand (iand (Lsyl pSuccNat ,nat-i) ,nat-r) (Lsyl cgv_turnedLe (iand (iand ,nat-i ,nat-r) ,(at 3 1)))))
					`(Lmpd ,(mps (inst '(j x)) (pth (up 4) 'anr) `(iand (Lsyl cgv_turnedI (iand ,(pth sum 'anl 'anl) ,(at 4 2))) ,(pth sum 'anl 'anr)))
						(!! eximd y (exp (iand anrl (mpbid ,(congr 'congr_cgc_word same `(Lsyl ,(snd sum) anl) same) anrr)))))))))))))
		(theorem F cgv_heldI ((U V R B Q N class)) #"obl_region V R B Q N /\ (mem_raw_readable U Q (pMul u8 R) /\ mem_raw_readable U V B) -> obl_held U V R B"
			(let ((q-is (snd (at 2 1))) (n-is (snd (at 2 2))))
				(named `(!! opsUseNat q0 (Lsyl anl (Lsyl obl_regionNat anl)) (!! opsUseNat n0 (Lsyl anr (Lsyl obl_regionNat (Lsyl anl anl))) (Lsyl (!! iex q0) (Lsyl (!! iex n0) (iand
					(mpbird ,(congr 'congr_obl_region same same same q-is n-is) ,(pth (up 2) 'anl))
					(iand (mpbird ,(congr 'congr_mem_raw_readable same q-is same) ,(pth (up 2) 'anr 'anl)) ,(pth (up 2) 'anr 'anr))))))))))
		(theorem F cgv_slotsEnd ((V R K X Y E class)) #"(obl_region V R K X Y /\ pNat E) /\ ~ paLT E (pAdd X Y) -> ~ paLT E (pAdd X (pMul u8 R))" (proof (by lia :cert ((0 1) (1 -1) (2 1)))))
		(theorem F cgv_octetsEnd ((V R K X Y T E B class))
			#"(obl_region V R K X Y /\ (pNat B /\ (pNat T /\ pNat E))) /\ (~ paLT K B /\ (~ paLT X T /\ ~ paLT E (pAdd X Y))) -> ~ paLT V T /\ ~ paLT E (pAdd V B)" (proof (by lia :cert (((3 1) (0 1)) ((1 -1) (2 1) (4 1))))))
		(theorem F cgv_headNat ((R B H class)) #"cgc_head R B H /\ (pNat R /\ pNat B) -> pNat H" (proof (by lia)))
		(theorem F cgv_headSome ((U V R B H class) (bound h set)) #"pNat H /\ (cgc_headAt U V H /\ cgc_head R B H) -> E. h (cgc_headAt U V h /\ cgc_head R B h)"
			(let ((h-is '(mEqTrd anr (Lsyl anr anlr))))
				(named `(!! opsUseNat k anl (!! xPut h ,V (iand (mpbird ,(congr 'congr_cgc_headAt same same h-is) ,(pth (up 2) 'anr 'anl)) (mpbird ,(congr 'congr_cgc_head same same h-is) ,(pth (up 2) 'anr 'anr))))))))
		(define kept (str #"((cgc_sent U L F X Z R /\ cgc_word U " slots #" H) /\ bytes_slice U " a " K = bytes_slice U " b " K)"))
		(theorem F cgv_wholeCopy ((U L C A I F O P T E X Y S G H Q R K Z class) (bound v n b s d set)) (str "((" held #") /\ " hole-parts #") /\ " kept " -> cgc_whole U L F n R b s d")
			(let* ((held-at '(Lsyl anl anl)) (inv (λ (what) `(Lsyl ,what (Lsyl anl ,held-at)))) (hole (λ path (apply pth (cons '(Lsyl anr anl) path)))) (pl (λ path (apply pth (cons `(Lsyl cgv_places ,held-at) path))))
					(old-r (hole 'anr 'anr 'anl 'anl)) (new-r (hole 'anr 'anr 'anl 'anr)) (nat-r (pl 'anl 'anl 'anl)) (nat-k (pl 'anl 'anl 'anr)) (nat-x (pl 'anl 'anr 'anr 'anl))
					(old (mps '(!! cgv_objParts v b s d) (inv 'cgi_olds) `(iand ,(hole 'anl 'anr) ,nat-r))) (nat-b (fst old)) (fits (hole 'anr 'anl 'anr '(Lsyl anl anr)))
					(ends (inv '(Lsyl anr (Lsyl cgk_ends cgi_halves)))) (nat-v (pth old-r 'anl 'anl 'anl)) (nat-n (pth new-r 'anl 'anl 'anl)) (halves (inv 'cgi_halves)))
				(named `(iand
					(iand
						(Lsyl cgv_heldI (iand (Lsyl cgi_regionRound (iand ,new-r ,nat-b)) (iand
							,(mps 'cgv_readNew halves `(iand (iand ,nat-x (sylc pMulNat ,eight ,nat-r)) (iand ,(pl 'anr 'anr 'anl 'anl) (Lsyl cgv_slotsEnd (iand (iand ,new-r ,(snd ends)) ,(pl 'anr 'anr 'anl 'anr))))))
							,(mps 'cgv_readNew halves `(iand (iand ,nat-n ,nat-b) (Lsyl cgv_octetsEnd (iand (iand ,new-r (iand ,nat-b ,ends)) (iand ,fits ,(pl 'anr 'anr 'anl)))))))))
						(iand (Lsyl cgv_wholeSlots (iand ,new-r (mpbid ,(congr 'congr_cgc_sent same same same same (hole 'anr 'anr 'anr) same) ,(pth 'anr 'anl 'anl))))
							(mEqTrd (opsSym (Lsyl cgv_prefix (iand (iand (iand ,nat-v ,nat-n) (iand ,nat-k ,nat-b)) (iand ,fits
									(mpbid (Teqeqd (Lsyl cgv_sliceC ,(pth old-r 'anr 'anl)) (Lsyl cgv_sliceC ,(pth new-r 'anr 'anl))) ,(pth 'anr 'anr))))))
								,(snd old))))
					(Lsyl cgv_headSome (iand (Lsyl cgv_headNat (iand ,(hole 'anr 'anl 'anl) (iand ,nat-r ,nat-b))) (iand
						(Lsyl cgs_headI (iand (Lsyl (Lsyl anr cgv_behindNat) (iand ,nat-r (iand ,(pl 'anl 'anr 'anl) ,nat-x))) (iand ,(pth new-r 'anr 'anl) ,(pth 'anr 'anl 'anr))))
						,(hole 'anr 'anl 'anl))))))))

		# --With it all copies up to `S` are whole
		(define copies "cgc_copies U L I F T X Y S G")
		(define names '(v n r b s d q m))
		(define copy1 "cgc_copy I F v n r b s d q m")
		(def F local cgv_full ((U L I F X Y class) (dummy v n r b s d q m set)) wff
			(str "A. v A. n A. r A. b A. s A. d A. q A. m (" copy1 #" /\ (q = X /\ m = Y) -> cgc_whole U L F n r b s d)"))
		(theorem F cgv_fullAt ((U L I F X Y class) (bound v n r b s d q m set)) (str "cgv_full U L I F X Y -> " copy1 #" /\ (q = X /\ m = Y) -> cgc_whole U L F n r b s d") (inst names))
		(theorem F cgv_crossLt ((A B C D class)) #"(((pNat A /\ pNat B) /\ (pNat C /\ pNat D)) /\ (A = C /\ B = D)) /\ paLT mz B -> paLT C (pAdd A B) /\ paLT A (pAdd C D)" (proof (by lia :cert (((0 -1) (2 1)) ((0 1) (2 1) (1 1))))))
		(theorem F cgv_notClear ((A B C D class)) #"(((pNat A /\ pNat B) /\ (pNat C /\ pNat D)) /\ (A = C /\ B = D)) /\ paLT mz B -> ~ obl_clear A B C D"
			'(mtd (La1i (notnot1 tru)) (exp (Lmpd anr (eord
				(exp (sylc absurd anr (Lsyl (Lsyl anl cgv_crossLt) (Lsyl anl anl))))
				(exp (sylc absurd anr (Lsyl (Lsyl anr cgv_crossLt) (Lsyl anl anl)))))))))
		(theorem F cgv_fullOf ((U L I F T X Y S G R class) (bound v0 n0 b0 s0 d0 set))
			(str "((" copies #" /\ cgc_sound I) /\ (cgc_map I F /\ paLT mz Y)) /\ (((pr v0 n0 e. F /\ cgc_obj I v0 R b0 s0 d0) /\ (cgc_tile n0 R b0 X Y /\ pNat R)) /\ cgc_whole U L F n0 R b0 s0 d0) -> cgv_full U L I F X Y")
			(let* ((all-of (λ (d . path) (apply pth (cons (up d) (cons 'anl path))))) (it (λ (d . path) (apply pth (cons (up d) (cons 'anr path))))) (r-is (λ (d) (snd (at d 2)))) (k-is (λ (d) (snd (at d 3)))) (l-is (λ (d) (snd (at d 4))))
					(copy (λ (d) (fst (at d 1)))) (parts (λ (d . path) (apply pth (cons `(Lsyl cgi_copyE ,(copy d)) path)))) (at-x (λ (d s) (pth (at d 1) 'anr s))) (tile (λ (d) (it d 'anl 'anr 'anl)))
					(tile-nat (λ (d) `(Lsyl anr (Lsyl cgi_tileNat ,(tile d))))) (obj2 (λ (d) `(mpbird ,(congr 'congr_cgc_obj same same (r-is d) same same same) ,(it d 'anl 'anl 'anr))))
					(copy2 (λ (d) `(iand (iand ,(it d 'anl 'anl 'anl) ,(obj2 d)) (mpbird ,(congr 'congr_cgc_tile same (r-is d) same (k-is d) (l-is d)) ,(tile d)))))
					(same-v (at 5 5)) (n-is (mps '(!! cgi_mapFun v n n0) (all-of 5 'anr 'anl) (parts 5 'anl 'anl) `(sylc xElL (Lsyl xEq1 (opsSym ,same-v)) ,(it 5 'anl 'anl 'anl))))
					(sames (mps 'cgi_objSame (all-of 5 'anl 'anr) `(iand ,(parts 5 'anl 'anr) (mpbird ,(congr 'congr_cgc_obj same same-v same same same same) ,(obj2 5))))))
				(named (all names `(exp (!! opsUseNat r0 ,(it 1 'anl 'anr 'anr) (!! opsUseNat k0 (Lsyl anl ,(tile-nat 2)) (!! opsUseNat l0 (Lsyl anr ,(tile-nat 3)) ,(note
					`(casesd (exp anr) (exp (sylc absurd
						(Lsyl cgv_notClear (iand
							(iand (iand (Lsyl anr (Lsyl cgi_tileNat ,(parts 5 'anr))) (iand (Lsyl indNatCv ,(fst (at 5 3))) (Lsyl indNatCv ,(fst (at 5 4))))) (iand (mEqTrd ,(at-x 5 'anl) (opsSym ,(k-is 5))) (mEqTrd ,(at-x 5 'anr) (opsSym ,(l-is 5)))))
							(mpbird ,(congr 'congr_paLT same (at-x 5 'anr)) ,(all-of 5 'anr 'anr))))
						,(mps '(!! cgi_copyClear v n r b s d q m v0 n0 r0 b0 s0 d0 k0 l0) (all-of 5 'anl 'anl) (copy 5) (copy2 5) 'anr))))
					`(mpbird ,(congr 'congr_cgc_whole same same same n-is `(mEqTrd ,(pth sames 'anl 'anl) ,(r-is 5)) (pth sames 'anl 'anr) (pth sames 'anr 'anl) (pth sames 'anr 'anr)) ,(it 5 'anr)))))))))))
		(define where #"((pNat X /\ pNat Y) /\ (pAdd X Y = S /\ (~ paLT X T /\ ~ paLT G S)))")
		(theorem F cgv_filled ((X Y S T G Q M class)) (str where #" /\ ((pNat Q /\ pNat M) /\ (Q = X /\ M = Y)) -> ~ paLT S (pAdd Q M)") (proof (by lia :cert ((1 1) (2 1) (0 1)))))
		(theorem F cgv_before ((X Y S T G Q M class)) (str where #" /\ ((pNat Q /\ pNat M) /\ ~ paLT X (pAdd Q M)) -> ~ paLT S (pAdd Q M)") (proof (by lia :cert ((3 1) (0 1)))))
		(theorem F cgv_copiesWhole ((U L I F T X Y S G class)) (str "(" copies #" /\ " where #") /\ cgv_full U L I F X Y -> cgc_copies U L I F T S mz S G")
			(let* ((of (λ (d) (pth (up d) 'anl 'anl))) (copy-at (mps '(!! cgi_copyAt v n r b s d q m w c f t e u k l) (of 1) 'anr)) (nats (λ (d) `(Lsyl anr (Lsyl cgi_tileNat (Lsyl anr (Lsyl cgi_copyE ,(at d 1))))))) (places (λ (d) (pth (up d) 'anl 'anr))))
				(named `(Lsyl (!! cgi_copiesMake v n r b s d q m i w c f t e u k l) (iand (iand
					,(all '(v n r b s d) '(Lsyl (!! cgi_copyTile v n r b s d q m) (Lsyl anl anl)))
					,(all names `(exp (iand (iand ,(pth copy-at 'anl 'anl) (Lmpd ,(pth copy-at 'anl 'anr) (eord
						(exp (orld (orrd (Lmpd anr (eord
							(exp (iand (Lsyl cgv_filled (iand ,(places 3) (iand ,(nats 3) anr))) ,(mps '(!! cgv_fullAt v n r b s d q m) (snd (up 3)) `(iand ,(at 3 1) anr))))
							(exp (iand (Lsyl cgv_before (iand ,(places 3) (iand ,(nats 3) anrl))) anrr)))))))
						(exp (orrd anr))))) ,(snd copy-at)))))
					,(all '(i) '(Lsyl (!! cgi_copyOctet v n r b s d q m i) (Lsyl anl anl))))))))
		(theorem F cgv_someOctets ((R K Y class)) #"(pNat R /\ pNat K) /\ Y = pAdd (pAdd (pMul u8 R) u8) K -> paLT mz Y" (proof (by lia :cert ((0 -1)))))
		(theorem F cgv_nextPlace ((X Y S T G class)) (str #"pNat T /\ " where #" -> pNat S /\ ~ paLT S T") (proof (by lia :cert (#false ((1 1) (0 1))))))
		(theorem F cgv_invWhole ((U L C A I F O P T E X Y S G H Q R K Z class)) (str "(" held #") /\ " kept " -> cgc_inv U L C A I F O P T E S mz S G")
			(let* ((held-at (λ (d) (pth (up d) 'anl))) (inv (λ (d what) `(Lsyl ,what (Lsyl anl ,(held-at d))))) (hole (λ (d . path) (apply pth (cons (at d 1) path)))) (pl (λ (d . path) (apply pth (cons `(Lsyl cgv_places ,(held-at d)) path))))
					(next `(Lsyl cgv_nextPlace (iand ,(inv 0 '(Lsyl anl (Lsyl anr (Lsyl cgk_ends cgi_halves)))) ,(inv 0 'cgi_places)))))
				(named `(Lsyl (!! cgi_make k) (iand
					(iand (iand ,(inv 0 'cgi_facts) ,(inv 0 'cgi_halves)) (iand ,(inv 0 'cgi_map) ,(inv 0 'cgi_olds)))
					(iand
						,(uses '(v n b s d) `(Lsyl (!! cgv_holeE v n b s d) (Lsyl anr ,(held-at 0)))
							`(Lsyl cgv_copiesWhole (iand (iand ,(inv 1 'cgi_copies) ,(inv 1 'cgi_places)) (Lsyl (!! cgv_fullOf v n b s d) (iand
								(iand (iand ,(inv 1 'cgi_copies) ,(inv 1 '(Lsyl cgi_sound cgi_facts))) (iand ,(inv 1 'cgi_map) (Lsyl cgv_someOctets (iand ,(pl 1 'anl 'anl) ,(pl 1 'anr 'anr 'anr)))))
								(iand (iand ,(hole 1 'anl) (iand (Lsyl cgv_tileI (iand ,(hole 1 'anr 'anl 'anr) ,(hole 1 'anr 'anr 'anl 'anr))) ,(pl 1 'anl 'anl 'anl)))
									(Lsyl (!! cgv_wholeCopy v n b s d) (iand (iand ,(held-at 1) anr) ,(pth (up 1) 'anr)))))))))
						(iand (iand (iand ,(fst next) ,zero) (iand (Lsyl pAdd0 ,(fst next)) (iand ,(snd next) ,(inv 0 '(Lsyl anr (Lsyl anr (Lsyl anr cgi_places)))))))
							,(inv 0 '(!! cgi_free k)))))))))

		# --No word is left
		(theorem F cgv_lenEnd ((J K class)) #"pNat J /\ pAdd J (pMul u8 mz) = K -> J = K" (proof (by lia :cert ((0 1)))))
		(theorem F cgv_octetsAll ((Q D K w x y class) (bound j set)) #"cgm_octets Q D K w x y mz -> x = pAdd Q K /\ bytes_slice w Q K = bytes_slice w D K"
			(let ((all-in `(Lsyl cgv_lenEnd (iand ,(pth (at 1 1) 'anl 'anl) ,(pth (at 1 1) 'anr 'anr)))))
				(uses '(j) '(!! cgv_octetsE j) `(iand (mEqTrd (opsSym ,(pth (at 1 1) 'anr 'anl 'anl)) ,(congr 'congr_pAdd same all-in)) (mpbid (Lsyl cgv_sliceC2 ,all-in) ,(pth (at 1 1) 'anl 'anr))))))
		(theorem F cgv_copyDone ((M W L C A I F O P T E X Y S G J V N H Q R K Z u x y class) (bound w j set))
			(str (copy-at "u" "x" "y" "mz") " -> x = " end #" /\ E. w cgm_going M W L C A I F O P T E S mz S G J V N u w")
			`(Lsyl (iand
				(!! eex w (Lsyl anl (Lsyl (!! cgv_octetsAll j) (Lsyl anr anr))))
				(!! eximi w (iand ,(pth 'anl 'anl 'anl) (iand
					(Lsyl cgv_invWhole (iand (iand ,(pth 'anl 'anl 'anr 'anl) ,(pth 'anl 'anr)) (iand ,(pth 'anr 'anl) (Lsyl anr (Lsyl (!! cgv_octetsAll j) (Lsyl anr anr))))))
					,(pth 'anl 'anl 'anr 'anr)))))
				(!! cgv_copyE w)))
		(theorem F pub cgm_octetsDone ((M W L C A I F O P T E X Y S G J V N H Q R K Z class) (u x y set) (bound w set))
			(str "pr u (pr x (pr y mz)) e. " copying " -> x = " end #" /\ E. w cgm_going M W L C A I F O P T E S mz S G J V N u w")
			(named `(Lsyl (!! cgv_copyDone w j) (cgv_copyTuple ,(num 0)))))
))
