# The invariants of the loops of a collection, and what a tuple of each says
(define-library (backend collector proof turns)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr)
		(prefix (only (backend collector proof passes) F) backend/collector/proof/passes:)
		(prefix (only (backend collector proof clear) F) backend/collector/proof/clear:)
		(prefix (only (backend collector proof send) F) backend/collector/proof/send:)
		(prefix (only (backend object proof leword) F) backend/object/proof/leword:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/turns"))
		(import-unit F backend/collector/proof/passes:F)
		(import-unit F backend/collector/proof/clear:F)
		(import-unit F backend/collector/proof/send:F)
		(import-unit F backend/object/proof/leword:F)
		(define str string-append)

		(def F cgm_out ((O P T E i class)) wff #"~ (~ paLT i O /\ paLT i P) /\ ~ (~ paLT i T /\ paLT i E)")
		(def F cgm_kept ((W U O P T E D N class) (dummy i b set)) wff
			#"A. i A. b (cgm_out O P T E i /\ ~ seq_win D N i -> (bytes_at U i b <-> bytes_at W i b))")
		(def F cgm_both ((M W O P T E D N u w class)) wff #"obl_split u M w /\ cgm_kept W w O P T E D N")
		(def F cgm_sides ((B O P T E class)) wff
			(str #"((pNat B /\ (pNat O /\ pNat P)) /\ (pNat T /\ pNat E)) /\ (((~ paLT O E \/ ~ paLT T P) /\ "
				#"(~ paLT O (pAdd B u10000) /\ ~ paLT T (pAdd B u10000))) /\ (~ paLT u800000000000 P /\ ~ paLT u800000000000 E))"))
		(def F cgm_blank ((O P w x n class) (dummy j l set)) wff
			#"E. j (obl_space w O j /\ pAdd O j = x) /\ (pAdd x (pMul u8 n) = P /\ E. l (mem_raw_readable w O l /\ pAdd O l = P))")
		(def F cgm_moved ((M W L C A I O P T G E u w class) (dummy k set)) wff
			#"cgm_both M W O P T E mz mz u w /\ (cgc_rest w L C A I T G /\ E. k (obl_space w G k /\ pAdd G k = E))")
		(def F cgm_clearAt ((M W L C A I O P T G E u x n class) (dummy w set)) wff
			#"E. w (cgm_moved M W L C A I O P T G E u w /\ cgm_blank O P w x n)")
		(def F cgm_clearing ((M W L C A I O P T G E class) (dummy u r x n set)) class
			"relationClass u r (r e. relationClass x n (cgm_clearAt M W L C A I O P T G E u x n))")
		(def F cgm_going ((M W L C A I F O P T E X Y S G J V N u w class)) wff
			#"cgm_both M W O P T E mz mz u w /\ (cgc_inv w L C A I F O P T E X Y S G /\ cgc_sent w L F J V N)")
		(def F cgm_octets ((Q D K w x y n class) (dummy j set)) wff
			#"E. j ((pNat j /\ bytes_slice w Q j = bytes_slice w D j) /\ ((pAdd Q j = x /\ pAdd D j = y) /\ pAdd j (pMul u8 n) = K))")
		(def F cgm_behind ((Q R class)) class "pAdd (pAdd Q (pMul u8 R)) u8")
		(def F cgm_copyAt ((M W L C A I F O P T E X Y S G J V N H Q R K Z u x y n class) (dummy w set)) wff
			(str #"E. w ((cgm_going M W L C A I F O P T E X Y S G J V N u w /\ cgc_hole I F X Y H Q R K Z) /\ "
				#"((cgc_sent w L F X Z R /\ cgc_word w (pAdd X (pMul u8 R)) H) /\ cgm_octets (cgm_behind Q R) (cgm_behind X R) K w x y n))"))
		(def F cgm_copying ((M W L C A I F O P T E X Y S G J V N H Q R K Z class) (dummy u r x q y n set)) class
			(str "relationClass u r (r e. relationClass x q (q e. relationClass y n ("
				"cgm_copyAt M W L C A I F O P T E X Y S G J V N H Q R K Z u x y n)))"))
		(def F cgm_place ((I F B X Y H Q D R K Z class)) wff
			(str #"cgc_fills Z R /\ ((cgc_hole I F X Y H Q R K Z /\ D = X) \/ "
				#"((Q = D /\ Y = mz) /\ (obl_within D (pAdd (pMul u8 R) u8) B u10000 /\ (H = mz /\ K = mz))))"))
		(def F cgm_words ((T G class) (dummy j set)) wff #"E. j (pNat j /\ pAdd T (pMul u8 j) = G)")
		(def F cgm_sweepAt((M W L C A I B O P T E X Y S J V N H Q D R K Z u s x y n class) (dummy w f j set)) wff
			(str #"E. w E. f E. j (((cgm_both M W O P T E D (pAdd (pMul u8 R) u8) u w /\ (cgc_inv w L C A I f O P T E X Y S s /\ cgc_sent w L f J V N)) /\ "
				#"cgm_place I f B X Y H Q D R K Z) /\ ((cgc_sweep w L A f Q D Z j /\ pNat j) /\ "
				#"((pAdd Q (pMul u8 j) = x /\ pAdd D (pMul u8 j) = y) /\ (pAdd j n = R /\ cgm_words T s))))"))
		(def F cgm_sweeping ((M W L C A I B O P T E X Y S J V N H Q D R K Z class) (dummy u r s p x q y n set)) class
			(str "relationClass u r (r e. relationClass s p (p e. relationClass x q (q e. relationClass y n ("
				"cgm_sweepAt M W L C A I B O P T E X Y S J V N H Q D R K Z u s x y n))))"))
		(def F cgm_scanAt ((M W L C A I O P T E J V N u x s n class) (dummy w f set)) wff
			#"E. w E. f (cgm_going M W L C A I f O P T E x mz x s J V N u w /\ ((pNat n /\ cgm_words T s) /\ ~ paLT (pAdd x (pMul u8 n)) E))")
		(def F cgm_scanning ((M W L C A I O P T E J V N class) (dummy u r x q s n set)) class
			"relationClass u r (r e. relationClass x q (q e. relationClass s n (cgm_scanAt M W L C A I O P T E J V N u x s n)))")
		(define F (congr-lemmas F '((cgm_clearAt 14 #t) (cgm_copyAt 27 #t) (cgm_sweepAt 28 #t) (cgm_scanAt 17 #t))))

		# --Tuples: the first part and the rest
		(theorem F cgm_partE ((bound a r set) (U B class) (W (class a)) (hU #"xSet U") (hB #"xSet B"))
			#"pr U B e. relationClass a r (r e. W) -> E. a (a = U /\ B e. W)"
			'(Lsyl (!! eximi a (!! eex r (iand anll (sylc xElL anlr anr)))) (!! xRelE a r hU hB)))
		(theorem F cgm_partI ((bound a r set) (U B class) (W (class a)) (hU #"xSet U") (hB #"xSet B"))
			#"E. a (a = U /\ B e. W) -> pr U B e. relationClass a r (r e. W)"
			'(Lsyl (!! xRelI a r hU hB) (!! eximi a (!! xPut r hB (iand (iand (Lsyl anl anl) anr) (sylc xElL (opsSym anr) (Lsyl anr anl)))))))
		(theorem F cgm_pull ((bound a set) (p wff) (q (wff a))) #"p /\ E. a q -> E. a (p /\ q)" '(Lsyl (!! alanex a) (anim1 ax_5)))
		# from a tuple of K parts to the body, whose congruence is CONG and has PARAMS parts more: AS and RS are the names of the class, Z its last
		(define (rest-set k) (foldr (λ (_ s) `(xSetP ,V ,s)) 'hK (iota 0 1 k)))
		(define (alike cong params eqs) (apply congr (append (list cong) (map (λ (_) same) (iota 0 1 params)) eqs)))
		(define (skips k) (if (= k 0) 'Lid `(Lsyl anr ,(skips (- k 1)))))
		(define (up1 p) `(Lsyl ,p anl))
		(define (pulls vs)
			(if (null? (cdr vs)) `(!! cgm_pull ,(car vs)) `(Lsyl (!! eximi ,(car vs) ,(pulls (cdr vs))) (!! cgm_pull ,(car vs)))))
		(define (into cong params as rs last n)
			(let ((inner (- (length as) 1)))
				`(Lsyl ,(foldr (λ (v p) `(!! eex ,v ,p))
						`(!! xPut ,n ,V (iand (mEqTrd anr (Lsyl anlr ,(up1 (skips inner))))
							(mpbird ,(alike cong params (append
									(map (λ (i) `(opsSym (Lsyl anl ,(up1 (skips i))))) (iota 0 1 inner))
									(list `(opsSym (Lsyl anll ,(up1 (skips inner)))) 'anr)))
								(Lsyl anr ,(up1 (skips inner))))))
						(append as (list last)))
					,(let loop ((as as) (rs rs))
						(if (null? (cdr as)) `(!! xRelE ,(car as) ,last ,V hK)
							`(Lsyl (!! eximi ,(car as) (Lsyl ,(pulls (append (cdr as) (list last))) (iand anl (Lsyl ,(loop (cdr as) (cdr rs)) anr))))
								(!! cgm_partE ,(car as) ,(car rs) ,V ,(rest-set (- (length as) 1)))))))))
		(define (out-of cong params as rs last n)
			`(!! eex ,n
				,(let loop ((as as) (rs rs) (d 0))
					(if (null? (cdr as))
						`(Lsyl (!! xRelI ,(car as) ,last ,V hK) (!! xPut ,(car as) ,V (!! xPut ,last hK (iand (iand anlr anr)
							(mpbird ,(alike cong params (append (map (λ (i) (at (+ d 2) i)) (iota 1 1 (+ d 2))) (list `(mEqTrd anr (opsSym (Lsyl anl ,(up (+ d 2))))))))
								(Lsyl anr ,(up (+ d 2))))))))
						`(Lsyl (!! cgm_partI ,(car as) ,(car rs) ,V ,(rest-set (- (length as) 1)))
							(!! xPut ,(car as) ,V (iand anr ,(loop (cdr as) (cdr rs) (+ d 1)))))))))
		(define (tuple cong params as rs)
			`(ibii ,(into cong params as rs 'n1 'n) ,(out-of cong params as rs 'n1 'n)))

		(define clear-in #"pr u (pr x K) e. cgm_clearing M W L C A I O P T G E <-> E. n (n = K /\ cgm_clearAt M W L C A I O P T G E u x n)")
		(theorem F cgm_clearIn1 ((M W L C A I O P T G E K class) (u x set) (bound n n1 a a2 r set) (hK #"xSet K")) clear-in
			(tuple 'congr_cgm_clearAt 11 '(a a2) '(r)))
		(theorem F pub cgm_clearIn ((M W L C A I O P T G E K class) (u x set) (bound n set) (hK #"xSet K")) clear-in
			(named '(!! cgm_clearIn1 n n1 a a2 r hK)))
		(define copy-in (str "pr u (pr x (pr y K)) e. cgm_copying M W L C A I F O P T E X Y S G J V N H Q R U Z <-> "
			#"E. n (n = K /\ cgm_copyAt M W L C A I F O P T E X Y S G J V N H Q R U Z u x y n)"))
		(theorem F cgm_copyIn1 ((M W L C A I F O P T E X Y S G J V N H Q R U Z K class) (u x y set) (bound n n1 a a2 a3 r r2 set) (hK #"xSet K")) copy-in
			(tuple 'congr_cgm_copyAt 23 '(a a2 a3) '(r r2)))
		(theorem F pub cgm_copyIn ((M W L C A I F O P T E X Y S G J V N H Q R U Z K class) (u x y set) (bound n set) (hK #"xSet K")) copy-in
			(named '(!! cgm_copyIn1 n n1 a a2 a3 r r2 hK)))
		(define sweep-in (str "pr u (pr s (pr x (pr y K))) e. cgm_sweeping M W L C A I B O P T E X Y S J V N H Q D R U Z <-> "
			#"E. n (n = K /\ cgm_sweepAt M W L C A I B O P T E X Y S J V N H Q D R U Z u s x y n)"))
		(theorem F cgm_sweepIn1 ((M W L C A I B O P T E X Y S J V N H Q D R U Z K class) (u s x y set) (bound n n1 a a2 a3 a4 r r2 r3 set) (hK #"xSet K")) sweep-in
			(tuple 'congr_cgm_sweepAt 23 '(a a2 a3 a4) '(r r2 r3)))
		(theorem F pub cgm_sweepIn ((M W L C A I B O P T E X Y S J V N H Q D R U Z K class) (u s x y set) (bound n set) (hK #"xSet K")) sweep-in
			(named '(!! cgm_sweepIn1 n n1 a a2 a3 a4 r r2 r3 hK)))
		(define scan-in (str "pr u (pr x (pr s K)) e. cgm_scanning M W L C A I O P T E J V N <-> "
			#"E. n (n = K /\ cgm_scanAt M W L C A I O P T E J V N u x s n)"))
		(theorem F cgm_scanIn1 ((M W L C A I O P T E J V N K class) (u x s set) (bound n n1 a a2 a3 r r2 set) (hK #"xSet K")) scan-in
			(tuple 'congr_cgm_scanAt 13 '(a a2 a3) '(r r2)))
		(theorem F pub cgm_scanIn ((M W L C A I O P T E J V N K class) (u x s set) (bound n set) (hK #"xSet K")) scan-in
			(named '(!! cgm_scanIn1 n n1 a a2 a3 r r2 hK)))

		# --With no room left there is no next copy
		(theorem F cgm_free ((U G E class) (bound k set)) #"E. k (obl_space U G k /\ pAdd G k = E) -> (pNat G /\ pNat E) /\ ~ paLT E G"
			'(iand (iand (Lsyl anl (!! cgk_room k)) (!! eex k (Lsyl anr cgw_free))) (Lsyl anr (!! cgk_room k))))
		(define full #"((pNat X /\ ((pNat G /\ pNat E) /\ pNat N)) /\ (~ paLT G X /\ ~ paLT E G)) /\ (N = mz /\ ~ paLT (pAdd X (pMul u8 N)) E) -> ")
		(theorem F cgm_least_ ((X G E N class)) (str full "~ paLT X G") (proof (by lia :cert ((2 1) (3 1) (0 8)))))
		(theorem F cgm_between ((A B class)) #"(pNat A /\ pNat B) /\ (~ paLT A B /\ ~ paLT B A) -> A = B"
			`(Lmpd (sylc word_compare anll anlr) (eord
				(exp (Lmpd (bytes_leCases (Lsyl anlr anl) anr) (eord (exp (opsSym anr)) (exp (sylc absurd (Lsyl anrr anll) anr)))))
				(exp (sylc absurd (Lsyl anrl anl) anr)))))
		(theorem F cgm_full_ ((X G E N class)) (str full "X = G")
			'(Lsyl cgm_between (iand (iand (Lsyl anl anll) (Lsyl anl (Lsyl anrl anll))) (iand cgm_least_ (Lsyl anl anlr)))))
		(theorem F cgm_scanFull ((M W L C A I O P T E J V N class) (u x s n set) (bound w f k set))
			#"n = mz /\ cgm_scanAt M W L C A I O P T E J V N u x s n -> x = s"
			(let ((inv (pth 'anr 'anl 'anr 'anl)))
				`(imp (!! opsElim w (!! opsElim f (exp (Lsyl cgm_full_
					(iand
						(iand (iand (Lsyl (Lsyl anl anl) (Lsyl cgi_places ,inv)) (iand (Lsyl anl (Lsyl (!! cgm_free k) (Lsyl (!! cgi_free k) ,inv))) ,(pth 'anr 'anr 'anl 'anl)))
							(iand (Lsyl ,(pth 'anr 'anr 'anr) (Lsyl cgi_places ,inv)) (Lsyl anr (Lsyl (!! cgm_free k) (Lsyl (!! cgi_free k) ,inv)))))
						(iand anl ,(pth 'anr 'anr 'anr))))))))))
		(theorem F pub cgm_scanEmpty ((M W L C A I O P T E J V N class)) #"cgr_scanEmpty (cgm_scanning M W L C A I O P T E J V N)"
			(named `(!! ax_gen u (!! ax_gen x (!! ax_gen s
				(Lsyl (!! eex n (!! cgm_scanFull w f k)) (bi1i (!! cgm_scanIn n ,(num 0)))))))))
		))
