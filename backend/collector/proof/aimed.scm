# The jumps to the targets of a `ref_new` by the names of the program that it may use, and the state with a new object
(define-library (backend collector proof aimed)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bridge) sxb-isnat sxb-natv)
		(backend object proof tac)
		(only (backend object proof text) numeral)
		(only (backend object proof simtac) V nat mps congr elim)
		(only (backend collector proof kept) all)
		(prefix (only (backend collector proof arriving) F) backend/collector/proof/arriving:)
		(prefix (only (backend collector proof opening) F) backend/collector/proof/opening:)
		(prefix (only (backend collector proof numbers) F) backend/collector/proof/numbers:)
		(prefix (only (backend collector proof grown) F) backend/collector/proof/grown:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/aimed"))
		(import-unit F backend/collector/proof/arriving:F)
		(import-unit F backend/collector/proof/opening:F)
		(import-unit F backend/collector/proof/numbers:F)
		(import-unit F backend/collector/proof/grown:F)
		(define str string-append)
		(define (show t)
			(cond ((symbol? t) (symbol->string t)) ((null? (cdr t)) (symbol->string (car t)))
				(else (str "(" (symbol->string (car t)) (string-concatenate (map (λ (a) (str " " (show a))) (cdr t))) ")"))))
		(define (tb n) (cond ((= n 0) '(mz)) ((= n 1) '(u1)) ((= 1 (remainder n 2)) `(Tb1 ,(tb (quotient n 2)))) (else `(Tb0 ,(tb (quotient n 2))))))
		(define (sx n) (show (numeral n)))
		(define (n k) (show (tb k)))

		(def F cgmk_jump ((P G N C A T class) (j set)) wff
			#"((sx_isNat N /\ sx_isList sxt_Nat C) /\ cgop_users (sxd_nats C)) /\ (yb_argsOk G A /\ yo_enters P (natv N) T j)")
		(define extra "cgm_extra w L (natv (sx_arg1 R)) (natv (sx_arg2 R)) v i p q")
		(define machine #"(cgm_matched X Y Z /\ yb_layout Z D)")
		(define given (str "(" machine #" /\ obl_fitsEnv g)"))
		(define args "(sxd_from1 (sxd_nats c))")
		(define args2 "(sxd_from1 (sxd_from1 (sxd_nats c)))")

		# -- The theorems of `arriving` for an environment that is a class

		(theorem F cgmk_failSet ((X Y Z R D L N G class) (w m h i n v p q c j set) (hG "xSet G"))
			(str "((" machine #" /\ obl_fitsEnv G) /\ ((obl_store m n i L v p q /\ obl_env L v G h p q) /\ " extra #")) /\ ((sx_isNat N /\ sx_isList sxt_Nat c) /\ (yb_argsOk G " args #" /\ yo_enters (yod_prog X) (natv N) (yb_args G " args ") j)) -> "
				"cgr_goes Z D (cgm_at R Y L w) m h (sxd_term (ol_fail N c)) (yo_state i n (yb_args G " args ") j)")
			(of-names '((g hG))
				'(imp (and (and (and _ (obl_fitsEnv g)) (and (and _ (obl_env _ _ g _ _ _)) _)) (and _ (and (yb_argsOk g _) (yo_enters _ _ (yb_args g _) _))))
					(cgr_goes _ _ _ _ _ _ (yo_state _ _ (yb_args g _) _))) 'cgt_failTo))
		(theorem F cgmk_madeSet ((X Y Z R D L A N F O G K B class) (w m h i n v u p q c j set) (hG "xSet G") (hK "xSet K") (hB "xSet B"))
			(str "((" machine #" /\ obl_fitsEnv G) /\ (obl_store m n i L v p q /\ " extra #")) /\ ((((obl_env L A G h u q /\ obl_more A v) /\ obl_entry v B B) /\ (yb_at h (natv F) (yb_bv u40) p /\ yb_at h (natv O) (yb_bv u40) B)) /\ "
				#"(((sx_isNat N /\ (sx_isNat F /\ sx_isNat O)) /\ natv O = ms (ms K)) /\ ((obl_avoid (sxd_nats c) K /\ sx_isList sxt_Nat c) /\ (yb_argsOk G " args2 #" /\ yo_enters (yod_prog X) (natv N) (yo_newArgs G " args2 " mz) j)))) -> "
				"cgr_goes Z D (cgm_at R Y L w) m h (sxd_term (ol_made N F O c)) (yo_state i n (yo_newArgs G " args2 " B) j)")
			(of-names '((g hG) (k hK) (o hB))
				'(imp (and (and (and _ (obl_fitsEnv g)) _)
						(and (and (and (and (obl_env _ _ g _ _ _) _) (obl_entry _ o o)) (and _ (yb_at _ _ _ o)))
							(and (and _ (= _ (ms (ms k)))) (and (and (obl_avoid _ k) _) (and (yb_argsOk g _) (yo_enters _ _ (yo_newArgs g _ _) _))))))
					(cgr_goes _ _ _ _ _ _ (yo_state _ _ (yo_newArgs g _ o) _))) 'cgt_madeTo))

		# -- The jumps

		(define fits (pth 'anl 'anl 'anr))
		(define (low p) `(Lsyl cgop_lowFits ,p))
		# of `cgmk_jump` at P: its types and names, and what the arguments with N fronts are by fewer names
		(define (typed p) (pth p 'anl 'anl))
		(define (names p) (pth p 'anl 'anr))
		(define (users p k) (if (= k 0) (names p) `(Lsyl cgop_usersFrom ,(users p (- k 1)))))
		(define (ok p k) `(Lsyl cgop_lowOk (iand ,(users p k) ,(pth p 'anr 'anl))))
		(define (enters p eq) `(mpbid ,(congr 'congr_yo_enters same same eq same) ,(pth p 'anr 'anr)))
		(define (to-low eq p) `(mpbird ,(congr 'congr_cgr_goes same same same same same same (congr 'congr_yo_state same same eq same)) ,p))
		(theorem F pub cgmk_failed ((X Y Z R D L N class) (w m h i n g v p q c j set))
			(str "(" given #" /\ ((obl_store m n i L v p q /\ obl_env L v (cgop_low g) h p q) /\ " extra #")) /\ cgmk_jump (yod_prog X) g N c " args " (yb_args g " args ") j -> "
				"cgr_goes Z D (cgm_at R Y L w) m h (sxd_term (ol_fail N c)) (yo_state i n (yb_args g " args ") j)")
			(let ((eq `(opsSym (Lsyl cgop_lowArgs ,(users 'anr 1)))))
				(named (to-low eq `(Lsyl (cgmk_failSet cgop_lowSet) (iand (iand (iand ,(pth 'anl 'anl 'anl) ,(low fits)) ,(pth 'anl 'anr)) (iand ,(typed 'anr) (iand ,(ok 'anr 1) ,(enters 'anr eq)))))))))

		(define (name-is k) (string->symbol (str "cgmk_name" (number->string k))))
		(theorem F cgmk_name4086 ((k class)) (str "k = " (n 4084) " -> ms (ms k) = " (n 4086)) (proof (by lia :cert ((0 1)))))
		(theorem F cgmk_name4088 ((k class)) (str "k = " (n 4086) " -> ms (ms k) = " (n 4088)) (proof (by lia :cert ((0 1)))))
		(theorem F cgmk_moreSame ((A class) (bound o v set)) "T. -> obl_more A A" (named (all '(o v) '(La1i Lid))))
		(define (lit k) `(La1i ,(sxb-isnat k)))
		(define (at-lit k p) `(mpbird ,(congr 'congr_yb_at same (sxb-natv k) same same) ,p))
		# the jump by the start of the free part at the name FREE and the object at NAME, 2 above that which the arguments avoid; JUMP is a `cgmk_jump`
		(define (made free name object env start at jump avoids)
			(let ((eq `(opsSym (Lsyl cgop_lowNew ,(users jump 2)))))
				(to-low eq `(Lsyl (cgmk_madeSet cgop_lowSet ,(num (- name 2)) ,object) (iand (iand (iand ,(pth 'anl 'anl 'anl) ,(low fits)) ,(pth 'anl 'anr))
					(iand (iand ,env (iand ,(at-lit free start) ,(at-lit name at)))
						(iand (iand (iand ,(pth (typed jump) 'anl) (iand ,(lit free) ,(lit name))) (mEqTrd ,(sxb-natv name) (opsSym (Lsyl ,(name-is name) ,same))))
							(iand (iand (Lsyl ,avoids (Lsyl cgop_avoids ,(names jump))) ,(pth (typed jump) 'anr)) (iand ,(ok jump 2) ,(enters jump eq))))))))))
		(theorem F pub cgmk_none ((X Y Z R D L N class) (w m h i n g v p q c j set))
			(str "(" given #" /\ ((obl_store m n i L v p q /\ obl_env L v (cgop_low g) h p q) /\ " extra #")) /\ (yb_at h " (n 4086) #" (yb_bv u40) mz /\ cgmk_jump (yod_prog X) g N c " args2 " (yo_newArgs g " args2 " mz) j) -> "
				"cgr_goes Z D (cgm_at R Y L w) m h (sxd_term (ol_made N " (sx 1) " " (sx 4086) " c)) (yo_state i n (yo_newArgs g " args2 " mz) j)")
			(let ((env (pth 'anl 'anr 'anl 'anr)))
				(named `(Lmpd (iand (iand ,(pth 'anl 'anl) (iand ,(pth 'anl 'anr 'anl 'anl) ,(pth 'anl 'anr 'anr))) (iand (iand (iand ,env (La1i (ax_mp tru cgmk_moreSame))) (Lsyl obl_storeNull ,(pth 'anl 'anr 'anl 'anl))) anr))
					(exp (Lsyl ,(made 1 4086 (num 0) (pth 'anr 'anl) (pth 'anr 'anl 'anl 'anl 'anr 'anl) (pth 'anr 'anr 'anl) (pth 'anr 'anr 'anr) 'anl) anr))))))
		(theorem F pub cgmk_made ((X Y Z R D L N class) (w m h i n g v p q c j a u o set))
			(str "(" given #" /\ (obl_store m n i L v p q /\ " extra #")) /\ (((obl_env L a (cgop_low g) h u q /\ (obl_more a v /\ obl_entry v o o)) /\ (yb_at h " (n 4085) #" (yb_bv u40) p /\ yb_at h " (n 4088) #" (yb_bv u40) o)) /\ "
				"cgmk_jump (yod_prog X) g N c " args2 " (yo_newArgs g " args2 " mz) j) -> "
				"cgr_goes Z D (cgm_at R Y L w) m h (sxd_term (ol_made N " (sx 4085) " " (sx 4088) " c)) (yo_state i n (yo_newArgs g " args2 " o) j)")
			(let ((env (λ path (apply pth (append '(anr anl anl) path)))))
				(named (made 4085 4088 V `(iand (iand ,(env 'anl) ,(env 'anr 'anl)) ,(env 'anr 'anr)) (pth 'anr 'anl 'anr 'anl) (pth 'anr 'anl 'anr 'anr) (pth 'anr 'anr) 'anr))))

		# -- The state with the object

		(theorem F pub cgmk_grown ((F L C S class) (m n i v p q e o x y j w z h set) (bound b a t u f set))
			(str #"(((obl_store m n i L v p q /\ obl_split n F e) /\ pNat C) /\ cgm_extra e L C S v i p q) /\ "
				#"(((cgc_tile o x y p j /\ pAdd p j = w) /\ ((pNat x /\ pNat y) /\ ~ (x = mz /\ y = mz))) /\ ((cgc_head x y h /\ ~ paLT q w) /\ (pNat z /\ pAdd z u8 = o))) -> "
				#"E. b E. a E. t E. u E. f (((yo_makes i x y o b /\ (obl_more v a /\ obl_entry a o o)) /\ (mem_raw_storeRel m z u8 h t /\ obl_split u F f)) /\ (obl_store t u b L a w q /\ cgm_extra f L C S a b w q))")
			(let* ((g (λ (d . path) (apply pth (cons (up d) path)))) (tile (λ (d) (g d 'anr 'anl 'anl 'anl))) (sum (λ (d) (g d 'anr 'anl 'anl 'anr))) (some (λ (d) (g d 'anr 'anl 'anr)))
					(room (λ (d) `(mpbird (noteqd ,(congr 'congr_paLT same (sum d))) ,(g d 'anr 'anr 'anl 'anr))))
					# 1 the size of its octets, 2 the rest of the last word, 3 the store with it, 4 its slots and octets
					(spot (λ (d) `(iand (Lsyl anr ,(at d 1)) (iand (iand ,(pth (some d) 'anl 'anr) (Lsyl indNatCv (Lsyl anl ,(at d 2)))) (Lsyl anr ,(at d 2))))))
					(store (λ (d) (g d 'anl 'anl 'anl 'anl))))
				(named `(Lmpd ,(tile 0) ,(elim '(c1) `(Lmpd
					,(mps '(!! cgc_left l1) `(iand ,(pth (some 1) 'anl 'anr) (Lsyl cgi_roundNat (Lsyl anl ,(at 1 1)))) `(Lsyl anl (Lsyl anr (Lsyl (!! cgi_roundE j9) (Lsyl anl ,(at 1 1)))))) ,(elim '(l1) `(Lmpd
					,(mps '(!! obl_storeNew b) (store 2) `(iand (iand (Lsyl cge_inside ,(spot 2)) (Lsyl cge_innerFits_ ,(spot 2))) (iand (Lsyl anr (Lsyl anr (Lsyl cgi_tileNat ,(tile 2)))) ,(room 2))) (pth (some 2) 'anr)) (!! eximd b (exp (Lmpd
					(Lsyl (!! cgq_made k1 s1 d1 e1) (iand ,(pth (at 3 3) 'anl 'anl) ,(some 3))) ,(elim '(k1 s1 d1) (put-names '() `((a (abp_setSet ,V ,(pS V V)))) (λ (lf eq)
						(lf '(ex t (ex u (ex f (and (and (and _ (and (obl_more _ a) (obl_entry a _ _))) _) (and (obl_store _ _ _ _ a _ _) (cgm_extra _ _ _ _ a _ _ _))))))
							`(Lmpd (Lsyl (!! cge_grown t u f)
									(iand ,(g 4 'anl) (iand (iand (iand (iand ,(tile 4) (iand ,(pth (some 4) 'anl 'anr) ,(pth (some 4) 'anr))) ,(pth (at 4 4) 'anr 'anl 'anr)) ,(pth (at 4 4) 'anr 'anr))
										(iand (iand ,(g 4 'anr 'anr 'anl 'anl) ,(room 4)) ,(g 4 'anr 'anr 'anr)))))
								(!! eximd t (!! eximd u (!! eximd f (exp (iand (iand (iand ,(pth (at 5 3) 'anl 'anl) ,(pth (at 5 3) 'anr)) ,(pth 'anr 'anl))
									(iand (mpbid ,(congr 'congr_obl_store same same same same same (sum 5) same) ,(pth 'anr 'anr 'anl))
										(mpbid ,(congr 'congr_cgm_extra same same same same same same (sum 5) same) ,(pth 'anr 'anr 'anr))))))))))))))))))))))))
		))
