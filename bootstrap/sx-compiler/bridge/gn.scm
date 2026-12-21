# A node's slot offset inside its block: the SX `c_p4c_idx_gn` against R3.1.3's `p4c_gs` plus `p4c_ns`, given the
# group and node sizes of the decoding
(define-library (bootstrap sx-compiler bridge gn)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(bootstrap sx lib context)
		(prefix (only (bootstrap sx-compiler decode nat p4c) F) bootstrap/sx-compiler/decode/nat/p4c:))
	(export F hf-conv)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/gn"))
		(import-unit F bootstrap/sx-compiler/decode/nat/p4c:F)
		(define (proj k n) (if (= n 1) 'Lid (apply an (if (= k (- n 1)) '(r) (append (map (λ (_) 'l) (iota 0 1 (- n 1 k))) (if (= k 0) '() '(r)))))))
		(define (curried n f) (fold (λ (p _) `(exp ,p)) (f (λ (k) (proj k n))) (iota 1 1 n)))
		(define (up p) (list 'Lsyl p 'anl))
		# nat/p4c's hf-conv-k: A. j (x_at G premise) from HFO, A. k (.. -> E (natv k) = natv (V (list_nth_or ..))), the list
		# typed (ISL); EC: Xc = Yc -> E Xc = E Yc
		(define (hf-conv ec VEq Tv Tz hfo isl)
			(lets ((nj (an 'l 'r)) (hfo (up (up hfo))) (isl (up (up isl)))
					(phic `(imeqd (Lsyl word_ltCongL (Lsyl natvEq Lid))
						(Teqeqd (Lsyl ,ec (Lsyl natvEq Lid)) (Lsyl natvEq (Lsyl ,VEq (Lmpd (La1i mEqId) (sylc list_nth_orEq (La1i mEqId) Lid)))))))
					(old `(Lmpd anr (sylc (!! sxa_allNat k a ,phic) ,hfo ,nj)))
					(nth (mp* `(!! sxa_nthTy x (!! ,Tz x)) isl nj 'anr))
					(pps `(mpbird (Lsyl bNatCong ,old) (Lsyl natvNat (Lsyl ,Tv ,nth))))
					(xat `(sylc (!! sxa_xatG t s m c ,ec ,ec) (Lsyl natvNat ,nj) ,pps)))
				`(!! iald j (exp @ exp ,(tr xat old)))))
		(define (not-none h) `(mpbird (Lsyl noteq (Lsyl Teqeq1 ,h)) (La1i sym_Some_ne_None)))
		(define S "c_bk_spine (sx_arg1 (c_bk_body L J))")
		(define X "c_bk_tx (sx_arg1 (c_p4c_idx__2 L J M))")
		(theorem F pub sxg_gn ((L D J M N class) (bound k set))
			(string-append "sx_isNat J -> sx_isNat M -> sx_isNat N -> sx_head (c_bk_body L J) = sym_Some -> sx_head (c_p4c_idx__2 L J M) = sym_Some -> "
				"sx_isList sxa_p4cGsT (" S ") -> sx_isList sxa_p4cSzT (" X ") -> "
				"A. k (sx_isNat k -> paLT (natv k) (natv (list_len (" S "))) -> p4c_ns D (natv J) (natv k) (bk_gl D (natv J) (natv k)) = natv (c_p4c_gsz (list_nth_or (" S ") k sx_Z))) -> "
				"A. k (sx_isNat k -> paLT (natv k) (natv (list_len (" X "))) -> p4c_size D (natv J) (natv M) (natv k) = natv (c_p4c_size (list_nth_or (" X ") k sx_Z))) -> "
				"paLT (natv M) (ms (natv (list_len (" S ")))) -> paLT (natv N) (ms (natv (list_len (" X ")))) -> "
				"sx_isNat (c_p4c_idx_gn L J M N) /\\ natv (c_p4c_idx_gn L J M N) = pAdd (p4c_gs D (natv J) (natv M)) (p4c_ns D (natv J) (natv M) (natv N))")
			(curried 11 (λ (h)
				(lets ((nG `(Lsyl sxa_p4cGsTy (sylc (!! sxa_takeTy x (!! sxa_p4cGsTz x)) ,(h 5) ,(h 1))))
						(nS `(Lsyl sxa_p4cSzTy (sylc (!! sxa_takeTy x (!! sxa_p4cSzTz x)) ,(h 6) ,(h 2))))
						(gs (mp* `(! sxa_p4cGsTake (p4c_gszG D (natv J)) (c_bk_spine (sx_arg1 (c_bk_body L J))) M j) (h 1) (h 5)
							(hf-conv 'p4cLc_k_gsz_2 'c_p4c_gszEq 'sxa_p4cGsTv 'sxa_p4cGsTz (h 7) (h 5)) (h 9)))
						(ns (mp* '(!! sxa_p4cNs k) (h 2) (h 6) (h 8) (h 10)))
						(in `(Lsyl ws_ifF ,(not-none (h 4))))
						(out `(Lsyl ws_ifF ,(not-none (h 3))))
						(nI `(mpbird (Lsyl sx_indCong ,in) ,nS)))
					`(iand (mpbird (Lsyl sx_indCong ,out) (sylc nat_addTy ,nG ,nI))
						,(tr `(Lsyl natvEq ,out) `(sylc sxa_addV ,nG ,nI) `(sylc pAddEq ,gs ,(tr `(Lsyl natvEq ,in) ns))))))))))
