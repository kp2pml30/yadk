# `+i`, `-I` and so on are no words for the pushing's reader either
(define-library (frontend lisp push units)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(backend object proof eval)
		(frontend sx text terms)
		(only (frontend sx source tac) tset)
		(only (frontend lisp push places) mp*)
		(only (frontend lisp push tables) is-nat value)
		(only (frontend lisp push gives) chars-set)
		(only (frontend lisp push tokens) code)
		(prefix (only (frontend lisp push tokens) F) frontend/lisp/push/tokens:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/push/units"))
		(import-unit F frontend/lisp/push/tokens:F)
		(define nat-set 'sxd_natvSet)

		# -- The list of octets that the characters of a word come from
		(theorem F lhuNever ((P wff) (C L class) (hc #"xSet C") (hl #"xSet L")) #"lm_nil = lp_c C L -> P"
			`(sylc absurd (La1i ,(ne 0 2)) ,(fst `(xInjD ,(num-set 0) ,(num-set 0) ,(num-set 2) (xSetP (xSetP ,(num-set 8) hc) hl) Lid))))
		(define (nil-chars eq) (tr `(Lsyl lwiCharsC ,eq) '(La1i lpd_charsNil)))
		# a part of a `Cons` with its type, 1 deeper
		(define first (fst (snd 'anr)))
		(define rest (snd (snd 'anr)))
		(define cons-chars (tr '(Lsyl lwiCharsC (Lsyl anl anr)) (mp* 'lpd_charsCons `(Lsyl sx_isNat_elE ,first) rest)))
		(theorem F lhuNil ((L class)) #"sx_isList sxt_Nat L /\ lpd_chars L = lm_nil -> L = sx_Nil"
			(cases* '(Lsyl lwiListCases anl) 'anr
				`(Lsyl (lhuNever ,nat-set ,chars-set) ,(tr (sym (snd 'anl)) cons-chars))))
		(def F local lhuFrom ((L C K A R class)) wff
			#"(L = sx_Cons A R /\ (sx_isNat A /\ natv A = C)) /\ (sx_isList sxt_Nat R /\ lpd_chars R = K)")
		(theorem F lhuCons ((L C K class) (hc #"xSet C") (hk #"xSet K")) #"sx_isList sxt_Nat L /\ lpd_chars L = lp_c C K -> lhuFrom L C K (sx_arg1 L) (sx_arg2 L)"
			(cases* '(Lsyl lwiListCases anl)
				`(Lsyl (lhuNever hc hk) ,(tr (sym (nil-chars 'anr)) (snd 'anl)))
				`(Lmpd (Lsyl (lhkFirst ,nat-set ,chars-set hc hk) ,(tr (sym cons-chars) (snd 'anl)))
					(exp (iand (iand ,(down (fst 'anr)) (iand (Lsyl sx_isNat_elE ,(down first)) ,(fst 'anr))) (iand ,(down rest) ,(snd 'anr)))))))

		# -- 2 octets that are a sign and an I
		(generate F (λ (env mutation) (list (equation env '(lhuUnitE (C S) ((sx_isNat C) (sx_isNat S)) (lps_unit__p (sx_Cons C (sx_Cons S (sx_Nil)))))))))
		(theorem F lhuAnd ((X Y class)) #"X = sx_True /\ Y = sx_True -> bool_and X Y = sx_True"
			(tr `(Lsyl ws_ifT ,(tr '(Lsyl sx_headEq anl) '(La1i sx_headNode))) 'anr))
		(theorem F lhuCapital ((C class)) #"pNat C /\ pAdd C u20 = sxt_i -> C = Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 u1)))))" (proof (by lia :cert ((0 1)))))
		(define (is-list ns) (if (null? ns) 'sx_isList_Nil `(ax_mp ,(is-list (cdr ns)) (ax_mp (ax_mp ,(is-nat (car ns)) sx_isNat_el) sx_isList_Cons))))
		(define (makes ns typed p) `(Lsyl (lhcAmongMakes ,(is-nat (car ns)) ,(value (car ns)) ,(is-list ns)) (iand ,typed ,p)))
		(define (first-of ns typed p) (makes ns typed `(orld ,p)))
		(define (second-of ns typed p) (makes ns typed `(orrd ,(first-of (cdr ns) typed p))))
		(theorem F lhuSign ((C class)) #"sx_isNat C /\ (natv C = sxt_plus \/ natv C = sxt_minus) -> lps_among C (sx_Cons (sx_B1 (sx_B1 (sx_B0 (sx_B1 (sx_B0 (sx_B1 sx_Z)))))) (sx_Cons (sx_B1 (sx_B0 (sx_B1 (sx_B1 (sx_B0 (sx_B1 sx_Z)))))) sx_Nil)) = sx_True"
			(cases* 'anr (first-of '(43 45) (fst 'anl) 'anr) (second-of '(43 45) (fst 'anl) 'anr)))
		(theorem F lhuLetter ((C class)) #"sx_isNat C /\ lr_like (natv C) sxt_i -> lps_among C (sx_Cons (sx_B1 (sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B1 (sx_B1 sx_Z))))))) (sx_Cons (sx_B1 (sx_B0 (sx_B0 (sx_B1 (sx_B0 (sx_B0 (sx_B1 sx_Z))))))) sx_Nil)) = sx_True"
			(cases* 'anr (first-of '(105 73) (fst 'anl) 'anr)
				(second-of '(105 73) (fst 'anl) `(Lsyl lhuCapital (iand (Lsyl natvNat ,(fst 'anl)) anr)))))
		(theorem F lhuTwo ((C S class)) #"(sx_isNat C /\ lr_like (natv C) sxt_i) /\ (sx_isNat S /\ (natv S = sxt_plus \/ natv S = sxt_minus)) -> lps_unit__p (sx_Cons C (sx_Cons S sx_Nil)) = sx_True"
			(tr (mp* 'lhuUnitE (fst 'anl) (fst 'anr)) '(Lsyl lhuAnd (iand (Lsyl lhuLetter anl) (Lsyl lhuSign anr)))))
		(theorem F lhuTwoC ((L A B M K class)) #"L = sx_Cons A M /\ (M = sx_Cons B K /\ K = sx_Nil) -> lps_unit__p L = lps_unit__p (sx_Cons A (sx_Cons B sx_Nil))"
			`(Lsyl lps_unit__pEq ,(tr 'anl `(sylc sx_Cons_eq ,refl ,(tr (fst 'anr) `(sylc sx_Cons_eq ,refl ,(snd 'anr)))))))
		(theorem F lhuLikeC ((C D class)) #"C = D -> (lr_like C sxt_i <-> lr_like D sxt_i)" (proof (by congr)))
		(theorem F lhuSignC ((C D class)) #"C = D -> (C = sxt_plus \/ C = sxt_minus <-> D = sxt_plus \/ D = sxt_minus)" (proof (by congr)))
		(theorem F lhuIsUnit ((L class)) #"sx_isList sxt_Nat L /\ lr_unit (lpd_chars L) -> lps_unit__p L = sx_True"
			(let ((nil (tset '(0 . 0))))
				(open 'anr
					(list '(s c)
						# 1 is the first octet, 2 the second, 3 that nothing is behind them; what the characters are is 3 deeper then
						`(Lmpd (Lsyl (lhuCons xSetS ,(code 'xSetS nil)) (iand ,(fst 'anl) ,(fst 'anr)))
							(exp (Lmpd (Lsyl (lhuCons xSetS ,nil) ,(snd 'anr))
								(exp (Lmpd (Lsyl lhuNil ,(snd 'anr))
									(exp ,(let* ((one (fst (downs 2 'anr))) (two (fst (down 'anr))) (says (snd (downs 3 'anr))))
										(tr `(Lsyl lhuTwoC (iand ,(fst one) (iand ,(fst two) anr)))
											`(Lsyl lhuTwo (iand
												(iand ,(fst (snd one)) (mpbird (Lsyl lhuLikeC ,(snd (snd one))) ,(snd says)))
												(iand ,(fst (snd two)) (mpbird (Lsyl lhuSignC ,(snd (snd two))) ,(fst says)))))))))))))))))
		(theorem F lhuUnit ((L class)) #"sx_isList sxt_Nat L /\ ~ lps_unit__p L = sx_True -> ~ lr_unit (lpd_chars L)"
			`(mtand anr (Lsyl lhuIsUnit (iand ,(fst 'anl) anr))))))
