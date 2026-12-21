# Copied from R3.4b/bktLt.scm for the byte backend; this is the source
(define-library (R3.1.3 fwd lt)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.1.3 fwd mem) F) mem:)
		(only (model amd64 mem sem) bkM-lt bkM-nat)
		(only (R3.1.3 stagebe R3.2.3 bk dcell) sApp sElim sExps sH)
		(only (R3.1.3 stagebe R3.2.3 x xsLib) xs-clt xs-cnat)
		(only (R3.1.3 fwd walk) p4t-eq)
		(only (R3.1.3 fwd src) p4t-ls p4t-lv p4t-ol p4t-p p4t-qn))
	(export F p4t-ltc p4t-natJ p4t-NEgt p4t-NEq p4t-rv p4t-bs p4t-put p4t-bank p4t-mov p4t-segLt p4t-stepLt)
	(begin
		(define F (unit "R3.1.3/fwd/lt"))
		(import-unit F mem:F)
		# Facts for the 14-slot unsigned compare: padding of 2- and 3-octet slots, division by `2^63` under a context, and the
		# first operand of a division rewritten
		(theorem F p4t_nopsE2 ((B C class)) #"p4t_nops (bk_e2 B C) u2"
			'(!! ax_gen a bk_padE2))
		(theorem F p4t_nopsE3 ((B C D class)) #"p4t_nops (bk_e3 B C D) (Tb1 u1)"
			'(!! ax_gen a bk_padE3))
		(theorem F p4t_divX ((X Y D Q T class)) #"X = Y -> n1f_div Y D Q T -> n1f_div X D Q T"
			'(exp @ iand (Lsyl anl anr) (mEqTrd anl (Lsyl anr anr))))
		(theorem F p4t_div63 ((X class) (bound q t set))
			#"pNat X -> E. q E. t n1f_div X (a64_pow2 bk_sh63) q t"
			(mm1-proof
				(let*
					((nd '(mpbir (bNatCong bkU_pw63) tu8000000000000000))
						(pos '(mpbir (ordLtCongR bkU_pw63) bkU_halfPos)))
					(let
						((REM
								(list 'Lmpd 'Lid (list 'Lmpd (list 'La1i pos) (list 'Lmpd (list 'La1i nd) '(La1i word_remTotal))))))
						(refine
							(list 'Lmpd REM
								'(La1i (Lsyl excom (!! eximi t (Lmpd anrr (!! eximd q (exp (iand (iand (Lsyl indNatCv anrl) (iand (Lsyl indNatCv anll) (Lsyl anl anlr))) (opsSym anrr))))))))))))))
		(theorem F p4t_quot ((G wff) (X Q T class) (h #"G -> n1f_div X (a64_pow2 bk_sh63) Q T"))
			#"G -> bk_quot63 X Q T"
			'(bkU_shiftQ (Lsyl anl h) (Lsyl anr h)))
		(define p4t-ltc
			'(mz u1 u2 (Tb1 u1) u4 (Tb1 u2) (Tb0 (Tb1 u1)) (Tb1 (Tb1 u1)) u8 (Tb1 u4) (Tb0 (Tb1 u2))
				(Tb1 (Tb1 u2)) (Tb0 (Tb0 (Tb1 u1))) (Tb1 (Tb0 (Tb1 u1)))))
		(define (p4t-natJ j) (if (= j 0) 'pZeroNat (bkM-nat j)))
		(define (p4t-NEgt a b)
			(list 'La1i
				(list 'mt (list 'mpbid '(Lsyl ordLtCongR Lid) (list 'La1i (bkM-lt b a)))
					(list 'ordIrrefl (p4t-natJ b)))))
		(define (p4t-NEq a b) (if (< b a) (p4t-NEgt a b) (list 'Lsyl '(con3 Teqcom) (p4t-NEgt b a))))
		(define (p4t-rv chain K)
			(let* ((e (car chain)))
				(if (= (car e) K)
					(let* ((bv (sApp 'bankValue (list 'La1i (p4t-natJ K)) (mm1-nth 1 e))))
						(if (mm1-null? (cdr (cdr e))) bv (list 'mEqTrd bv (p4t-rv (cdr chain) (mm1-nth 2 e)))))
					(list 'mEqTrd
						(sApp 'bkK_movO (list 'La1i (p4t-natJ K))
							(sApp 'x_putMove (list 'La1i (p4t-natJ (car e))) (mm1-nth 1 e))
							(p4t-NEq K (car e))) (p4t-rv (cdr chain) K)))))
		(define (p4t-bs chain)
			(if (mm1-null? chain) '(La1i ir_setIsSet)
				(sApp 'a64f_bankSet (p4t-bs (cdr chain))
					(list 'La1i (list 'bkLc_natSet (p4t-natJ (car (car chain)))))
					(list 'Lsyl 'bkLc_natSet (mm1-nth 1 (car chain))))))
		(define (p4t-put chain j np) (cons (list j np) chain))
		(define (p4t-bank chain j np) (cons (list j np) (cons (list 16 '(La1i pZeroNat)) chain)))
		(define (p4t-mov chain g h ng)
			(cons (list h (list 'mpbird (list 'Lsyl 'bNatCong (p4t-rv chain g)) ng) g) chain))
		(define (p4t-segLt taken)
			(mm1-lazy
				(let ((qn p4t-qn))
					(let ((ol p4t-ol))
						(letrec
							((H (lambda (d i) (if (= d 0) (sH 21 i) (list 'Lsyl (sH 21 i) (mm1-apply-variadic p4t-p (p4t-ls d)))))))
							(letrec ((src (lambda (d) (list 'Lsyl 'anl (H d 1)))))
								(letrec ((SIZE (lambda (d) (sApp 'p4cU_size (H d 5) (H d 6))))) (letrec ((sizeLt (lambda (d q) (mm1-lazy (tac-bind (tac-bind (xs-clt q 14) (lambda (%v231) (tac-return (list 'La1i %v231)))) (lambda (%v232) (tac-return (list 'mpbird (list 'Lsyl 'ordLtCongR (SIZE d)) %v232)))))))) (letrec ((natQ (lambda (q) (mm1-lazy (tac-bind (xs-cnat q) (lambda (%v234) (tac-return (list 'La1i %v234)))))))) (letrec ((QE (lambda (q c) (mm1-lazy (tac-bind (tac-bind (p4t-eq q c) (lambda (%v237) (tac-return (list 'La1i %v237)))) (lambda (%v238) (tac-return (list 'iand %v238 '(La1i mEqId))))))))) (letrec ((INS (lambda (d n) (mm1-lazy (tac-bind (mm1-call qn n) (lambda (q) (let ((c (mm1-nth n p4t-ltc))) (tac-bind (if (= n 0) (tac-bind (QE q c) (lambda (%v243) (mm1-call ol 13 %v243))) (tac-bind (tac-bind (QE q c) (lambda (%v244) (tac-return (list 'orrd %v244)))) (lambda (%v245) (mm1-call ol (- 13 n) %v245)))) (lambda (%v246) (tac-return (sApp 'p4cU_ins (H d 5) (H d 6) %v246))))))))))) (letrec ((slot (lambda (d n mem) (mm1-lazy (tac-bind (tac-bind (mm1-call qn n) (lambda (%v252) (natQ %v252))) (lambda (%v254) (tac-bind (tac-bind (mm1-call qn n) (lambda (%v253) (sizeLt d %v253))) (lambda (%v255) (tac-bind (INS d n) (lambda (%v256) (tac-return (sApp 'p4t_slotQ (H d 1) mem (H d 2) (H d 3) (H d 4) %v254 %v255 %v256)))))))))))) (letrec ((nK (lambda (d n) (mm1-lazy (tac-bind (tac-bind (mm1-call qn n) (lambda (%v261) (natQ %v261))) (lambda (%v263) (tac-bind (tac-bind (mm1-call qn n) (lambda (%v262) (sizeLt d %v262))) (lambda (%v264) (tac-return (sApp 'p4t_idxNatQ (src d) (H d 2) (H d 3) (H d 4) %v263 %v264)))))))))) (letrec ((nP (lambda (d n) (mm1-lazy (tac-bind (nK d n) (lambda (%v266) (tac-return (list 'Lsyl 'bk_addrNat %v266)))))))) (letrec ((next (lambda (d n) (mm1-lazy (tac-bind (tac-bind (mm1-call qn n) (lambda (%v270) (natQ %v270))) (lambda (%v271) (tac-bind (nK d n) (lambda (%v272) (tac-return (sApp 'p4t_nextSlot (src d) (H d 2) (H d 3) (H d 4) %v271 %v272)))))))))) (letrec ((moveTo (lambda (d n s) (mm1-lazy (tac-bind (tac-bind (tac-bind (next d n) (lambda (%v276) (tac-return (list 'opsSym %v276)))) (lambda (%v277) (tac-return (list 'Lsyl 'p4t_seenCongP %v277)))) (lambda (%v278) (tac-return (list 'mpbird %v278 s)))))))) (letrec ((adv (lambda (d ins n len S s) (mm1-lazy (tac-bind (tac-bind (tac-bind (nP d n) (lambda (%v282) (tac-return (list 'sylc 'pAddNat %v282 len)))) (lambda (%v283) (tac-return (list 'Lsyl 'bkLc_natSet %v283)))) (lambda (%v284) (tac-return (sApp 'p4t_adv ins %v284 S '(La1i ir_setIsSet) s)))))))) (letrec ((pads (lambda (d n J N S s nops) (mm1-lazy (tac-bind (slot d n (H d 7)) (lambda (%v296) (tac-bind (nP d n) (lambda (%v297) (tac-bind (tac-bind (xs-cnat J) (lambda (%v293) (tac-return (list 'La1i %v293)))) (lambda (%v298) (tac-bind (tac-bind (xs-cnat N) (lambda (%v294) (tac-return (list 'La1i %v294)))) (lambda (%v299) (tac-bind (tac-bind (p4t-eq (list 'pAdd J N) 'bk_ten) (lambda (%v295) (tac-return (list 'La1i %v295)))) (lambda (%v300) (tac-return (sApp 'p4t_pads %v296 %v297 S '(La1i ir_setIsSet) %v298 %v299 %v300 nops s)))))))))))))))) (letrec ((binA (lambda (d) (sApp 'p4cP3_binA (src d) (H d 2) (H d 3) (H d 4) (H d 5) (list 'orrd (H d 6)))))) (letrec ((enLe (lambda (d) (sApp 'bkK_asym '(La1i bkS_enNat) (list 'Lsyl 'anl (binA d)))))) (letrec ((XA (lambda (d) (sApp 'p4cK_xaLt (H d 1) (list 'Lsyl 'anrl (binA d)) (enLe d))))) (letrec ((YA (lambda (d) (sApp 'p4cK_xaLt (H d 1) (list 'Lsyl 'anrr (binA d)) (enLe d))))) (letrec ((nva (lambda (d) (list 'Lsyl 'anl (H d 11))))) (letrec ((nvb (lambda (d) (list 'Lsyl 'anl (H d 12))))) (letrec ((nDv (lambda (d) (list 'Lsyl 'anl (H d 13))))) (letrec ((nQd (lambda (d) (list 'Lsyl 'anll (H d 15))))) (letrec ((nQb (lambda (d) (list 'Lsyl 'anll (H d 16))))) (letrec ((nQa (lambda (d) (list 'Lsyl 'anll (H d 17))))) (letrec ((nE (lambda (d) (list 'Lsyl 'anl (H d 18))))) (letrec ((low (lambda (g) (list 'La1i (list 'iani (p4t-natJ g) (bkM-lt g 8)))))) (let ((padAbs '(La1i p4t_nopsAbs))) (let ((padE4 '(La1i p4t_nopsE4))) (let ((padE3 '(La1i p4t_nopsE3))) (let ((padE2 '(La1i p4t_nopsE2))) (letrec ((c1 (lambda (d) (p4t-put '() 1 (nva d))))) (letrec ((c2 (lambda (d) (p4t-put (c1 d) 0 (nvb d))))) (letrec ((c3 (lambda (d) (p4t-bank (c2 d) 1 (nDv d))))) (letrec ((c4 (lambda (d) (p4t-bank (c3 d) 1 (nQd d))))) (letrec ((c5 (lambda (d) (p4t-mov (c4 d) 1 2 (nQd d))))) (letrec ((c6 (lambda (d) (p4t-mov (c5 d) 0 1 (nvb d))))) (letrec ((c7 (lambda (d) (p4t-bank (c6 d) 1 (nQb d))))) (letrec ((c8 (lambda (d) (p4t-mov (c7 d) 1 0 (nQb d))))) (letrec ((c9 (lambda (d) (p4t-put (c8 d) 1 (nva d))))) (letrec ((c10 (lambda (d) (p4t-bank (c9 d) 1 (nQa d))))) (letrec ((c11 (lambda (d) (p4t-bank (c10 d) 1 (nE d))))) (letrec ((c13 (lambda (d) (if (mm1-truthy taken) (c11 d) (p4t-mov (c11 d) 0 2 (nQb d)))))) (letrec ((ld (lambda (d n g A V rd c s) (mm1-lazy (tac-bind (tac-bind (tac-bind (tac-bind (slot d n (H d 7)) (lambda (%v305) (tac-return (sApp 'p4t_loadD %v305 (low g) (list 'Lsyl 'anl A) (list 'Lsyl 'anr A) V rd)))) (lambda (%v306) (adv d %v306 n '(La1i tu8) (p4t-bs c) s))) (lambda (%v307) (pads d n 'u8 'u2 (p4t-bs c) %v307 padAbs))) (lambda (%v308) (moveTo d n %v308))))))) (letrec ((sb (lambda (d n V wv eq c s) (mm1-lazy (tac-bind (tac-bind (tac-bind (tac-bind (slot d n (H d 7)) (lambda (%v315) (tac-return (sApp 'p4t_subRD %v315 wv eq)))) (lambda (%v317) (tac-bind (tac-bind (xs-cnat '(Tb1 u1)) (lambda (%v316) (tac-return (list 'La1i %v316)))) (lambda (%v318) (adv d %v317 n %v318 (p4t-bs c) s))))) (lambda (%v319) (pads d n '(Tb1 u1) '(Tb1 (Tb1 u1)) (p4t-bs c) %v319 padE3))) (lambda (%v320) (moveTo d n %v320))))))) (letrec ((sh (lambda (d n div c s) (mm1-lazy (tac-bind (tac-bind (tac-bind (tac-bind (slot d n (H d 7)) (lambda (%v325) (tac-return (sApp 'p4t_shrD %v325 (list 'La1i (bkM-nat 63)) (list 'La1i (bkM-lt 63 64)) div)))) (lambda (%v326) (adv d %v326 n '(La1i tu4) (p4t-bs c) s))) (lambda (%v327) (pads d n 'u4 '(Tb0 (Tb1 u1)) (p4t-bs c) %v327 padE4))) (lambda (%v328) (moveTo d n %v328))))))) (letrec ((mv (lambda (d n g h cprev c s) (mm1-lazy (tac-bind (tac-bind (tac-bind (tac-bind (slot d n (H d 7)) (lambda (%v335) (tac-return (sApp 'p4t_movRD %v335 (list 'La1i (p4t-natJ g)) (list 'La1i (bkM-lt g 16)) (list 'La1i (p4t-natJ h)) (list 'La1i (bkM-lt h 16)) (mm1-nth 1 (car c)))))) (lambda (%v337) (tac-bind (tac-bind (xs-cnat '(Tb1 u1)) (lambda (%v336) (tac-return (list 'La1i %v336)))) (lambda (%v338) (adv d %v337 n %v338 (p4t-bs c) s))))) (lambda (%v339) (pads d n '(Tb1 u1) '(Tb1 (Tb1 u1)) (p4t-bs c) %v339 padE3))) (lambda (%v340) (moveTo d n %v340))))))) (letrec ((wrapE (lambda (d cprev eqH) (list 'mEqTrd (list 'Lsyl 'bkM_wrapCong (list 'Taddeqd (p4t-rv cprev 0) '(La1i mEqId))) (list 'mEqTrd eqH (list 'opsSym (list 'Lsyl 'bkM_wrapCong (p4t-rv cprev 1)))))))) (letrec ((S11 (lambda (d) (mm1-lazy (tac-bind (ld d 0 1 (XA d) (nva d) (H d 9) (c1 d) (H d 8)) (lambda (s1) (tac-bind (ld d 1 0 (YA d) (nvb d) (H d 10) (c2 d) s1) (lambda (s2) (tac-bind (sb d 2 (nDv d) (H d 13) (wrapE d (c2 d) (H d 14)) (c3 d) s2) (lambda (s3) (tac-bind (sh d 3 (sApp 'p4t_divX (p4t-rv (c3 d) 1) (H d 15)) (c4 d) s3) (lambda (s4) (tac-bind (mv d 4 1 2 (c4 d) (c5 d) s4) (lambda (s5) (tac-bind (mv d 5 0 1 (c5 d) (c6 d) s5) (lambda (s6) (tac-bind (sh d 6 (sApp 'p4t_divX (p4t-rv (c6 d) 1) (H d 16)) (c7 d) s6) (lambda (s7) (tac-bind (mv d 7 1 0 (c7 d) (c8 d) s7) (lambda (s8) (tac-bind (ld d 8 1 (XA d) (nva d) (H d 9) (c9 d) s8) (lambda (s9) (tac-bind (sh d 9 (sApp 'p4t_divX (p4t-rv (c9 d) 1) (H d 17)) (c10 d) s9) (lambda (s10) (sb d 10 (nE d) (H d 18) (wrapE d (c10 d) (H d 19)) (c11 d) s10))))))))))))))))))))))))) (letrec ((eq13 (lambda (d) (mm1-lazy (tac-bind (tac-bind (nP d 11) (lambda (%v362) (tac-bind (tac-bind (xs-cnat '(Tb0 (Tb1 u4))) (lambda (%v361) (tac-return (list 'La1i %v361)))) (lambda (%v363) (tac-return (list 'Daddass %v362 '(La1i tu2) %v363)))))) (lambda (%v379) (tac-bind (tac-bind (tac-bind (tac-bind (p4t-eq '(pAdd u2 (Tb0 (Tb1 u4))) '(pAdd bk_ten bk_ten)) (lambda (%v364) (tac-return (list 'La1i %v364)))) (lambda (%v365) (tac-return (list 'Lsyl 'Taddeq2 %v365)))) (lambda (%v377) (tac-bind (tac-bind (tac-bind (tac-bind (nP d 11) (lambda (%v368) (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v366) (tac-return (list 'La1i %v366)))) (lambda (%v369) (tac-bind (tac-bind (xs-cnat 'bk_ten) (lambda (%v367) (tac-return (list 'La1i %v367)))) (lambda (%v370) (tac-return (list 'Daddass %v368 %v369 %v370)))))))) (lambda (%v371) (tac-return (list 'opsSym %v371)))) (lambda (%v375) (tac-bind (tac-bind (tac-bind (next d 11) (lambda (%v372) (tac-return (list 'Lsyl 'Taddeq1 %v372)))) (lambda (%v373) (tac-bind (next d 12) (lambda (%v374) (tac-return (list 'mEqTrd %v373 %v374)))))) (lambda (%v376) (tac-return (list 'mEqTrd %v375 %v376)))))) (lambda (%v378) (tac-return (list 'mEqTrd %v377 %v378)))))) (lambda (%v380) (tac-return (list 'mEqTrd %v379 %v380)))))))))) (letrec ((S13 (lambda (d) (mm1-lazy (if (mm1-truthy taken) (tac-bind (tac-bind (nK d 13) (lambda (%v414) (tac-bind (tac-bind (tac-bind (mm1-call qn 13) (lambda (%v410) (natQ %v410))) (lambda (%v412) (tac-bind (tac-bind (mm1-call qn 13) (lambda (%v411) (sizeLt d %v411))) (lambda (%v413) (tac-return (sApp 'p4t_idxLtQ (src d) (H d 2) (H d 3) (H d 4) %v412 %v413)))))) (lambda (%v415) (tac-return (sApp 'p4cK_ripLt (H d 1) %v414 %v415 '(La1i pZeroNat) (list 'La1i (bkM-lt 0 10)))))))) (lambda (RL) (tac-bind (tac-bind (tac-bind (tac-bind (eq13 d) (lambda (%v418) (tac-bind (tac-bind (tac-bind (nP d 13) (lambda (%v416) (tac-return (list 'Dadd02 %v416)))) (lambda (%v417) (tac-return (list 'opsSym %v417)))) (lambda (%v419) (tac-return (list 'mEqTrd %v418 %v419)))))) (lambda (%v420) (tac-return (list 'Lsyl 'word_ltCongL %v420)))) (lambda (%v421) (tac-return (list 'mpbird %v421 (list 'Lsyl 'anr (sApp 'bkK_31w (list 'Lsyl 'anl RL) (list 'Lsyl 'anr RL))))))) (lambda (END) (tac-bind (tac-bind (slot d 11 (H d 7)) (lambda (%v423) (tac-bind (nP d 11) (lambda (%v424) (tac-bind (tac-bind (xs-cnat '(Tb0 (Tb1 u4))) (lambda (%v422) (tac-return (list 'La1i %v422)))) (lambda (%v425) (tac-return (sApp 'p4t_takeD %v423 %v424 %v425 (list 'La1i (bkM-lt 18 128)) END (list 'mEqTrd (p4t-rv (c11 d) 1) (H d 20)))))))))) (lambda (tk) (tac-bind (tac-bind (tac-bind (eq13 d) (lambda (%v426) (tac-return (list 'opsSym %v426)))) (lambda (%v427) (tac-return (list 'Lsyl 'p4t_seenCongP %v427)))) (lambda (%v433) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (nP d 11) (lambda (%v428) (tac-return (list 'sylc 'pAddNat %v428 '(La1i tu2))))) (lambda (%v429) (tac-return (list 'Lsyl 'bkS_TaddNat %v429)))) (lambda (%v430) (tac-return (list 'Lsyl 'bkLc_natSet %v430)))) (lambda (%v431) (tac-bind (S11 d) (lambda (%v432) (tac-return (sApp 'p4t_adv tk %v431 (p4t-bs (c11 d)) '(La1i ir_setIsSet) %v432)))))) (lambda (%v434) (tac-return (list 'mpbird %v433 %v434)))))))))))) (tac-bind (tac-bind (slot d 11 (H d 7)) (lambda (%v435) (tac-return (sApp 'p4t_fallD %v435 (list 'mpbird (list 'noteqd (list 'Lsyl 'Teqeq1 (p4t-rv (c11 d) 1))) (H d 20)))))) (lambda (fl) (tac-bind (tac-bind (tac-bind (tac-bind (S11 d) (lambda (%v436) (adv d fl 11 '(La1i tu2) (p4t-bs (c11 d)) %v436))) (lambda (%v437) (pads d 11 'u2 'u8 (p4t-bs (c11 d)) %v437 padE2))) (lambda (%v438) (moveTo d 11 %v438))) (lambda (s12) (mv d 12 0 2 (c11 d) (c13 d) s12)))))))))) (letrec ((ENC (lambda (d) (sApp 'wrW_ltAddR '(La1i bkS_enNat) '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat))) (list 'Lsyl 'anl (binA d)))))) (letrec ((CA (lambda (d) (sApp 'p4cK_caLt (H d 1) '(La1i bkS_enNat) (ENC d))))) (let ((WR0 (sApp 'p4t_storeW (H 0 1) (H 0 7) '(La1i bkS_enNat) (ENC 0) (H 0 21)))) (let ((WR (list 'Lsyl WR0 'anl))) (let ((RES (p4t-rv (c13 1) 2))) (let ((WR3 (list 'mpbid (list 'bkM_wrD '(La1i mEqId) '(La1i mEqId) (list 'opsSym RES)) WR))) (let ((mem2 (sApp 'p4c_wrMem (H 1 7) (list 'mpbird '(Lsyl p4t_cWr3 anr) WR) (list 'Lsyl 'anl (CA 1)) '(La1i (ax_mp bkS_enNat p4cP2_caNlt))))) (tac-bind (tac-bind (slot 1 13 (H 1 7)) (lambda (%v439) (tac-return (sApp 'p4t_storeD %v439 (low 2) (list 'Lsyl 'anl (CA 1)) (list 'Lsyl 'anr (CA 1)) WR3)))) (lambda (st) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (nP 1 13) (lambda (%v440) (tac-return (list 'sylc 'pAddNat %v440 '(La1i tu8))))) (lambda (%v441) (tac-return (list 'Lsyl 'bkLc_natSet %v441)))) (lambda (%v443) (tac-bind (tac-bind (S13 0) (lambda (%v442) (tac-return (list 'Lsyl %v442 'anl)))) (lambda (%v444) (tac-return (sApp 'p4t_adv st %v443 (p4t-bs (c13 1)) '(Lsyl (!! iex w2) anr) %v444)))))) (lambda (%v445) (tac-return (list 'mpbird (sApp 'p4t_seenCongSM '(La1i mEqId) 'anr) %v445)))) (lambda (stw) (tac-bind (tac-bind (tac-bind (slot 1 13 mem2) (lambda (%v447) (tac-bind (nP 1 13) (lambda (%v448) (tac-bind (tac-bind (p4t-eq '(pAdd u8 u2) 'bk_ten) (lambda (%v446) (tac-return (list 'La1i %v446)))) (lambda (%v449) (tac-return (sApp 'p4t_pads %v447 %v448 (p4t-bs (c13 1)) '(La1i ir_setIsSet) '(La1i tu8) '(La1i tu2) %v449 padAbs stw)))))))) (lambda (%v450) (moveTo 1 13 %v450))) (lambda (s14) (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (tac-bind (mm1-call qn 14) (lambda (%v451) (p4t-eq '(Tb0 (Tb1 (Tb1 u1))) %v451))) (lambda (%v452) (tac-return (list 'La1i %v452)))) (lambda (%v453) (tac-return (list 'Lsyl 'p4cLc_k_idx_4 %v453)))) (lambda (%v454) (tac-return (list 'Lsyl 'bkL_addrCong %v454)))) (lambda (%v455) (tac-return (list 'Lsyl 'p4t_seenCongP %v455)))) (lambda (%v456) (tac-return (list 'mpbird %v456 s14)))) (lambda (s14u) (let ((SEEN (list 'mpbid (sApp 'p4t_seenCongSM '(La1i mEqId) 'anr) s14u))) (tac-return (sExps 21 (list 'Lmpd (list 'Lsyl 'bytes_materialize (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl WR0)))) (sElim '(w2) (list '!! 'n1f_exD 'b2 (p4t-bs (c13 1)) '(aneq2d (sylc p4t_seenCongSM Lid (La1i mEqId))) (list 'iand WR SEEN))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		# Template `ltu`, top bits equal: the borrow bit of `va - vb` is stored
		(theorem F p4t_segLtT
			((L D Y class) (p r set) (bound tr set) (j M T b m va vb Dv Qd Td Qb Tb Qa Ta E set)
				(bound f x y k b2 set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_op f (ir_l2 x y) k -> f = ir_fLtU64 -> p4c_mem L D m -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> a64_rd m (p4c_xa L (bk_en L j M T) x) va -> a64_rd m (p4c_xa L (bk_en L j M T) y) vb -> x_word va -> x_word vb -> x_word Dv -> a64_wrap (pAdd vb Dv) = a64_wrap va -> n1f_div Dv (a64_pow2 bk_sh63) Qd Td -> n1f_div vb (a64_pow2 bk_sh63) Qb Tb -> n1f_div va (a64_pow2 bk_sh63) Qa Ta -> x_word E -> a64_wrap (pAdd Qb E) = a64_wrap Qa -> E = mz -> x_word Qd -> E. b2 (a64_wr m (p4c_ca L (bk_en L j M T)) Qd (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 Qd) u8) /\ p4f_seen Y p r tr (bk_addr (p4c_idx L j M T bk_ltN)) b2 (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 Qd) u8))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36) (p4t-segLt #true))))
		# Template `ltu`, top bits differ: the top bit of `vb` is stored
		(theorem F p4t_segLtF
			((L D Y class) (p r set) (bound tr set) (j M T b m va vb Dv Qd Td Qb Tb Qa Ta E set)
				(bound f x y k b2 set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> bk_node L j M T = ir_op f (ir_l2 x y) k -> f = ir_fLtU64 -> p4c_mem L D m -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> a64_rd m (p4c_xa L (bk_en L j M T) x) va -> a64_rd m (p4c_xa L (bk_en L j M T) y) vb -> x_word va -> x_word vb -> x_word Dv -> a64_wrap (pAdd vb Dv) = a64_wrap va -> n1f_div Dv (a64_pow2 bk_sh63) Qd Td -> n1f_div vb (a64_pow2 bk_sh63) Qb Tb -> n1f_div va (a64_pow2 bk_sh63) Qa Ta -> x_word E -> a64_wrap (pAdd Qb E) = a64_wrap Qa -> ~ E = mz -> x_word Qb -> E. b2 (a64_wr m (p4c_ca L (bk_en L j M T)) Qb (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 Qb) u8) /\ p4f_seen Y p r tr (bk_addr (p4c_idx L j M T bk_ltN)) b2 (seq_write m (p4cM_off L (bk_en L j M T)) (wr_le64 Qb) u8))"
			(mm1-proof (mm1-with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19 aux20 aux21 aux22 aux23 aux24 aux25 aux26 aux27 aux28 aux29 aux30 aux31 aux32 aux33 aux34 aux35 aux36) (p4t-segLt #false))))
		(theorem F p4t_wbW ((bound x set)) #"x_word x -> word_below word_mod64 x"
			'(iand (sylc bkS_fltFin anr (La1i word_mod64Nat)) anr))
		(define (p4t-stepLt)
			(define h
				(lambda (D i)
					(if (= D 0) (sH 13 i) (list 'Lsyl (sH 13 i) (mm1-apply-variadic p4t-p (p4t-ls D))))))
			(define lv (lambda (D j . xs) (mm1-apply-variadic p4t-lv D j xs)))
			(define (src D) (list 'Lsyl 'anl (h D 1)))
			(define (binA D) (sApp 'p4cP3_binA (src D) (h D 2) (h D 3) (h D 4) (h D 8) (list 'orrd (h D 9))))
			(define (wbA D) (list 'Lsyl 'p4cS_fvalW64 (lv D 1 'anr 'anl)))
			(define (wbB D) (list 'Lsyl 'p4cS_fvalW64 (lv D 2 'anr 'anl)))
			(define (xwA D) (list 'Lsyl 'bkP3_w64W (wbA D))) (define (xwB D) (list 'Lsyl 'bkP3_w64W (wbB D)))
			(define (rdV D i)
				(list 'mpbid '(bkM_rdD sem_ceqidd sem_ceqidd (La1i p4cS_encW64)) (lv D i 'anr 'anr)))
			(define (HS D . xs) (mm1-apply-spread lv D 3 xs))
			(define teqF
				(list 'mEqTrd (HS 3 'anr 'anl)
					(list 'mEqTrd (h 3 8)
						(list 'sylc 'ir_pairEq '(La1i mEqId) (list 'sylc 'ir_pairEq (h 3 9) '(La1i mEqId))))))
			(define ROP
				(sApp '(p4t_rOp2 (ir_pairIsSet ir_n11IsSet ir_czIsSet) bkS_shcEq bkU_shsLt) (HS 3 'anl 'anl)
					(HS 3 'anl 'anr) (lv 3 1 'anl) (lv 3 2 'anl) (wbA 3) (wbB 3) teqF (HS 3 'anr 'anr)))
			(define (RB D . xs) (mm1-apply-spread lv D 4 xs)) (define (SD D) (lv D 5))
			(define (xwD D)
				(list 'Lsyl 'bkP3_w64W (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl (SD D))))))
			(define (wrapId D nat xw) (sApp 'bkM_wrapId nat (list 'Lsyl 'anr xw)))
			(define (wrD D)
				(list 'mEqTrd
					(sApp 'bkM_wrapEq (list 'iand (list 'Lsyl 'anl (xwA D)) (list 'Lsyl 'anr (SD D))))
					(list 'opsSym (wrapId D (list 'Lsyl 'anl (xwA D)) (xwA D)))))
			(define (divD D . xs) (mm1-apply-spread lv D 6 xs))
			(define (divB D . xs) (mm1-apply-spread lv D 7 xs))
			(define (divA D . xs) (mm1-apply-spread lv D 8 xs))
			(define (TA D) (list 'bkU_qTop (xwA D) (list 'p4t_quot (divA D))))
			(define (TB D) (list 'bkU_qTop (xwB D) (list 'p4t_quot (divB D))))
			(define (TD D) (list 'bkU_qTop (xwD D) (list 'p4t_quot (divD D))))
			(define (xwQa D) (list 'bkU_topW (TA D))) (define (xwQb D) (list 'bkU_topW (TB D)))
			(define (xwQd D) (list 'bkU_topW (TD D))) (define (SE D) (lv D 9))
			(define (xwE D)
				(list 'Lsyl 'bkP3_w64W (list 'Lsyl 'anr (list 'Lsyl 'anl (list 'Lsyl 'anl (SE D))))))
			(define (wrE D)
				(list 'mEqTrd
					(sApp 'bkM_wrapEq (list 'iand (list 'Lsyl 'anl (xwQa D)) (list 'Lsyl 'anr (SE D))))
					(list 'opsSym (wrapId D (list 'Lsyl 'anl (xwQa D)) (xwQa D)))))
			(define (CAND D)
				(list 'bkU_hiDiff (xwA D) (xwB D) (list 'iand (xwD D) (wrD D)) (list 'p4t_quot (divD D))))
			(define (SEL D)
				(list 'bkU_select (xwA D) (xwB D) (TA D) (TB D) (CAND D) (list 'iand (xwE D) (wrE D))))
			(define (arm taken)
				(define (SEG D)
					(sApp (if (mm1-truthy taken) 'p4t_segLtT 'p4t_segLtF) (h D 1) (h D 2) (h D 3) (h D 4)
						(h D 8) (h D 9) (h D 6) (h D 5) (rdV D 1) (rdV D 2) (xwA D) (xwB D) (xwD D) (wrD D)
						(divD D) (divB D) (divA D) (xwE D) (wrE D) (lv D 10)
						(if (mm1-truthy taken) (xwQd D) (xwQb D))))
				(define (SG D . xs) (mm1-apply-spread lv D 11 xs))
				(define (RES D) (list 'Lmpd (lv D 10) (list 'Lsyl (if (mm1-truthy taken) 'anl 'anr) (SEL D))))
				(define (CV D) (sApp 'bkS_fReq (RES D) (RB D 'anl 'anl 'anl)))
				(define (WRc D)
					(list 'mpbird (list 'Lsyl 'p4t_cWr3 (lv D 12))
						(list 'mpbid (list 'bkM_wrD '(La1i mEqId) '(La1i mEqId) (CV D)) (SG D 'anl))))
				(define NEXT
					(sApp 'p4t_binLt (h 12 1) (h 12 3) (h 12 4) (h 12 7) (h 12 8) (list 'Lsyl 'anl (binA 12))
						(lv 12 1 'anl) (lv 12 2 'anl) (wbA 12) (wbB 12) (h 12 9) (RB 12 'anl 'anl 'anl)
						(WRc 12) (RB 12 'anl 'anl 'anr)))
				(define (ENC D)
					(sApp 'wrW_ltAddR '(La1i bkS_enNat) '(La1i (ax_mp pTheNat (ax_mp pTheNat pMulNat)))
						(list 'Lsyl 'anl (binA D))))
				(define (CA D) (sApp 'p4cK_caLt (h D 1) '(La1i bkS_enNat) (ENC D)))
				(define mem2
					(sApp 'p4c_wrMem (h 13 6) (WRc 13) (list 'Lsyl 'anl (CA 13))
						'(La1i (ax_mp bkS_enNat p4cP2_caNlt))))
				(define FIN
					(sApp 'p4t_finStep (h 13 1) (h 13 2) (h 13 3) (h 13 4)
						(list 'orld (list 'Lsyl 'p4t_isOpL2 (h 13 8))) (sApp 'p4cU_size (h 13 8) (h 13 9))
						(list 'mpbird (sApp 'p4t_seenCongSM '(La1i mEqId) (lv 13 12)) (SG 13 'anr))
						'(La1i ir_setIsSet) mem2 (lv 13 13) (HS 13 'anl 'anl) (HS 13 'anl 'anr)
						(RB 13 'anl 'anr 'anl) (sApp 'p4t_fnextOp (h 13 3) (h 13 4) (h 13 8)) (h 13 11)
						(RB 13 'anr 'anl) (RB 13 'anl 'anr 'anr) (h 13 10) (h 13 12) (h 13 13)))
				(list 'exp
					(list 'Lmpd (SEG 10)
						(sElim '(b2)
							(list 'Lmpd
								(list 'Lsyl 'bytes_materialize (list 'Lsyl 'anl (list 'Lsyl 'anl (list 'Lsyl 'anl (SG 11 'anl)))))
								(sElim '(m2) (list 'Lmpd NEXT (sElim '(s3) FIN))))))))
			(sExps 13
				(list 'Lmpd (sApp 'p4c_hereArg (h 0 7) (list 'Lsyl 'anrl (binA 0)))
					(sElim '(va)
						(list 'Lmpd (sApp 'p4c_hereArg (h 1 7) (list 'Lsyl 'anrr (binA 1)))
							(sElim '(vb)
								(list 'Lmpd (list 'Lsyl 'p4t_hereState (h 2 7)) (sElim '(z n t) (list 'Lmpd ROP (sElim '(c9 g2 s2) (list 'Lmpd (list 'Lsyl 'bkS_shcSub (list 'iand (wbA 4) (wbB 4))) (sElim '(Dv) (list 'Lmpd (list 'Lsyl 'p4t_div63 (list 'Lsyl 'anl (xwD 5))) (sElim '(Qd Td) (list 'Lmpd (list 'Lsyl 'p4t_div63 (list 'Lsyl 'anl (xwB 6))) (sElim '(Qb Tb) (list 'Lmpd (list 'Lsyl 'p4t_div63 (list 'Lsyl 'anl (xwA 7))) (sElim '(Qa Ta) (list 'Lmpd (list 'Lsyl 'bkS_shcSub (list 'iand (list 'Lsyl 'p4t_wbW (xwQa 8)) (list 'Lsyl 'p4t_wbW (xwQb 8)))) (sElim '(E) (list 'casesd (arm #true) (arm #false))))))))))))))))))))))
		# Template `ltu`: the node step, by the native top bits, R3.2.3's selection lemma and the two arms of the `JRCXZ`
		(theorem F p4t_stepLt
			((L D class) (c0 set) (Y class) (p r set) (bound tr set) (j M T set)
				(bound g w s b m f x y k c o set))
			#"p4c_ok L D -> word_below (bk_nb L) j -> word_below (ms (bk_n L j)) M -> word_below (bk_gl L j M) T -> p4f_seen Y p r tr (bk_addr (p4c_idx L j M T mz)) b m -> p4c_mem L D m -> p4c_here L D c0 j M T g w s m -> bk_node L j M T = ir_op f (ir_l2 x y) k -> f = ir_fLtU64 -> ir_out word_V (bk_prog L) s o -> p4t_ready (bk_prog L) c s -> yReach (bk_mach L) c0 c -> p4t_q L D c0 Y p r tr (p4c_idx L j M T bk_ltN) -> p4t_goal L D c0 Y p r tr o"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8 aux9 aux10 aux11 aux12 aux13 aux14 aux15 aux16 aux17 aux18 aux19) (p4t-stepLt)))))
