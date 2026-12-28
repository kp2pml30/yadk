(define-library (model yair ghosts swap)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(logic zf context)
		(only (model amd64 mem sem) bkM-nat bkM-mul)
		(only (model yair bottom access) pS ne)
		(prefix (only (model yair ghosts code) F) model/yair/ghosts/code:))
	(export F)
	(begin
		(define F (unit "model/yair/ghosts/swap"))
		(import-unit F model/yair/ghosts/code:F)
		(def F ex_swap () class
			#"yb_let u4 (mem_raw_load u1 u8) (yb_let (Tb1 u2) (mem_raw_load u2 u8) (yb_do (mem_raw_store u1 u8 (Tb1 u2)) (yb_do (mem_raw_store u2 u8 u4) (yb_jumpInd (Tb1 u1) mz))))")
		(define (n k) (list 'yg_setN (bkM-nat k)))

		# Words of 8 octets
		(theorem F exw_64 () #"pMul u8 u8 = u40" (bkM-mul 8 8))
		(theorem F exw_bitsC ((N M X class)) #"N = M -> (yb_bits N X <-> yb_bits M X)" (proof (by congr)))
		(theorem F exw_atC ((G A N M X class)) #"N = M -> (yb_at G A (yb_bv N) X <-> yb_at G A (yb_bv M) X)" (proof (by congr)))
		(theorem F exw_okC ((P L Q G V N M X J class) (n set))
			#"N = M -> (yg_ok P L n Q (yb_set G V (pr (yb_bv N) X)) J <-> yg_ok P L n Q (yb_set G V (pr (yb_bv M) X)) J)" (proof (by congr)))
		(define (as-64 lem p) `(mpbird (La1i (ax_mp exw_64 ,lem)) ,p))
		(define size '(La1i (orr mEqId)))
		(theorem F exw_load ((P L U A Y X R G V J class) (bound n set))
			#"((finiteNat n /\ yg_env G) /\ (yg_set Y /\ (yg_set V /\ yg_set J))) /\ ((pNat A /\ yg_share U) /\ (yb_at G Y (yb_bv u40) A /\ yb_bits u40 X)) -> yg_ok P L n (yg_and (yg_own U A u8 X) R) (yb_set G V (pr (yb_bv u40) X)) J -> yg_ok P L n (yg_and (yg_own U A u8 X) R) G (yb_let V (mem_raw_load Y u8) J)"
			`(exp (Lmpd ,(as-64 'exw_okC 'anr) (Lmpd (iand ,(fst (snd (snd (up 1)))) (iand ,size ,(as-64 'exw_bitsC (snd (snd (snd (up 1)))))))
				(Lmpd ,(snd (fst (snd (up 1)))) (Lmpd (iand (iand ,(snd (fst (fst (up 1)))) ,(fst (fst (snd (up 1))))) ,(snd (fst (up 1))))
					(Lsyl yg_okLoad an4l)))))))
		(theorem F exw_store ((P L A Y Z X O R G J class) (bound n set))
			#"((finiteNat n /\ yg_env G) /\ (yg_set Y /\ (yg_set Z /\ yg_set J))) /\ ((yb_at G Y (yb_bv u40) A /\ yb_at G Z (yb_bv u40) X) /\ (pNat A /\ (yb_bits u40 X /\ yb_bits u40 O))) -> yg_ok P L n (yg_and (yg_own yg_all A u8 X) R) G J -> yg_ok P L n (yg_and (yg_own yg_all A u8 O) R) G (yb_do (mem_raw_store Y u8 Z) J)"
			(let ((w (snd (snd (up 1)))))
				`(exp (Lmpd anr (Lmpd (iand (iand ,(fst (fst (snd (up 1)))) ,(as-64 'exw_atC (snd (fst (snd (up 1))))))
						(iand ,size (iand ,(as-64 'exw_bitsC (fst (snd w))) ,(as-64 'exw_bitsC (snd (snd w))))))
					(Lmpd (iand (iand ,(snd (fst (fst (up 1)))) ,(fst w)) ,(snd (fst (up 1))))
						(Lsyl yg_okStore an4l)))))))

		# The 2nd ghost to the front
		(theorem F exw_front ((P Q R class)) #"sp_le (yg_and P (yg_and Q R)) (yg_and Q (yg_and P R))"
			'(ax_mp (ax_mp (ax_mp sp_comm (ax_mp sp_leId sp_mono)) (ax_mp sp_assoc sp_leTrans)) (ax_mp sp_comm sp_leTrans)))

		(define (op-store a b) (pS (n 2) (n 1) (n a) (n 8) (n b)))
		(define ret (pS (n 9) (n 3) (n 0)))
		(define store2 (pS (n 6) (op-store 2 4) ret))
		(define store1 (pS (n 6) (op-store 1 5) store2))
		(define load2 (pS (n 5) (n 5) (pS (n 2) (n 0) (n 2) (n 8)) store1))
		(theorem F pub ex_swapOk ((P L V W X Y C Q R G class) (bound n h set))
			#"finiteNat n /\ yg_env G -> (yb_at G u1 (yb_bv u40) V /\ yb_at G u2 (yb_bv u40) W) /\ (yg_set C /\ yb_at G (Tb1 u1) (yb_code mz) C) -> (pNat V /\ pNat W) /\ (yb_bits u40 X /\ yb_bits u40 Y) -> yg_code P L n mz C Q -> A. h (h ec. yg_and (yg_own yg_all V u8 Y) (yg_and (yg_own yg_all W u8 X) R) -> pr mz h e. Q) -> yg_ok P L n (yg_and (yg_own yg_all V u8 X) (yg_and (yg_own yg_all W u8 Y) R)) G ex_swap"
			(lets
				((fin '(Lsyl anl an4l)) (env '(Lsyl anr an4l))
					(nv (fst (fst (at 4 2)))) (nw (snd (fst (at 4 2)))) (bx (fst (snd (at 4 2)))) (by (snd (snd (at 4 2))))
					(set-c (fst (snd (at 4 1)))) (nat-set (λ (p) `(Lsyl yg_prSet (Lsyl yg_natSet ,p)))) (word (λ (p) `(Lsyl yg_wordSet ,p)))
					# what a name has, with the proof that its value is a set, in the environment with the name K set
					(old (λ (key k set-of p) `(Lmpd ,p (Lmpd (La1i ,(ne key k)) (Lsyl yb_atOld (iand (La1i ,(n key)) ,set-of))))))
					(both (λ (key set-of p) (old key 5 set-of (old key 4 set-of p))))
					(put (λ (k env p) `(Lsyl yg_envPut (iand ,env (iand (La1i ,(n k)) ,(word p))))))
					(e1 (put 4 env bx)) (e2 (put 5 e1 by))
					(p2 (both 1 (nat-set nv) (fst (fst (at 4 1))))) (q1 (old 2 4 (nat-set nw) (snd (fst (at 4 1))))) (q2 (old 2 5 (nat-set nw) q1))
					(c2 (both 3 `(Lsyl yg_prSet ,set-c) (snd (snd (at 4 1)))))
					(x2 (old 4 5 (word bx) `(Lsyl yb_atNew (iand (La1i ,(n 4)) ,(word bx))))) (y2 `(Lsyl yb_atNew (iand (La1i ,(n 5)) ,(word by))))
					(sets (λ (a b c) `(iand (La1i ,a) (iand (La1i ,b) (La1i ,c)))))
					(load (λ (env ss nat at bits rest) `(sylc exw_load (iand (iand (iand ,fin ,env) ,ss) (iand (iand ,nat (La1i yg_allShare)) (iand ,at ,bits))) ,rest)))
					(store (λ (ss at val nat new old rest)
						`(sylc exw_store (iand (iand (iand ,fin ,e2) ,ss) (iand (iand ,at ,val) (iand ,nat (iand ,new ,old)))) ,rest)))
					(front (λ (rest) `(sylc yg_okLe (La1i exw_front) ,rest))))
				`(exp (exp (exp (exp
					,(load env (sets (n 1) (n 4) load2) nv (fst (fst (at 4 1))) bx (front
						(load e1 (sets (n 2) (n 5) store1) nw q1 by (front
							(store (sets (n 1) (n 5) store2) p2 y2 nv by bx (front
								(store (sets (n 2) (n 4) ret) q2 x2 nw bx by (front
									`(Lmpd anr (Lmpd ,(at 4 3) (Lmpd (iand (iand ,e2 (iand (La1i ,(n 3)) ,set-c)) ,c2) (Lsyl (!! yg_okReturn n h) ,fin))))))))))))))))))
))
