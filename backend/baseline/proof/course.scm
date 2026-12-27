# `Lo` for a program of the Lisp's dialect: a state that the memory has, and from which all items to come go through
(define-library (backend baseline proof course)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) open)
		(backend object proof tac)
		(only (backend baseline proof lisps) related)
		(prefix (only (backend baseline proof courses) F) backend/baseline/proof/courses:)
		(prefix (only (backend baseline proof whole) F) backend/baseline/proof/whole:)
		(prefix (only (backend baseline proof lisps) F) backend/baseline/proof/lisps:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/course"))
		(import-unit F backend/baseline/proof/courses:F)
		(import-unit F backend/baseline/proof/whole:F)
		(import-unit F backend/baseline/proof/lisps:F)
		(define (str . parts) (flat (foldr string-append "" parts)))

		# --The memory
		(def F pub blp_booked ((A M W class) (dummy n x set)) wff #"W = mz \/ E. n E. x (W = pr u1 (pr n x) /\ (blr_lispBook M A n x /\ ~ paLT blc_names (ms (ms n))))")
		(def F pub blp_holds ((A M S class) (dummy c s l g a z i j w d set)) wff
			(str #"E. c E. s E. l E. g E. a E. z E. i E. j E. w E. d ((S = blp_state (pr c (pr s l)) (pr g (pr a z)) (pr i j) w d /\
			(mem_raw_loadRel M (pAdd A blf_block_count) u8 c /\ (mem_raw_loadRel M (pAdd A blf_blocks_seen) u8 s /\ mem_raw_loadRel M (pAdd A blf_last_block) u8 l))) /\
			(((mem_raw_loadRel M (pAdd A blf_stage) u8 g /\ (g = mz \/ (mem_raw_loadRel M (pAdd A blf_slot) u8 a /\ mem_raw_loadRel M (pAdd A blf_slots) u8 z))) /\
				(mem_raw_loadRel M (pAdd A blf_lambda) u8 i /\ mem_raw_loadRel M (pAdd A blf_lambda_end) u8 j)) /\
				blp_booked A M w))"))
		(def F pub blp_frame ((A N K M class) (dummy j t set)) wff (str #"(mem_raw_loadRel M (pAdd A blf_shift) u8 u1 /\ paLT K u10000000000) /\
			(E. j (blt_records N j /\ (mem_raw_loadRel M (pAdd A blf_blocks_end) u8 (pAdd j u2) /\ ~ paLT (pAdd j u2) K)) /\ E. t (mem_raw_loadRel M (pAdd A blf_block_count) u8 t /\ paLT u1 t))"))
		(define (block-word odd?) (str "E. e (mem_raw_loadRel M (pAdd (pAdd A blc_size_arena) (pMul u8 l)) u8 e /\\ " (if odd? "" "~ ") "blr_odd e)"))
		(def F pub blp_known ((A K M U class) (dummy l e set)) wff (str #"A. l (bly_has U l -> (pNat l /\ paLT l K) /\ " (block-word #true) ")"))
		(def F pub blp_below ((C D class) (dummy l set)) wff #"A. l (l e. D -> pNat l /\ paLT l C)")
		(def F pub blp_open ((A K M C D class) (dummy l e set)) wff (str #"A. l ((l e. D \/ ((pNat l /\ paLT l K) /\ ~ paLT l C)) -> " (block-word #false) ")"))
		(def F pub blp_blocks ((A K M U S class) (dummy c s g j w d set)) wff
			#"blp_known A K M U /\ E. c E. s E. g E. j E. w E. d (S = blp_state (pr c s) g j w d /\ (blp_below c d /\ blp_open A K M c d))")
		(def F pub blp_reads ((A G O W M class) (dummy q i n set)) wff (str #"(blm_same (blm_span A (pAdd A W)) O M /\ ~ paLT W blc_size_arena) /\
			E. q E. i E. n ((mem_raw_loadRel M (pAdd A blf_next) u8 q /\ (mem_raw_loadRel M (pAdd A blf_lowest) u8 i /\ mem_raw_loadRel M (pAdd A blf_ops) u8 n)) /\ pr q (pr i n) e. G)"))
		(define (memory m u s) (str "((blp_holds A " m " " s #" /\ blp_blocks A K " m " " u " " s #") /\ (blp_frame A N K " m #" /\ blp_reads A G O W " m "))"))
		(define (lo-row m y) (str "((" y #" = pr u r /\ blp_course E K r s) /\ " (memory m "u" "s") ")"))
		(def F pub blp_loAt ((A N K E G O W M Y class) (dummy u r s set)) wff (str "E. u E. r E. s " (lo-row "M" "Y")))
		(define F (related F 'blp_lo '(A N K E G O W) 'blp_loAt))
		(define rest-of #"(blp_course E K r t /\ blp_step E f r s t)")
		(theorem F blp_memoryC ((A M N K G O W S T U V class)) (str #"U = V /\ S = T -> (" (memory "M" "U" "S") " <-> " (memory "M" "V" "T") ")") (proof (by congr)))
		(theorem F blp_loPut ((A N K E G O W M class) (u r s set)) (str #"blp_course E K r s /\ " (memory "M" "u" "s") " -> blp_loAt A N K E G O W M (pr u r)")
			(named `(!! xPut u1 xSetS (!! xPut r1 xSetS (!! xPut s1 xSetS (iand
				(iand (sylc xPairEq (opsSym ,(at 3 1)) (opsSym ,(at 3 2))) (mpbird (Lsyl blp_courseC (iand ,(at 3 2) ,(at 3 3))) ,(fst (up 3))))
				(mpbird (Lsyl blp_memoryC (iand ,(at 3 1) ,(at 3 3))) ,(snd (up 3)))))))))
		(theorem F blp_loNext ((A N K E G O W class) (m u f r set) (bound s t set))
			(str #"pr m (pr u (pr f r)) e. blp_lo A N K E G O W -> E. s (" (memory "m" "u" "s") #" /\ E. t " rest-of ")")
			(named (open '(mpbid (La1i (ax_mp (iani xSetS (xSetP xSetS (xSetP xSetS xSetS))) blp_loIs)) Lid) (list '(u1 r1 s1)
				`(!! xPut s xSetS (iand (mpbird (Lsyl blp_memoryC (iand (Lsyl (Lsyl anl (xInjD xSetS (xSetP xSetS xSetS) xSetS xSetS (Lsyl anl (Lsyl anl anr)))) anl) anr)) (Lsyl (Lsyl anr anr) anl)) (Lsyl (!! blp_courseNext t)
					(mpbird (Lsyl blp_courseC (iand (Lsyl (Lsyl anr (xInjD xSetS (xSetP xSetS xSetS) xSetS xSetS (Lsyl anl (Lsyl anl anr)))) anl) anr)) (Lsyl (Lsyl anr (Lsyl anl anr)) anl)))))))))
		(theorem F blp_loOpen ((A N K E G O W class) (m u r set) (bound s set))
			(str #"pr m (pr u r) e. blp_lo A N K E G O W -> E. s (blp_course E K r s /\ " (memory "m" "u" "s") ")")
			(let ((parts '(xInjD xSetS xSetS xSetS xSetS (Lsyl anl (Lsyl anl anr)))))
				(named (open '(mpbid (La1i (ax_mp (iani xSetS (xSetP xSetS xSetS)) blp_loIs)) Lid) (list '(u1 r1 s1)
					`(!! xPut s xSetS (iand
						(mpbird (Lsyl blp_courseC (iand (Lsyl (Lsyl anr ,parts) anl) anr)) (Lsyl (Lsyl anr (Lsyl anl anr)) anl))
						(mpbird (Lsyl blp_memoryC (iand (Lsyl (Lsyl anl ,parts) anl) anr)) (Lsyl (Lsyl anr anr) anl)))))))))
		(theorem F blp_loMade ((A N K E G O W class) (m u r s set)) (str #"blp_course E K r s /\ " (memory "m" "u" "s") " -> pr m (pr u r) e. blp_lo A N K E G O W")
			(named `(mpbird (La1i (ax_mp (iani xSetS (xSetP xSetS xSetS)) blp_loIs)) blp_loPut)))
	))
