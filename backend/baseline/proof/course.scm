# `Lo` for a program of the Lisp's dialect: a state that the memory has, and from which all items to come go through
(define-library (backend baseline proof course)
	(import (owl toplevel)
		(core file)
		(only (model amd64 mem sem) bkM-nat bkM-lt)
		(only (bootstrap sx lib context) tr)
		(only (frontend lisp source machine) flat)
		(only (frontend sx text terms) eqs open)
		(backend object proof tac)
		(only (backend baseline proof items) ind-none ind-one)
		(only (backend baseline proof made) with)
		(only (backend baseline proof lisps) related)
		(prefix (only (backend baseline proof whole) F) backend/baseline/proof/whole:)
		(prefix (only (backend baseline proof lisps) F) backend/baseline/proof/lisps:))
	(export F calls-row counts-row leaves-row turn-row)
	(begin
		(define F (unit "backend/baseline/proof/course"))
		(import-unit F backend/baseline/proof/whole:F)
		(import-unit F backend/baseline/proof/lisps:F)
		(define (str . parts) (flat (foldr string-append "" parts)))

		# --What an op does to the state
		(def F pub blp_isLisp ((O class)) wff #"~ paLT O blc_op_program /\ ~ paLT blc_op_bind O")
		(def F pub blp_splits ((O class)) wff (str #"O = blc_op_word \/ (O = blc_op_two \/ (O = blc_op_octets \/ (O = blc_op_closure \/ (O = blc_op_group \/ (O = blc_op_lambda \/
			(O = blc_op_frame \/ (O = blc_op_apply \/ O = blc_op_bind)))))))"))
		(define (calls-row i b c d y)
			(str "((" i #" = blc_op_block \/ (" i #" = blc_op_addr \/ " i #" = blc_op_jump)) /\ " y " = " b #" \/ (
				(" i #" = blc_any_block \/ (" i #" = blc_any_addr \/ (" i #" = blc_any_jump \/ (" i #" = blc_op_program \/ (" i #" = blc_op_body \/ (" i #" = blc_op_rest \/ (" i #" = blc_op_enter \/
					(" i #" = blc_op_closure \/ (" i #" = blc_op_lambda \/ " i #" = blc_op_frame))))))))) /\ " y " = pAdd u1 " b #" \/ (
				" i #" = blc_op_new /\ (" y " = pAdd u1 " c #" \/ " y " = pAdd u1 " d #") \/
				blp_isLisp " i #" /\ " y " = Tb1 (Tb1 (Tb0 (Tb1 u1))))))"))
		(def F pub blp_calls ((F Y class) (dummy i n a b c d v e x set)) wff
			(str #"E. i E. n E. a E. b E. c E. d E. v E. e E. x (F = blt_with (blt_put i n a b c d v) e x /\ " (calls-row "i" "b" "c" "d" "Y") ")"))
		(define (counts-row o s t c p l)
			(str "((" s " = pr " c " (pr " p " " l #") /\ (pNat " c #" /\ (pNat " p #" /\ pNat " l #"))) /\ (
				(" o #" = blc_op_block \/ " o #" = blc_op_start) /\ " t " = pr " c " (pr (pAdd u1 " p ") (pAdd u1 " l #")) \/ (
				(" o #" = blc_any_block \/ (" o #" = blc_op_body \/ " o #" = blc_op_rest)) /\ " t " = pr " c " (pr (pAdd u1 " p ") (pAdd u2 " l #")) \/ (
				blp_splits " o #" /\ " t " = pr (pAdd u1 " c ") (pr (pAdd u1 " p ") (pAdd u2 " l #")) \/ (
				" o #" = blc_op_program /\ " t " = pr (pAdd u1 " c ") (pr (pAdd u2 " p ") (pAdd u4 " l #")) \/
				~ ((" o #" = blc_op_block \/ " o #" = blc_op_start) \/ ((" o #" = blc_any_block \/ (" o #" = blc_op_body \/ " o #" = blc_op_rest)) \/ (blp_splits " o #" \/ " o #" = blc_op_program))) /\ " t " = " s ")))))"))
		(def F pub blp_counts ((O S T class) (dummy c s l set)) wff (str "E. c E. s E. l " (counts-row "O" "S" "T" "c" "s" "l")))
		(def F pub blp_stages ((O B C V S T class) (dummy a z set)) wff (str #"E. a E. z (
			O = blc_op_program /\ (S = pr mz (pr a z) /\ T = pr u1 (pr mz V)) \/ (
			(O = blc_op_word \/ (O = blc_op_two \/ O = blc_op_octets)) /\ ((S = pr u1 (pr C z) /\ paLT C z) /\ T = pr u1 (pr (pAdd u1 C) z)) \/ (
			O = blc_op_enter /\ (S = pr u1 (pr z z) /\ T = pr u2 (pr z z)) \/ (
			(O = blc_op_body \/ (O = blc_op_rest \/ ~ paLT O blc_op_constant)) /\ (blp_isLisp O /\ ((S = pr u2 (pr a z) /\ T = S) /\ (O = blc_op_constant -> paLT B z))) \/
			~ blp_isLisp O /\ T = S))))"))
		(def F pub blp_lambdas ((O D V S T class) (dummy i j set)) wff (str #"E. i E. j (
			O = blc_op_lambda /\ ((S = pr D j /\ ~ D = j) /\ T = pr (pAdd u1 D) j) \/ (
			O = blc_op_group /\ (S = pr i i /\ T = pr u1 (pAdd u1 V)) \/ (
			(blp_isLisp O /\ ~ (O = blc_op_lambda \/ O = blc_op_group)) /\ (S = pr i i /\ T = S) \/
			~ blp_isLisp O /\ T = S)))"))
		(def F pub blp_split ((E G W class) (dummy c s x l set)) wff #"E. c E. s E. x E. l ((G = pr (pAdd u1 c) l /\ pr c (pr s x) e. E) /\ W = pr u1 x)")
		(def F pub blp_slots ((O class)) wff #"O = blc_op_word \/ (O = blc_op_two \/ O = blc_op_octets)")
		(def F pub blp_books ((E O B G S T class) (dummy s x c set)) wff (str #"((
			(O = blc_any_block -> E. s E. x (pr B (pr s x) e. E /\ S = pr u1 x)) /\
			(O = blc_op_block -> B = mz \/ E. c E. s E. x ((B = pAdd u1 c /\ pr c (pr s x) e. E) /\ S = pr u1 x))) /\ (blp_slots O -> blp_split E G S /\ T = S)) /\
			((blp_isLisp O -> blp_slots O \/ (T = mz \/ (O = blc_op_program /\ blp_split E G T))) /\ (T = S \/ (T = mz \/ O = blc_op_program)))"))
		(def F pub blp_takes ((L S T class) (dummy x set)) wff #"~ L e. T /\ A. x (x e. S <-> (x = L \/ x e. T))")
		(define (leaves-row c p l)
			(str "(G = pr " c " (pr " p " " l #") /\ (
				O = blc_op_block /\ ((" p #" = mz -> B = mz /\ E = mz) /\ blp_takes B S T) \/ (
				O = blc_op_start /\ (" p #" = mz /\ blp_takes mz S T) \/ (
				(O = blc_any_block \/ (O = blc_op_body \/ (O = blc_op_rest \/ O = blc_op_program))) /\ (~ " p #" = mz /\ blp_takes (pAdd u1 B) S T) \/
				~ ((O = blc_op_block \/ O = blc_op_start) \/ (O = blc_any_block \/ (O = blc_op_body \/ (O = blc_op_rest \/ O = blc_op_program)))) /\ (T = S /\ (blp_splits O -> ~ " p " = mz))))))"))
		(def F pub blp_leaves ((O B E G S T class) (dummy c s l set)) wff (str "E. c E. s E. l " (leaves-row "c" "s" "l")))
		(def F pub blp_state ((C G J W D class)) class "pr (pr C G) (pr J (pr W D))")
		(define (turn-row i n a b c d v e x g h p q j k u w m z)
			(str "((((F = blt_with (blt_put " i " " n " " a " " b " " c " " d " " v ") " e " " x #" \/ (" i #" = blc_op_start /\ E. o F = blt_with (pr " i " o) " e " " x
				#")) /\ (S = blp_state " g " " p " " j " " u " " m #" /\ T = blp_state " h " " q " " k " " w " " z #")) /\
				((blp_counts " i " " g " " h #" /\ blp_stages " i " " b " " c " " v " " p " " q #") /\ (blp_lambdas " i " " d " " v " " j " " k
				#" /\ (blp_books E " i " " b " " g " " u " " w #" /\ blp_leaves " i " " b " " e " " g " " m " " z #")))) /\
				E. r E. s (" g #" = pr r s /\ A. y (blp_calls F y -> paLT y r)))"))
		(def F pub blp_turn ((E F S T class) (dummy i n a b c d v e x g h p q j k u w r s y o m z set)) wff
			(str "E. i E. n E. a E. b E. c E. d E. v E. e E. x E. g E. h E. p E. q E. j E. k E. u E. w E. m E. z "
				(turn-row "i" "n" "a" "b" "c" "d" "v" "e" "x" "g" "h" "p" "q" "j" "k" "u" "w" "m" "z")))

		# --All items
		# as `ind-none`, for a ROW that needs what is given
		(define (ind-given at set row) `(Lmpd (La1i ,set) (!! sx_indI0c y (exp (!! iald i (Lsyl (bi2i ,at) (Lsyl ,row Lid)))))))
		(define end-state "blp_state (pr K (pr K l)) (pr u2 z) (pr j j) w d")
		(define end-is #"((pNat K /\ pNat l) /\ paLT l u10000000000)")
		(def F pub blp_heads ((R class) (dummy i n x r set)) wff #"E. i E. n E. x E. r (R = pr (pr (pr i n) x) r /\ (i = blc_op_block \/ i = blc_op_start))")
		(def F pub blp_step ((E F R S T class)) wff #"blp_turn E F S T /\ ~ blp_heads R")
		(define (more-row i y) (str "((pr r t e. " i #" /\ blp_step E f r s t) /\ " y " = pr (pr f r) s)"))
		(define (course-row i y) (str "E. l E. z E. j E. w E. d (" end-is #" /\ " y " = pr mz (" end-state #")) \/ E. f E. r E. s E. t " (more-row i y)))
		(def F pub blp_courseRule ((E K class) (dummy i y f r s t l z j w d set)) class (str "relationClass i y (" (course-row "i" "y") ")"))
		(def F pub blp_course ((E K R S class)) wff "sx_ind (blp_courseRule E K) (pr R S)")
		(def F local blp_courseRow ((E K I Y class) (dummy f r s t l z j w d set)) wff (course-row "I" "Y"))
		(theorem F blp_courseRowC ((E K I J X Y class)) #"I = J /\ X = Y -> (blp_courseRow E K I X <-> blp_courseRow E K J Y)" (proof (by congr)))
		(theorem F blp_courseAt ((E K class) (i y set)) #"iterEdge i y (blp_courseRule E K) <-> blp_courseRow E K i y"
			(named `(!! relationAt i1 y1 @ exp @ Lsyl blp_courseRowC (iand ,(eqs 'anl) ,(eqs 'anr)))))
		(theorem F blp_courseUp ((E K J T class) (i set) (bound z set)) "A. z (z es. i -> z ec. J) -> blp_courseRow E K i T -> blp_courseRow E K J T"
			(named `(orimd (La1i Lid) ,(foldr (λ (x p) `(!! eximd ,x ,p)) '(anim1d (anim1d (!! sxuSub z))) '(f r s t)))))
		(theorem F blp_courseMono ((E K class) (bound z set)) "sx_mono (blp_courseRule E K)"
			(named '(!! ax_gen r @ !! ax_gen s @ !! iald y @ exp @ Lsyl (bi2i blp_courseAt) @ sylc (!! blp_courseUp z) (Lsyl (bi2i (!! aleqi z (imeq2i mMember))) anl) (Lsyl (bi1i blp_courseAt) anr))))
		(def F local blp_through ((E K class) (dummy p set)) class "{p | sx_ind (blp_courseRule E K) p}")
		(theorem F blp_throughAt ((E K T class)) "T e. blp_through E K -> sx_ind (blp_courseRule E K) T" (named '(!! sx_abE p v sx_indCong)))
		(theorem F blp_throughAll ((E K class) (j set) (bound z set)) "A. z (z es. j -> sx_ind (blp_courseRule E K) z) -> A. z (z es. j -> z ec. blp_through E K)"
			(named '(bi2i (!! aleqi z (imeq2i (ax_mp mEqId (!! indBeta p sx_indCong)))))))
		(theorem F blp_courseOpen ((E K T class) (bound j y z set)) "sx_ind (blp_courseRule E K) T -> blp_courseRow E K (blp_through E K) T"
			(named (with 'y '(ax_mp (!! blp_courseMono z) (!! sx_indInv y j z)) (with 'j '(Lsyl anr anr)
				`(mpbid (Lsyl blp_courseRowC (iand ,same (Lsyl anl anlr)))
					(sylc (!! blp_courseUp z) (Lsyl (!! blp_throughAll z) (Lsyl anl anr)) (Lsyl (bi1i blp_courseAt) (Lsyl anr anr))))))))
		(theorem F blp_endRow ((E K class) (i y set) (bound l z j w d set)) (str end-is #" /\ y = pr mz (" end-state ") -> blp_courseRow E K i y")
			(named `(orld ,(ex '(l z j w d) 'Lid))))
		(theorem F blp_courseEnd ((E K class) (bound l z j w d set) (hK "xSet K")) (str end-is " -> blp_course E K mz (" end-state ")")
			(named (ind-given 'blp_courseAt `(xSetP ,(num 0) (xSetP (xSetP (xSetP hK (xSetP hK xSetS)) (xSetP ,(num 2) xSetS)) (xSetP (xSetP xSetS xSetS) (xSetP xSetS xSetS)))) '(!! blp_endRow l z j w d))))
		(theorem F blp_moreRow ((E K class) (i y set) (bound f r s t set)) (str (more-row "i" "y") " -> blp_courseRow E K i y")
			(named `(orrd ,(ex '(f r s t) 'Lid))))
		(theorem F blp_courseMore ((E K class) (bound f r s t set)) #"blp_course E K r t /\ blp_step E f r s t -> blp_course E K (pr f r) s"
			(named (ind-one 'blp_courseAt '(xSetP (xSetP xSetS xSetS) xSetS) 'anl
				'(Lsyl (!! blp_moreRow f r s t) (iand (iand (Lsyl blt_mem (iand (Lsyl anr (Lsyl anl anl)) anr)) (Lsyl anr (Lsyl anl (Lsyl anl anl)))) (Lsyl anr anl))))))
		(theorem F blp_courseC ((E K R S T U class)) #"R = S /\ T = U -> (blp_course E K R T <-> blp_course E K S U)" (proof (by congr)))
		(theorem F blp_stepC ((E F G Q R S T V W class)) #"(F = G /\ Q = R) /\ (S = T /\ V = W) -> (blp_step E F Q S V <-> blp_step E G R T W)" (proof (by congr)))
		(theorem F blp_courseNext ((E K class) (f r s set) (bound t set)) #"blp_course E K (pr f r) s -> E. t (blp_course E K r t /\ blp_step E f r s t)"
			(let* ((V 'xSetS) (was (λ (p) `(Lsyl ,p anl))) (outer `(xInjD (xSetP ,V ,V) ,V (xSetP ,V ,V) ,V (Lsyl anr anr))) (inner `(xInjD ,V ,V ,V ,V (Lsyl anl ,outer))))
				(named (open 'blp_courseOpen
					(list '(l z j w d) `(sylc absurd (La1i (xPairNe xSetS)) (Lsyl (xFst (xSetP xSetS xSetS) ,(num 0)) (Lsyl anr anr))))
					(list '(f1 r1 s1 t1) `(!! xPut t xSetS (iand
						(mpbird (Lsyl blp_courseC (iand ,(was `(Lsyl anr ,inner)) anr)) ,(was '(Lsyl blp_throughAt (Lsyl anl (Lsyl anl anr)))))
						(mpbird (Lsyl blp_stepC (iand (iand ,(was `(Lsyl anl ,inner)) ,(was `(Lsyl anr ,inner))) (iand ,(was `(Lsyl anr ,outer)) anr))) ,(was '(Lsyl anr (Lsyl anl anr)))))))))))

		# --The memory
		(def F pub blp_booked ((A M W class) (dummy n x set)) wff #"W = mz \/ E. n E. x (W = pr u1 (pr n x) /\ (blr_lispBook M A n x /\ ~ paLT blc_names (ms (ms n))))")
		(def F pub blp_holds ((A M S class) (dummy c s l g a z i j w d set)) wff
			(str #"E. c E. s E. l E. g E. a E. z E. i E. j E. w E. d ((S = blp_state (pr c (pr s l)) (pr g (pr a z)) (pr i j) w d /\
			(mem_raw_loadRel M (pAdd A blf_block_count) u8 c /\ (mem_raw_loadRel M (pAdd A blf_blocks_seen) u8 s /\ mem_raw_loadRel M (pAdd A blf_last_block) u8 l))) /\
			(((mem_raw_loadRel M (pAdd A blf_stage) u8 g /\ (g = mz \/ (mem_raw_loadRel M (pAdd A blf_slot) u8 a /\ mem_raw_loadRel M (pAdd A blf_slots) u8 z))) /\
				(mem_raw_loadRel M (pAdd A blf_lambda) u8 i /\ mem_raw_loadRel M (pAdd A blf_lambda_end) u8 j)) /\
				blp_booked A M w))"))
		(def F pub blp_frame ((A N K M class) (dummy j set)) wff (str #"(mem_raw_loadRel M (pAdd A blf_shift) u8 u1 /\ paLT K u10000000000) /\
			E. j (blt_records N j /\ (mem_raw_loadRel M (pAdd A blf_blocks_end) u8 (pAdd j u2) /\ ~ paLT (pAdd j u2) K))"))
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
