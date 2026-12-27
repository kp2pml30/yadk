# What the induction of the loop asks of its parts: of `Lo` and `Ev`, the row of a block, and `next` with an item to come
(define-library (backend baseline proof loopshapes)
	(import (owl toplevel)
		(core file)
		(only (frontend lisp source machine) flat)
		(prefix (only (backend baseline proof branches) F) backend/baseline/proof/branches:)
		(prefix (only (backend baseline proof laid) F) backend/baseline/proof/laid:)
		(prefix (only (backend baseline proof known) F) backend/baseline/proof/known:)
		(prefix (only (backend baseline proof awaits) F) backend/baseline/proof/awaits:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/loopshapes"))
		(import-unit F backend/baseline/proof/branches:F)
		(import-unit F backend/baseline/proof/laid:F)
		(import-unit F backend/baseline/proof/known:F)
		(import-unit F backend/baseline/proof/awaits:F)
		(define str string-append)
		(define (word m f x) (str "mem_raw_loadRel " m " (pAdd A blf_" f ") u8 " x))
		(define (go p l block m steps) (str "blp_ok " p " " l " R " block " " m " (sxd_from1 (cgr_w A mz)) b " steps))
		(define item "(pr (blt_with Fi E X) Is)")

		# --Where a block starts
		(def F blr_blockWord ((M A L E class)) wff "mem_raw_loadRel M (pAdd (pAdd A blc_size_arena) (pMul u8 L)) u8 E")
		(def F blr_started ((M A U class) (dummy l e set)) wff #"A. l (bly_has U l -> E. e (blr_blockWord M A l e /\ blr_odd e))")
		(def F blr_fresh ((M A L E class) (dummy e s c set)) wff
			(str #"E. e (blr_blockWord M A L e /\ ~ blr_odd e) /\ E. s E. c (((" (word "M" "blocks_seen" "s") #" /\ paLT (pAdd s u1) u10000000000) /\ ("
				(word "M" "last_block" "c") #" /\ paLT (pAdd c u1) u10000000000)) /\ (s = mz -> L = mz /\ E = mz))"))
		(def F blr_beginning ((A B C S class)) class
			"blm_and (blt_writes A B C S) (blm_and (blm_span (pAdd A blf_blocks_seen) (pAdd A blf_shift)) (blm_span (pAdd A blf_body) (pAdd A blf_scope)))")
		(def F blr_begins ((M N A Nb L class) (dummy s c e l f set)) wff
			(str "(E. s (" (word "M" "blocks_seen" "s") #" /\ " (word "N" "blocks_seen" "(pAdd s u1)") #") /\ "
				"E. c (" (word "M" "last_block" "c") #" /\ (" (word "N" "last_block" "(pAdd c u1)") #" /\ " (word "N" "gen" "(pAdd c u1)") #"))) /\ "
				#"(E. e (blr_blockWord N A L e /\ blr_odd e) /\ A. l A. e ((((pNat l /\ paLT l Nb) /\ ~ l = L) /\ blr_blockWord M A l e) -> "
				#"E. f (blr_blockWord N A l f /\ (blr_odd e <-> blr_odd f))))"))
		(def F blr_heads ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Fi E X L T Dn Lb Rn Kt Kc Bl P Lp R N class) (b set) (dummy m v k set)) wff
			(str #"((((blm_ready P Lp M A N /\ (blr_item M A S Fi E X /\ blr_labelled M A Nb Fi)) /\ blr_all J V Vf M A B C O S G I Q H Sr D W Z F Rg mz Ls Ad Nb K) /\ "
				#"(((blt_starts Fi L /\ blt_address Ls L (pAdd Ad I)) /\ blt_params T E X Dn) /\ ((blr_fresh M A L E /\ (" (word "M" "last_block" "Lb") #" /\ ~ paLT Lb G)) /\ ((Rg = pAdd Kc Rn /\ pNat Rn) /\ ~ paLT Kc E)))) /\ "
				#"A. m A. v A. k ((blr_all J v Vf m A B C O S (pAdd Lb u1) I Q H (bl_enter T) Dn W Z F Rn mz Ls Ad Nb k /\ "
				#"((blm_same (blr_beginning A B C S) M m /\ blr_begins M m A Nb L) /\ " (word "m" "body" "u1") ")) -> " (go "P" "Lp" "bln_next" "m" "N") ")) -> " (go "P" "Lp" "Bl" "M" "(pAdd Kt N)")))
		(def F blr_last ((J V Vf M A B C O S G I Q H Sr D W Z F Rg Ls Ad Nb K Fi E X In Qn Rn Kt Kc Bl P L R N class) (b set) (dummy m v k s d set)) wff
			(str #"(((blm_ready P L M A N /\ (blr_item M A S Fi E X /\ blr_labelled M A Nb Fi)) /\ blr_all J V Vf M A B C O S G I Q H Sr D W Z F Rg mz Ls Ad Nb K) /\ "
				#"((pAdd I Q = pAdd In Qn /\ (pNat Qn /\ ~ paLT Qn blc_most_octets)) /\ (Rg = pAdd Kc Rn /\ pNat Rn))) /\ "
				#"A. m A. v A. k A. s A. d ((blr_all J v Vf m A B C O S G In Qn H s d W Z F Rn mz Ls Ad Nb k /\ (blm_same (blt_writes A B C S) M m /\ blr_blocks M m A Nb)) -> "
				(go "P" "L" "bln_ended" "m" "N") ") -> " (go "P" "L" "Bl" "M" "(pAdd Kt N)")))
		(def F blr_counting ((A Eh class) (dummy m n y c d set)) wff
			(str "A. m A. n A. y (pr y (pr m n) e. Eh -> A. c (" (word "m" "last_block" "c") " -> E. d (" (word "n" "last_block" "d") #" /\ ~ paLT d c)))"))
		(def F blr_unnested ((M A B Z F class)) wff (str #"(blt_opens F /\ " (word "M" "rank" "u2") ") -> Z = B"))

		# --What `Lo` and `Ev` give
		(def F blr_blocksGo ((A B C S Nb Lo class) (dummy m n u f e x r l k t set)) wff
			(flat #"A. m A. u A. f A. e A. x A. r A. l ((pr m (pr u (pr (blt_with f e x) r)) e. Lo /\ blt_starts f l) -> blr_fresh m A l e /\
			A. n A. k A. t ((blm_same (blr_beginning A B C S) m n /\ blr_begins m n A Nb l) -> pr n (pr (blm_and u (blt_block f k t)) r) e. Lo))"))
		(def F blr_namesGo ((A B C S Nb Ev Eh En class) (dummy m n h f e x v l set)) wff
			(flat #"A. m A. n A. h A. f A. e A. x A. v A. l (((pr m h e. Ev /\ pr (pr h (blt_with f e x)) v e. En) /\
			((blt_starts f l /\ blr_fresh m A l e) /\ (blm_same (blr_beginning A B C S) m n /\ blr_begins m n A Nb l))) -> pr n v e. Ev /\ pr h (pr m n) e. Eh)"))
		(def F blr_fitting ((C H class)) wff #"blr_single H /\ pr blc_names C e. H")
		(def F blr_dated ((M A class) (dummy g c set)) wff (str "E. g E. c ((" (word "M" "gen" "g") #" /\ " (word "M" "last_block" "c") #") /\ ~ paLT c g)"))
		(def F blr_dates ((A Ev class) (dummy m y set)) wff "A. m A. y (pr m y e. Ev -> blr_dated m A)")
		(def F blr_begunOnly ((A Lo class) (dummy m u r set)) wff "A. m A. u A. r (pr m (pr u r) e. Lo -> blr_started m A u)")
		(def F blr_sized ((Ev A C class) (dummy m y set)) class #"relationClass m y ((pr m y e. Ev /\ blr_dated m A) /\ pr blc_names C e. y)")
		(def F blr_alone ((Ev C class) (dummy n y h set)) wff #"A. n A. y A. h ((pr n y e. Ev /\ blr_fitting C h) -> pr n h e. Ev)")
		(def F blr_lone ((C Ev Lo class) (dummy m u i f e x r l t set)) wff
			(flat #"A. m A. u A. i A. f A. e A. x A. r ((pr m (pr u (pr i (pr (blt_with f e x) r))) e. Lo /\ (E. l blt_starts f l \/ E. t f = pr blc_op_start t)) -> blr_alone Ev C)"))
		(def F blr_lowsGo ((Lo class) (dummy m u f e x r l set)) wff
			#"A. m A. u A. f A. e A. x A. r ((pr m (pr u (pr (blt_with f e x) r)) e. Lo /\ (blt_isLow f /\ ~ E. l blt_starts f l)) -> pr m (pr u r) e. Lo)")
		(def F blr_calledThere ((A Lo class) (dummy m u i n a b c d v e x r set)) wff
			(flat #"A. m A. u A. i A. n A. a A. b A. c A. d A. v A. e A. x A. r (pr m (pr u (pr (blt_with (blt_put i n a b c d v) e x) r)) e. Lo ->
			((i = blc_any_addr \/ i = blc_any_jump) -> blr_there m A (pAdd u1 b)) /\ (i = blc_op_new -> blr_there m A (pAdd u1 c) /\ blr_there m A (pAdd u1 d)))"))
		(def F blr_lasts ((A Lo class) (dummy m u c set)) wff
			(str #"A. m A. u (pr m (pr u mz) e. Lo -> blr_started m A u /\ (E. c (" (word "m" "blocks_seen" "c") #" /\ " (word "m" "block_count" "c") #") /\ "
				"(" (word "m" "rank" "u2") " -> " (word "m" "stage" "u2") ")))"))

		# --`next` with an item to come
		(define (all m) (str "blr_all J v Vf " m " A B C O S c i q j s d w z f g h Ls Ad Nb k"))
		(define (body m to-come) (str "blr_body " m " A C S z Zs Dp Ev Lo Co Cc Cb o " to-come " " item " y u p r"))
		(def F blr_draws ((J Vf A B C O S Ls Ad Nb Zs Dp Ev Eh Lo Co Cc Cb Fi E X Is Kn P L R class) (b set) (dummy m v k h s d w z f i q g j c o p r u y n a set)) wff
			(str "A. m A. v A. k A. h A. s A. d A. w A. z A. f A. i A. q A. g A. j A. c A. o A. p A. r A. u A. y A. a (((blm_ready P L m A a /\\ (" (word "m" "top" "(pAdd A blf_stack)") " -> blr_unnested m A B z (blt_with Fi E X))) /\\ ((" (all "m") #" /\ " (body "m" item) #") /\ "
				"A. n (((" (all "n") #" /\ " (body "n" "Is") #") /\ ((blr_work n A S Fi E X /\ blr_allowed n A S Dp Fi E X) /\ blr_kept A B S z Eh y m n)) -> "
				(go "P" "L" "bln_enter" "n" "a") "))) -> " (go "P" "L" "bln_next" "m" "(pAdd Kn a)") ")"))
		(def F blr_topmost ((A S Zs Dp Lo Wt class) (dummy m u f r n set)) wff
			(str #"A. m A. u A. f A. r A. n (((pr m (pr u (pr f r)) e. Lo /\ blr_coming m A S Zs Dp (pr f r)) /\ (" (word "m" "top" "(pAdd A blf_stack)") #" /\ ("
				(word "m" "rank" "u2") #" /\ blt_opens f))) /\ blt_awaits Wt (pr f r) n -> n = mz)"))
	))
