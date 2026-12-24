# A `ref_new` of the ghost, and what the program does there
(define-library (backend collector proof ghosts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (logic nat peano logic cong) congr-lemmas)
		(backend object proof tac)
		(only (backend object proof simtac) V mps congr elim)
		(only (backend collector proof kept) any-set)
		(prefix (only (backend collector proof forget) F) backend/collector/proof/forget:)
		(prefix (only (backend object proof step) F) backend/object/proof/step:))
	(export F)
	(begin
		(define F (unit "backend/collector/proof/ghosts"))
		(import-unit F backend/collector/proof/forget:F)
		(import-unit F backend/object/proof/step:F)
		(define F (congr-lemmas F '((abp_ybMap 1 #t))))

		(def F cgh_asks ((P class) (g r b u a c d x y k l set) (dummy o set)) wff
			#"((yb_at g r (yb_bv u40) x /\ yb_at g b (yb_bv u40) y) /\ (pNat x /\ pNat y)) /\ (((yb_argsOk g a /\ ~ E. o pr u1 o e. a) /\ yo_enters P u (yo_newArgs g a mz) k) /\ (yb_argsOk g d /\ yo_enters P c (yb_args g d) l))")

		(theorem F cgh_asksE ((P class) (g r b u a c d x y k l set) (bound o set))
			#"cgh_asks P g r b u a c d x y k l -> ((yb_at g r (yb_bv u40) x /\ yb_at g b (yb_bv u40) y) /\ (pNat x /\ pNat y)) /\ (((yb_argsOk g a /\ ~ E. o pr u1 o e. a) /\ yo_enters P u (yo_newArgs g a mz) k) /\ (yb_argsOk g d /\ yo_enters P c (yb_args g d) l))" 'Lid)
		(define (step-asks p) (let ((asks `(Lsyl (!! cgh_asksE o) ,p))) `(iand ,(pth asks 'anl 'anl) ,(snd asks))))
		(define (sets k) (map (λ (_) V) (iota 0 1 k)))

		# --The parts of a relation P
		(define (heap p) (pth p 'anl 'anl))
		(define (bounded p) (pth p 'anl 'anr))
		(define (env p) (pth p 'anr 'anr 'anl))
		(define (is-map p) (pth p 'anr 'anr 'anr))
		(theorem F pub cgh_nearArgs ((A W V class) (h m g i n t a q set))
			#"(cgf_near A W h m g i n t /\ yb_argsOk g a) /\ obl_split q m V -> cgf_near A V h m (yb_args g a) i q (yb_args t a)"
			`(iand (iand ,(heap 'anll) ,(bounded 'anll)) (iand anr (iand (Lsyl cgf_envArgs ,(env 'anll)) (Lsyl cgf_mapArgs (iand anlr ,(is-map 'anll)))))))
		(theorem F pub cgh_nearMoved ((A W V class) (h m g i n t f j s q set))
			#"(cgf_near A W h m g i n t /\ (cgf_heap f i j /\ cgf_env f t s)) /\ obl_split q m V -> cgf_near (cgf_after A f) V h m g j q s"
			`(iand (iand ,(mps 'cgf_heapAfter (heap 'anll) (fst 'anlr)) ,(bounded 'anll))
				(iand anr (iand ,(mps 'cgf_envAfter (env 'anll) (snd 'anlr)) ,(is-map 'anll)))))

		# --With the object O of the program for the ghost's v
		(theorem F cgh_mapNew ((G X W class) (hX #"xSet X") (hW #"xSet W")) #"abp_ybMap G -> abp_ybMap (yb_set G X W)"
			(of-names '((x hX) (w hW)) '(imp (abp_ybMap G) (abp_ybMap (yb_set G x w))) 'cgf_mapSet))
		(theorem F cgh_ends ((P A O H V class) (m g t r b u a c d x y k l v j q h set) (hO #"xSet O") (hH #"xSet H"))
			#"(cgh_asks P g r b u a c d x y k l /\ yo_makes h x y O H) /\ (((cgf_heap A H j /\ cgf_bounded H) /\ (cgf_env A (yb_args g a) t /\ cgf_any A (yo_ofObj O) (yo_ofObj v))) /\ (abp_ybMap (yb_args g a) /\ obl_split q m V)) -> pr (yo_state h m g (yo_new r b u a c d)) (pr mz (yo_state H m (yo_newArgs g a O) k)) e. yo_step P /\ cgf_near A V H m (yo_newArgs g a O) j q (yb_set t u1 (pr yo_any (yo_ofObj v)))"
			(let ((obj (λ (s) (pS (num 1) s))))
				`(iand
					(Lsyl (!! obp_new o ,@(sets 13) hO hH (abp_setSet abj_argsSet ,(pS (num 1) any-set (num 1) 'hO))) (iand ,(step-asks 'anll) anlr))
					(iand ,(pth 'anr 'anl 'anl) (iand ,(pth 'anr 'anr 'anr) (iand
						(Lsyl (cgf_envSet ,(pS any-set (num 1) 'hO) ,(pS any-set (num 1) V)) (iand ,(pth 'anr 'anl 'anr 'anl)
							(sylc (cgf_valAs ,(obj 'hO) ,(obj V)) ,same ,(pth 'anr 'anl 'anr 'anr))))
						(Lsyl (cgh_mapNew ,(num 1) ,(pS any-set (num 1) 'hO)) ,(pth 'anr 'anr 'anl))))))))
		(theorem F cgh_out ((P S A O H V T class) (m g a k j q set) (bound o e f set) (hO #"xSet O") (hH #"xSet H") (hA #"xSet A"))
			#"pr S (pr mz (yo_state H m (yo_newArgs g a O) k)) e. yo_step P /\ cgf_near A V H m (yo_newArgs g a O) j q T -> E. o E. e E. f (pr S (pr mz (yo_state e m (yo_newArgs g a o) k)) e. yo_step P /\ cgf_near f V e m (yo_newArgs g a o) j q T)"
			(put-names '() '((o hO) (e hH) (f hA)) (λ (lf eq)
				(lf '(and (wcel (pr S (pr (mz) (yo_state e m (yo_newArgs g a o) k))) (yo_step P)) (cgf_near f V e m (yo_newArgs g a o) j q T)) 'Lid))))
		(theorem F cgh_makesOf ((I R B U J class)) #"yo_makes I R B U J -> (R = mz /\ B = mz) /\ (U = mz /\ J = I) \/ ~ (R = mz /\ B = mz)"
			(named '(orim Lid anl)))
		(theorem F cgh_newAny ((G wff) (A class) (o v set)) #"G -> cgf_any (yb_set A o v) (yo_ofObj o) (yo_ofObj v)"
			(named `(orld ,(put-names '() `((o1 ,V) (v1 ,V)) (λ (lf eq)
				`(iand ,(lf '(wcel (pr o1 v1) (yb_set A o v)) `(mpbird (La1i (obl_setAt ,V ,V)) (orld (iand ,same ,same))))
					(iand ,(eq #f '(yo_ofObj o1)) ,(eq #f '(yo_ofObj v1)))))))))
		(theorem F pub cgh_made ((P W V class) (A h m g i n t r b u a c d x y k l v j q set) (bound o e f set))
			#"(cgh_asks P g r b u a c d x y k l /\ cgf_near A W h m (yb_args g a) i n t) /\ (yo_makes i x y v j /\ obl_split q m V) -> E. o E. e E. f (pr (yo_state h m g (yo_new r b u a c d)) (pr mz (yo_state e m (yo_newArgs g a o) k)) e. yo_step P /\ cgf_near f V e m (yo_newArgs g a o) j q (yb_set t u1 (pr yo_any (yo_ofObj v))))"
			(let* ((near (λ (d) `(Lsyl anlr ,(up d)))) (asks (λ (d) `(Lsyl anll ,(up d))))
					(end (λ (d o-set a-set makes heaps rel) `(Lsyl (!! cgh_out o e f ,o-set ,V ,a-set) (Lsyl (cgh_ends ,o-set ,V)
						(iand (iand ,(asks d) ,makes) (iand (iand ,heaps ,rel) (iand ,(is-map (near d)) ,(pth (up d) 'anr 'anr)))))))))
				`(Lmpd (Lsyl cgh_makesOf ,(fst 'anr)) (eord
					# the empty object
					(exp ,(end 1 (num 0) V '(Lsyl obl_makesNone anrl)
						`(iand (mpbird ,(congr 'congr_cgf_heap same same (snd 'anrr)) ,(heap (near 1))) ,(bounded (near 1)))
						`(iand ,(env (near 1)) (mpbird ,(congr 'congr_cgf_any same same `(sylc xPairEq ,same ,(fst 'anrr)))
							(Lsyl cgf_anyNull (Lsyl cgf_heapNames ,(heap (near 1))))))))
					(exp (Lmpd ,(mps '(!! cgf_new o1 e1) `(iand (iand ,(heap (near 1)) ,(bounded (near 1))) ,(pth `(Lsyl (!! cgh_asksE o2) ,(asks 1)) 'anl 'anr))
							`(iand ,(pth 'anl 'anr 'anl) anr))
						,(elim '(o1 e1) (end 2 V `(abp_setSet ,V ,(pS V V)) (fst 'anr) (snd 'anr)
							`(iand
								,(mps '(!! cgf_envMore e2) `(iand ,(heap (near 2))
									,(pth `(Lsyl (!! cgf_makesE e2) (iand ,(fst 'anr) anlr)) 'anl 'anr)) (env (near 2)))
								cgh_newAny)))))))))
		(theorem F pub cgh_failed ((P class) (h m g r b u a c d x y k l set))
			#"cgh_asks P g r b u a c d x y k l /\ ~ (x = mz /\ y = mz) -> pr (yo_state h m g (yo_new r b u a c d)) (pr mz (yo_state h m (yb_args g d) l)) e. yo_step P"
			`(Lsyl (!! obp_newFail o ,@(sets 13) abj_argsSet) (iand ,(step-asks 'anl) anr)))))
