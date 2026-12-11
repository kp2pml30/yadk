# Transpiled once from R2.3.2-hello/source/closure.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello source closure)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello source blockHello) F) R2.3.2-hello/source/blockHello:)
		(prefix (only (R2.3.2-hello source runStdout) F) R2.3.2-hello/source/runStdout:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/source/closure"))
		(import-unit F R2.3.2-hello/source/blockHello:F)
		(import-unit F R2.3.2-hello/source/runStdout:F)
		(theorem F block_xCong ((o q r set)) #"o =s q -> (yX o r <-> yX q r)"
			(fresh '(!! exeqd w @ aneq2d @ !! exeqd t @ aneq2d opCongP)))
		(theorem F block_oneCong ((t v set) (B R D class))
			#"t =s v -> (fix_oneTrace t B R D <-> fix_oneTrace v B R D)"
			(fresh '(!! exeqd e @ !! exeqd u @ aneq1d @ aneq2d opCongP)))
		(theorem F block_twoCong ((t v set) (B R D C S F class))
			#"t =s v -> (fix_twoTrace t B R D C S F <-> fix_twoTrace v B R D C S F)"
			(fresh '(!! exeqd e @ !! exeqd u @ aneq1d @ aneq2d opCongP)))
		(theorem F block_helloIndex ((s h o t v set) (B R D class))
			#"t =s v -> (lets_hello s h o t B R D <-> lets_hello s h o v B R D)"
			(fresh '(!! exeqd z @ aneq2d @ !! exeqd n @ aneq2d @ !! exeqd b @ aneq2d block_writeIndex)))
		(theorem F block_twoIndex ((s h o t v set) (B R D C S F class))
			#"t =s v -> (lets_two s h o t B R D C S F <-> lets_two s h o v B R D C S F)"
			(fresh '(!! exeqd f @ aneq2d @ !! exeqd n @ aneq2d block_writeIndex)))
		(theorem F block_letsHello ((s h o t z set) (R D class))
			#"z = mz -> lets_hello s h o t img_hello R D -> (yX o z /\ fix_oneTrace t img_hello R D)"
			(fresh
				'(exp @ !! opsUse n (La1i out_set12) @ sylc fix_helloInv anll
					(mpbid (Lsyl lets_helloEval (iand anll anr)) anlr))))
		(theorem F block_letsHelloStdout ((s h o t set) (D class))
			#"lets_hello s h o t img_hello img_12 D -> D = img_hello"
			(fresh
				'(!! opsUse z (La1i out_set0) @ !! opsUse n (La1i out_set12) @ sylc out_helloCountStdout anr
					(mpbid (Lsyl lets_helloEval (iand anlr anr)) anll))))
		(theorem F block_letsTwo ((s h o t u set) (R D S F class))
			#"u = c1 -> lets_two s h o t img_head R D img_tail S F -> (yX o u /\ fix_twoTrace t img_head R D img_tail S F)"
			(fresh
				'(exp @ !! opsUse z (La1i out_set0) @ !! opsUse f (La1i out_set5) @ sylc fix_twoInv an3l
					(mpbid (Lsyl lets_twoEval (iand (iand anlr anr) an3l)) anllr))))
		(theorem F block_letsTwoStdout ((s h o t set) (D F class))
			#"lets_two s h o t img_head img_5 D img_tail img_5 F -> (D = img_head /\ F = img_tail /\ out_join D img_5 F = bytes_cat img_head img_5 img_tail)"
			(fresh
				'(!! opsUse z (La1i out_set0) @ !! opsUse f (La1i out_set5) @ !! opsUse u
					(La1i (!! out_natSet u word_tag1Nat)) @ sylc out_twoCountsStdout anlr
					(mpbid (Lsyl lets_twoEval (iand (iand anllr anlr) anr)) an3l))))
		(theorem F pub block_helloInv ((pc h tr c q z set) (R D class))
			#"z = mz -> yRun (block_hello pc h tr img_hello R D) c q -> (yX q z /\ fix_oneTrace tr img_hello R D)"
			(fresh
				(let* ((run '(sylc block_letsHello anr anlr)))
					`(Lcom12
						(!! block_elim s o t
							(exp
								(exp (exp (exp (iand (mpbid (Lsyl block_xCong (anwl anllr)) (anld ,run)) (mpbid (Lsyl block_oneCong anllr) (anrd ,run))))))))))))
		(theorem F pub block_helloStdout ((pc h tr c q set) (D class))
			#"yRun (block_hello pc h tr img_hello img_12 D) c q -> D = img_hello"
			(fresh '(!! block_elim s o t @ La1i @ La1i @ La1i block_letsHelloStdout)))
		(theorem F pub block_twoInv ((pc h tr c q u set) (R D S F class))
			#"u = c1 -> yRun (block_two pc h tr img_head R D img_tail S F) c q -> (yX q u /\ fix_twoTrace tr img_head R D img_tail S F)"
			(fresh
				(let* ((run '(sylc block_letsTwo anr anlr)))
					`(Lcom12
						(!! block_elim s o t
							(exp
								(exp (exp (exp (iand (mpbid (Lsyl block_xCong (anwl anllr)) (anld ,run)) (mpbid (Lsyl block_twoCong anllr) (anrd ,run))))))))))))
		(theorem F pub block_twoStdout ((pc h tr c q set) (D F class))
			#"yRun (block_two pc h tr img_head img_5 D img_tail img_5 F) c q -> (D = img_head /\ F = img_tail /\ out_join D img_5 F = bytes_cat img_head img_5 img_tail)"
			(fresh '(!! block_elim s o t @ La1i @ La1i @ La1i block_letsTwoStdout)))
		(theorem F block_helloGood ((bound x set) (pc h tr c q set) (R D class) (K (wff x)))
			#"yRun (block_hello pc h tr img_hello R D) c q -> (~ yU q /\ A. x (yJc q x -> K))"
			(fresh '(!! opsUse z (La1i out_set0) @ Lsyl (!! yXGood x) @ anld @ sylc block_helloInv anr anl)))
		(theorem F block_twoGood ((bound x set) (pc h tr c q set) (R D S F class) (K (wff x)))
			#"yRun (block_two pc h tr img_head R D img_tail S F) c q -> (~ yU q /\ A. x (yJc q x -> K))"
			(fresh
				'(!! opsUse u (La1i (!! out_natSet u word_tag1Nat)) @ Lsyl (!! yXGood x) @ anld @ sylc
					block_twoInv anr anl)))
		(theorem F pub block_helloTyped ((pc h tr set) (R D E class))
			#"yTypedJump (block_hello pc h tr img_hello R D) E"
			(fresh '(!! ax_gen c @ La1i @ !! ax_gen o @ Lsyl anr (!! block_helloGood d))))
		(theorem F pub block_twoTyped ((pc h tr set) (R D S F E class))
			#"yTypedJump (block_two pc h tr img_head R D img_tail S F) E"
			(fresh '(!! ax_gen c @ La1i @ !! ax_gen o @ Lsyl anr (!! block_twoGood d))))
		(def F block_entries ((pc set) (dummy c s set)) class #"{c | E. s block_config pc s c}")
		(theorem F pub block_entryMem ((pc c set) (bound s set))
			#"c ec. block_entries pc <-> E. s block_config pc s c"
			(fresh '(clabE @ !! exeqd s block_cfgCong)))
		(theorem F block_cfgHas ((pc s c set) (A class) (hd #"pc ec. A")) #"block_config pc s c -> yHas A c"
			(fresh
				'(Lsyl (!! put v (bi2d @ !! exeqd e @ aneqd opCongA clCong)) @ Lsyl
					(!! eximi e @ iand Lid (La1i hd)) @ !! eex z @ Lsyl (!! eximi e anr) anr)))
		(theorem F block_entryHas ((pc c set) (A class) (hd #"pc ec. A"))
			#"c ec. block_entries pc -> yHas A c"
			(fresh '(sylbi block_entryMem @ !! eex s (block_cfgHas hd))))
		(theorem F pub block_helloSafe ((pc h tr set) (R D A class) (hd #"pc ec. A"))
			#"ySafe (block_hello pc h tr img_hello R D) A (block_entries pc)"
			(fresh '(yBlockRule @ !! ax_gen c @ iand (block_entryHas hd) (La1i @ !! ax_gen o block_helloGood))))
		(theorem F pub block_twoSafe ((pc h tr set) (R D S F A class) (hd #"pc ec. A"))
			#"ySafe (block_two pc h tr img_head R D img_tail S F) A (block_entries pc)"
			(fresh '(yBlockRule @ !! ax_gen c @ iand (block_entryHas hd) (La1i @ !! ax_gen o block_twoGood))))
		(theorem F block_helloAt ((pc h z n tr set) (R D class) (bound s c o set))
			#"(z = mz /\ n = img_12) -> block_config pc s c -> fix_helloRun s h z n o tr R D -> yRun (block_hello pc h tr img_hello R D) c o"
			(fresh
				'(exp @ exp @ !! opsUse t (La1i ax_6) @ Lmpd
					(mpbird (Lsyl block_helloIndex anr) (mpbird (Lsyl lets_helloEval an3l) anlr))
					(sylc (!! block_intro c s o t) anllr anr))))
		(theorem F block_twoAt ((pc h z f u tr set) (R D S F class) (bound s c o set))
			#"(z = mz /\ f = img_5 /\ u = c1) -> block_config pc s c -> fix_twoRun s h z f u o tr R D S F -> yRun (block_two pc h tr img_head R D img_tail S F) c o"
			(fresh
				'(exp @ exp @ !! opsUse t (La1i ax_6) @ Lmpd
					(mpbird (Lsyl block_twoIndex anr) (mpbird (Lsyl lets_twoEval an3l) anlr))
					(sylc (!! block_intro c s o t) anllr anr))))
		(theorem F block_helloFrom
			((pc h z n set) (R D class) (bound s c o tr set) (G (wff s c)) (zn #"G -> z = mz /\ n = img_12")
				(resp #"G -> sys_response img_hello n R D") (cfg #"G -> block_config pc s c")
				(req #"G -> sys_request s h z n img_hello"))
			#"G -> E. o E. tr (yRun (block_hello pc h tr img_hello R D) c o /\ yX o z /\ fix_oneTrace tr img_hello R D)"
			(fresh
				(let* ((inv '(sylc fix_helloInv (anwl (Lsyl anl zn)) anr)))
					`(Lmpd (sylc (!! fix_helloProgress o tr) req resp)
						(!! eximd o
							(!! eximd tr
								(exp (iand (iand (Lmpd anr (sylc block_helloAt (anwl zn) (anwl cfg))) (anld ,inv)) (anrd ,inv)))))))))
		(theorem F block_twoFrom
			((pc h z f u set) (R D S F class) (bound s c o tr set) (G (wff s c))
				(zfu #"G -> z = mz /\ f = img_5 /\ u = c1")
				(resp #"G -> sys_response img_head f R D /\ sys_response img_tail f S F")
				(cfg #"G -> block_config pc s c")
				(req #"G -> sys_request s h f f img_head /\ sys_request s h z f img_tail"))
			#"G -> E. o E. tr (yRun (block_two pc h tr img_head R D img_tail S F) c o /\ yX o u /\ fix_twoTrace tr img_head R D img_tail S F)"
			(fresh
				(let* ((inv '(sylc fix_twoInv (anwl (Lsyl anr zfu)) anr)))
					`(Lmpd (sylc (!! fix_twoProgress o tr) req resp)
						(!! eximd o
							(!! eximd tr
								(exp (iand (iand (Lmpd anr (sylc block_twoAt (anwl zfu) (anwl cfg))) (anld ,inv)) (anrd ,inv)))))))))
		(theorem F pub block_helloStart ((pc h z n set) (R D class) (bound s c o tr set))
			#"(z = mz /\ n = img_12) -> sys_response img_hello n R D -> A. s A. c (block_config pc s c -> sys_request s h z n img_hello -> E. o E. tr (yRun (block_hello pc h tr img_hello R D) c o /\ yX o z /\ fix_oneTrace tr img_hello R D))"
			(fresh '(exp @ !! iald s @ !! iald c @ exp @ exp @ block_helloFrom an3l anllr anlr anr)))
		(theorem F pub block_twoStart ((pc h z f u set) (R D S F class) (bound s c o tr set))
			#"(z = mz /\ f = img_5 /\ u = c1) -> (sys_response img_head f R D /\ sys_response img_tail f S F) -> A. s A. c (block_config pc s c -> (sys_request s h f f img_head /\ sys_request s h z f img_tail) -> E. o E. tr (yRun (block_two pc h tr img_head R D img_tail S F) c o /\ yX o u /\ fix_twoTrace tr img_head R D img_tail S F))"
			(fresh '(exp @ !! iald s @ !! iald c @ exp @ exp @ block_twoFrom an3l anllr anlr anr)))
		(theorem F pub block_helloMem ((pc h z n set) (R D class) (bound s c m o tr set))
			#"(z = mz /\ n = img_12) -> sys_response img_hello n R D -> A. s A. c A. m (block_config pc s c -> (sys_mem s h m /\ m = img_hello) -> E. o E. tr (yRun (block_hello pc h tr img_hello R D) c o /\ yX o z /\ fix_oneTrace tr img_hello R D))"
			(fresh
				'(exp @ !! iald s @ !! iald c @ !! iald m @ exp @ syld
					(exp @ imgHelloRequest anrr anrl (Lsyl anl @ Lsyl anll anl) (Lsyl anr @ Lsyl anll anl))
					(exp @ block_helloFrom an3l anllr anlr anr))))
		(theorem F pub block_twoMem ((pc h z f u set) (R D S F class) (bound s c m o tr set))
			#"(z = mz /\ f = img_5 /\ u = c1) -> (sys_response img_head f R D /\ sys_response img_tail f S F) -> A. s A. c A. m (block_config pc s c -> (sys_mem s h m /\ m = img_two) -> E. o E. tr (yRun (block_two pc h tr img_head R D img_tail S F) c o /\ yX o u /\ fix_twoTrace tr img_head R D img_tail S F))"
			(fresh
				'(exp @ !! iald s @ !! iald c @ !! iald m @ exp @ syld
					(exp @ imgRequests anrr anrl (Lsyl anll @ Lsyl anll anl) (Lsyl anlr @ Lsyl anll anl))
					(exp @ block_twoFrom an3l anllr anlr anr))))))
