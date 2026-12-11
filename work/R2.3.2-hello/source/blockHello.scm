# Transpiled once from R2.3.2-hello/source/blockHello.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello source blockHello)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello source block) F) R2.3.2-hello/source/block:)
		(prefix (only (R2.3.2-hello source hello) F) R2.3.2-hello/source/hello:)
		(prefix (only (R2.3.2-hello source lets) F) R2.3.2-hello/source/lets:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/source/blockHello"))
		(import-unit F R2.3.2-hello/source/block:F)
		(import-unit F R2.3.2-hello/source/hello:F)
		(import-unit F R2.3.2-hello/source/lets:F)
		(def F block_hello ((pc h tr set) (B R D class) (dummy o s t set)) class
			#"block_code pc tr s o t (lets_hello s h o t B R D)")
		(def F block_two ((pc h tr set) (B R D C S F class) (dummy o s t set)) class
			#"block_code pc tr s o t (lets_two s h o t B R D C S F)")
		(theorem F block_indexWitness
			((pc tr set) (bound c s o t set) (K (wff s o t)) (P (wff s o)) (h #"t =s tr -> P -> K"))
			#"P -> E. c (block_config pc s c /\ yRun (block_code pc tr s o t K) c o)"
			'(mpi (!! block_configExists c) @ !! eximd c @ exp @ iand anr @ Lsyl (!! block_admit c o) @ !! put
				t @ exp @ iand anl @ Lsyl (!! iex s) @ iand anrr (sylc h anl anrl)))
		(theorem F block_writeIndex ((s h a n tr v set) (B R D class) (bound x t set) (K (wff x t)))
			#"tr =s v -> (src_write s h a n tr B R D x t K <-> src_write s h a n v B R D x t K)"
			(fresh '(!! exeqd e @ !! exeqd x @ !! exeqd t @ aneq1d @ aneq2d opCongP)))
		(theorem F block_onePack ((pc h z n tr set) (bound c s o set) (R D class))
			#"(z = mz /\ n = img_12) /\ fix_helloRun s h z n o tr R D -> E. c (block_config pc s c /\ yRun (block_hello pc h tr img_hello R D) c o)"
			(fresh
				'(!! block_indexWitness c s o t @ exp @ mpbird (Lsyl lets_helloEval anrl)
					(mpbird (Lsyl (!! block_writeIndex x k) anl) anrr))))
		(theorem F block_twoPack ((pc h z f u tr set) (bound c s o set))
			#"(z = mz /\ f = img_5 /\ u = c1) /\ fix_twoRun s h z f u o tr img_5 img_head img_5 img_tail -> E. c (block_config pc s c /\ yRun (block_two pc h tr img_head img_5 img_head img_tail img_5 img_tail) c o)"
			(fresh
				'(!! block_indexWitness c s o t @ exp @ mpbird (Lsyl lets_twoEval anrl)
					(mpbird (Lsyl (!! block_writeIndex x k) anl) anrr))))
		(theorem F block_addObs ((bound c set) (G A X T wff) (B (wff c)) (h #"G /\ A -> E. c B"))
			#"G -> A /\ X /\ T -> E. c (B /\ X /\ T)"
			'(exp @ Lmpd (Lsyl h @ iand anl (anwr anll)) @ !! eximd c @ exp @ iand
				(iand anr (anwl @ anwr anlr)) (anwl anrr)))
		(def F block_helloDone ((pc h set) (R D class) (dummy c n o s tr z set)) wff
			#"E. z E. n (z = mz /\ n = img_12 /\ E. s E. o E. tr E. c (block_config pc s c /\ yRun (block_hello pc h tr img_hello R D) c o /\ yX o z /\ fix_oneTrace tr img_hello R D))")
		(theorem F pub block_helloLift ((pc h set) (R D class))
			#"hello_done h R D -> block_helloDone pc h R D"
			(fresh
				'(!! eximi z @ !! eximi n @ iand anl @ imp @ !! eximd s @ !! eximd o @ !! eximd tr @ !!
					block_addObs c (!! block_onePack c s o))))
		(theorem F pub block_helloFull ((pc h set)) #"block_helloDone pc h img_12 img_hello"
			'(block_helloLift hello_full))
		(theorem F pub block_helloShort ((pc h set))
			#"block_helloDone pc h img_5 (bytes_slice img_hello mz img_5)"
			'(block_helloLift hello_short))
		(theorem F pub block_helloZero ((pc h set)) #"block_helloDone pc h mz bytes_empty"
			'(block_helloLift hello_zero))
		(theorem F pub block_helloEintr ((pc h set)) #"block_helloDone pc h sys_eintr bytes_empty"
			'(block_helloLift hello_eintr))
		(def F block_twoDone ((pc h set) (dummy c f o s tr u z set)) wff
			#"E. z E. f E. u (z = mz /\ f = img_5 /\ u = c1 /\ E. s E. o E. tr E. c (block_config pc s c /\ yRun (block_two pc h tr img_head img_5 img_head img_tail img_5 img_tail) c o /\ yX o u /\ fix_twoTrace tr img_head img_5 img_head img_tail img_5 img_tail))")
		(theorem F pub block_twoFull ((pc h set)) #"block_twoDone pc h"
			(fresh
				'(Lsyl
					(!! eximi z @ !! eximi f @ !! eximi u @ iand anl @ imp @ !! eximd s @ !! eximd o @ !!
						eximd tr @ !! block_addObs c (!! block_twoPack c s o)) Lid hello_twoFull)))))
