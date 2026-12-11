# Transpiled once from R2.3.2-hello/source/hello.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello source hello)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello source fixtures) F) R2.3.2-hello/source/fixtures:)
		(prefix (only (R2.3.2-hello source hosts) F) R2.3.2-hello/source/hosts:)
		(prefix (only (R2.3.2-hello source output) F) R2.3.2-hello/source/output:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/source/hello"))
		(import-unit F R2.3.2-hello/source/fixtures:F)
		(import-unit F R2.3.2-hello/source/hosts:F)
		(import-unit F R2.3.2-hello/source/output:F)
		(def F hello_done ((h set) (R D class) (dummy n o s tr z set)) wff
			#"E. z E. n (z = mz /\ n = img_12 /\ E. s E. o E. tr (fix_helloRun s h z n o tr R D /\ yX o z /\ fix_oneTrace tr img_hello R D))")
		(theorem F hello_steps
			((h set) (bound z n s o tr set) (R D class) (resp #"n = img_12 -> sys_response img_hello n R D"))
			#"z = mz /\ n = img_12 -> E. s E. o E. tr (fix_helloRun s h z n o tr R D /\ yX o z /\ fix_oneTrace tr img_hello R D)"
			'(Lmpd (Lmpd (Lsyl resp anr) fix_helloWorldRun) @ !! eximd s @ !! eximd o @ !! eximd tr @ exp @
				iand (iand anr (anld (sylc fix_helloInv anll anr))) (anrd (sylc fix_helloInv anll anr))))
		(theorem F hello_reaches
			((h set) (R D class) (bound n set) (resp #"n = img_12 -> sys_response img_hello n R D"))
			#"hello_done h R D"
			(fresh
				'(!! eximi z
					(mpi (!! out_set12 n) @ !! eximd n @ exp @ iand Lid (!! hello_steps z n s o tr resp))
					(!! out_set0 z))))
		(theorem F pub hello_full ((h set)) #"hello_done h img_12 img_hello"
			(fresh '(!! hello_reaches n out_helloFull)))
		(theorem F pub hello_short ((h set)) #"hello_done h img_5 (bytes_slice img_hello mz img_5)"
			(fresh '(!! hello_reaches n out_helloShort)))
		(theorem F pub hello_zero ((h set)) #"hello_done h mz bytes_empty"
			(fresh '(!! hello_reaches n out_helloZero)))
		(theorem F pub hello_eintr ((h set)) #"hello_done h sys_eintr bytes_empty"
			(fresh '(!! hello_reaches n out_helloEintr)))
		(def F hello_twoDone ((h set) (dummy f o s tr u z set)) wff
			#"E. z E. f E. u (z = mz /\ f = img_5 /\ u = c1 /\ E. s E. o E. tr (fix_twoRun s h z f u o tr img_5 img_head img_5 img_tail /\ yX o u /\ fix_twoTrace tr img_head img_5 img_head img_tail img_5 img_tail))")
		(theorem F hello_twoSteps ((h set) (bound z f u s o tr set))
			#"z = mz /\ f = img_5 /\ u = c1 -> E. s E. o E. tr (fix_twoRun s h z f u o tr img_5 img_head img_5 img_tail /\ yX o u /\ fix_twoTrace tr img_head img_5 img_head img_tail img_5 img_tail)"
			'(Lmpd (Lmpd (iand (Lsyl out_headFull anlr) (Lsyl out_tailFull anlr)) fix_twoWorldRun) @ !! eximd
				s @ !! eximd o @ !! eximd tr @ exp @ iand (iand anr (anld (sylc fix_twoInv anlr anr)))
				(anrd (sylc fix_twoInv anlr anr))))
		(theorem F pub hello_twoFull ((h set)) #"hello_twoDone h"
			(fresh
				'(!! eximi z
					(mpi (!! out_set5 f) @ !! eximd f @ exp @ mpi (!! word_tag1Set u) @ !! eximd u @ exp @
						iand Lid (!! hello_twoSteps z f u s o tr)) (!! out_set0 z))))
		(theorem F pub hello_stdout ((s h z n o tr set) (B R D class))
			#"z = mz -> fix_helloRun s h z n o tr img_12 img_hello -> fix_oneTrace tr B R D -> D = img_hello"
			'(exp @ exp @ Lsyl anr @ sylc out_oneDecode anr (anrd (sylc fix_helloInv anll anlr))))
		(theorem F pub hello_twoStdout ((s h z f u o tr set) (A R D B S F class))
			#"u = c1 -> fix_twoRun s h z f u o tr img_5 img_head img_5 img_tail -> fix_twoTrace tr A R D B S F -> out_join D img_5 F = bytes_cat img_head img_5 img_tail"
			'(exp @ exp @ Lsyl (out_joinCong (Lsyl anr an3l) (La1i mEqId) anr)
				(sylc out_twoDecode anr (anrd (sylc fix_twoInv anll anlr)))))))
