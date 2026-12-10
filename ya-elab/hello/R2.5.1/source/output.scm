# Transpiled from R2.5.1/source/output.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 source output)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.5.1 source fixtureTraces) F) R2.5.1/source/fixtureTraces:)
		(prefix (only (hello R2.4.1 host contract) F) R2.4.1/host/contract:)
		(prefix (only (hello R1.2.1 length length) F) R1.2.1/length/length:))
	(export F)
	(begin
		(define F (unit "R2.5.1/source/output.mm1"))
		(import-unit F R2.5.1/source/fixtureTraces:F)
		(import-unit F R2.4.1/host/contract:F)
		(import-unit F R1.2.1/length/length:F)
		(theorem F out_eventEq ((e j set) (A R D class))
			#"e =s j -> (sys_writeEvent c1 A R D e <-> sys_writeEvent c1 A R D j)"
			(fresh '(!! exeqd f @ !! exeqd b @ !! exeqd r @ !! exeqd d @ aneq2d @ !! exeqd t @ aneq2d opCongP)))
		(theorem F out_traceEq ((t v set) (A R D class))
			#"t =s v -> (fix_oneTrace t A R D <-> fix_oneTrace v A R D)"
			(fresh '(!! exeqd e @ !! exeqd q @ aneq1d @ aneq2d opCongP)))
		(theorem F out_heads
			((G wff) (e j set) (A R D B S F class) (p #"G -> sys_writeEvent c1 A R D e")
				(q #"G -> sys_writeEvent c1 B S F j") (same #"G -> e =s j"))
			#"G -> (A = B /\ R = S /\ D = F)"
			'(Lsyl (iand (iand anllr anlr) anr) (sylc sys_eventInject p (mpbird (Lsyl out_eventEq same) q))))
		(theorem F out_use2
			((bound e t set) (G Q wff) (P (wff e t)) (a #"G -> E. e E. t P") (b #"G /\ P -> Q"))
			#"G -> Q"
			'(Lmpd a @ !! opsElim e @ !! opsElim t @ exp b))
		(theorem F pub out_oneDecode ((tr set) (A R D B S F class))
			#"fix_oneTrace tr A R D -> fix_oneTrace tr B S F -> (A = B /\ R = S /\ D = F)"
			(fresh
				'(exp @ !! out_use2 e t anl @ !! out_use2 j v anlr @ out_heads (anwl (Lsyl anll anr))
					(Lsyl anll anr) (anld (sylc opInject (anwl (Lsyl anlr anr)) (Lsyl anlr anr))))))
		(theorem F out_both ((G A B C D wff) (a #"G -> A") (b #"G -> (B /\ C /\ D)"))
			#"G -> (A /\ B /\ C /\ D)"
			'(iand (iand (iand a (Lsyl anll b)) (Lsyl anlr b)) (anrd b)))
		(theorem F pub out_twoDecode ((tr set) (A R D B S F C U G H V J class))
			#"fix_twoTrace tr A R D B S F -> fix_twoTrace tr C U G H V J -> (A = C /\ R = U /\ D = G /\ B = H /\ S = V /\ F = J)"
			(fresh
				'(exp @ !! out_use2 e t anl @ !! out_use2 j v anlr @ out_both
					(out_heads (anwl (Lsyl anll anr)) (Lsyl anll anr)
						(anld (sylc opInject (anwl (Lsyl anlr anr)) (Lsyl anlr anr))))
					(sylc out_oneDecode (anwl anrr)
						(mpbird
							(Lsyl out_traceEq (anrd (sylc opInject (anwl (Lsyl anlr anr)) (Lsyl anlr anr))))
							anrr)))))
		(def F out_join ((D L F class)) class #"bytes_cat D L F")
		(theorem F pub out_joinByte ((D L F class) (i b set) (bound j set))
			#"bytes_at (out_join D L F) i b <-> bytes_at D i b \/ E. j (bytes_at F j b /\ pAdd L j = i)"
			'(!! bytes_catAt j))
		(theorem F out_relCong ((bound i b set) (G wff) (P Q (wff i b)) (h #"G -> (P <-> Q)"))
			#"G -> relationClass i b P = relationClass i b Q"
			(fresh
				'(!! iald p @ bitrd (La1i (!! relationBit i b)) @ bitrd (!! exeqd i @ !! exeqd b @ aneq2d h)
					(La1i (bicom (!! relationBit i b))))))
		(theorem F out_joinCong
			((D L F G M J class) (P wff) (d #"P -> D = G") (l #"P -> L = M") (f #"P -> F = J"))
			#"P -> out_join D L F = out_join G M J"
			(fresh
				'(!! out_relCong i b @ oreqd (Lsyl sys_atEq d) @ !! exeqd j @ aneqd (Lsyl sys_atEq f)
					(Teqeq1d (Lsyl Taddeq1 l)))))
		(theorem F pub out_joinFunctional ((D L F G M J class))
			#"D = G /\ F = J -> bytes_seq D L -> bytes_seq D M -> out_join D L F = out_join G M J"
			'(exp @ exp @ out_joinCong an3l (sylc bytes_lengthUnique anlr anr) anllr))))
