# Transpiled once from R2.3.2-hello/source/output.mm1 at ef2e09789300; this is the source
(define-library (example hello source output)
	(import (owl toplevel)
		(core file)
		(prefix (only (example hello source fixtureTraces) F) example/hello/source/fixtureTraces:)
		(prefix (only (model linux host contract) F) model/linux/host/contract:)
		(prefix (only (logic bytes length) F) logic/bytes/length:))
	(export F)
	(begin
		(define F (unit "example/hello/source/output"))
		(import-unit F example/hello/source/fixtureTraces:F)
		(import-unit F model/linux/host/contract:F)
		(import-unit F logic/bytes/length:F)
		(theorem F out_eventEq ((e j set) (A R D class))
			#"e =s j -> (sys_writeEvent c1 A R D e <-> sys_writeEvent c1 A R D j)"
			'(!! exeqd f @ !! exeqd b @ !! exeqd r @ !! exeqd d @ aneq2d @ !! exeqd t @ aneq2d opCongP))
		(theorem F out_traceEq ((t v set) (A R D class))
			#"t =s v -> (fix_oneTrace t A R D <-> fix_oneTrace v A R D)"
			'(!! exeqd e @ !! exeqd q @ aneq1d @ aneq2d opCongP))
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
			'(exp @ !! out_use2 e t anl @ !! out_use2 j v anlr @ out_heads (anwl (Lsyl anll anr))
				(Lsyl anll anr) (anld (sylc opInject (anwl (Lsyl anlr anr)) (Lsyl anlr anr)))))
		(theorem F out_both ((G A B C D wff) (a #"G -> A") (b #"G -> (B /\ C /\ D)"))
			#"G -> (A /\ B /\ C /\ D)"
			'(iand (iand (iand a (Lsyl anll b)) (Lsyl anlr b)) (anrd b)))
		(theorem F pub out_twoDecode ((tr set) (A R D B S F C U G H V J class))
			#"fix_twoTrace tr A R D B S F -> fix_twoTrace tr C U G H V J -> (A = C /\ R = U /\ D = G /\ B = H /\ S = V /\ F = J)"
			'(exp @ !! out_use2 e t anl @ !! out_use2 j v anlr @ out_both
				(out_heads (anwl (Lsyl anll anr)) (Lsyl anll anr)
					(anld (sylc opInject (anwl (Lsyl anlr anr)) (Lsyl anlr anr))))
				(sylc out_oneDecode (anwl anrr)
					(mpbird
						(Lsyl out_traceEq (anrd (sylc opInject (anwl (Lsyl anlr anr)) (Lsyl anlr anr))))
						anrr))))
		(def F out_join ((D L F class)) class #"bytes_cat D L F")
		(theorem F pub out_joinByte ((D L F class) (i b set) (bound j set))
			#"bytes_at (out_join D L F) i b <-> bytes_at D i b \/ E. j (bytes_at F j b /\ pAdd L j = i)"
			'(!! bytes_catAt j))
		(theorem F out_relCong ((bound i b set) (G wff) (P Q (wff i b)) (h #"G -> (P <-> Q)"))
			#"G -> relationClass i b P = relationClass i b Q"
			'(!! iald p @ bitrd (La1i (!! relationBit i b)) @ bitrd (!! exeqd i @ !! exeqd b @ aneq2d h)
				(La1i (bicom (!! relationBit i b)))))
		(theorem F out_joinCong
			((D L F G M J class) (P wff) (d #"P -> D = G") (l #"P -> L = M") (f #"P -> F = J"))
			#"P -> out_join D L F = out_join G M J"
			'(!! out_relCong i b @ oreqd (Lsyl sys_atEq d) @ !! exeqd j @ aneqd (Lsyl sys_atEq f)
				(Teqeq1d (Lsyl Taddeq1 l))))
		(theorem F pub out_joinFunctional ((D L F G M J class))
			#"D = G /\ F = J -> bytes_seq D L -> bytes_seq D M -> out_join D L F = out_join G M J"
			'(exp @ exp @ out_joinCong an3l (sylc bytes_lengthUnique anlr anr) anllr))))
