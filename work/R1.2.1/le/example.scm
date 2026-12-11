# Transpiled once from R1.2.1/le/example.mm1 at b4bcc39179ce; this is the source
(define-library (R1.2.1 le example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R1.2.1 le numbers) F) R1.2.1/le/numbers:))
	(export F)
	(begin
		(define F (unit "R1.2.1/le/example"))
		(import-unit F R1.2.1/le/numbers:F)
		(theorem F leJoinFixture
			((G A B C D E P Q wff) (a #"G -> A") (b #"G -> B") (c #"G -> C") (d #"G -> D") (e #"G -> E")
				(pair #"G -> (P /\ Q)"))
			#"G -> (A /\ B /\ C /\ D /\ E /\ P /\ Q)"
			'(iand (iand (iand (iand (iand (iand a b) c) d) e) (Lsyl anl pair)) (Lsyl anr pair)))
		(theorem F leFixture
			((bound x z o l h set) (G (wff x z o l h)) (nx #"G -> finiteNat x") (xx #"G -> x = bytes_x1234")
				(ez #"G -> zEmpty z") (so #"G -> zSucc z o") (nl #"G -> finiteNat l")
				(ll #"G -> l = bytes_x34") (nh #"G -> finiteNat h") (hh #"G -> h = bytes_x12"))
			#"G -> (x = bytes_x1234 /\ z = mz /\ o = ms mz /\ l = bytes_x34 /\ h = bytes_x12 /\ bytes_at (bytes_le u2 x) z l /\ bytes_at (bytes_le u2 x) o h)"
			'(leJoinFixture xx (Lsyl mZeroBridge ez) (opsSucTag so (Lsyl mZeroBridge ez)) ll hh
				(lePairRule ez so nx (iand nl (mpbird (Lsyl word_ltCongL ll) (La1i leLt34)))
					(iand nh (mpbird (Lsyl word_ltCongL hh) (La1i leLt12)))
					(mEqTrd (sylc pAddEq (Lsyl Tmuleq1 hh) ll) (mEqTrd (La1i leExact1234) (opsSym xx))))))
		(theorem F pub bytes_x1234LE ((bound x z o l h set))
			#"E. x E. z E. o E. l E. h (x = bytes_x1234 /\ z = mz /\ o = ms mz /\ l = bytes_x34 /\ h = bytes_x12 /\ bytes_at (bytes_le u2 x) z l /\ bytes_at (bytes_le u2 x) o h)"
			(fresh
				'(ax_mp leNat1234 @ !! eximi x @ mpi emptySet @ !! eximd z @ exp @ mpi successorExists @ !!
					eximd o @ exp @ mpi leNat34 @ !! eximd l @ exp @ mpi leNat12 @ !! eximd h @ exp @
					leFixture (anwll (anwll anl)) (anwll (anwll anr)) (anw3l anr) (anwll anr) (anwl anrl)
					(anwl anrr) anrl anrr)))))
