# Transpiled once from R2.3.2-hello/stage/R1.1.1/encoding/empty.mm1 at ef2e09789300; this is the source
(define-library (R2.3.2-hello stage R1.1.1 encoding empty)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2-hello stage R1.1.1 encoding dispatch) F) R2.3.2-hello/stage/R1.1.1/encoding/dispatch:))
	(export F)
	(begin
		(define F (unit "R2.3.2-hello/stage/R1.1.1/encoding/empty"))
		(import-unit F R2.3.2-hello/stage/R1.1.1/encoding/dispatch:F)
		(theorem F word_hitTag ((A N class) (q i j set)) #"word_hit A N q -> zOp i j q -> i = A"
			(fresh
				'(!! eex a @ !! eex n @ exp @ mEqTrd (Lsyl (bi2i mSetEq) @ Lsyl anl @ sylc opInject anr anlr)
					(Lsyl anl anll))))
		(theorem F word_memberKey ((A N class) (q k set)) #"k = wKey A N -> q es. k -> word_hit A N q"
			(fresh
				'(syl6 (bi1i word_keyMem) @ syl5 (bi2i mMember) @ bi1d @ !! get j @ bi1d @ bieqd clCong clCong)))
		(theorem F word_badDecode ((T A N C class) (i j q t k set) (h #"~ A = T"))
			#"k = wKey A N -> q es. k -> ~ (zOp i j q /\ (i = T /\ yRun C j t))"
			'(exp @ Lsyl inot @ exp @ sylc absurd
				(Lsyl (word_neTag h) @ sylc word_hitTag (sylc word_memberKey anll anlr) anrl) (Lsyl anl anrr)))
		(theorem F word_noArm ((T A N C class) (k t p set) (h #"~ A = T"))
			#"k = wKey A N /\ zOp k t p -> ~ word_arm T C p"
			(fresh
				'(mtbird (Lsyl word_armAt anr) @ Lsyl
					(!! nexd q @ sylibr notan2 @ exp @ !! nexd i @ !! nexd j @ imp @ word_badDecode h) anl)))
		(theorem F word_noEither ((G P Q wff) (p #"G -> ~ P") (q #"G -> ~ Q")) #"G -> ~ (P \/ Q)"
			'(sylibr notor @ iand p q))
		(theorem F word_noTag7 ((W Num Add Sub Lt Zext Byte N class) (t set))
			#"~ wR (word_model W Num Add Sub Lt Zext Byte) (wKey c7 N) t"
			(fresh
				'(!! nexi k @ mpbir notan2 @ !! nexd p @ sylibr notan2 @ exp @ mtbird (La1i word_modelMem) @
					word_noEither (word_noArm (mt Teqcom word_width0Ne7)) @ word_noEither
					(word_noArm (mt Teqcom word_width1Ne7)) @ word_noEither
					(word_noArm (mt Teqcom word_width2Ne7)) @ word_noEither
					(word_noArm (mt Teqcom word_width3Ne7)) @ word_noEither
					(word_noArm (mt Teqcom word_width4Ne7)) @ word_noEither
					(word_noArm (mt Teqcom word_width5Ne7)) (word_noArm (mt Teqcom word_width6Ne7)))))
		(theorem F pub word_emptyOp ((W Num Add Sub Lt Zext Byte N K class) (a b c set))
			#"~ wOp (word_model W Num Add Sub Lt Zext Byte) N K a b c"
			(fresh '(!! nexi s @ mt anr @ !! nexi t @ mt anr word_noTag7)))))
