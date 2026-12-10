# Transpiled from encoding/dispatch.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (r111 encoding dispatch)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (r111 encoding encoding) F) encoding/encoding:))
	(export F)
	(begin
		(define F (unit "encoding/dispatch.mm1"))
		(import-unit F encoding/encoding:F)
		(def F word_model ((W Num Add Sub Lt Zext Byte class) (dummy p set)) class
			#"{p | word_arm cz W p \/ (word_arm c1 Num p \/ (word_arm c2 Add p \/ (word_arm c3 Sub p \/ (word_arm c4 Lt p \/ (word_arm c5 Zext p \/ (word_arm c6 Byte p))))))}")
		(theorem F word_modelMem ((W Num Add Sub Lt Zext Byte class) (p set))
			#"p ec. word_model W Num Add Sub Lt Zext Byte <-> word_arm cz W p \/ (word_arm c1 Num p \/ (word_arm c2 Add p \/ (word_arm c3 Sub p \/ (word_arm c4 Lt p \/ (word_arm c5 Zext p \/ (word_arm c6 Byte p))))))"
			(fresh
				'(clabE
					(oreqd word_armCong
						(oreqd word_armCong
							(oreqd word_armCong
								(oreqd word_armCong (oreqd word_armCong (oreqd word_armCong word_armCong)))))))))
		(theorem F word_readTag0 ((W Num Add Sub Lt Zext Byte N class) (n t set))
			#"n = N -> (wR (word_model W Num Add Sub Lt Zext Byte) (wKey cz N) t <-> yRun W n t)"
			(fresh
				'(!! eex a
					(exp @ !! word_RAt k p @ bitrd (La1i word_modelMem) @ ibid
						(eord (bi1d word_armHit)
							(eord (word_armMiss word_width0Ne1)
								(eord (word_armMiss word_width0Ne2)
									(eord (word_armMiss word_width0Ne3)
										(eord (word_armMiss word_width0Ne4)
											(eord (word_armMiss word_width0Ne5) (word_armMiss word_width0Ne6)))))))
						(syl6 orl (bi2d word_armHit))) (!! word_tag0Set a))))
		(theorem F pub word_readW ((W Num Add Sub Lt Zext Byte N class) (n x set))
			#"n = N -> (wW (word_model W Num Add Sub Lt Zext Byte) N x <-> yRun W n x)"
			(fresh '(word_readTag0)))
		(theorem F word_readTag1 ((W Num Add Sub Lt Zext Byte N class) (n t set))
			#"n = N -> (wR (word_model W Num Add Sub Lt Zext Byte) (wKey c1 N) t <-> yRun Num n t)"
			(fresh
				'(!! eex a
					(exp @ !! word_RAt k p @ bitrd (La1i word_modelMem) @ ibid
						(eord (word_armMiss (mt Teqcom word_width0Ne1))
							(eord (bi1d word_armHit)
								(eord (word_armMiss word_width1Ne2)
									(eord (word_armMiss word_width1Ne3)
										(eord (word_armMiss word_width1Ne4)
											(eord (word_armMiss word_width1Ne5) (word_armMiss word_width1Ne6)))))))
						(syl6 orr (syl6 orl (bi2d word_armHit)))) (!! word_tag1Set a))))
		(theorem F pub word_readNum ((bound l t set) (W Num Add Sub Lt Zext Byte N L class) (n x set))
			#"n = N -> (wNum (word_model W Num Add Sub Lt Zext Byte) N L x <-> E. l (l = L /\ E. t (zOp l x t /\ yRun Num n t)))"
			(fresh '(!! rexeqd l @ !! rexeqd t word_readTag1)))
		(theorem F word_readTag2 ((W Num Add Sub Lt Zext Byte N class) (n t set))
			#"n = N -> (wR (word_model W Num Add Sub Lt Zext Byte) (wKey c2 N) t <-> yRun Add n t)"
			(fresh
				'(!! eex a
					(exp @ !! word_RAt k p @ bitrd (La1i word_modelMem) @ ibid
						(eord (word_armMiss (mt Teqcom word_width0Ne2))
							(eord (word_armMiss (mt Teqcom word_width1Ne2))
								(eord (bi1d word_armHit)
									(eord (word_armMiss word_width2Ne3)
										(eord (word_armMiss word_width2Ne4)
											(eord (word_armMiss word_width2Ne5) (word_armMiss word_width2Ne6)))))))
						(syl6 orr (syl6 orr (syl6 orl (bi2d word_armHit))))) (!! word_tag2Set a))))
		(theorem F pub word_readAdd ((bound s t set) (W Num Add Sub Lt Zext Byte N class) (n a b c set))
			#"n = N -> (wAdd (word_model W Num Add Sub Lt Zext Byte) N a b c <-> E. s (zOp b c s /\ E. t (zOp a s t /\ yRun Add n t)))"
			(fresh '(!! rexeqd s @ !! rexeqd t word_readTag2)))
		(theorem F word_readTag3 ((W Num Add Sub Lt Zext Byte N class) (n t set))
			#"n = N -> (wR (word_model W Num Add Sub Lt Zext Byte) (wKey c3 N) t <-> yRun Sub n t)"
			(fresh
				'(!! eex a
					(exp @ !! word_RAt k p @ bitrd (La1i word_modelMem) @ ibid
						(eord (word_armMiss (mt Teqcom word_width0Ne3))
							(eord (word_armMiss (mt Teqcom word_width1Ne3))
								(eord (word_armMiss (mt Teqcom word_width2Ne3))
									(eord (bi1d word_armHit)
										(eord (word_armMiss word_width3Ne4)
											(eord (word_armMiss word_width3Ne5) (word_armMiss word_width3Ne6)))))))
						(syl6 orr (syl6 orr (syl6 orr (syl6 orl (bi2d word_armHit)))))) (!! word_tag3Set a))))
		(theorem F pub word_readSub ((bound s t set) (W Num Add Sub Lt Zext Byte N class) (n a b c set))
			#"n = N -> (wSub (word_model W Num Add Sub Lt Zext Byte) N a b c <-> E. s (zOp b c s /\ E. t (zOp a s t /\ yRun Sub n t)))"
			(fresh '(!! rexeqd s @ !! rexeqd t word_readTag3)))
		(theorem F word_readTag4 ((W Num Add Sub Lt Zext Byte N class) (n t set))
			#"n = N -> (wR (word_model W Num Add Sub Lt Zext Byte) (wKey c4 N) t <-> yRun Lt n t)"
			(fresh
				'(!! eex a
					(exp @ !! word_RAt k p @ bitrd (La1i word_modelMem) @ ibid
						(eord (word_armMiss (mt Teqcom word_width0Ne4))
							(eord (word_armMiss (mt Teqcom word_width1Ne4))
								(eord (word_armMiss (mt Teqcom word_width2Ne4))
									(eord (word_armMiss (mt Teqcom word_width3Ne4))
										(eord (bi1d word_armHit)
											(eord (word_armMiss word_width4Ne5) (word_armMiss word_width4Ne6)))))))
						(syl6 orr (syl6 orr (syl6 orr (syl6 orr (syl6 orl (bi2d word_armHit)))))))
					(!! word_tag4Set a))))
		(theorem F pub word_readLt ((bound t set) (W Num Add Sub Lt Zext Byte N class) (n a b set))
			#"n = N -> (wLt (word_model W Num Add Sub Lt Zext Byte) N a b <-> E. t (zOp a b t /\ yRun Lt n t))"
			(fresh '(!! rexeqd t word_readTag4)))
		(theorem F word_readTag5 ((W Num Add Sub Lt Zext Byte N class) (n t set))
			#"n = N -> (wR (word_model W Num Add Sub Lt Zext Byte) (wKey c5 N) t <-> yRun Zext n t)"
			(fresh
				'(!! eex a
					(exp @ !! word_RAt k p @ bitrd (La1i word_modelMem) @ ibid
						(eord (word_armMiss (mt Teqcom word_width0Ne5))
							(eord (word_armMiss (mt Teqcom word_width1Ne5))
								(eord (word_armMiss (mt Teqcom word_width2Ne5))
									(eord (word_armMiss (mt Teqcom word_width3Ne5))
										(eord (word_armMiss (mt Teqcom word_width4Ne5))
											(eord (bi1d word_armHit) (word_armMiss word_width5Ne6)))))))
						(syl6 orr (syl6 orr (syl6 orr (syl6 orr (syl6 orr (syl6 orl (bi2d word_armHit))))))))
					(!! word_tag5Set a))))
		(theorem F pub word_readZext ((bound t set) (W Num Add Sub Lt Zext Byte N U class) (n a b set))
			#"n = wKey U N -> (wZext (word_model W Num Add Sub Lt Zext Byte) U N a b <-> E. t (zOp a b t /\ yRun Zext n t))"
			(fresh '(!! rexeqd t word_readTag5)))
		(theorem F word_readTag6 ((W Num Add Sub Lt Zext Byte N class) (n t set))
			#"n = N -> (wR (word_model W Num Add Sub Lt Zext Byte) (wKey c6 N) t <-> yRun Byte n t)"
			(fresh
				'(!! eex a
					(exp @ !! word_RAt k p @ bitrd (La1i word_modelMem) @ ibid
						(eord (word_armMiss (mt Teqcom word_width0Ne6))
							(eord (word_armMiss (mt Teqcom word_width1Ne6))
								(eord (word_armMiss (mt Teqcom word_width2Ne6))
									(eord (word_armMiss (mt Teqcom word_width3Ne6))
										(eord (word_armMiss (mt Teqcom word_width4Ne6))
											(eord (word_armMiss (mt Teqcom word_width5Ne6)) (bi1d word_armHit)))))))
						(syl6 orr (syl6 orr (syl6 orr (syl6 orr (syl6 orr (syl6 orr (bi2d word_armHit))))))))
					(!! word_tag6Set a))))
		(theorem F pub word_readByte ((bound s t set) (W Num Add Sub Lt Zext Byte N class) (n a b c set))
			#"n = N -> (wByte (word_model W Num Add Sub Lt Zext Byte) N a b c <-> E. s (zOp b c s /\ E. t (zOp a s t /\ yRun Byte n t)))"
			(fresh '(!! rexeqd s @ !! rexeqd t word_readTag6)))))
