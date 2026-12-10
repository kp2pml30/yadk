# Transpiled from R1.2.1/literals/helpers.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R1.2.1 literals helpers)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R1.2.1 literals one) F) R1.2.1/literals/one:))
	(export F)
	(begin
		(define F (unit "R1.2.1/literals/helpers.mm1"))
		(import-unit F R1.2.1/literals/one:F)
		(def F local lit_hit ((A I V class) (dummy b i set)) wff
			#"A. i A. b (i = I -> b = V -> bytes_at A i b)")
		(theorem F lit_get ((A I V class) (bound i b set))
			#"lit_hit A I V -> i = I -> b = V -> bytes_at A i b"
			'(Lsyl (!! eal b) (!! eal i)))
		(theorem F lit_hitOne ((V class)) #"lit_hit (bytes_one V) mz V"
			(fresh '(!! ax_gen i @ !! ax_gen b @ exp @ Lsyl (bi2i bytes_oneAt) Lid)))
		(theorem F lit_left ((A N B I V class) (h #"lit_hit A I V")) #"lit_hit (bytes_cat A N B) I V"
			(fresh
				'(!! ax_gen i @ !! ax_gen b @ exp @ Lsyl (bi2i (!! bytes_catAt j)) @ orld @ sylc
					(!! lit_get i b h) anl anr)))
		(theorem F lit_right ((A N B I J V class) (n #"pNat J") (sum #"pAdd N J = I") (h #"lit_hit B J V"))
			#"lit_hit (bytes_cat A N B) I V"
			(fresh
				'(!! ax_gen i @ !! ax_gen b @ exp @ Lsyl (bi2i (!! bytes_catAt j)) @ orrd @ Lmpd (La1i n) @ !!
					eximd j @ exp @ iand (sylc (!! lit_get j b h) anrr anlr)
					(mEqTrd (Lsyl Taddeq2 anrr) (mEqTrd (La1i sum) (opsSym anll))))))
		(theorem F lit_belowLen ((A B class) (i set)) #"A = B -> (word_below A i <-> word_below B i)"
			'(aneq2d ordLtCongR))
		(theorem F lit_seqLen ((S A B class) (e #"A = B") (s #"bytes_seq S A")) #"bytes_seq S B"
			(fresh
				'(bi1i
					(ax_mp e @ aneq1d @ aneqd (aneqd (aneq1d bNatCong) (!! aleqd i @ imeq1d lit_belowLen))
						(!! aleqd i @ !! aleqd b @ imeq2d @ aneq1d lit_belowLen)) s)))
		(theorem F lit_lessNe ((A B class) (n #"pNat A") (l #"paLT A B")) #"~ A = B"
			'(mt (mpbird ordLtCongR (La1i l)) (ordIrrefl n)))
		(theorem F lit_reject
			((A N I V W class) (bound i b set) (s #"bytes_seq A N") (n #"pNat V") (h #"lit_hit A I V")
				(ne #"~ V = W") (pos #"i = I") (val #"b = W"))
			#"~ bytes_at A i b"
			(fresh
				'(mt
					(!! opsUseNat c (La1i n) @ mEqTrd (opsSym anrr) @ mEqTrd
						(Lsyl (bi2i mSetEq) @ Lmpd anl @ Lsyl (!! bytes_unique i c b s) @ Lmpd anrr
							(La1i (!! lit_get i c h pos))) (La1i val)) ne)))
		(theorem F lit_pick
			((bound x y set) (i b set) (P (wff x y)) (Q wff) (h #"x =s i -> y =s b -> P -> Q"))
			#"A. x A. y P -> Q"
			'(!! get x @ Lcom12 @ !! get y @ exp @ exp @ Lmpd anlr @ sylc h anr anll))
		(theorem F lit_readAt ((A I V class) (i b set) (h #"lit_hit A I V") (pi #"i = I") (pv #"b = V"))
			#"bytes_at A i b"
			(fresh
				'(!! lit_pick x y
					(exp @ exp @ mpbid (bitrd (Lsyl edgeL anll) (Lsyl edgeR anlr)) @ Lmpd
						(mEqTrd (Lsyl (bi2i mSetEq) anlr) (La1i pv)) @ Lmpd
						(mEqTrd (Lsyl (bi2i mSetEq) anll) (La1i pi)) anr) h)))
		(theorem F lit_badAll
			((A N I V W class) (bound i b set) (s #"bytes_seq A N") (n #"pNat V") (h #"lit_hit A I V")
				(ne #"~ V = W"))
			#"A. i A. b (i = I -> b = W -> ~ bytes_at A i b)"
			(fresh
				'(!! ax_gen i @ !! ax_gen b @ exp @ mtd (La1i ne) @ exp @ !! opsUseNat c (La1i n) @ mEqTrd
					(opsSym anrr) @ mEqTrd
					(Lsyl (bi2i mSetEq) @ Lmpd anlr @ Lsyl (!! bytes_unique i c b s) @ sylc (!! lit_get i c h)
						an3l anrr) anllr)))
		(theorem F lit_readBad
			((A I W class) (i b set) (bound x y set) (h #"A. x A. y (x = I -> y = W -> ~ bytes_at A x y)")
				(pi #"i = I") (pv #"b = W"))
			#"~ bytes_at A i b"
			'(!! lit_pick x y
				(exp @ exp @ mpbid (noteqd @ bitrd (Lsyl edgeL anll) (Lsyl edgeR anlr)) @ Lmpd
					(mEqTrd (Lsyl (bi2i mSetEq) anlr) (La1i pv)) @ Lmpd
					(mEqTrd (Lsyl (bi2i mSetEq) anll) (La1i pi)) anr) h))))
