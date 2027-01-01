(define-library (backend baseline proof raw-elf-take)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-octets) F) backend/baseline/proof/raw-elf-octets:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-take"))
		(import-unit F backend/baseline/proof/raw-elf-octets:F)

		# At each prefix length below K the next byte extends the invariant
		(theorem F rbe_limitEq ((K U V class)) #"U = V → (¬ paLT K U ↔ ¬ paLT K V)" (proof (by congr)))
		(theorem F rbe_octetInd ((bound x y set) (G wff) (K class) (P (wff x)) (p0 pk wff) (py ps (wff y))
				(h0 #"x = mz → (P ↔ p0)") (hk #"x = K → (P ↔ pk)") (hy #"x = y → (P ↔ py)") (hs #"x = ms y → (P ↔ ps)")
				(n #"G → pNat K") (b #"G → p0") (s #"G ∧ word_below K y → py → ps"))
			#"G → pk"
			(proof
				(l #"pNat y ∧ pNat K → ¬ paLT K (ms y) → paLT y K" (by lia :cert ((0 1))))
				(m #"pNat y ∧ pNat K → ¬ paLT K (ms y) → ¬ paLT K y" (by lia :cert ((0 1))))
				(w #"pNat y → paLT y K → word_below K y" (exp (iand (Lsyl yi_fin anl) anr)))
				(t #"G ∧ pNat y → (¬ paLT K y → py) → ¬ paLT K (ms y) → ps" (by taut l m w n s))
				(r #"G → pNat K → ¬ paLT K K → pk" (!! interpIndD x y (imeqd rbe_limitEq h0) (imeqd rbe_limitEq hk) (imeqd rbe_limitEq hy) (imeqd rbe_limitEq hs) (a1d b) t))
				(Lmpd (Lsyl ordIrrefl n) (Lmpd n r))))
		(theorem F rbe_segmentZero ((W I M H class))
			#"pNat I ∧ rbe_Clean M → rbe_Segment W I M H (pAdd I mz) M H"
			(proof
				(c #"pAdd I mz = I → (rbe_Segment W I M H (pAdd I mz) M H ↔ rbe_Segment W I M H I M H)" (by congr))
				(mpbird (Lsyl c (Dadd02 anl)) (Lsyl rbe_segmentEmpty anr))))
		(theorem F rbe_nextIndex ((W I M H V class) (r t set))
			#"(pNat I ∧ pNat r) ∧ t = pAdd I r → rbe_Segment W t M H (ms t) V H → rbe_Segment W (pAdd I r) M H (pAdd I (ms r)) V H"
			(proof
				(l #"pNat I → pNat r → pAdd I (ms r) = ms (pAdd I r)" pAddS)
				(c #"t = pAdd I r → (rbe_Segment W t M H (ms t) V H ↔ rbe_Segment W (pAdd I r) M H (ms (pAdd I r)) V H)" (by congr))
				(d #"pAdd I (ms r) = ms (pAdd I r) → (rbe_Segment W (pAdd I r) M H (pAdd I (ms r)) V H ↔ rbe_Segment W (pAdd I r) M H (ms (pAdd I r)) V H)" (by congr))
				(by taut l c d)))
		(theorem F rbe_takeOne ((W N I P K Z D A C class) (m h r t z b set) (bound p set))
			#"((seq_of W N seq_univ ∧ (pNat I ∧ pNat r)) ∧ (rbe_Clean m ∧ Z = bytes_slice m P K)) ∧ (t = pAdd I r ∧ p = pAdd P r) → bytes_at W t z ∧ (bytes_at Z r b ∧ z = ym_action (ym_label kind_read (ym_octet (pAdd P r)) ord_na b) D A C) → rbe_Segment W (pAdd I r) m h (pAdd I (ms r)) m h"
			(proof
				(c #"Z = bytes_slice m P K → (bytes_at Z r b ↔ bytes_at (bytes_slice m P K) r b)" (by congr))
				(d #"p = pAdd P r → (z = ym_action (ym_label kind_read (ym_octet p) ord_na b) D A C ↔ z = ym_action (ym_label kind_read (ym_octet (pAdd P r)) ord_na b) D A C)" (by congr))
				(e #"p = pAdd P r → (bytes_at (bytes_slice m P K) r b ↔ word_below K r ∧ bytes_at m p b)" (Lsyl bytes_sliceIndex Teqcom))
				(a #"((seq_of W N seq_univ ∧ bytes_at W t z) ∧ z = ym_action (ym_label kind_read (ym_octet p) ord_na b) D A C) ∧ (rbe_Clean m ∧ bytes_at m p b) → rbe_Segment W t m h (ms t) m h" (rbe_octetRead ym_no_set))
				(n #"(pNat I ∧ pNat r) ∧ t = pAdd I r → rbe_Segment W t m h (ms t) m h → rbe_Segment W (pAdd I r) m h (pAdd I (ms r)) m h" rbe_nextIndex)
				(by taut c d e a n)))
		(theorem F rbe_readEq ((W I M H U V class))
			#"U = V → (rbe_Segment W I M H (pAdd I U) M H ↔ rbe_Segment W I M H (pAdd I V) M H)" (proof (by congr)))
		(theorem F rbe_takeStep ((W N I P K Z D A C class) (m h r set))
			#"(((seq_of W N seq_univ ∧ rbe_Octets kind_read W I P K Z D A C) ∧ (pNat I ∧ pNat P)) ∧ (rbe_Clean m ∧ Z = bytes_slice m P K)) ∧ word_below K r → rbe_Segment W (pAdd I r) m h (pAdd I (ms r)) m h"
			(let* ((nat '(word_belowNat anr)) (start '(Lsyl anrl anll)) (addr '(Lsyl anrr anll))
					(found '(sylc (!! rbe_octetsAt z b) (anwll (anrd an3l)) (iand anllr (opsSym (anwl anrr)))))
					(inputs `(anwll (iand (iand (Lsyl anll anll) (iand ,start ,nat)) anlr))))
				`(!! opsUseNat t (sylc pAddNat ,start ,nat) @ !! opsUseNat p (anwl (sylc pAddNat ,addr ,nat))
					@ sylc (!! opsElim z (!! opsElim b (!! rbe_takeOne p))) (iand ,inputs (iand (anwl anrr) anrr)) ,found)))
		(theorem F pub rbe_readOctets ((W N I P K Z D A C class) (m h set))
			#"((seq_of W N seq_univ ∧ rbe_Octets kind_read W I P K Z D A C) ∧ (pNat I ∧ pNat P)) ∧ (rbe_Clean m ∧ Z = bytes_slice m P K) → rbe_Segment W I m h (pAdd I K) m h"
			'(!! rbe_octetInd x y rbe_readEq rbe_readEq rbe_readEq rbe_readEq
				(Lsyl seq_nat (Lsyl rbe_octetsSeq (anrd anll))) (Lsyl rbe_segmentZero (iand (anld anlr) anrl))
				(exp (Lsyl rbe_segmentChain (iand anr (anwl rbe_takeStep))))))
		(theorem F pub rbe_takeSegment ((W N I S P K Z A C class) (m h set))
			#"((seq_of W N seq_univ ∧ (yq_part W I S ∧ ym_take P K Z A C S)) ∧ (pNat I ∧ pNat P)) ∧ (rbe_Clean m ∧ Z = bytes_slice m P K) → rbe_Segment W I m h (pAdd I K) m h"
			'(Lsyl rbe_readOctets (iand (iand (iand (anld anll) (Lsyl rbe_takeOctets (anrd anll))) anlr) anr)))
	))
