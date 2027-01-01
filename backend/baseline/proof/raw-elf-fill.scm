(define-library (backend baseline proof raw-elf-fill)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend baseline proof raw-elf-take) F) backend/baseline/proof/raw-elf-take:))
	(export F)
	(begin
		(define F (unit "backend/baseline/proof/raw-elf-fill"))
		(import-unit F backend/baseline/proof/raw-elf-take:F)

		# Each prefix supplies a memory witness for the next octet
		(def F local rbe_Written ((W I M H P Z R class)) wff
			#"is_set (seq_write M P Z R) ∧ rbe_Segment W I M H (pAdd I R) (seq_write M P Z R) H")
		(theorem F rbe_fillEq ((W I M H P Z U V class))
			#"U = V → (rbe_Written W I M H P Z U ↔ rbe_Written W I M H P Z V)" (proof (by congr)))
		(theorem F rbe_fillEnd ((W I M H P Z R V class))
			#"V = seq_write M P Z R → is_set V ∧ rbe_Segment W I M H (pAdd I R) V H → rbe_Written W I M H P Z R"
			(proof
				(c #"V = seq_write M P Z R → (is_set V ∧ rbe_Segment W I M H (pAdd I R) V H ↔ is_set (seq_write M P Z R) ∧ rbe_Segment W I M H (pAdd I R) (seq_write M P Z R) H)" (by congr))
				(bi1d c)))
		(theorem F rbe_fillZero ((W I P Z class) (m h set))
			#"pNat I ∧ rbe_Clean m → rbe_Written W I m h P Z mz"
			(proof
				(e #"j = mz → (seq_write m P Z j = m ↔ seq_write m P Z mz = m)" (by congr))
				(b #"rbe_Clean m → seq_write m P Z mz = m" (!! opsUse j (La1i ym_no_set) @ mpbid (Lsyl e anr) (sylc yi_write_none (anld (Lsyl rbe_cleanMemory anl)) anr)))
				(sylc rbe_fillEnd (opsSym (Lsyl b anr)) (iand (La1i set_is_set) rbe_segmentZero))))
		(theorem F rbe_fillNext ((M P Z K class) (r u p b set))
			#"(seq_of Z K seq_octets ∧ pNat P) ∧ (u = seq_write M P Z r ∧ p = pAdd P r) ∧ bytes_at Z r b → seq_write u p (bytes_one b) u1 = seq_write M P Z (ms r)"
			(proof
				(c #"u = seq_write M P Z r ∧ j = ms r → (seq_write u p (bytes_one b) u1 = seq_write M P Z (ms r) ↔ seq_write (seq_write M P Z r) p (bytes_one b) u1 = seq_write M P Z j)" (by congr))
				(s #"seq_of Z K seq_octets → bytes_at Z r b → pNat (ms r)" (syl6 pSuccNat (syl6 (word_belowNat anl) seq_bound)))
				(!! opsUseNat j (sylc s (anld anll) anr) @ mpbird (Lsyl c (iand (anwl (anld anlr)) anrr)) @ Lsyl yi_write_next
					(iand (iand an3l (iand anrr (anwl (anrd anlr)))) anlr))))
		(theorem F rbe_fillMapped ((M P K U class) (p r set))
			#"(ym_mapped M P K ∧ ym_domain M ⊆ ym_domain U) ∧ (word_below K r ∧ p = pAdd P r) → value_defined U p"
			(proof
				(c #"p = pAdd P r → (value_defined M p ↔ value_defined M (pAdd P r))" (by congr))
				(Lsyl (bi1i yq_domain_at) @ sylc sub_mem anlr @ Lsyl (bi2i yq_domain_at) @ mpbird (Lsyl c anrr) (sylc yq_mapped_at anll anrl))))
		(theorem F rbe_fillOne ((W N I P K Z D A C class) (m h r t p u z b set))
			#"(((seq_of W N seq_univ ∧ seq_of Z K seq_octets) ∧ (pNat I ∧ pNat P)) ∧ (ym_mapped m P K ∧ word_below K r)) ∧ ((u = seq_write m P Z r ∧ rbe_Segment W I m h (pAdd I r) u h) ∧ (t = pAdd I r ∧ p = pAdd P r)) → bytes_at W t z ∧ (bytes_at Z r b ∧ z = ym_action (ym_label kind_write (ym_octet (pAdd P r)) ord_na b) D A C) → rbe_Written W I m h P Z (ms r)"
			(proof
				(c #"p = pAdd P r → (z = ym_action (ym_label kind_write (ym_octet p) ord_na b) D A C ↔ z = ym_action (ym_label kind_write (ym_octet (pAdd P r)) ord_na b) D A C)" (by congr))
				(d #"rbe_Segment W I m h (pAdd I r) u h → rbe_Clean u ∧ ym_domain m ⊆ ym_domain u" (iand (anld rbe_segmentEnd) rbe_segmentGrow))
				(f #"(ym_mapped m P K ∧ ym_domain m ⊆ ym_domain u) ∧ (word_below K r ∧ p = pAdd P r) → value_defined u p" rbe_fillMapped)
				(o #"seq_of Z K seq_octets → bytes_at Z r b → word_below word_mod8 b" (syl6 (Lsyl (bi1i seq_octetsAt) anr) seq_bound))
				(a #"((seq_of W N seq_univ ∧ bytes_at W t z) ∧ z = ym_action (ym_label kind_write (ym_octet p) ord_na b) D A C) ∧ (rbe_Clean u ∧ value_defined u p ∧ word_below word_mod8 b) → rbe_Segment W t u h (ms t) (seq_write u p (bytes_one b) u1) h" (rbe_octetWrite ym_no_set))
				(n #"word_below K r → pNat r" (word_belowNat Lid))
				(q #"(pNat I ∧ pNat r) ∧ t = pAdd I r → rbe_Segment W t u h (ms t) (seq_write u p (bytes_one b) u1) h → rbe_Segment W (pAdd I r) u h (pAdd I (ms r)) (seq_write u p (bytes_one b) u1) h" rbe_nextIndex)
				(e #"(seq_of Z K seq_octets ∧ pNat P) ∧ (u = seq_write m P Z r ∧ p = pAdd P r) ∧ bytes_at Z r b → seq_write u p (bytes_one b) u1 = seq_write m P Z (ms r)" rbe_fillNext)
				(g #"rbe_Segment W I m h (pAdd I r) u h ∧ rbe_Segment W (pAdd I r) u h (pAdd I (ms r)) (seq_write u p (bytes_one b) u1) h → rbe_Segment W I m h (pAdd I (ms r)) (seq_write u p (bytes_one b) u1) h" rbe_segmentChain)
				(s #"is_set (seq_write u p (bytes_one b) u1)" (ax_mp set_is_set yq_octet_set))
				(w #"seq_write u p (bytes_one b) u1 = seq_write m P Z (ms r) → is_set (seq_write u p (bytes_one b) u1) ∧ rbe_Segment W I m h (pAdd I (ms r)) (seq_write u p (bytes_one b) u1) h → rbe_Written W I m h P Z (ms r)" rbe_fillEnd)
				(by taut c d f o a n q e g s w)))
		(theorem F rbe_fillStep ((W N I P K Z D A C class) (m h r set))
			#"(((seq_of W N seq_univ ∧ rbe_Octets kind_write W I P K Z D A C) ∧ (pNat I ∧ pNat P)) ∧ (rbe_Clean m ∧ ym_mapped m P K)) ∧ word_below K r → rbe_Written W I m h P Z r → rbe_Written W I m h P Z (ms r)"
			(proof
				(c #"u = seq_write m P Z r → (rbe_Segment W I m h (pAdd I r) u h ↔ rbe_Segment W I m h (pAdd I r) (seq_write m P Z r) h)" (by congr))
				(f #"(((seq_of W N seq_univ ∧ rbe_Octets kind_write W I P K Z D A C) ∧ (pNat I ∧ pNat P)) ∧ (rbe_Clean m ∧ ym_mapped m P K)) ∧ word_below K r → ((seq_of W N seq_univ ∧ seq_of Z K seq_octets) ∧ (pNat I ∧ pNat P)) ∧ (ym_mapped m P K ∧ word_below K r)"
					(iand (iand (iand (anld an3l) (Lsyl rbe_octetsSeq (anrd an3l))) (anrd anll)) (iand (anrd anlr) anr)))
				(x #"(((seq_of W N seq_univ ∧ rbe_Octets kind_write W I P K Z D A C) ∧ (pNat I ∧ pNat P)) ∧ (rbe_Clean m ∧ ym_mapped m P K)) ∧ word_below K r → pNat (pAdd I r) ∧ pNat (pAdd P r)"
					(iand (sylc pAddNat (Lsyl anrl anll) (word_belowNat anr)) (sylc pAddNat (Lsyl anrr anll) (word_belowNat anr))))
				(exp @ !! opsUse u anrl @ !! opsUseNat t (anwll (anld x)) @ !! opsUseNat p (anw3l (anrd x))
					@ sylc (!! opsElim z (!! opsElim b rbe_fillOne))
					(iand (anw4l f) (iand (anwll (iand anr (mpbird (Lsyl c anr) (anwl anrr)))) (iand (anwl anrr) anrr)))
					(sylc (!! rbe_octetsAt z b) (anw4l (anrd an3l)) (iand (anw4l anr) (opsSym (anwl anrr)))))))
		(theorem F pub rbe_writeOctets ((W N I P K Z D A C class) (m h set))
			#"((seq_of W N seq_univ ∧ rbe_Octets kind_write W I P K Z D A C) ∧ (pNat I ∧ pNat P)) ∧ (rbe_Clean m ∧ ym_mapped m P K) → rbe_Segment W I m h (pAdd I K) (seq_write m P Z K) h"
			'(anrd @ !! rbe_octetInd x y rbe_fillEq rbe_fillEq rbe_fillEq rbe_fillEq
				(Lsyl seq_nat (Lsyl rbe_octetsSeq (anrd anll))) (Lsyl rbe_fillZero (iand (anld anlr) anrl)) rbe_fillStep))
		(theorem F pub rbe_fillSegment ((W N I S P K Z A C class) (m h set))
			#"((seq_of W N seq_univ ∧ (yq_part W I S ∧ ym_fill P K Z A C S)) ∧ (pNat I ∧ pNat P)) ∧ (rbe_Clean m ∧ ym_mapped m P K) → rbe_Segment W I m h (pAdd I K) (seq_write m P Z K) h"
			'(Lsyl rbe_writeOctets (iand (iand (iand (anld anll) (Lsyl rbe_fillOctets (anrd anll))) anlr) anr)))
	))
