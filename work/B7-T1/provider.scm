# Transpiled once from B7-T1/provider.mm1 at d92a773; this is the source
(define-library (B7-T1 provider)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.4.1 examples examples) F) R2.4.1/examples/examples:))
	(export F)
	(begin
		(define F (unit "B7-T1/provider"))
		(import-unit F R2.4.1/examples/examples:F)
		(def F b7_call ((C O A B R D class) (k set) (dummy e set)) wff
			#"E. e (sys_writeEvent C O A e k /\ sys_writeEvent c1 B R D e)")
		(def F b7_single ((e t set) (dummy z set)) wff #"E. z (zEmpty z /\ zOp e z t)")
		(def F b7_args ((h a n v set)) wff #"sys_tail h a n v")
		(def F b7_entry ((s h a n set) (B class)) wff
			#"(word_below u100000000 a /\ n = u1) /\ sys_request s h a n B")
		(def F b7_witness ((s h a n s2 b r d v k e t set)) wff
			#"(b7_entry s h a n b /\ b7_args h a n v /\ sys_write1 s h a n s2 b r d e) /\ (sys_writeEvent c1 c1 v e k /\ b7_single e t)")
		(def F b7_segment ((s k t s2 set) (dummy a b d e h n r v set)) wff
			#"E. h E. a E. n E. b E. r E. d E. v E. e b7_witness s h a n s2 b r d v k e t")
		(theorem F b7_setSelf ((a set) (bound x set)) #"E. x x = a"
			'(!! put1 x @ bi2i mSetEq))
		(theorem F b7_eventCong ((F B R D class) (e j set))
			#"e =s j -> (sys_writeEvent F B R D e <-> sys_writeEvent F B R D j)"
			(fresh '(!! exeqd f @ !! exeqd b @ !! exeqd r @ !! exeqd d @ aneq2d @ !! exeqd t @ aneq2d opCongP)))
		(theorem F b7_callIntro ((bound e set) (C O A B R D class) (k set))
			#"sys_writeEvent C O A e k -> sys_writeEvent c1 B R D e -> b7_call C O A B R D k"
			'(exp @ !! iex e))
		(theorem F pub b7_callBuild ((c o a set) (B R D N M class) (bound k set))
			#"bytes_seq B N -> pNat R -> paLT R word_mod64 -> bytes_seq D M -> E. k b7_call c o a B R D k"
			(fresh
				'(exp @ exp @ exp @ !! opsUse e
					(!! sys_eventBuild e (La1i word_tag1Set) (Lsyl bytes_materialize an3l)
						(Lsyl sys_natIsSet anllr) (Lsyl bytes_materialize anr)) @ Lmpd
					(!! sys_eventBuild k (La1i b7_setSelf) (La1i b7_setSelf) (La1i b7_setSelf)
						(La1i b7_setSelf)) @ !! eximd k @ exp @ sylc (!! b7_callIntro e) anr anlr)))
		(theorem F b7_fields
			((G wff) (C O A B R D F P H X Y Z class) (e j set) (m #"G -> (C = F /\ O = P /\ A = H /\ e = j)")
				(l #"G -> sys_writeEvent c1 B R D e") (r #"G -> sys_writeEvent c1 X Y Z j"))
			#"G -> ((C = F /\ O = P /\ A = H) /\ (B = X /\ R = Y /\ D = Z))"
			'(iand (anld m) @ Lsyl (iand (iand anllr anlr) anr) @ sylc sys_eventInject l
				(mpbird (Lsyl b7_eventCong (Lsyl (bi1i mSetEq) (anrd m))) r)))
		(theorem F pub b7_callInject ((C O A B R D F P H X Y Z class) (k set))
			#"b7_call C O A B R D k -> b7_call F P H X Y Z k -> ((C = F /\ O = P /\ A = H) /\ (B = X /\ R = Y /\ D = Z))"
			(fresh
				'(exp @ !! opsUse e anl @ !! opsUse j anlr @ b7_fields (sylc sys_eventInject (anwl anrl) anrl)
					(anwl anrr) anrr)))
		(theorem F pub b7_argsInject ((h a n j x m v set))
			#"b7_args h a n v -> b7_args j x m v -> (h =s j /\ a =s x /\ n =s m)"
			'(exp @ sys_tailEqD eqidd anl anr))
		(theorem F pub b7_singleBuild ((e set) (bound t set)) #"E. t b7_single e t"
			(fresh
				'(!! eex z
					(mpi (!! orderedPairExists t) @ !! eximd t @ exp @ !! put q @ exp @ iand
						(mpbird (Lsyl emptyCong anl) anrl) (mpbird (Lsyl opCongB anl) anrr)) emptySet)))
		(theorem F pub b7_segmentIntro ((bound h a n b r d v e set) (s s2 k t set))
			#"b7_witness s h a n s2 b r d v k e t -> b7_segment s k t s2"
			'(Lsyl (!! iex h) @ Lsyl (!! iex a) @ Lsyl (!! iex n) @ Lsyl (!! iex b) @ Lsyl (!! iex r) @ Lsyl
				(!! iex d) @ Lsyl (!! iex v) (!! iex e)))
		(theorem F pub b7_segmentFrame ((s k t s2 set)) #"b7_segment s k t s2 -> s2 =s s"
			(fresh
				'(!! eex h @ !! eex a @ !! eex n @ !! eex b @ !! eex r @ !! eex d @ !! eex v @ !! eex e @ Lsyl
					sys_preservesWorld anlr)))
		(theorem F pub b7_witnessDecode ((s h a n s2 b r d v k t set) (bound e set))
			#"b7_witness s h a n s2 b r d v k e t -> (b7_call c1 c1 v b r d k /\ sys_writeEvent c1 b r d e /\ b7_single e t)"
			'(iand (iand (sylc (!! b7_callIntro e) anrl (Lsyl anr anlr)) (Lsyl anr anlr)) anrr))
		(theorem F pub b7_noShort ((R class)) #"pNat R -> paLT mz R -> ~ paLT R u1"
			'(exp @ mtani (ordIrrefl pZeroNat) @ mpbid
				(Lsyl ordLtCongR (sylc ordLtOne anll (mpbird (La1i (! ordLtCongR R _ _ hdrOneEq)) anr))) anlr))
		(def F b7_A () class #"Tb1 u20")
		(def F b7_bytesA () class #"bytes_one b7_A")
		(theorem F b7_nat65 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 tu20))
		(theorem F b7_nat5 () #"pNat (Tb1 (Tb0 (Tb1 mz)))"
			'(gd1 tu2))
		(theorem F b7_nat11 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			'(gd1 b7_nat5))
		(theorem F b7_nat23 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			'(gd1 b7_nat11))
		(theorem F b7_nat47 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd1 b7_nat23))
		(theorem F b7_nat95 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd1 b7_nat47))
		(theorem F b7_nat190 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gd0 b7_nat95))
		(theorem F b7_nat33 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd1 tu10))
		(theorem F b7_nat511 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))"
			'(gd1 tuff))
		(theorem F b7_nat1023 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))"
			'(gd1 b7_nat511))
		(theorem F b7_nat2047 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))"
			'(gd1 b7_nat1023))
		(theorem F b7_nat4095 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))"
			'(gd1 b7_nat2047))
		(theorem F b7_nat8191 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))"
			'(gd1 b7_nat4095))
		(theorem F b7_nat16383 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))"
			'(gd1 b7_nat8191))
		(theorem F b7_nat32767 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))"
			'(gd1 b7_nat16383))
		(theorem F b7_nat65535 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))"
			'(gd1 b7_nat32767))
		(theorem F b7_nat131071 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))"
			'(gd1 b7_nat65535))
		(theorem F b7_nat262143 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))"
			'(gd1 b7_nat131071))
		(theorem F b7_nat524287 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))"
			'(gd1 b7_nat262143))
		(theorem F b7_nat1048575 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))"
			'(gd1 b7_nat524287))
		(theorem F b7_nat2097151 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))"
			'(gd1 b7_nat1048575))
		(theorem F b7_nat4194303 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))"
			'(gd1 b7_nat2097151))
		(theorem F b7_nat8388607 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))"
			'(gd1 b7_nat4194303))
		(theorem F b7_nat16777215 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))"
			'(gd1 b7_nat8388607))
		(theorem F b7_nat33554431 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))"
			'(gd1 b7_nat16777215))
		(theorem F b7_nat67108863 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))"
			'(gd1 b7_nat33554431))
		(theorem F b7_nat134217727 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))"
			'(gd1 b7_nat67108863))
		(theorem F b7_nat268435455 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))"
			'(gd1 b7_nat134217727))
		(theorem F b7_nat536870911 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))"
			'(gd1 b7_nat268435455))
		(theorem F b7_nat1073741823 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))"
			'(gd1 b7_nat536870911))
		(theorem F b7_nat2147483647 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))"
			'(gd1 b7_nat1073741823))
		(theorem F b7_nat4294967295 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))"
			'(gd1 b7_nat2147483647))
		(theorem F pub b7_bytesASeq () #"bytes_seq b7_bytesA u1"
			'(lit_seqLen (Teqcom Tb10)
				(bytes_oneSeqC b7_nat65
					(gLt b7_nat190
						(Teqtr (Taddeq1 (Teqtr (Tsucb1 tu20) (Tb0eq (Tsucb0 tu10))))
							(Teqtr (Taddb00 b7_nat33 b7_nat95)
								(Tb0eq (Teqtr (Taddb11 tu10 b7_nat47) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 tu8 b7_nat23) (Tb1eq (Teqtr (Taddb01 tu4 b7_nat11) (Tb1eq (Teqtr (Taddb01 tu2 b7_nat5) (Tb1eq (Teqtr (Taddb01 tu1 tu2) (Tb1eq (Teqtr (Taddb10 pZeroNat tu1) (Tb1eq (Tadd01 tu1)))))))))))) (Teqtr (Tsucb1 tu1f) (Tb0eq (Teqtr (Tsucb1 tuf) (Tb0eq (Teqtr (Tsucb1 tu7) (Tb0eq (Teqtr (Tsucb1 tu3) (Tb0eq (Teqtr (Tsucb1 tu1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))
		(theorem F b7_zero32 () #"paLT mz u100000000"
			'(gLt b7_nat4294967295
				(Teqtr (Taddeq1 (Teqcom Tb10))
					(Teqtr (Taddb11 pZeroNat b7_nat2147483647)
						(Tb0eq
							(Teqtr (Tsuceq (Tadd01 b7_nat2147483647))
								(Teqtr (Tsucb1 b7_nat1073741823) (Tb0eq (Teqtr (Tsucb1 b7_nat536870911) (Tb0eq (Teqtr (Tsucb1 b7_nat268435455) (Tb0eq (Teqtr (Tsucb1 b7_nat134217727) (Tb0eq (Teqtr (Tsucb1 b7_nat67108863) (Tb0eq (Teqtr (Tsucb1 b7_nat33554431) (Tb0eq (Teqtr (Tsucb1 b7_nat16777215) (Tb0eq (Teqtr (Tsucb1 b7_nat8388607) (Tb0eq (Teqtr (Tsucb1 b7_nat4194303) (Tb0eq (Teqtr (Tsucb1 b7_nat2097151) (Tb0eq (Teqtr (Tsucb1 b7_nat1048575) (Tb0eq (Teqtr (Tsucb1 b7_nat524287) (Tb0eq (Teqtr (Tsucb1 b7_nat262143) (Tb0eq (Teqtr (Tsucb1 b7_nat131071) (Tb0eq (Teqtr (Tsucb1 b7_nat65535) (Tb0eq (Teqtr (Tsucb1 b7_nat32767) (Tb0eq (Teqtr (Tsucb1 b7_nat16383) (Tb0eq (Teqtr (Tsucb1 b7_nat8191) (Tb0eq (Teqtr (Tsucb1 b7_nat4095) (Tb0eq (Teqtr (Tsucb1 b7_nat2047) (Tb0eq (Teqtr (Tsucb1 b7_nat1023) (Tb0eq (Teqtr (Tsucb1 b7_nat511) (Tb0eq (Teqtr (Tsucb1 tuff) (Tb0eq (Teqtr (Tsucb1 tu7f) (Tb0eq (Teqtr (Tsucb1 tu3f) (Tb0eq (Teqtr (Tsucb1 tu1f) (Tb0eq (Teqtr (Tsucb1 tuf) (Tb0eq (Teqtr (Tsucb1 tu7) (Tb0eq (Teqtr (Tsucb1 tu3) (Tb0eq (Teqtr (Tsucb1 tu1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		(theorem F pub b7_fullReply () #"sys_response b7_bytesA u1 u1 b7_bytesA"
			'(sys_fullExact b7_bytesASeq sys_fits1))
		(theorem F pub b7_zeroReply () #"sys_response b7_bytesA u1 mz bytes_empty"
			'(sys_zeroExact b7_bytesASeq sys_fits1))
		(theorem F pub b7_errnoReply ((R class)) #"sys_errno R -> sys_response b7_bytesA u1 R bytes_empty"
			'(sys_error b7_bytesASeq sys_fits1))
		(theorem F pub b7_eintrReply () #"sys_response b7_bytesA u1 sys_eintr bytes_empty"
			'(b7_errnoReply sys_errnoEintr))
		(theorem F pub b7_shortTwo ()
			#"paLT mz u1 /\ paLT u1 u2 /\ sys_response lit_hdr u2 u1 (bytes_slice lit_hdr mz u1)"
			'(iani (iani hdrLt01 hdrLt12) (sys_short lit_hdr_seq sys_fits2 tu1 hdrLt12)))
		(theorem F b7_envelope ((v e set) (bound k set)) #"E. k sys_writeEvent c1 c1 v e k"
			(fresh
				'(ax_mp pZeroNat @ !! sys_eventBuild k (La1i word_tag1Set) (La1i word_tag1Set)
					(La1i b7_setSelf) (La1i b7_setSelf))))
		(theorem F b7_finish ((bound h a n b r d v e k t set) (s set))
			#"(b7_entry s h a n b /\ b7_args h a n v /\ sys_write1 s h a n s b r d e) -> E. k E. t (b7_segment s k t s /\ sys_writeEvent c1 b r d e /\ b7_single e t)"
			'(mpi (!! b7_envelope k) @ !! eximd k @ exp @ mpi (!! b7_singleBuild t) @ !! eximd t @ exp @ iand
				(iand (Lsyl (!! b7_segmentIntro h a n b r d v e) (iand anll (iand anlr anr)))
					(Lsyl anr (Lsyl anr anll))) anr))
		(theorem F pub b7_returning ((bound h a n b r d k e t set) (s set))
			#"b7_entry s h a n b -> sys_response b n r d -> E. k E. e E. t (b7_segment s k t s /\ sys_writeEvent c1 b r d e /\ b7_single e t)"
			(fresh
				'(exp @ !! opsUse v (La1i (!! sys_tailExists v)) @ Lsyl (!! excom e k) @ Lmpd
					(sylc (!! sys_returning e) (Lsyl anr anll) anlr) @ !! eximd e @ exp @ Lsyl
					(!! b7_finish h a n b r d v e k t) (iand (iand (Lsyl anll anl) anlr) anr))))
		(theorem F b7_relabel
			((G wff) (B X R Y D Z class) (e set) (b #"G -> B = X") (r #"G -> R = Y") (d #"G -> D = Z")
				(h #"G -> sys_writeEvent c1 B R D e"))
			#"G -> sys_writeEvent c1 X Y Z e"
			(fresh
				'(!! sys_useEvent f m n p h @ Lsyl (!! sys_pack f m n p) @ iand
					(iand
						(iand (iand (Lsyl an3l anrl) (mEqTrd (Lsyl anllr anrl) (anwl b)))
							(mEqTrd (Lsyl anlr anrl) (anwl r))) (mEqTrd (Lsyl anr anrl) (anwl d))) anrr)))
		(def F b7_run ((B R D class) (dummy e k s t set)) wff
			#"E. s E. k E. e E. t (b7_segment s k t s /\ sys_writeEvent c1 B R D e /\ b7_single e t)")
		(theorem F b7_labelRun
			((bound h a n b r d s set) (B R D class) (G (wff h a n b r d s)) (en #"G -> b7_entry s h a n b")
				(rp #"G -> sys_response b n r d") (bb #"G -> b = B") (rr #"G -> r = R") (dd #"G -> d = D"))
			#"G -> b7_run B R D"
			(fresh
				'(Lsyl (!! iex s) @ Lmpd (sylc (!! b7_returning h a n b r d k e t) en rp) @ !! eximd k @ !!
					eximd e @ !! eximd t @ exp @ iand
					(iand (Lsyl anll anr) (b7_relabel (anwl bb) (anwl rr) (anwl dd) (Lsyl anlr anr))) anrr)))
		(theorem F b7_oneFits ((n set)) #"n = u1 -> sys_fits n"
			'(mpbiri sys_fits1 @ aneqd bNatCong word_ltCongL))
		(theorem F b7_sliceCong ((G wff) (B X R Y class) (b #"G -> B = X") (r #"G -> R = Y"))
			#"G -> bytes_slice B mz R = bytes_slice X mz Y"
			(fresh
				'(!! iald p @ bitrd (La1i (!! relationBit i v)) @ bitrd
					(!! exeqd i @ !! exeqd v @ aneq2d @ aneqd (aneq2d (Lsyl ordLtCongR r))
						(!! exeqd j @ aneq2d (Lsyl sys_edgeCong b))) (La1i (bicom (!! relationBit i v))))))
		(theorem F b7_countCong ((G wff) (N M R Y class) (n #"G -> N = M") (r #"G -> R = Y"))
			#"G -> (sys_count N R <-> sys_count M Y)"
			'(aneqd (aneqd (Lsyl bNatCong r) (Lsyl word_ltCongL r))
				(oreqd (Teqeqd r n) (bitrd (Lsyl word_ltCongL r) (Lsyl ordLtCongR n)))))
		(theorem F b7_errnoCong ((R Y class)) #"R = Y -> (sys_errno R <-> sys_errno Y)"
			'(aneqd (aneqd bNatCong word_ltCongL) @ oreqd
				(oreqd (oreqd (oreqd (Lsyl Teqeq1 Taddeq1) (Lsyl Teqeq1 Taddeq1)) (Lsyl Teqeq1 Taddeq1))
					(Lsyl Teqeq1 Taddeq1)) (Lsyl Teqeq1 Taddeq1)))
		(theorem F b7_responseCong
			((G wff) (B X N M R Y D Z class) (b #"G -> B = X") (n #"G -> N = M") (r #"G -> R = Y")
				(d #"G -> D = Z"))
			#"G -> (sys_response B N R D <-> sys_response X M Y Z)"
			'(aneqd
				(aneqd (bitrd (Lsyl sys_seqCong b) (Lsyl sys_seqLen n))
					(aneqd (Lsyl bNatCong n) (Lsyl word_ltCongL n)))
				(oreqd (aneqd (b7_countCong n r) (Teqeqd d (b7_sliceCong b r)))
					(aneqd (Lsyl b7_errnoCong r) (Lsyl Teqeq1 d)))))
		(theorem F b7_atOrigin
			((bound h a n b r d s set) (G (wff h a n b r d s)) (R D class) (a0 #"G -> a = mz")
				(n1 #"G -> n = u1") (bb #"G -> b = b7_bytesA") (rr #"G -> r = R") (dd #"G -> d = D")
				(rq #"G -> sys_request s h a n b") (rp #"G -> sys_response b7_bytesA u1 R D"))
			#"G -> b7_run b7_bytesA R D"
			'(!! b7_labelRun h a n b r d s
				(iand (iand (lit_belowRep (La1i pZeroNat) (La1i b7_zero32) a0) n1) rq)
				(mpbird (b7_responseCong bb n1 rr dd) rp) bb rr dd))
		(theorem F b7_fixtureAt
			((bound a n b set) (G (wff a n b)) (R D class) (a0 #"G -> a = mz") (n1 #"G -> n = u1")
				(bb #"G -> b = b7_bytesA") (rp #"G -> sys_response b7_bytesA u1 R D"))
			#"G -> b7_run b7_bytesA R D"
			(fresh
				'(!! opsUse h (La1i (! sys_natIsSet (mz) pZeroNat)) @ !! opsUse r
					(anwl (Lsyl sys_natIsSet (Lsyl sys_resultNat rp))) @ !! opsUse d
					(anwll (Lsyl sys_deliverySet rp)) @ !! opsUse s
					(Lmpd
						(mpbird (Lsyl sys_seqCong (anw3l bb))
							(mpbird (Lsyl sys_seqLen (anw3l n1)) (La1i b7_bytesASeq)))
						(sylc (!! sys_originWorld s) (anw3l a0)
							(lit_belowRep (La1i tu1) (La1i (sys_fitsWord sys_fits1)) (anw3l n1)))) @ !!
					b7_atOrigin h a n b r d s (anwl (anw3l a0)) (anwl (anw3l n1)) (anwl (anw3l bb)) anllr anlr
					anr (anwl (anw3l rp)))))
		(theorem F pub b7_fixture ((R D class)) #"sys_response b7_bytesA u1 R D -> b7_run b7_bytesA R D"
			(fresh
				'(!! opsUse a (La1i (! sys_natIsSet (mz) pZeroNat)) @ !! opsUse n (La1i (sys_natIsSet tu1)) @
					!! opsUse b (La1i (bytes_materialize b7_bytesASeq)) @ !! b7_fixtureAt a n b anllr anlr anr
					an3l)))
		(theorem F pub b7_fullA ((bound s k e t set))
			#"E. s E. k E. e E. t (b7_segment s k t s /\ sys_writeEvent c1 b7_bytesA u1 b7_bytesA e /\ b7_single e t)"
			'(b7_fixture b7_fullReply))
		(theorem F pub b7_zeroA () #"b7_run b7_bytesA mz bytes_empty"
			'(b7_fixture b7_zeroReply))
		(theorem F pub b7_eintrA () #"b7_run b7_bytesA sys_eintr bytes_empty"
			'(b7_fixture b7_eintrReply))
		(def F b7_completed ((s h a n set) (B R D class) (k e t set) (dummy v set)) wff
			#"((E. v (b7_args h a n v /\ sys_writeEvent c1 c1 v e k)) /\ sys_writeEvent c1 B R D e) /\ (b7_single e t /\ b7_segment s k t s)")
		(theorem F b7_completeWith
			((bound h a n b r d v e k t set) (s set) (B R D class) (G (wff h a n b r d v e))
				(en #"G -> b7_entry s h a n b") (args #"G -> b7_args h a n v")
				(wr #"G -> sys_write1 s h a n s b r d e") (bb #"G -> b = B") (rr #"G -> r = R")
				(dd #"G -> d = D"))
			#"G -> E. k E. t b7_completed s h a n B R D k e t"
			'(mpi (!! b7_envelope k) @ !! eximd k @ exp @ mpi (!! b7_singleBuild t) @ !! eximd t @ exp @ iand
				(iand (Lsyl (!! iex v) (iand (anwll args) anlr))
					(b7_relabel (anwll bb) (anwll rr) (anwll dd) (Lsyl anr (anwll wr))))
				(iand anr
					(Lsyl (!! b7_segmentIntro h a n b r d v e)
						(iand (iand (iand (anwll en) (anwll args)) (anwll wr)) (iand anlr anr))))))
		(theorem F b7_completeSets
			((bound h a n b r d v k e t set) (s set) (B R D class) (G (wff h a n b r d v))
				(en #"G -> b7_entry s h a n b") (args #"G -> b7_args h a n v")
				(rp #"G -> sys_response b n r d") (bb #"G -> b = B") (rr #"G -> r = R") (dd #"G -> d = D"))
			#"G -> E. e E. k E. t b7_completed s h a n B R D k e t"
			'(Lmpd (sylc (!! sys_returning e) (anrd en) rp) @ !! eximd e @ exp @ !! b7_completeWith h a n b r
				d v e k t (anwl en) (anwl args) anr (anwl bb) (anwl rr) (anwl dd)))
		(theorem F b7_useReps
			((bound h a n b r d v k e t set) (s set) (B R D class) (G (wff h a n b r d v))
				(en #"G -> b7_entry s h a n B") (args #"G -> b7_args h a n v")
				(rp #"G -> sys_response B n R D") (bb #"G -> b = B") (rr #"G -> r = R") (dd #"G -> d = D"))
			#"G -> E. e E. k E. t b7_completed s h a n B R D k e t"
			'(!! b7_completeSets h a n b r d v k e t (iand (anld en) (mpbird (Lsyl sys_reqCong bb) (anrd en)))
				args (mpbird (b7_responseCong bb (La1i mEqId) rr dd) rp) bb rr dd))
		(theorem F pub b7_allReplies ((bound h a n e k t set) (s set) (B R D class))
			#"b7_entry s h a n B -> sys_response B n R D -> E. e E. k E. t b7_completed s h a n B R D k e t"
			(fresh
				'(exp @ !! opsUse v (La1i (!! sys_tailExists v)) @ !! opsUse b
					(Lsyl bytes_materialize (Lsyl sys_requestSeq (Lsyl anr anll))) @ !! opsUse r
					(Lsyl sys_natIsSet (Lsyl sys_resultNat (Lsyl anlr anl))) @ !! opsUse d
					(Lsyl sys_deliverySet (Lsyl anlr anll)) @ !! b7_useReps h a n b r d v k e t (anw3l anll)
					(anw3l anr) (anw3l anlr) anllr anlr anr)))
		(theorem F pub b7_completedCall ((s h a n k t set) (bound e v set) (B R D class))
			#"b7_completed s h a n B R D k e t -> E. v (b7_args h a n v /\ b7_call c1 c1 v B R D k)"
			(fresh '(Lmpd anll @ !! eximd v @ exp @ iand anrl (sylc (!! b7_callIntro e) anrr (Lsyl anlr anl)))))
		(theorem F b7_matchFields
			((bound e set) (G (wff e)) (C O A X Y Z class) (s h a n s2 b r d v k t set)
				(w #"G -> b7_witness s h a n s2 b r d v k e t") (c #"G -> b7_call C O A X Y Z k"))
			#"G -> (sys_writeEvent c1 X Y Z e /\ b7_single e t)"
			'(Lmpd (anrd (sylc b7_callInject (Lsyl anll (Lsyl (!! b7_witnessDecode e) w)) c)) @ exp @ iand
				(b7_relabel (Lsyl anll anr) (Lsyl anlr anr) anrr (Lsyl anr (Lsyl anlr (anwl w))))
				(Lsyl anrr (anwl w))))
		(theorem F pub b7_exact ((s k t s2 set) (C O A B R D class) (bound e set))
			#"b7_segment s k t s2 -> b7_call C O A B R D k -> E. e (sys_writeEvent c1 B R D e /\ b7_single e t)"
			(fresh
				'(!! eex h @ !! eex a @ !! eex n @ !! eex b @ !! eex r @ !! eex d @ !! eex v @ Lcom12 @ !!
					eximd e @ exp @ !! b7_matchFields e anr anl)))))
