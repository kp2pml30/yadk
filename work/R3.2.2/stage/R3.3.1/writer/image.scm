# Transpiled once from R3.2.2/stage/R3.3.1/writer/image.mm1 at eb542aff0297; this is the source
(define-library (R3.2.2 stage R3.3.1 writer image)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R3.2.2 stage R3.3.1 writer code) F) R3.2.2/stage/R3.3.1/writer/code:))
	(export F)
	(begin
		(define F (unit "R3.2.2/stage/R3.3.1/writer/image"))
		(import-unit F R3.2.2/stage/R3.3.1/writer/code:F)
		# Constant header octets 0..95 and 112..119 (see header.py); p_filesz and p_memsz are wr_le64 S
		(def F wr_ehdr () class
			#"(bytes_cat (bytes_cat (bytes_cat (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one (Tb0 (Tb1 mz))) (Tb1 mz) (bytes_one (Tb1 mz))))) (Tb0 (Tb1 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one (Tb1 mz)) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one (Tb0 (Tb1 mz))) (Tb1 mz) (bytes_one mz)))) (Tb0 (Tb1 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one (Tb1 mz)))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))) (bytes_cat (bytes_cat (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))) (Tb0 (Tb1 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))) (Tb0 (Tb1 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))) (bytes_cat (bytes_cat (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one mz)))) (Tb0 (Tb1 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one (Tb1 mz)))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one (Tb1 mz)) (Tb1 mz) (bytes_one mz)))) (Tb0 (Tb1 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one (Tb1 (Tb0 (Tb1 mz)))))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))))) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))) (bytes_cat (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))) (Tb0 (Tb1 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_one mz))))) (Tb0 (Tb0 (Tb1 (Tb1 mz)))) (bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)))) (Tb0 (Tb1 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb1 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))))))")
		(def F wr_align () class
			#"(bytes_cat (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))) (Tb0 (Tb0 (Tb1 mz))) (bytes_cat (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz)) (Tb0 (Tb1 mz)) (bytes_cat (bytes_one mz) (Tb1 mz) (bytes_one mz))))")
		(def F wr_header ((S class)) class
			#"bytes_cat (bytes_cat wr_ehdr (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) (wr_le64 S)) (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) (bytes_cat (wr_le64 S) u8 wr_align)")
		(def F wr_size ((T N D class)) class #"pAdd x_elf78 (pAdd (wr_off T N) (x_len D))")
		(def F wr_image ((T V F N D class)) class
			#"bytes_cat (wr_header (wr_size T N D)) x_elf78 (bytes_cat (wr_code T V F N N) (wr_off T N) D)")
		# Supported input: a valid nonempty list, data, and a file of at most 2^31 octets
		(def F wr_ok ((T V F N D class)) wff
			#"(wr_list T V F N /\ ~ N = mz) /\ (x_seq D /\ paLT (wr_size T N D) (ms u80000000))")
		(theorem F wrImg_rd
			((G wff) (M N I J V class) (s #"G -> bytes_seq M N") (iN #"pNat I") (vN #"pNat V")
				(h #"lit_hit M I V") (j #"J = I"))
			#"G -> x_at M J = V"
			'(mEqTrd (La1i (x_atCong j)) @ !! opsUseNat i (La1i iN) @ !! opsUseNat b (La1i vN) @ mEqTrd
				(Lsyl x_atCong (opsSym (anwl anrr))) @ mEqTrd
				(Lmpd (sylc (!! lit_get i b h) (anwl anrr) anrr) (Lsyl x_atRead (anwll s))) anrr))
		(theorem F wrImg_pl ((A B C D E class) (h #"A = B") (j #"C = D") (k #"pAdd B D = E")) #"pAdd A C = E"
			'(Teqtr (pAddEq h j) k))
		(theorem F wrImg_tm ((A B C D E class) (h #"A = B") (j #"C = D") (k #"pMul B D = E")) #"pMul A C = E"
			'(Teqtr (pMulEq h j) k))
		(theorem F wrImg_lt ((A B C D class) (h #"A = B") (j #"C = D") (k #"paLT B D")) #"paLT A C"
			'(bi2i (word_ltCongL h) (bi2i (ordLtCongR j) k)))
		(theorem F wrImg_plD
			((G wff) (A B C D E class) (h #"G -> A = B") (j #"G -> C = D") (k #"pAdd B D = E"))
			#"G -> pAdd A C = E"
			'(mEqTrd (Taddeqd h j) (La1i k)))
		(theorem F wrImg_tmD
			((G wff) (A B C D E class) (h #"G -> A = B") (j #"G -> C = D") (k #"pMul B D = E"))
			#"G -> pMul A C = E"
			'(mEqTrd (sylc pMulEq h j) (La1i k)))
		(theorem F wrImg_eqD ((G wff) (A B C class) (h #"G -> A = B") (j #"G -> C = B")) #"G -> A = C"
			'(mEqTrd h (opsSym j)))
		(theorem F wrImg_quadD
			((G wff) (M I A B C D E F H K class) (a #"G -> x_at M I = A") (b #"G -> x_at M (ms I) = B")
				(c #"G -> x_at M (pAdd I u2) = C") (d #"G -> x_at M (ms (pAdd I u2)) = D")
				(e #"G -> x_at M (pAdd I u4) = E") (f #"G -> x_at M (ms (pAdd I u4)) = F")
				(g #"G -> x_at M (pAdd (pAdd I u4) u2) = H") (h #"G -> x_at M (ms (pAdd (pAdd I u4) u2)) = K"))
			#"G -> x_elfQuad M I = pAdd (pAdd (pAdd A (pMul u100 B)) (pMul u10000 (pAdd C (pMul u100 D)))) (pMul u100000000 (pAdd (pAdd E (pMul u100 F)) (pMul u10000 (pAdd H (pMul u100 K)))))"
			'(Taddeqd (Taddeqd (Taddeqd a (Tmuleq2d b)) (Tmuleq2d (Taddeqd c (Tmuleq2d d))))
				(Tmuleq2d (Taddeqd (Taddeqd e (Tmuleq2d f)) (Tmuleq2d (Taddeqd g (Tmuleq2d h)))))))
		(theorem F wrImg_offCong ((T A B class)) #"A = B -> wr_off T A = wr_off T B"
			'(!! mAbsCond aux1 @ !! exeqd aux2 @ !! exeqd aux3 @ !! exeqd aux4 @ !! exeqd aux5 @ !! exeqd aux6 @ aneq1d @ aneq2d @ aneq1d Teqeq2))
		# generated by gen_image.py: begin
		(theorem F wrImg_nat1 () #"pNat (Tb1 mz)"
			'(gd1 pZeroNat))
		(theorem F wrImg_nat3 () #"pNat (Tb1 (Tb1 mz))"
			'(gd1 wrImg_nat1))
		(theorem F wrImg_nat6 () #"pNat (Tb0 (Tb1 (Tb1 mz)))"
			'(gd0 wrImg_nat3))
		(theorem F wrImg_nat12 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(gd0 wrImg_nat6))
		(theorem F wrImg_nat24 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd0 wrImg_nat12))
		(theorem F wrImg_nat7 () #"pNat (Tb1 (Tb1 (Tb1 mz)))"
			'(gd1 wrImg_nat3))
		(theorem F wrImg_nat15 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			'(gd1 wrImg_nat7))
		(theorem F wrImg_nat31 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd1 wrImg_nat15))
		(theorem F wrImg_nat63 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd1 wrImg_nat31))
		(theorem F wrImg_nat127 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd1 wrImg_nat63))
		(theorem F wrImg_nat2 () #"pNat (Tb0 (Tb1 mz))"
			'(gd0 wrImg_nat1))
		(theorem F wrImg_nat4 () #"pNat (Tb0 (Tb0 (Tb1 mz)))"
			'(gd0 wrImg_nat2))
		(theorem F wrImg_nat8 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			'(gd0 wrImg_nat4))
		(theorem F wrImg_nat16 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd0 wrImg_nat8))
		(theorem F wrImg_nat32 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 wrImg_nat16))
		(theorem F wrImg_nat64 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat32))
		(theorem F wrImg_nat128 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd0 wrImg_nat64))
		(theorem F wrImg_nat17 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd1 wrImg_nat8))
		(theorem F wrImg_nat34 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 wrImg_nat17))
		(theorem F wrImg_nat69 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat34))
		(theorem F wrImg_nat5 () #"pNat (Tb1 (Tb0 (Tb1 mz)))"
			'(gd1 wrImg_nat2))
		(theorem F wrImg_nat11 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			'(gd1 wrImg_nat5))
		(theorem F wrImg_nat23 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			'(gd1 wrImg_nat11))
		(theorem F wrImg_nat46 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd0 wrImg_nat23))
		(theorem F wrImg_nat93 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat46))
		(theorem F wrImg_nat186 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gd0 wrImg_nat93))
		(theorem F wrImg_nat35 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd1 wrImg_nat17))
		(theorem F wrImg_nat9 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			'(gd1 wrImg_nat4))
		(theorem F wrImg_nat19 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd1 wrImg_nat9))
		(theorem F wrImg_nat38 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 wrImg_nat19))
		(theorem F wrImg_nat76 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat38))
		(theorem F wrImg_nat22 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			'(gd0 wrImg_nat11))
		(theorem F wrImg_nat44 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd0 wrImg_nat22))
		(theorem F wrImg_nat89 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat44))
		(theorem F wrImg_nat179 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gd1 wrImg_nat89))
		(theorem F wrImg_nat70 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat35))
		(theorem F wrImg_nat92 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat46))
		(theorem F wrImg_nat185 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gd1 wrImg_nat92))
		(theorem F wrImg_nat126 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd0 wrImg_nat63))
		(theorem F wrImg_nat253 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))"
			'(gd1 wrImg_nat126))
		(theorem F wrImg_nat254 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))"
			'(gd0 wrImg_nat127))
		(theorem F wrImg_nat255 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))"
			'(gd1 wrImg_nat127))
		(theorem F wrImg_nat62 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd0 wrImg_nat31))
		(theorem F wrImg_nat48 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 wrImg_nat24))
		(theorem F wrImg_nat96 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 wrImg_nat48))
		(theorem F wrImg_nat193 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))))"
			'(gd1 wrImg_nat96))
		(theorem F wrImg_nat30 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd0 wrImg_nat15))
		(theorem F wrImg_nat60 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd0 wrImg_nat30))
		(theorem F wrImg_nat120 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd0 wrImg_nat60))
		(theorem F wrImg_nat33 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd1 wrImg_nat16))
		(theorem F wrImg_nat67 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat33))
		(theorem F wrImg_nat135 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))"
			'(gd1 wrImg_nat67))
		(theorem F wrImg_nat47 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd1 wrImg_nat23))
		(theorem F wrImg_nat95 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat47))
		(theorem F wrImg_nat191 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))))"
			'(gd1 wrImg_nat95))
		(theorem F wrImg_nat14 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			'(gd0 wrImg_nat7))
		(theorem F wrImg_nat28 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd0 wrImg_nat14))
		(theorem F wrImg_nat56 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd0 wrImg_nat28))
		(theorem F wrImg_nat49 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd1 wrImg_nat24))
		(theorem F wrImg_nat99 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 wrImg_nat49))
		(theorem F wrImg_nat199 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))))"
			'(gd1 wrImg_nat99))
		(theorem F wrImg_nat125 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd1 wrImg_nat62))
		(theorem F wrImg_nat250 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))"
			'(gd0 wrImg_nat125))
		(theorem F wrImg_ehdrSeq () #"bytes_seq wr_ehdr (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(lit_seqLen
				(Teqtr (Taddb00 wrImg_nat24 wrImg_nat24)
					(Tb0eq
						(Teqtr (Taddb00 wrImg_nat12 wrImg_nat12)
							(Tb0eq
								(Teqtr (Taddb00 wrImg_nat6 wrImg_nat6) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat3) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1))))))))))))
				(bytes_catSeq
					(lit_seqLen
						(Teqtr (Taddb00 wrImg_nat12 wrImg_nat12)
							(Tb0eq
								(Teqtr (Taddb00 wrImg_nat6 wrImg_nat6) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat3) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1))))))))))
						(bytes_catSeq
							(lit_seqLen
								(Teqtr (Taddb00 wrImg_nat6 wrImg_nat6) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat3) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1))))))))
								(bytes_catSeq (lit_seqLen (Teqtr (Taddb00 wrImg_nat3 wrImg_nat3) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat127 (gLt wrImg_nat128 (Teqtr (Taddeq1 (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))) (Teqtr (Taddb00 wrImg_nat64 wrImg_nat64) (Tb0eq (Teqtr (Taddb00 wrImg_nat32 wrImg_nat32) (Tb0eq (Teqtr (Taddb00 wrImg_nat16 wrImg_nat16) (Tb0eq (Teqtr (Taddb00 wrImg_nat8 wrImg_nat8) (Tb0eq (Teqtr (Taddb00 wrImg_nat4 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat2 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat69 (gLt wrImg_nat186 (Teqtr (Taddeq1 (Teqtr (Tsucb1 wrImg_nat34) (Tb0eq (Tsucb0 wrImg_nat17)))) (Teqtr (Taddb00 wrImg_nat35 wrImg_nat93) (Tb0eq (Teqtr (Taddb11 wrImg_nat17 wrImg_nat46) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 wrImg_nat8 wrImg_nat23) (Tb1eq (Teqtr (Taddb01 wrImg_nat4 wrImg_nat11) (Tb1eq (Teqtr (Taddb01 wrImg_nat2 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1)))))))))))) (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat76 (gLt wrImg_nat179 (Teqtr (Taddeq1 (Tsucb0 wrImg_nat38)) (Teqtr (Taddb11 wrImg_nat38 wrImg_nat89) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 wrImg_nat19 wrImg_nat44) (Tb1eq (Teqtr (Taddb10 wrImg_nat9 wrImg_nat22) (Tb1eq (Teqtr (Taddb10 wrImg_nat4 wrImg_nat11) (Tb1eq (Teqtr (Taddb01 wrImg_nat2 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1)))))))))))))) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat70 (gLt wrImg_nat185 (Teqtr (Taddeq1 (Tsucb0 wrImg_nat35)) (Teqtr (Taddb11 wrImg_nat35 wrImg_nat92) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 wrImg_nat17 wrImg_nat46) (Tb1eq (Teqtr (Taddb10 wrImg_nat8 wrImg_nat23) (Tb1eq (Teqtr (Taddb01 wrImg_nat4 wrImg_nat11) (Tb1eq (Teqtr (Taddb01 wrImg_nat2 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1)))))))))))))) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat2 (gLt wrImg_nat253 (Teqtr (Taddeq1 (Tsucb0 wrImg_nat1)) (Teqtr (Taddb11 wrImg_nat1 wrImg_nat126) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 pZeroNat wrImg_nat63) (Tb1eq (Tadd01 wrImg_nat63)))) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat1 (gLt wrImg_nat254 (Teqtr (Taddeq1 (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))) (Teqtr (Taddb00 wrImg_nat1 wrImg_nat127) (Tb0eq (Teqtr (Taddb11 pZeroNat wrImg_nat63) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat63)) (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat1 (gLt wrImg_nat254 (Teqtr (Taddeq1 (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))) (Teqtr (Taddb00 wrImg_nat1 wrImg_nat127) (Tb0eq (Teqtr (Taddb11 pZeroNat wrImg_nat63) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat63)) (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb00 wrImg_nat3 wrImg_nat3) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat2 (gLt wrImg_nat253 (Teqtr (Taddeq1 (Tsucb0 wrImg_nat1)) (Teqtr (Taddb11 wrImg_nat1 wrImg_nat126) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 pZeroNat wrImg_nat63) (Tb1eq (Tadd01 wrImg_nat63)))) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat62 (gLt wrImg_nat193 (Teqtr (Taddeq1 (Tsucb0 wrImg_nat31)) (Teqtr (Taddb11 wrImg_nat31 wrImg_nat96) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 wrImg_nat15 wrImg_nat48) (Tb1eq (Teqtr (Taddb10 wrImg_nat7 wrImg_nat24) (Tb1eq (Teqtr (Taddb10 wrImg_nat3 wrImg_nat12) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat6) (Tb1eq (Teqtr (Taddb10 pZeroNat wrImg_nat3) (Tb1eq (Tadd01 wrImg_nat3)))))))))))) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat1 (gLt wrImg_nat254 (Teqtr (Taddeq1 (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))) (Teqtr (Taddb00 wrImg_nat1 wrImg_nat127) (Tb0eq (Teqtr (Taddb11 pZeroNat wrImg_nat63) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat63)) (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))))))))
							(lit_seqLen
								(Teqtr (Taddb00 wrImg_nat6 wrImg_nat6) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat3) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1))))))))
								(bytes_catSeq (lit_seqLen (Teqtr (Taddb00 wrImg_nat3 wrImg_nat3) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat120 (gLt wrImg_nat135 (Teqtr (Taddeq1 (Tsucb0 wrImg_nat60)) (Teqtr (Taddb11 wrImg_nat60 wrImg_nat67) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 wrImg_nat30 wrImg_nat33) (Tb1eq (Teqtr (Taddb01 wrImg_nat15 wrImg_nat16) (Tb1eq (Teqtr (Taddb10 wrImg_nat7 wrImg_nat8) (Tb1eq (Teqtr (Taddb10 wrImg_nat3 wrImg_nat4) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1)))))))))))))) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat64 (gLt wrImg_nat191 (Teqtr (Taddeq1 (Tsucb0 wrImg_nat32)) (Teqtr (Taddb11 wrImg_nat32 wrImg_nat95) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 wrImg_nat16 wrImg_nat47) (Tb1eq (Teqtr (Taddb01 wrImg_nat8 wrImg_nat23) (Tb1eq (Teqtr (Taddb01 wrImg_nat4 wrImg_nat11) (Tb1eq (Teqtr (Taddb01 wrImg_nat2 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1)))))))))))))) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat64 (gLt wrImg_nat191 (Teqtr (Taddeq1 (Tsucb0 wrImg_nat32)) (Teqtr (Taddb11 wrImg_nat32 wrImg_nat95) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 wrImg_nat16 wrImg_nat47) (Tb1eq (Teqtr (Taddb01 wrImg_nat8 wrImg_nat23) (Tb1eq (Teqtr (Taddb01 wrImg_nat4 wrImg_nat11) (Tb1eq (Teqtr (Taddb01 wrImg_nat2 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1)))))))))))))) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb00 wrImg_nat3 wrImg_nat3) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))))))))))
					(lit_seqLen
						(Teqtr (Taddb00 wrImg_nat12 wrImg_nat12)
							(Tb0eq
								(Teqtr (Taddb00 wrImg_nat6 wrImg_nat6) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat3) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1))))))))))
						(bytes_catSeq
							(lit_seqLen
								(Teqtr (Taddb00 wrImg_nat6 wrImg_nat6) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat3) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1))))))))
								(bytes_catSeq (lit_seqLen (Teqtr (Taddb00 wrImg_nat3 wrImg_nat3) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat64 (gLt wrImg_nat191 (Teqtr (Taddeq1 (Tsucb0 wrImg_nat32)) (Teqtr (Taddb11 wrImg_nat32 wrImg_nat95) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 wrImg_nat16 wrImg_nat47) (Tb1eq (Teqtr (Taddb01 wrImg_nat8 wrImg_nat23) (Tb1eq (Teqtr (Taddb01 wrImg_nat4 wrImg_nat11) (Tb1eq (Teqtr (Taddb01 wrImg_nat2 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1)))))))))))))) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat56 (gLt wrImg_nat199 (Teqtr (Taddeq1 (Tsucb0 wrImg_nat28)) (Teqtr (Taddb11 wrImg_nat28 wrImg_nat99) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 wrImg_nat14 wrImg_nat49) (Tb1eq (Teqtr (Taddb01 wrImg_nat7 wrImg_nat24) (Tb1eq (Teqtr (Taddb10 wrImg_nat3 wrImg_nat12) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat6) (Tb1eq (Teqtr (Taddb10 pZeroNat wrImg_nat3) (Tb1eq (Tadd01 wrImg_nat3)))))))))))) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat1 (gLt wrImg_nat254 (Teqtr (Taddeq1 (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))) (Teqtr (Taddb00 wrImg_nat1 wrImg_nat127) (Tb0eq (Teqtr (Taddb11 pZeroNat wrImg_nat63) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat63)) (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb00 wrImg_nat3 wrImg_nat3) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat1 (gLt wrImg_nat254 (Teqtr (Taddeq1 (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))) (Teqtr (Taddb00 wrImg_nat1 wrImg_nat127) (Tb0eq (Teqtr (Taddb11 pZeroNat wrImg_nat63) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat63)) (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat5 (gLt wrImg_nat250 (Teqtr (Taddeq1 (Teqtr (Tsucb1 wrImg_nat2) (Tb0eq (Tsucb0 wrImg_nat1)))) (Teqtr (Taddb00 wrImg_nat3 wrImg_nat125) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat62) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb10 pZeroNat wrImg_nat31) (Tb1eq (Tadd01 wrImg_nat31)))) (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))))))))
							(lit_seqLen
								(Teqtr (Taddb00 wrImg_nat6 wrImg_nat6) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat3) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1))))))))
								(bytes_catSeq (lit_seqLen (Teqtr (Taddb00 wrImg_nat3 wrImg_nat3) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat64 (gLt wrImg_nat191 (Teqtr (Taddeq1 (Tsucb0 wrImg_nat32)) (Teqtr (Taddb11 wrImg_nat32 wrImg_nat95) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 wrImg_nat16 wrImg_nat47) (Tb1eq (Teqtr (Taddb01 wrImg_nat8 wrImg_nat23) (Tb1eq (Teqtr (Taddb01 wrImg_nat4 wrImg_nat11) (Tb1eq (Teqtr (Taddb01 wrImg_nat2 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1)))))))))))))) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb00 wrImg_nat3 wrImg_nat3) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 wrImg_nat1 wrImg_nat1) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 wrImg_nat1)))) (bytes_catSeq (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat64 (gLt wrImg_nat191 (Teqtr (Taddeq1 (Tsucb0 wrImg_nat32)) (Teqtr (Taddb11 wrImg_nat32 wrImg_nat95) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 wrImg_nat16 wrImg_nat47) (Tb1eq (Teqtr (Taddb01 wrImg_nat8 wrImg_nat23) (Tb1eq (Teqtr (Taddb01 wrImg_nat4 wrImg_nat11) (Tb1eq (Teqtr (Taddb01 wrImg_nat2 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1)))))))))))))) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb10 pZeroNat wrImg_nat1) (Tb1eq (Tadd01 wrImg_nat1))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))))))))))
		(theorem F wrImg_nat29 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			'(gd1 wrImg_nat14))
		(theorem F wrImg_nat59 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd1 wrImg_nat29))
		(theorem F wrImg_nat119 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd1 wrImg_nat59))
		(theorem F wrImg_nat239 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))))"
			'(gd1 wrImg_nat119))
		(theorem F wrImg_alignSeq () #"bytes_seq wr_align u8"
			'(lit_seqLen
				(Teqtr (Taddb00 wrImg_nat2 wrImg_nat2)
					(Tb0eq
						(Teqtr (Taddb00 wrImg_nat1 wrImg_nat1)
							(Tb0eq
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))
				(bytes_catSeq
					(lit_seqLen
						(Teqtr (Taddb00 wrImg_nat1 wrImg_nat1)
							(Tb0eq
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))
						(bytes_catSeq
							(lit_seqLen
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC wrImg_nat16 (gLt wrImg_nat239 (Teqtr (Taddeq1 (Tsucb0 wrImg_nat8)) (Teqtr (Taddb11 wrImg_nat8 wrImg_nat119) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 wrImg_nat4 wrImg_nat59) (Tb1eq (Teqtr (Taddb01 wrImg_nat2 wrImg_nat29) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 wrImg_nat14) (Tb1eq (Teqtr (Taddb10 pZeroNat wrImg_nat7) (Tb1eq (Tadd01 wrImg_nat7)))))))))) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))
							(lit_seqLen
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))
					(lit_seqLen
						(Teqtr (Taddb00 wrImg_nat1 wrImg_nat1)
							(Tb0eq
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))
						(bytes_catSeq
							(lit_seqLen
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))
							(lit_seqLen
								(Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))
								(bytes_catSeq (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))) (lit_seqLen (Teqcom Tb10) (bytes_oneSeqC pZeroNat (gLt wrImg_nat255 (Teqtr (Taddeq1 (Teqcom Tb10)) (Teqtr (Taddb11 pZeroNat wrImg_nat127) (Tb0eq (Teqtr (Tsuceq (Tadd01 wrImg_nat127)) (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))))))))))))))))))))
		(theorem F wrImg_sum104 ()
			#"pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(Teqtr (Taddb00 wrImg_nat48 wrImg_nat4)
				(Tb0eq
					(Teqtr (Taddb00 wrImg_nat24 wrImg_nat2)
						(Tb0eq
							(Teqtr (Taddb00 wrImg_nat12 wrImg_nat1)
								(Tb0eq (Teqtr (Taddb01 wrImg_nat6 pZeroNat) (Tb1eq (Tadd0 wrImg_nat6))))))))))
		(theorem F wrImg_sum16 ()
			#"pAdd (Tb0 (Tb0 (Tb0 (Tb1 mz)))) (Tb0 (Tb0 (Tb0 (Tb1 mz)))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(Teqtr (Taddb00 wrImg_nat4 wrImg_nat4)
				(Tb0eq
					(Teqtr (Taddb00 wrImg_nat2 wrImg_nat2)
						(Tb0eq
							(Teqtr (Taddb00 wrImg_nat1 wrImg_nat1)
								(Tb0eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))
		(theorem F wrImg_nat13 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			'(gd1 wrImg_nat6))
		(theorem F wrImg_nat26 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd0 wrImg_nat13))
		(theorem F wrImg_nat52 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 wrImg_nat26))
		(theorem F wrImg_sum120 ()
			#"pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(Teqtr (Taddb00 wrImg_nat52 wrImg_nat8)
				(Tb0eq
					(Teqtr (Taddb00 wrImg_nat26 wrImg_nat4)
						(Tb0eq
							(Teqtr (Taddb00 wrImg_nat13 wrImg_nat2)
								(Tb0eq (Teqtr (Taddb10 wrImg_nat6 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))))))))))
		(theorem F wrImg_lt01 () #"paLT mz u1"
			'(gLt pZeroNat (Teqtr (Taddeq1 (Teqcom Tb10)) (Tadd0 wrImg_nat1))))
		(theorem F wrImg_e76 ()
			#"u80000000 = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))))))))))))"
			'mEqId)
		(theorem F wrImg_nat256 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))"
			'(gd0 wrImg_nat128))
		(theorem F wrImg_nat512 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))"
			'(gd0 wrImg_nat256))
		(theorem F wrImg_nat1024 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))"
			'(gd0 wrImg_nat512))
		(theorem F wrImg_nat2048 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))"
			'(gd0 wrImg_nat1024))
		(theorem F wrImg_nat4096 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))"
			'(gd0 wrImg_nat2048))
		(theorem F wrImg_nat8192 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))"
			'(gd0 wrImg_nat4096))
		(theorem F wrImg_nat16384 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))"
			'(gd0 wrImg_nat8192))
		(theorem F wrImg_nat32768 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))"
			'(gd0 wrImg_nat16384))
		(theorem F wrImg_nat65536 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))"
			'(gd0 wrImg_nat32768))
		(theorem F wrImg_nat131072 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))"
			'(gd0 wrImg_nat65536))
		(theorem F wrImg_nat262144 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))"
			'(gd0 wrImg_nat131072))
		(theorem F wrImg_nat524288 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))"
			'(gd0 wrImg_nat262144))
		(theorem F wrImg_nat1048576 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))"
			'(gd0 wrImg_nat524288))
		(theorem F wrImg_nat2097152 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))"
			'(gd0 wrImg_nat1048576))
		(theorem F wrImg_nat4194304 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'(gd0 wrImg_nat2097152))
		(theorem F wrImg_nat8388608 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))))"
			'(gd0 wrImg_nat4194304))
		(theorem F wrImg_nat16777216 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))))"
			'(gd0 wrImg_nat8388608))
		(theorem F wrImg_nat33554432 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))))))"
			'(gd0 wrImg_nat16777216))
		(theorem F wrImg_nat67108864 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))))))"
			'(gd0 wrImg_nat33554432))
		(theorem F wrImg_nat134217728 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))))))))"
			'(gd0 wrImg_nat67108864))
		(theorem F wrImg_nat268435456 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))))))))"
			'(gd0 wrImg_nat134217728))
		(theorem F wrImg_nat536870912 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))))))))))"
			'(gd0 wrImg_nat268435456))
		(theorem F wrImg_nat1073741824 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))))))))))"
			'(gd0 wrImg_nat536870912))
		(theorem F wrImg_e100 ()
			#"(ms u80000000) = (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))))))))))))"
			'(Teqtr (Tsuceq wrImg_e76) (Tsucb0 wrImg_nat1073741824)))
		(theorem F wrImg_e101 ()
			#"u10000000000000000 = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'mEqId)
		(theorem F wrImg_nat511 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))"
			'(gd1 wrImg_nat255))
		(theorem F wrImg_nat1023 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))"
			'(gd1 wrImg_nat511))
		(theorem F wrImg_nat2047 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))"
			'(gd1 wrImg_nat1023))
		(theorem F wrImg_nat4095 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))"
			'(gd1 wrImg_nat2047))
		(theorem F wrImg_nat8191 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))"
			'(gd1 wrImg_nat4095))
		(theorem F wrImg_nat16383 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))"
			'(gd1 wrImg_nat8191))
		(theorem F wrImg_nat32767 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))"
			'(gd1 wrImg_nat16383))
		(theorem F wrImg_nat65535 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))"
			'(gd1 wrImg_nat32767))
		(theorem F wrImg_nat131071 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))"
			'(gd1 wrImg_nat65535))
		(theorem F wrImg_nat262143 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))"
			'(gd1 wrImg_nat131071))
		(theorem F wrImg_nat524287 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))"
			'(gd1 wrImg_nat262143))
		(theorem F wrImg_nat1048575 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))"
			'(gd1 wrImg_nat524287))
		(theorem F wrImg_nat2097151 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))"
			'(gd1 wrImg_nat1048575))
		(theorem F wrImg_nat4194303 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))"
			'(gd1 wrImg_nat2097151))
		(theorem F wrImg_nat8388607 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))"
			'(gd1 wrImg_nat4194303))
		(theorem F wrImg_nat16777215 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))"
			'(gd1 wrImg_nat8388607))
		(theorem F wrImg_nat33554431 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))"
			'(gd1 wrImg_nat16777215))
		(theorem F wrImg_nat67108863 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))"
			'(gd1 wrImg_nat33554431))
		(theorem F wrImg_nat134217727 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))"
			'(gd1 wrImg_nat67108863))
		(theorem F wrImg_nat268435455 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat134217727))
		(theorem F wrImg_nat536870911 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat268435455))
		(theorem F wrImg_nat1073741823 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat536870911))
		(theorem F wrImg_nat2147483647 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat1073741823))
		(theorem F wrImg_nat4294967295 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat2147483647))
		(theorem F wrImg_nat8589934590 ()
			#"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))"
			'(gd0 wrImg_nat4294967295))
		(theorem F wrImg_nat17179869181 ()
			#"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat8589934590))
		(theorem F wrImg_nat34359738363 ()
			#"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat17179869181))
		(theorem F wrImg_nat68719476727 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat34359738363))
		(theorem F wrImg_nat137438953455 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat68719476727))
		(theorem F wrImg_nat274877906911 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat137438953455))
		(theorem F wrImg_nat549755813823 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat274877906911))
		(theorem F wrImg_nat1099511627647 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat549755813823))
		(theorem F wrImg_nat2199023255295 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat1099511627647))
		(theorem F wrImg_nat4398046510591 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat2199023255295))
		(theorem F wrImg_nat8796093021183 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat4398046510591))
		(theorem F wrImg_nat17592186042367 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat8796093021183))
		(theorem F wrImg_nat35184372084735 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat17592186042367))
		(theorem F wrImg_nat70368744169471 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat35184372084735))
		(theorem F wrImg_nat140737488338943 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat70368744169471))
		(theorem F wrImg_nat281474976677887 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat140737488338943))
		(theorem F wrImg_nat562949953355775 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat281474976677887))
		(theorem F wrImg_nat1125899906711551 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat562949953355775))
		(theorem F wrImg_nat2251799813423103 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat1125899906711551))
		(theorem F wrImg_nat4503599626846207 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat2251799813423103))
		(theorem F wrImg_nat9007199253692415 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat4503599626846207))
		(theorem F wrImg_nat18014398507384831 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat9007199253692415))
		(theorem F wrImg_nat36028797014769663 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat18014398507384831))
		(theorem F wrImg_nat72057594029539327 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat36028797014769663))
		(theorem F wrImg_nat144115188059078655 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat72057594029539327))
		(theorem F wrImg_nat288230376118157311 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat144115188059078655))
		(theorem F wrImg_nat576460752236314623 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat288230376118157311))
		(theorem F wrImg_nat1152921504472629247 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat576460752236314623))
		(theorem F wrImg_nat2305843008945258495 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat1152921504472629247))
		(theorem F wrImg_nat4611686017890516991 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat2305843008945258495))
		(theorem F wrImg_nat9223372035781033983 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat4611686017890516991))
		(theorem F wrImg_nat18446744071562067966 ()
			#"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd0 wrImg_nat9223372035781033983))
		(theorem F wrImg_nat1073741825 ()
			#"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat536870912))
		(theorem F wrImg_nat8589934591 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat4294967295))
		(theorem F wrImg_nat17179869183 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat8589934591))
		(theorem F wrImg_nat34359738367 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat17179869183))
		(theorem F wrImg_nat68719476735 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat34359738367))
		(theorem F wrImg_nat137438953471 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat68719476735))
		(theorem F wrImg_nat274877906943 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat137438953471))
		(theorem F wrImg_nat549755813887 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat274877906943))
		(theorem F wrImg_nat1099511627775 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat549755813887))
		(theorem F wrImg_nat2199023255551 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat1099511627775))
		(theorem F wrImg_nat4398046511103 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat2199023255551))
		(theorem F wrImg_nat8796093022207 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat4398046511103))
		(theorem F wrImg_nat17592186044415 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat8796093022207))
		(theorem F wrImg_nat35184372088831 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat17592186044415))
		(theorem F wrImg_nat70368744177663 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat35184372088831))
		(theorem F wrImg_nat140737488355327 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat70368744177663))
		(theorem F wrImg_nat281474976710655 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat140737488355327))
		(theorem F wrImg_nat562949953421311 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat281474976710655))
		(theorem F wrImg_nat1125899906842623 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat562949953421311))
		(theorem F wrImg_nat2251799813685247 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat1125899906842623))
		(theorem F wrImg_nat4503599627370495 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat2251799813685247))
		(theorem F wrImg_nat9007199254740991 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat4503599627370495))
		(theorem F wrImg_nat18014398509481983 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat9007199254740991))
		(theorem F wrImg_nat36028797018963967 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat18014398509481983))
		(theorem F wrImg_nat72057594037927935 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat36028797018963967))
		(theorem F wrImg_nat144115188075855871 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat72057594037927935))
		(theorem F wrImg_nat288230376151711743 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat144115188075855871))
		(theorem F wrImg_nat576460752303423487 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat288230376151711743))
		(theorem F wrImg_nat1152921504606846975 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat576460752303423487))
		(theorem F wrImg_nat2305843009213693951 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat1152921504606846975))
		(theorem F wrImg_e188 () #"(paLT (ms u80000000) u10000000000000000)"
			'(wrImg_lt wrImg_e100 wrImg_e101
				(gLt wrImg_nat18446744071562067966
					(Teqtr (Taddeq1 (Teqtr (Tsucb1 wrImg_nat1073741824) (Tb0eq (Tsucb0 wrImg_nat536870912))))
						(Teqtr (Taddb00 wrImg_nat1073741825 wrImg_nat9223372035781033983)
							(Tb0eq
								(Teqtr (Taddb11 wrImg_nat536870912 wrImg_nat4611686017890516991) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 wrImg_nat268435456 wrImg_nat2305843008945258495) (Tb1eq (Teqtr (Taddb01 wrImg_nat134217728 wrImg_nat1152921504472629247) (Tb1eq (Teqtr (Taddb01 wrImg_nat67108864 wrImg_nat576460752236314623) (Tb1eq (Teqtr (Taddb01 wrImg_nat33554432 wrImg_nat288230376118157311) (Tb1eq (Teqtr (Taddb01 wrImg_nat16777216 wrImg_nat144115188059078655) (Tb1eq (Teqtr (Taddb01 wrImg_nat8388608 wrImg_nat72057594029539327) (Tb1eq (Teqtr (Taddb01 wrImg_nat4194304 wrImg_nat36028797014769663) (Tb1eq (Teqtr (Taddb01 wrImg_nat2097152 wrImg_nat18014398507384831) (Tb1eq (Teqtr (Taddb01 wrImg_nat1048576 wrImg_nat9007199253692415) (Tb1eq (Teqtr (Taddb01 wrImg_nat524288 wrImg_nat4503599626846207) (Tb1eq (Teqtr (Taddb01 wrImg_nat262144 wrImg_nat2251799813423103) (Tb1eq (Teqtr (Taddb01 wrImg_nat131072 wrImg_nat1125899906711551) (Tb1eq (Teqtr (Taddb01 wrImg_nat65536 wrImg_nat562949953355775) (Tb1eq (Teqtr (Taddb01 wrImg_nat32768 wrImg_nat281474976677887) (Tb1eq (Teqtr (Taddb01 wrImg_nat16384 wrImg_nat140737488338943) (Tb1eq (Teqtr (Taddb01 wrImg_nat8192 wrImg_nat70368744169471) (Tb1eq (Teqtr (Taddb01 wrImg_nat4096 wrImg_nat35184372084735) (Tb1eq (Teqtr (Taddb01 wrImg_nat2048 wrImg_nat17592186042367) (Tb1eq (Teqtr (Taddb01 wrImg_nat1024 wrImg_nat8796093021183) (Tb1eq (Teqtr (Taddb01 wrImg_nat512 wrImg_nat4398046510591) (Tb1eq (Teqtr (Taddb01 wrImg_nat256 wrImg_nat2199023255295) (Tb1eq (Teqtr (Taddb01 wrImg_nat128 wrImg_nat1099511627647) (Tb1eq (Teqtr (Taddb01 wrImg_nat64 wrImg_nat549755813823) (Tb1eq (Teqtr (Taddb01 wrImg_nat32 wrImg_nat274877906911) (Tb1eq (Teqtr (Taddb01 wrImg_nat16 wrImg_nat137438953455) (Tb1eq (Teqtr (Taddb01 wrImg_nat8 wrImg_nat68719476727) (Tb1eq (Teqtr (Taddb01 wrImg_nat4 wrImg_nat34359738363) (Tb1eq (Teqtr (Taddb01 wrImg_nat2 wrImg_nat17179869181) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 wrImg_nat8589934590) (Tb1eq (Teqtr (Taddb10 pZeroNat wrImg_nat4294967295) (Tb1eq (Tadd01 wrImg_nat4294967295)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Teqtr (Tsucb1 wrImg_nat2305843009213693951) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1152921504606846975) (Tb0eq (Teqtr (Tsucb1 wrImg_nat576460752303423487) (Tb0eq (Teqtr (Tsucb1 wrImg_nat288230376151711743) (Tb0eq (Teqtr (Tsucb1 wrImg_nat144115188075855871) (Tb0eq (Teqtr (Tsucb1 wrImg_nat72057594037927935) (Tb0eq (Teqtr (Tsucb1 wrImg_nat36028797018963967) (Tb0eq (Teqtr (Tsucb1 wrImg_nat18014398509481983) (Tb0eq (Teqtr (Tsucb1 wrImg_nat9007199254740991) (Tb0eq (Teqtr (Tsucb1 wrImg_nat4503599627370495) (Tb0eq (Teqtr (Tsucb1 wrImg_nat2251799813685247) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1125899906842623) (Tb0eq (Teqtr (Tsucb1 wrImg_nat562949953421311) (Tb0eq (Teqtr (Tsucb1 wrImg_nat281474976710655) (Tb0eq (Teqtr (Tsucb1 wrImg_nat140737488355327) (Tb0eq (Teqtr (Tsucb1 wrImg_nat70368744177663) (Tb0eq (Teqtr (Tsucb1 wrImg_nat35184372088831) (Tb0eq (Teqtr (Tsucb1 wrImg_nat17592186044415) (Tb0eq (Teqtr (Tsucb1 wrImg_nat8796093022207) (Tb0eq (Teqtr (Tsucb1 wrImg_nat4398046511103) (Tb0eq (Teqtr (Tsucb1 wrImg_nat2199023255551) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1099511627775) (Tb0eq (Teqtr (Tsucb1 wrImg_nat549755813887) (Tb0eq (Teqtr (Tsucb1 wrImg_nat274877906943) (Tb0eq (Teqtr (Tsucb1 wrImg_nat137438953471) (Tb0eq (Teqtr (Tsucb1 wrImg_nat68719476735) (Tb0eq (Teqtr (Tsucb1 wrImg_nat34359738367) (Tb0eq (Teqtr (Tsucb1 wrImg_nat17179869183) (Tb0eq (Teqtr (Tsucb1 wrImg_nat8589934591) (Tb0eq (Teqtr (Tsucb1 wrImg_nat4294967295) (Tb0eq (Teqtr (Tsucb1 wrImg_nat2147483647) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1073741823) (Tb0eq (Teqtr (Tsucb1 wrImg_nat536870911) (Tb0eq (Teqtr (Tsucb1 wrImg_nat268435455) (Tb0eq (Teqtr (Tsucb1 wrImg_nat134217727) (Tb0eq (Teqtr (Tsucb1 wrImg_nat67108863) (Tb0eq (Teqtr (Tsucb1 wrImg_nat33554431) (Tb0eq (Teqtr (Tsucb1 wrImg_nat16777215) (Tb0eq (Teqtr (Tsucb1 wrImg_nat8388607) (Tb0eq (Teqtr (Tsucb1 wrImg_nat4194303) (Tb0eq (Teqtr (Tsucb1 wrImg_nat2097151) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1048575) (Tb0eq (Teqtr (Tsucb1 wrImg_nat524287) (Tb0eq (Teqtr (Tsucb1 wrImg_nat262143) (Tb0eq (Teqtr (Tsucb1 wrImg_nat131071) (Tb0eq (Teqtr (Tsucb1 wrImg_nat65535) (Tb0eq (Teqtr (Tsucb1 wrImg_nat32767) (Tb0eq (Teqtr (Tsucb1 wrImg_nat16383) (Tb0eq (Teqtr (Tsucb1 wrImg_nat8191) (Tb0eq (Teqtr (Tsucb1 wrImg_nat4095) (Tb0eq (Teqtr (Tsucb1 wrImg_nat2047) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1023) (Tb0eq (Teqtr (Tsucb1 wrImg_nat511) (Tb0eq (Teqtr (Tsucb1 wrImg_nat255) (Tb0eq (Teqtr (Tsucb1 wrImg_nat127) (Tb0eq (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		(theorem F wrImg_ltSize () #"paLT (ms u80000000) u10000000000000000"
			'wrImg_e188)
		(theorem F wrImg_e190 ()
			#"u400000 = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'mEqId)
		(theorem F wrImg_e191 ()
			#"(pAdd u400000 (ms u80000000)) = (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))))))))))))"
			'(wrImg_pl wrImg_e190 wrImg_e100
				(Teqtr (Taddb01 wrImg_nat2097152 wrImg_nat1073741824)
					(Tb1eq
						(Teqtr (Taddb00 wrImg_nat1048576 wrImg_nat536870912)
							(Tb0eq
								(Teqtr (Taddb00 wrImg_nat524288 wrImg_nat268435456) (Tb0eq (Teqtr (Taddb00 wrImg_nat262144 wrImg_nat134217728) (Tb0eq (Teqtr (Taddb00 wrImg_nat131072 wrImg_nat67108864) (Tb0eq (Teqtr (Taddb00 wrImg_nat65536 wrImg_nat33554432) (Tb0eq (Teqtr (Taddb00 wrImg_nat32768 wrImg_nat16777216) (Tb0eq (Teqtr (Taddb00 wrImg_nat16384 wrImg_nat8388608) (Tb0eq (Teqtr (Taddb00 wrImg_nat8192 wrImg_nat4194304) (Tb0eq (Teqtr (Taddb00 wrImg_nat4096 wrImg_nat2097152) (Tb0eq (Teqtr (Taddb00 wrImg_nat2048 wrImg_nat1048576) (Tb0eq (Teqtr (Taddb00 wrImg_nat1024 wrImg_nat524288) (Tb0eq (Teqtr (Taddb00 wrImg_nat512 wrImg_nat262144) (Tb0eq (Teqtr (Taddb00 wrImg_nat256 wrImg_nat131072) (Tb0eq (Teqtr (Taddb00 wrImg_nat128 wrImg_nat65536) (Tb0eq (Teqtr (Taddb00 wrImg_nat64 wrImg_nat32768) (Tb0eq (Teqtr (Taddb00 wrImg_nat32 wrImg_nat16384) (Tb0eq (Teqtr (Taddb00 wrImg_nat16 wrImg_nat8192) (Tb0eq (Teqtr (Taddb00 wrImg_nat8 wrImg_nat4096) (Tb0eq (Teqtr (Taddb00 wrImg_nat4 wrImg_nat2048) (Tb0eq (Teqtr (Taddb00 wrImg_nat2 wrImg_nat1024) (Tb0eq (Teqtr (Taddb00 wrImg_nat1 wrImg_nat512) (Tb0eq (Teqtr (Taddb10 pZeroNat wrImg_nat256) (Tb1eq (Tadd01 wrImg_nat256)))))))))))))))))))))))))))))))))))))))))))))))))
		(theorem F wrImg_e192 ()
			#"u800000000000 = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))))"
			'mEqId)
		(theorem F wrImg_nat513 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))"
			'(gd1 wrImg_nat256))
		(theorem F wrImg_nat1026 ()
			#"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))"
			'(gd0 wrImg_nat513))
		(theorem F wrImg_nat2052 ()
			#"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))"
			'(gd0 wrImg_nat1026))
		(theorem F wrImg_nat4104 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))"
			'(gd0 wrImg_nat2052))
		(theorem F wrImg_nat8208 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))"
			'(gd0 wrImg_nat4104))
		(theorem F wrImg_nat16416 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))"
			'(gd0 wrImg_nat8208))
		(theorem F wrImg_nat32832 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))"
			'(gd0 wrImg_nat16416))
		(theorem F wrImg_nat65664 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))"
			'(gd0 wrImg_nat32832))
		(theorem F wrImg_nat131328 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))"
			'(gd0 wrImg_nat65664))
		(theorem F wrImg_nat262656 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))"
			'(gd0 wrImg_nat131328))
		(theorem F wrImg_nat525312 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))"
			'(gd0 wrImg_nat262656))
		(theorem F wrImg_nat1050624 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))"
			'(gd0 wrImg_nat525312))
		(theorem F wrImg_nat2101248 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))"
			'(gd0 wrImg_nat1050624))
		(theorem F wrImg_nat4202496 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'(gd0 wrImg_nat2101248))
		(theorem F wrImg_nat8404992 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))))"
			'(gd0 wrImg_nat4202496))
		(theorem F wrImg_nat16809984 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))))"
			'(gd0 wrImg_nat8404992))
		(theorem F wrImg_nat33619968 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))))))"
			'(gd0 wrImg_nat16809984))
		(theorem F wrImg_nat67239936 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))))))"
			'(gd0 wrImg_nat33619968))
		(theorem F wrImg_nat134479872 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))))))))"
			'(gd0 wrImg_nat67239936))
		(theorem F wrImg_nat268959744 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))))))))"
			'(gd0 wrImg_nat134479872))
		(theorem F wrImg_nat537919488 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))))))))))"
			'(gd0 wrImg_nat268959744))
		(theorem F wrImg_nat1075838976 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))))))))))"
			'(gd0 wrImg_nat537919488))
		(theorem F wrImg_nat65534 ()
			#"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))"
			'(gd0 wrImg_nat32767))
		(theorem F wrImg_nat131069 ()
			#"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))"
			'(gd1 wrImg_nat65534))
		(theorem F wrImg_nat262139 ()
			#"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))"
			'(gd1 wrImg_nat131069))
		(theorem F wrImg_nat524279 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))"
			'(gd1 wrImg_nat262139))
		(theorem F wrImg_nat1048559 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))"
			'(gd1 wrImg_nat524279))
		(theorem F wrImg_nat2097119 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))"
			'(gd1 wrImg_nat1048559))
		(theorem F wrImg_nat4194239 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))"
			'(gd1 wrImg_nat2097119))
		(theorem F wrImg_nat8388479 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))"
			'(gd1 wrImg_nat4194239))
		(theorem F wrImg_nat16776959 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))"
			'(gd1 wrImg_nat8388479))
		(theorem F wrImg_nat33553918 ()
			#"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))"
			'(gd0 wrImg_nat16776959))
		(theorem F wrImg_nat67107837 ()
			#"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))"
			'(gd1 wrImg_nat33553918))
		(theorem F wrImg_nat134215675 ()
			#"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))"
			'(gd1 wrImg_nat67107837))
		(theorem F wrImg_nat268431351 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat134215675))
		(theorem F wrImg_nat536862703 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat268431351))
		(theorem F wrImg_nat1073725407 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat536862703))
		(theorem F wrImg_nat2147450815 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat1073725407))
		(theorem F wrImg_nat4294901631 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat2147450815))
		(theorem F wrImg_nat8589803263 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat4294901631))
		(theorem F wrImg_nat17179606527 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat8589803263))
		(theorem F wrImg_nat34359213055 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat17179606527))
		(theorem F wrImg_nat68718426111 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat34359213055))
		(theorem F wrImg_nat137436852223 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat68718426111))
		(theorem F wrImg_nat274873704447 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat137436852223))
		(theorem F wrImg_nat549747408895 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat274873704447))
		(theorem F wrImg_nat1099494817791 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat549747408895))
		(theorem F wrImg_nat2198989635583 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat1099494817791))
		(theorem F wrImg_nat4397979271167 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat2198989635583))
		(theorem F wrImg_nat8795958542335 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat4397979271167))
		(theorem F wrImg_nat17591917084671 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat8795958542335))
		(theorem F wrImg_nat35183834169343 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat17591917084671))
		(theorem F wrImg_nat70367668338687 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat35183834169343))
		(theorem F wrImg_nat140735336677374 ()
			#"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))))))))))))))))))))))))))))))))))))))))))"
			'(gd0 wrImg_nat70367668338687))
		(theorem F wrImg_nat1075838977 ()
			#"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))))))))))"
			'(gd1 wrImg_nat537919488))
		(theorem F wrImg_e248 () #"(paLT (pAdd u400000 (ms u80000000)) u800000000000)"
			'(wrImg_lt wrImg_e191 wrImg_e192
				(gLt wrImg_nat140735336677374
					(Teqtr (Taddeq1 (Teqtr (Tsucb1 wrImg_nat1075838976) (Tb0eq (Tsucb0 wrImg_nat537919488))))
						(Teqtr (Taddb00 wrImg_nat1075838977 wrImg_nat70367668338687)
							(Tb0eq
								(Teqtr (Taddb11 wrImg_nat537919488 wrImg_nat35183834169343) (Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb01 wrImg_nat268959744 wrImg_nat17591917084671) (Tb1eq (Teqtr (Taddb01 wrImg_nat134479872 wrImg_nat8795958542335) (Tb1eq (Teqtr (Taddb01 wrImg_nat67239936 wrImg_nat4397979271167) (Tb1eq (Teqtr (Taddb01 wrImg_nat33619968 wrImg_nat2198989635583) (Tb1eq (Teqtr (Taddb01 wrImg_nat16809984 wrImg_nat1099494817791) (Tb1eq (Teqtr (Taddb01 wrImg_nat8404992 wrImg_nat549747408895) (Tb1eq (Teqtr (Taddb01 wrImg_nat4202496 wrImg_nat274873704447) (Tb1eq (Teqtr (Taddb01 wrImg_nat2101248 wrImg_nat137436852223) (Tb1eq (Teqtr (Taddb01 wrImg_nat1050624 wrImg_nat68718426111) (Tb1eq (Teqtr (Taddb01 wrImg_nat525312 wrImg_nat34359213055) (Tb1eq (Teqtr (Taddb01 wrImg_nat262656 wrImg_nat17179606527) (Tb1eq (Teqtr (Taddb01 wrImg_nat131328 wrImg_nat8589803263) (Tb1eq (Teqtr (Taddb01 wrImg_nat65664 wrImg_nat4294901631) (Tb1eq (Teqtr (Taddb01 wrImg_nat32832 wrImg_nat2147450815) (Tb1eq (Teqtr (Taddb01 wrImg_nat16416 wrImg_nat1073725407) (Tb1eq (Teqtr (Taddb01 wrImg_nat8208 wrImg_nat536862703) (Tb1eq (Teqtr (Taddb01 wrImg_nat4104 wrImg_nat268431351) (Tb1eq (Teqtr (Taddb01 wrImg_nat2052 wrImg_nat134215675) (Tb1eq (Teqtr (Taddb01 wrImg_nat1026 wrImg_nat67107837) (Tb1eq (Teqtr (Taddb01 wrImg_nat513 wrImg_nat33553918) (Tb1eq (Teqtr (Taddb10 wrImg_nat256 wrImg_nat16776959) (Tb1eq (Teqtr (Taddb01 wrImg_nat128 wrImg_nat8388479) (Tb1eq (Teqtr (Taddb01 wrImg_nat64 wrImg_nat4194239) (Tb1eq (Teqtr (Taddb01 wrImg_nat32 wrImg_nat2097119) (Tb1eq (Teqtr (Taddb01 wrImg_nat16 wrImg_nat1048559) (Tb1eq (Teqtr (Taddb01 wrImg_nat8 wrImg_nat524279) (Tb1eq (Teqtr (Taddb01 wrImg_nat4 wrImg_nat262139) (Tb1eq (Teqtr (Taddb01 wrImg_nat2 wrImg_nat131069) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 wrImg_nat65534) (Tb1eq (Teqtr (Taddb10 pZeroNat wrImg_nat32767) (Tb1eq (Tadd01 wrImg_nat32767)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (Teqtr (Tsucb1 wrImg_nat17592186044415) (Tb0eq (Teqtr (Tsucb1 wrImg_nat8796093022207) (Tb0eq (Teqtr (Tsucb1 wrImg_nat4398046511103) (Tb0eq (Teqtr (Tsucb1 wrImg_nat2199023255551) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1099511627775) (Tb0eq (Teqtr (Tsucb1 wrImg_nat549755813887) (Tb0eq (Teqtr (Tsucb1 wrImg_nat274877906943) (Tb0eq (Teqtr (Tsucb1 wrImg_nat137438953471) (Tb0eq (Teqtr (Tsucb1 wrImg_nat68719476735) (Tb0eq (Teqtr (Tsucb1 wrImg_nat34359738367) (Tb0eq (Teqtr (Tsucb1 wrImg_nat17179869183) (Tb0eq (Teqtr (Tsucb1 wrImg_nat8589934591) (Tb0eq (Teqtr (Tsucb1 wrImg_nat4294967295) (Tb0eq (Teqtr (Tsucb1 wrImg_nat2147483647) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1073741823) (Tb0eq (Teqtr (Tsucb1 wrImg_nat536870911) (Tb0eq (Teqtr (Tsucb1 wrImg_nat268435455) (Tb0eq (Teqtr (Tsucb1 wrImg_nat134217727) (Tb0eq (Teqtr (Tsucb1 wrImg_nat67108863) (Tb0eq (Teqtr (Tsucb1 wrImg_nat33554431) (Tb0eq (Teqtr (Tsucb1 wrImg_nat16777215) (Tb0eq (Teqtr (Tsucb1 wrImg_nat8388607) (Tb0eq (Teqtr (Tsucb1 wrImg_nat4194303) (Tb0eq (Teqtr (Tsucb1 wrImg_nat2097151) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1048575) (Tb0eq (Teqtr (Tsucb1 wrImg_nat524287) (Tb0eq (Teqtr (Tsucb1 wrImg_nat262143) (Tb0eq (Teqtr (Tsucb1 wrImg_nat131071) (Tb0eq (Teqtr (Tsucb1 wrImg_nat65535) (Tb0eq (Teqtr (Tsucb1 wrImg_nat32767) (Tb0eq (Teqtr (Tsucb1 wrImg_nat16383) (Tb0eq (Teqtr (Tsucb1 wrImg_nat8191) (Tb0eq (Teqtr (Tsucb1 wrImg_nat4095) (Tb0eq (Teqtr (Tsucb1 wrImg_nat2047) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1023) (Tb0eq (Teqtr (Tsucb1 wrImg_nat511) (Tb0eq (Teqtr (Tsucb1 wrImg_nat255) (Tb0eq (Teqtr (Tsucb1 wrImg_nat127) (Tb0eq (Teqtr (Tsucb1 wrImg_nat63) (Tb0eq (Teqtr (Tsucb1 wrImg_nat31) (Tb0eq (Teqtr (Tsucb1 wrImg_nat15) (Tb0eq (Teqtr (Tsucb1 wrImg_nat7) (Tb0eq (Teqtr (Tsucb1 wrImg_nat3) (Tb0eq (Teqtr (Tsucb1 wrImg_nat1) (Tb0eq (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
		(theorem F wrImg_ltAddr () #"paLT (pAdd u400000 (ms u80000000)) u800000000000"
			'wrImg_e248)
		(theorem F wrImg_e250 () #"mz = mz"
			'mEqId)
		(theorem F wrImg_e251 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) mz) = (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(wrImg_rd Lid pZeroNat wrImg_nat127
				(lit_left
					(lit_left
						(lit_left (lit_left (lit_left (lit_left (lit_left (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e250))
		(theorem F wrImg_e252 () #"u1 = (Tb1 mz)"
			'mEqId)
		(theorem F wrImg_e253 () #"(Tb1 u1) = (Tb1 (Tb1 mz))"
			'(Tb1eq wrImg_e252))
		(theorem F wrImg_e254 () #"(Tb1 (Tb1 u1)) = (Tb1 (Tb1 (Tb1 mz)))"
			'(Tb1eq wrImg_e253))
		(theorem F wrImg_e255 () #"(Tb1 (Tb1 (Tb1 u1))) = (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			'(Tb1eq wrImg_e254))
		(theorem F wrImg_e256 () #"x_elfF = (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			'wrImg_e255)
		(theorem F wrImg_e257 () #"(Tb1 x_elfF) = (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			'(Tb1eq wrImg_e256))
		(theorem F wrImg_e258 () #"(Tb1 (Tb1 x_elfF)) = (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(Tb1eq wrImg_e257))
		(theorem F wrImg_e259 () #"(Tb1 (Tb1 (Tb1 x_elfF))) = (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(Tb1eq wrImg_e258))
		(theorem F wrImg_e260 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_at (bytes_cat (wr_header S) x_elf78 R) mz) = (Tb1 (Tb1 (Tb1 x_elfF))))"
			'(wrImg_eqD wrImg_e251 (La1i wrImg_e259)))
		(theorem F wrImg_e261 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) u1) = (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_rd Lid wrImg_nat1 wrImg_nat69
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_left (lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e252))
		(theorem F wrImg_e262 () #"u8 = (Tb0 (Tb0 (Tb0 (Tb1 mz))))"
			'mEqId)
		(theorem F wrImg_e263 () #"(Tb1 u8) = (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(Tb1eq wrImg_e262))
		(theorem F wrImg_e264 () #"(Tb0 (Tb1 u8)) = (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(Tb0eq wrImg_e263))
		(theorem F wrImg_e265 () #"(Tb1 (Tb0 (Tb1 u8))) = (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(Tb1eq wrImg_e264))
		(theorem F wrImg_e266 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_at (bytes_cat (wr_header S) x_elf78 R) u1) = (Tb1 (Tb0 (Tb1 u8))))"
			'(wrImg_eqD wrImg_e261 (La1i wrImg_e265)))
		(theorem F wrImg_e267 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((x_at (bytes_cat (wr_header S) x_elf78 R) mz) = (Tb1 (Tb1 (Tb1 x_elfF)))) /\ ((x_at (bytes_cat (wr_header S) x_elf78 R) u1) = (Tb1 (Tb0 (Tb1 u8)))))"
			'(iand wrImg_e260 wrImg_e266))
		(theorem F wrImg_e268 () #"u2 = (Tb0 (Tb1 mz))"
			'mEqId)
		(theorem F wrImg_e269 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) u2) = (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_rd Lid wrImg_nat2 wrImg_nat76
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_left (lit_left (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e268))
		(theorem F wrImg_e270 () #"u4 = (Tb0 (Tb0 (Tb1 mz)))"
			'mEqId)
		(theorem F wrImg_e271 () #"(Tb1 u4) = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			'(Tb1eq wrImg_e270))
		(theorem F wrImg_e272 () #"(Tb1 (Tb1 u4)) = (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			'(Tb1eq wrImg_e271))
		(theorem F wrImg_e273 () #"(Tb0 (Tb1 (Tb1 u4))) = (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(Tb0eq wrImg_e272))
		(theorem F wrImg_e274 () #"(Tb0 (Tb0 (Tb1 (Tb1 u4)))) = (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(Tb0eq wrImg_e273))
		(theorem F wrImg_e275 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_at (bytes_cat (wr_header S) x_elf78 R) u2) = (Tb0 (Tb0 (Tb1 (Tb1 u4)))))"
			'(wrImg_eqD wrImg_e269 (La1i wrImg_e274)))
		(theorem F wrImg_e276 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 u1)) = (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_rd Lid wrImg_nat3 wrImg_nat70
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e253))
		(theorem F wrImg_e277 () #"(Tb1 (Tb1 u8)) = (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(Tb1eq wrImg_e263))
		(theorem F wrImg_e278 () #"(Tb0 (Tb1 (Tb1 u8))) = (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(Tb0eq wrImg_e277))
		(theorem F wrImg_e279 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 u1)) = (Tb0 (Tb1 (Tb1 u8))))"
			'(wrImg_eqD wrImg_e276 (La1i wrImg_e278)))
		(theorem F wrImg_e280 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((x_at (bytes_cat (wr_header S) x_elf78 R) u2) = (Tb0 (Tb0 (Tb1 (Tb1 u4))))) /\ ((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 u1)) = (Tb0 (Tb1 (Tb1 u8)))))"
			'(iand wrImg_e275 wrImg_e279))
		(theorem F wrImg_e281 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((((x_at (bytes_cat (wr_header S) x_elf78 R) mz) = (Tb1 (Tb1 (Tb1 x_elfF)))) /\ ((x_at (bytes_cat (wr_header S) x_elf78 R) u1) = (Tb1 (Tb0 (Tb1 u8))))) /\ (((x_at (bytes_cat (wr_header S) x_elf78 R) u2) = (Tb0 (Tb0 (Tb1 (Tb1 u4))))) /\ ((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 u1)) = (Tb0 (Tb1 (Tb1 u8))))))"
			'(iand wrImg_e267 wrImg_e280))
		(theorem F wrImg_e282 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) u4) = (Tb0 (Tb1 mz))"
			'(wrImg_rd Lid wrImg_nat4 wrImg_nat2
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_left (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e270))
		(theorem F wrImg_e283 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_at (bytes_cat (wr_header S) x_elf78 R) u4) = u2)"
			'(wrImg_eqD wrImg_e282 (La1i wrImg_e268)))
		(theorem F wrImg_e284 () #"(Tb1 u2) = (Tb1 (Tb0 (Tb1 mz)))"
			'(Tb1eq wrImg_e268))
		(theorem F wrImg_e285 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 u2)) = (Tb1 mz)"
			'(wrImg_rd Lid wrImg_nat5 wrImg_nat1
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_left (lit_left (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e284))
		(theorem F wrImg_e286 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 u2)) = u1)"
			'(wrImg_eqD wrImg_e285 (La1i wrImg_e252)))
		(theorem F wrImg_e287 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((x_at (bytes_cat (wr_header S) x_elf78 R) u4) = u2) /\ ((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 u2)) = u1))"
			'(iand wrImg_e283 wrImg_e286))
		(theorem F wrImg_e288 () #"(Tb0 (Tb1 u1)) = (Tb0 (Tb1 (Tb1 mz)))"
			'(Tb0eq wrImg_e253))
		(theorem F wrImg_e289 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 u1))) = (Tb1 mz)"
			'(wrImg_rd Lid wrImg_nat6 wrImg_nat1
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat6) (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e288))
		(theorem F wrImg_e290 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 u1))) = u1)"
			'(wrImg_eqD wrImg_e289 (La1i wrImg_e252)))
		(theorem F wrImg_e291 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 (Tb1 u1))) = mz"
			'(wrImg_rd Lid wrImg_nat7 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e254))
		(theorem F wrImg_e292 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 (Tb1 u1))) = mz)"
			'(wrImg_eqD wrImg_e291 (La1i wrImg_e250)))
		(theorem F wrImg_e293 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 u1))) = u1) /\ ((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 (Tb1 u1))) = mz))"
			'(iand wrImg_e290 wrImg_e292))
		(theorem F wrImg_e294 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((((x_at (bytes_cat (wr_header S) x_elf78 R) u4) = u2) /\ ((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 u2)) = u1)) /\ (((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 u1))) = u1) /\ ((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 (Tb1 u1))) = mz)))"
			'(iand wrImg_e287 wrImg_e293))
		(theorem F wrImg_e295 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) u8) = mz"
			'(wrImg_rd Lid wrImg_nat8 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_left (lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e262))
		(theorem F wrImg_e296 () #"u100 = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))"
			'mEqId)
		(theorem F wrImg_e297 () #"(ms u8) = (Tb1 (Tb0 (Tb0 (Tb1 mz))))"
			'(Teqtr (Tsuceq wrImg_e262) (Tsucb0 wrImg_nat4)))
		(theorem F wrImg_e298 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms u8)) = mz"
			'(wrImg_rd Lid wrImg_nat9 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_left (lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e297))
		(theorem F wrImg_e299 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms u8))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e298 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e300 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) u8) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms u8)))) = mz"
			'(wrImg_plD wrImg_e295 wrImg_e299 (Tadd01 pZeroNat)))
		(theorem F wrImg_e301 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) u8) = mz"
			'wrImg_e300)
		(theorem F wrImg_e302 ()
			#"u10000 = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))"
			'mEqId)
		(theorem F wrImg_e303 () #"(pAdd u8 u2) = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(wrImg_pl wrImg_e262 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat4 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat2 pZeroNat) (Tb1eq (Tadd0 wrImg_nat2)))))))
		(theorem F wrImg_nat10 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(gd0 wrImg_nat5))
		(theorem F wrImg_e305 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd u8 u2)) = mz"
			'(wrImg_rd Lid wrImg_nat10 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_left (lit_right wrImg_nat4 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e303))
		(theorem F wrImg_e306 () #"(ms (pAdd u8 u2)) = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			'(Teqtr (Tsuceq wrImg_e303) (Tsucb0 wrImg_nat5)))
		(theorem F wrImg_e307 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd u8 u2))) = mz"
			'(wrImg_rd Lid wrImg_nat11 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_left (lit_right wrImg_nat5 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e306))
		(theorem F wrImg_e308 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd u8 u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e307 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e309 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd u8 u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd u8 u2))))) = mz"
			'(wrImg_plD wrImg_e305 wrImg_e308 (Tadd01 pZeroNat)))
		(theorem F wrImg_e310 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd u8 u2)) = mz"
			'wrImg_e309)
		(theorem F wrImg_e311 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd u8 u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e310 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e312 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) u8) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd u8 u2)))) = mz"
			'(wrImg_plD wrImg_e301 wrImg_e311 (Tadd01 pZeroNat)))
		(theorem F wrImg_e313 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) u8) = mz"
			'wrImg_e312)
		(theorem F wrImg_e314 ()
			#"u100000000 = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))))))))))))"
			'mEqId)
		(theorem F wrImg_e315 () #"(pAdd u8 u4) = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(wrImg_pl wrImg_e262 wrImg_e270
				(Teqtr (Taddb00 wrImg_nat4 wrImg_nat2)
					(Tb0eq
						(Teqtr (Taddb00 wrImg_nat2 wrImg_nat1)
							(Tb0eq (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1)))))))))
		(theorem F wrImg_e316 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd u8 u4)) = mz"
			'(wrImg_rd Lid wrImg_nat12 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_right pZeroNat (Tadd0 wrImg_nat12) (lit_left (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e315))
		(theorem F wrImg_e317 () #"(ms (pAdd u8 u4)) = (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			'(Teqtr (Tsuceq wrImg_e315) (Tsucb0 wrImg_nat6)))
		(theorem F wrImg_e318 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd u8 u4))) = mz"
			'(wrImg_rd Lid wrImg_nat13 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat6 pZeroNat) (Tb1eq (Tadd0 wrImg_nat6))) (lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e317))
		(theorem F wrImg_e319 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd u8 u4)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e318 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e320 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd u8 u4)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd u8 u4))))) = mz"
			'(wrImg_plD wrImg_e316 wrImg_e319 (Tadd01 pZeroNat)))
		(theorem F wrImg_e321 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd u8 u4)) = mz"
			'wrImg_e320)
		(theorem F wrImg_e322 () #"(pAdd (pAdd u8 u4) u2) = (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			'(wrImg_pl wrImg_e315 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat6 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3)))))))
		(theorem F wrImg_e323 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd u8 u4) u2)) = mz"
			'(wrImg_rd Lid wrImg_nat14 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))) (lit_left (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e322))
		(theorem F wrImg_e324 () #"(ms (pAdd (pAdd u8 u4) u2)) = (Tb1 (Tb1 (Tb1 (Tb1 mz))))"
			'(Teqtr (Tsuceq wrImg_e322) (Tsucb0 wrImg_nat7)))
		(theorem F wrImg_e325 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd u8 u4) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat15 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e324))
		(theorem F wrImg_e326 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd u8 u4) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e325 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e327 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd u8 u4) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd u8 u4) u2))))) = mz"
			'(wrImg_plD wrImg_e323 wrImg_e326 (Tadd01 pZeroNat)))
		(theorem F wrImg_e328 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd u8 u4) u2)) = mz"
			'wrImg_e327)
		(theorem F wrImg_e329 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd u8 u4) u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e328 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e330 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd u8 u4)) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd u8 u4) u2)))) = mz"
			'(wrImg_plD wrImg_e321 wrImg_e329 (Tadd01 pZeroNat)))
		(theorem F wrImg_e331 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd u8 u4)) = mz"
			'wrImg_e330)
		(theorem F wrImg_nat2147483648 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))))))))))))"
			'(gd0 wrImg_nat1073741824))
		(theorem F wrImg_nat4294967296 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))))))))))))"
			'(gd0 wrImg_nat2147483648))
		(theorem F wrImg_e334 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd u8 u4))) = mz"
			'(wrImg_tmD (La1i wrImg_e314) wrImg_e331 (Tmul0 wrImg_nat4294967296)))
		(theorem F wrImg_e335 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfWord (bytes_cat (wr_header S) x_elf78 R) u8) (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd u8 u4)))) = mz"
			'(wrImg_plD wrImg_e313 wrImg_e334 (Tadd01 pZeroNat)))
		(theorem F wrImg_e336 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfQuad (bytes_cat (wr_header S) x_elf78 R) u8) = mz"
			'wrImg_e335)
		(theorem F wrImg_e337 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) u8) = mz)"
			'(wrImg_eqD wrImg_e336 (La1i wrImg_e250)))
		(theorem F wrImg_e338 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((((x_at (bytes_cat (wr_header S) x_elf78 R) u4) = u2) /\ ((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 u2)) = u1)) /\ (((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 u1))) = u1) /\ ((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 (Tb1 u1))) = mz))) /\ ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) u8) = mz))"
			'(iand wrImg_e294 wrImg_e337))
		(theorem F wrImg_e339 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((((x_at (bytes_cat (wr_header S) x_elf78 R) mz) = (Tb1 (Tb1 (Tb1 x_elfF)))) /\ ((x_at (bytes_cat (wr_header S) x_elf78 R) u1) = (Tb1 (Tb0 (Tb1 u8))))) /\ (((x_at (bytes_cat (wr_header S) x_elf78 R) u2) = (Tb0 (Tb0 (Tb1 (Tb1 u4))))) /\ ((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 u1)) = (Tb0 (Tb1 (Tb1 u8)))))) /\ (((((x_at (bytes_cat (wr_header S) x_elf78 R) u4) = u2) /\ ((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 u2)) = u1)) /\ (((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 u1))) = u1) /\ ((x_at (bytes_cat (wr_header S) x_elf78 R) (Tb1 (Tb1 u1))) = mz))) /\ ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) u8) = mz)))"
			'(iand wrImg_e281 wrImg_e338))
		(theorem F wrImg_e340 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfIdent (bytes_cat (wr_header S) x_elf78 R))"
			'wrImg_e339)
		(theorem F wrImg_e341 () #"u10 = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'mEqId)
		(theorem F wrImg_e342 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) u10) = (Tb0 (Tb1 mz))"
			'(wrImg_rd Lid wrImg_nat16 wrImg_nat2
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_right wrImg_nat4 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e341))
		(theorem F wrImg_e343 () #"(ms u10) = (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(Teqtr (Tsuceq wrImg_e341) (Tsucb0 wrImg_nat8)))
		(theorem F wrImg_e344 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms u10)) = mz"
			'(wrImg_rd Lid wrImg_nat17 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_right wrImg_nat5 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_left (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e343))
		(theorem F wrImg_e345 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms u10))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e344 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e346 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) u10) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms u10)))) = (Tb0 (Tb1 mz))"
			'(wrImg_plD wrImg_e342 wrImg_e345 (Tadd0 wrImg_nat2)))
		(theorem F wrImg_e347 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) u10) = (Tb0 (Tb1 mz))"
			'wrImg_e346)
		(theorem F wrImg_e348 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) u10) = u2)"
			'(wrImg_eqD wrImg_e347 (La1i wrImg_e268)))
		(theorem F wrImg_e349 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfIdent (bytes_cat (wr_header S) x_elf78 R)) /\ ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) u10) = u2))"
			'(iand wrImg_e340 wrImg_e348))
		(theorem F wrImg_e350 () #"(Tb0 (Tb1 u4)) = (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			'(Tb0eq wrImg_e271))
		(theorem F wrImg_nat18 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			'(gd0 wrImg_nat9))
		(theorem F wrImg_e352 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 u4))) = (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(wrImg_rd Lid wrImg_nat18 wrImg_nat62
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_right wrImg_nat6 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_right pZeroNat (Tadd0 wrImg_nat6) (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e350))
		(theorem F wrImg_e353 () #"(ms (Tb0 (Tb1 u4))) = (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))"
			'(Teqtr (Tsuceq wrImg_e350) (Tsucb0 wrImg_nat9)))
		(theorem F wrImg_e354 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb1 u4)))) = mz"
			'(wrImg_rd Lid wrImg_nat19 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_right wrImg_nat7 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e353))
		(theorem F wrImg_e355 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb1 u4))))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e354 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e356 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 u4))) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb1 u4)))))) = (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(wrImg_plD wrImg_e352 wrImg_e355 (Tadd0 wrImg_nat62)))
		(theorem F wrImg_e357 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 u4))) = (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'wrImg_e356)
		(theorem F wrImg_e358 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfMachine (bytes_cat (wr_header S) x_elf78 R)) = (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'wrImg_e357)
		(theorem F wrImg_e359 () #"(Tb0 (Tb1 x_elfF)) = (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(Tb0eq wrImg_e257))
		(theorem F wrImg_e360 () #"x_elf3e = (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'wrImg_e359)
		(theorem F wrImg_e361 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfMachine (bytes_cat (wr_header S) x_elf78 R)) = x_elf3e)"
			'(wrImg_eqD wrImg_e358 (La1i wrImg_e360)))
		(theorem F wrImg_e362 () #"(Tb0 (Tb1 u2)) = (Tb0 (Tb1 (Tb0 (Tb1 mz))))"
			'(Tb0eq wrImg_e284))
		(theorem F wrImg_e363 () #"(Tb0 (Tb0 (Tb1 u2))) = (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			'(Tb0eq wrImg_e362))
		(theorem F wrImg_nat20 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			'(gd0 wrImg_nat10))
		(theorem F wrImg_e365 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u2)))) = (Tb1 mz)"
			'(wrImg_rd Lid wrImg_nat20 wrImg_nat1
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_right wrImg_nat8 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e363))
		(theorem F wrImg_e366 () #"(ms (Tb0 (Tb0 (Tb1 u2)))) = (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			'(Teqtr (Tsuceq wrImg_e363) (Tsucb0 wrImg_nat10)))
		(theorem F wrImg_nat21 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))"
			'(gd1 wrImg_nat10))
		(theorem F wrImg_e368 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb1 u2))))) = mz"
			'(wrImg_rd Lid wrImg_nat21 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_right wrImg_nat9 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e366))
		(theorem F wrImg_e369 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb1 u2)))))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e368 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e370 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u2)))) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb1 u2))))))) = (Tb1 mz)"
			'(wrImg_plD wrImg_e365 wrImg_e369 (Tadd0 wrImg_nat1)))
		(theorem F wrImg_e371 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u2)))) = (Tb1 mz)"
			'wrImg_e370)
		(theorem F wrImg_e372 () #"(pAdd (Tb0 (Tb0 (Tb1 u2))) u2) = (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			'(wrImg_pl wrImg_e363 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat10 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat5 pZeroNat) (Tb1eq (Tadd0 wrImg_nat5)))))))
		(theorem F wrImg_e373 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb1 u2))) u2)) = mz"
			'(wrImg_rd Lid wrImg_nat22 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_right wrImg_nat10 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat4 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e372))
		(theorem F wrImg_e374 () #"(ms (pAdd (Tb0 (Tb0 (Tb1 u2))) u2)) = (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			'(Teqtr (Tsuceq wrImg_e372) (Tsucb0 wrImg_nat11)))
		(theorem F wrImg_e375 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb1 u2))) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat23 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_left (lit_right wrImg_nat11 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat5 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e374))
		(theorem F wrImg_e376 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb1 u2))) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e375 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e377 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb1 u2))) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb1 u2))) u2))))) = mz"
			'(wrImg_plD wrImg_e373 wrImg_e376 (Tadd01 pZeroNat)))
		(theorem F wrImg_e378 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb1 u2))) u2)) = mz"
			'wrImg_e377)
		(theorem F wrImg_e379 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb1 u2))) u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e378 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e380 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u2)))) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb1 u2))) u2)))) = (Tb1 mz)"
			'(wrImg_plD wrImg_e371 wrImg_e379 (Tadd0 wrImg_nat1)))
		(theorem F wrImg_e381 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u2)))) = (Tb1 mz)"
			'wrImg_e380)
		(theorem F wrImg_e382 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u2)))) = u1)"
			'(wrImg_eqD wrImg_e381 (La1i wrImg_e252)))
		(theorem F wrImg_e383 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((x_elfMachine (bytes_cat (wr_header S) x_elf78 R)) = x_elf3e) /\ ((x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u2)))) = u1))"
			'(iand wrImg_e361 wrImg_e382))
		(theorem F wrImg_e384 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((x_elfIdent (bytes_cat (wr_header S) x_elf78 R)) /\ ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) u10) = u2)) /\ (((x_elfMachine (bytes_cat (wr_header S) x_elf78 R)) = x_elf3e) /\ ((x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u2)))) = u1)))"
			'(iand wrImg_e349 wrImg_e383))
		(theorem F wrImg_e385 () #"(Tb0 (Tb0 (Tb1 u1))) = (Tb0 (Tb0 (Tb1 (Tb1 mz))))"
			'(Tb0eq wrImg_e288))
		(theorem F wrImg_e386 () #"(Tb0 (Tb0 (Tb0 (Tb1 u1)))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			'(Tb0eq wrImg_e385))
		(theorem F wrImg_e387 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(wrImg_rd Lid wrImg_nat24 wrImg_nat120
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right pZeroNat (Tadd0 wrImg_nat24) (lit_left (lit_left (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e386))
		(theorem F wrImg_e388 () #"(ms (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			'(Teqtr (Tsuceq wrImg_e386) (Tsucb0 wrImg_nat12)))
		(theorem F wrImg_nat25 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd1 wrImg_nat12))
		(theorem F wrImg_e390 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) = mz"
			'(wrImg_rd Lid wrImg_nat25 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat12 pZeroNat) (Tb1eq (Tadd0 wrImg_nat12))) (lit_left (lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e388))
		(theorem F wrImg_e391 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e390 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e392 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb1 u1)))))))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(wrImg_plD wrImg_e387 wrImg_e391 (Tadd0 wrImg_nat120)))
		(theorem F wrImg_e393 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'wrImg_e392)
		(theorem F wrImg_e394 () #"(pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u2) = (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			'(wrImg_pl wrImg_e386 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat12 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat6 pZeroNat) (Tb1eq (Tadd0 wrImg_nat6)))))))
		(theorem F wrImg_e395 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u2)) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_rd Lid wrImg_nat26 wrImg_nat64
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 pZeroNat) (Tb1eq (Tadd0 wrImg_nat6))))) (lit_left (lit_left (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e394))
		(theorem F wrImg_e396 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u2)) = (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			'(Teqtr (Tsuceq wrImg_e394) (Tsucb0 wrImg_nat13)))
		(theorem F wrImg_nat27 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			'(gd1 wrImg_nat13))
		(theorem F wrImg_e398 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat27 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 pZeroNat) (Tb1eq (Tadd0 wrImg_nat6))))) (lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e396))
		(theorem F wrImg_e399 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e398 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e400 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u2))))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_plD wrImg_e395 wrImg_e399 (Tadd0 wrImg_nat64)))
		(theorem F wrImg_e401 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u2)) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'wrImg_e400)
		(theorem F wrImg_e402 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u2))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e401
				(Teqtr (Taddmul wrImg_nat32768 wrImg_nat32768 wrImg_nat64)
					(Tb0eq
						(Teqtr (Taddmul wrImg_nat16384 wrImg_nat16384 wrImg_nat64)
							(Tb0eq
								(Teqtr (Taddmul wrImg_nat8192 wrImg_nat8192 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat4096 wrImg_nat4096 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat2048 wrImg_nat2048 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat1024 wrImg_nat1024 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat512 wrImg_nat512 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat256 wrImg_nat256 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat128 wrImg_nat128 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat64 wrImg_nat64 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat32 wrImg_nat32 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat16 wrImg_nat16 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat8 wrImg_nat8 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat4 wrImg_nat4 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat2 wrImg_nat2 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat1 wrImg_nat1 wrImg_nat64) (Tb0eq (Teqtr (Tmuleq1 Tb10) (Tmul11 wrImg_nat64))))))))))))))))))))))))))))))))))))
		(theorem F wrImg_e403 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u2)))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'(wrImg_plD wrImg_e393 wrImg_e402
				(Teqtr (Taddb00 wrImg_nat60 wrImg_nat2097152)
					(Tb0eq
						(Teqtr (Taddb00 wrImg_nat30 wrImg_nat1048576)
							(Tb0eq
								(Teqtr (Taddb00 wrImg_nat15 wrImg_nat524288) (Tb0eq (Teqtr (Taddb10 wrImg_nat7 wrImg_nat262144) (Tb1eq (Teqtr (Taddb10 wrImg_nat3 wrImg_nat131072) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat65536) (Tb1eq (Teqtr (Taddb10 pZeroNat wrImg_nat32768) (Tb1eq (Tadd01 wrImg_nat32768)))))))))))))))))
		(theorem F wrImg_e404 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'wrImg_e403)
		(theorem F wrImg_e405 () #"(pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4) = (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			'(wrImg_pl wrImg_e386 wrImg_e270
				(Teqtr (Taddb00 wrImg_nat12 wrImg_nat2)
					(Tb0eq
						(Teqtr (Taddb00 wrImg_nat6 wrImg_nat1)
							(Tb0eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3)))))))))
		(theorem F wrImg_e406 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4)) = mz"
			'(wrImg_rd Lid wrImg_nat28 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat4 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))))) (lit_left (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e405))
		(theorem F wrImg_e407 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4)) = (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			'(Teqtr (Tsuceq wrImg_e405) (Tsucb0 wrImg_nat14)))
		(theorem F wrImg_e408 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4))) = mz"
			'(wrImg_rd Lid wrImg_nat29 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat5 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))))) (lit_left (lit_left (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e407))
		(theorem F wrImg_e409 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e408 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e410 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4))))) = mz"
			'(wrImg_plD wrImg_e406 wrImg_e409 (Tadd01 pZeroNat)))
		(theorem F wrImg_e411 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4)) = mz"
			'wrImg_e410)
		(theorem F wrImg_e412 ()
			#"(pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4) u2) = (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			'(wrImg_pl wrImg_e405 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat14 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat7 pZeroNat) (Tb1eq (Tadd0 wrImg_nat7)))))))
		(theorem F wrImg_e413 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4) u2)) = mz"
			'(wrImg_rd Lid wrImg_nat30 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat6 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat6) (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e412))
		(theorem F wrImg_e414 ()
			#"(ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4) u2)) = (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			'(Teqtr (Tsuceq wrImg_e412) (Tsucb0 wrImg_nat15)))
		(theorem F wrImg_e415 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat31 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat7 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))))) (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e414))
		(theorem F wrImg_e416 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e415 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e417 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4) u2))))) = mz"
			'(wrImg_plD wrImg_e413 wrImg_e416 (Tadd01 pZeroNat)))
		(theorem F wrImg_e418 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4) u2)) = mz"
			'wrImg_e417)
		(theorem F wrImg_e419 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4) u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e418 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e420 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4)) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4) u2)))) = mz"
			'(wrImg_plD wrImg_e411 wrImg_e419 (Tadd01 pZeroNat)))
		(theorem F wrImg_e421 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4)) = mz"
			'wrImg_e420)
		(theorem F wrImg_e422 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4))) = mz"
			'(wrImg_tmD (La1i wrImg_e314) wrImg_e421 (Tmul0 wrImg_nat4294967296)))
		(theorem F wrImg_nat65537 ()
			#"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))"
			'(gd1 wrImg_nat32768))
		(theorem F wrImg_nat131075 ()
			#"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))"
			'(gd1 wrImg_nat65537))
		(theorem F wrImg_nat262151 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))"
			'(gd1 wrImg_nat131075))
		(theorem F wrImg_nat524303 ()
			#"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))"
			'(gd1 wrImg_nat262151))
		(theorem F wrImg_nat1048606 ()
			#"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))"
			'(gd0 wrImg_nat524303))
		(theorem F wrImg_nat2097212 ()
			#"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))))))))))))))))))"
			'(gd0 wrImg_nat1048606))
		(theorem F wrImg_nat4194424 ()
			#"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'(gd0 wrImg_nat2097212))
		(theorem F wrImg_e430 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u1)))) u4)))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'(wrImg_plD wrImg_e404 wrImg_e422 (Tadd0 wrImg_nat4194424)))
		(theorem F wrImg_e431 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'wrImg_e430)
		(theorem F wrImg_e432 () #"(Tb0 x_elfF) = (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))"
			'(Tb0eq wrImg_e256))
		(theorem F wrImg_e433 () #"(Tb0 (Tb0 x_elfF)) = (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(Tb0eq wrImg_e432))
		(theorem F wrImg_e434 () #"(Tb0 (Tb0 (Tb0 x_elfF))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(Tb0eq wrImg_e433))
		(theorem F wrImg_e435 () #"x_elf78 = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz)))))))"
			'wrImg_e434)
		(theorem F wrImg_e436 ()
			#"(pAdd u400000 x_elf78) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'(wrImg_pl wrImg_e190 wrImg_e435
				(Teqtr (Taddb00 wrImg_nat2097152 wrImg_nat60)
					(Tb0eq
						(Teqtr (Taddb00 wrImg_nat1048576 wrImg_nat30)
							(Tb0eq
								(Teqtr (Taddb00 wrImg_nat524288 wrImg_nat15) (Tb0eq (Teqtr (Taddb01 wrImg_nat262144 wrImg_nat7) (Tb1eq (Teqtr (Taddb01 wrImg_nat131072 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat65536 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat32768 pZeroNat) (Tb1eq (Tadd0 wrImg_nat32768)))))))))))))))))
		(theorem F wrImg_e437 ()
			#"(x_addr x_elf78) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'wrImg_e436)
		(theorem F wrImg_e438 ()
			#"x_entry = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'wrImg_e437)
		(theorem F wrImg_e439 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = x_entry)"
			'(wrImg_eqD wrImg_e431 (La1i wrImg_e438)))
		(theorem F wrImg_e440 () #"u20 = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'mEqId)
		(theorem F wrImg_e441 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) u20) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_rd Lid wrImg_nat32 wrImg_nat64
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat8 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_left (lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e440))
		(theorem F wrImg_e442 () #"(ms u20) = (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e440) (Tsucb0 wrImg_nat16)))
		(theorem F wrImg_e443 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms u20)) = mz"
			'(wrImg_rd Lid wrImg_nat33 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat9 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_left (lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e442))
		(theorem F wrImg_e444 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms u20))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e443 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e445 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) u20) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms u20)))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_plD wrImg_e441 wrImg_e444 (Tadd0 wrImg_nat64)))
		(theorem F wrImg_e446 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) u20) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'wrImg_e445)
		(theorem F wrImg_e447 () #"(pAdd u20 u2) = (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(wrImg_pl wrImg_e440 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat16 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat8 pZeroNat) (Tb1eq (Tadd0 wrImg_nat8)))))))
		(theorem F wrImg_e448 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd u20 u2)) = mz"
			'(wrImg_rd Lid wrImg_nat34 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat10 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_left (lit_right wrImg_nat4 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e447))
		(theorem F wrImg_e449 () #"(ms (pAdd u20 u2)) = (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e447) (Tsucb0 wrImg_nat17)))
		(theorem F wrImg_e450 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd u20 u2))) = mz"
			'(wrImg_rd Lid wrImg_nat35 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat11 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_left (lit_right wrImg_nat5 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e449))
		(theorem F wrImg_e451 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd u20 u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e450 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e452 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd u20 u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd u20 u2))))) = mz"
			'(wrImg_plD wrImg_e448 wrImg_e451 (Tadd01 pZeroNat)))
		(theorem F wrImg_e453 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd u20 u2)) = mz"
			'wrImg_e452)
		(theorem F wrImg_e454 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd u20 u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e453 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e455 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) u20) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd u20 u2)))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_plD wrImg_e446 wrImg_e454 (Tadd0 wrImg_nat64)))
		(theorem F wrImg_e456 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) u20) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'wrImg_e455)
		(theorem F wrImg_e457 () #"(pAdd u20 u4) = (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(wrImg_pl wrImg_e440 wrImg_e270
				(Teqtr (Taddb00 wrImg_nat16 wrImg_nat2)
					(Tb0eq
						(Teqtr (Taddb00 wrImg_nat8 wrImg_nat1)
							(Tb0eq (Teqtr (Taddb01 wrImg_nat4 pZeroNat) (Tb1eq (Tadd0 wrImg_nat4)))))))))
		(theorem F wrImg_nat36 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd0 wrImg_nat18))
		(theorem F wrImg_e459 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd u20 u4)) = mz"
			'(wrImg_rd Lid wrImg_nat36 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat12 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat6) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_right pZeroNat (Tadd0 wrImg_nat12) (lit_left (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e457))
		(theorem F wrImg_e460 () #"(ms (pAdd u20 u4)) = (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e457) (Tsucb0 wrImg_nat18)))
		(theorem F wrImg_nat37 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd1 wrImg_nat18))
		(theorem F wrImg_e462 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd u20 u4))) = mz"
			'(wrImg_rd Lid wrImg_nat37 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat13 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat6) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat6 pZeroNat) (Tb1eq (Tadd0 wrImg_nat6))) (lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e460))
		(theorem F wrImg_e463 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd u20 u4)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e462 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e464 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd u20 u4)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd u20 u4))))) = mz"
			'(wrImg_plD wrImg_e459 wrImg_e463 (Tadd01 pZeroNat)))
		(theorem F wrImg_e465 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd u20 u4)) = mz"
			'wrImg_e464)
		(theorem F wrImg_e466 () #"(pAdd (pAdd u20 u4) u2) = (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(wrImg_pl wrImg_e457 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat18 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat9 pZeroNat) (Tb1eq (Tadd0 wrImg_nat9)))))))
		(theorem F wrImg_e467 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd u20 u4) u2)) = mz"
			'(wrImg_rd Lid wrImg_nat38 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat14 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat7) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))) (lit_left (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e466))
		(theorem F wrImg_e468 () #"(ms (pAdd (pAdd u20 u4) u2)) = (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e466) (Tsucb0 wrImg_nat19)))
		(theorem F wrImg_nat39 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(gd1 wrImg_nat19))
		(theorem F wrImg_e470 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd u20 u4) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat39 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat15 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat7) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e468))
		(theorem F wrImg_e471 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd u20 u4) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e470 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e472 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd u20 u4) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd u20 u4) u2))))) = mz"
			'(wrImg_plD wrImg_e467 wrImg_e471 (Tadd01 pZeroNat)))
		(theorem F wrImg_e473 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd u20 u4) u2)) = mz"
			'wrImg_e472)
		(theorem F wrImg_e474 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd u20 u4) u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e473 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e475 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd u20 u4)) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd u20 u4) u2)))) = mz"
			'(wrImg_plD wrImg_e465 wrImg_e474 (Tadd01 pZeroNat)))
		(theorem F wrImg_e476 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd u20 u4)) = mz"
			'wrImg_e475)
		(theorem F wrImg_e477 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd u20 u4))) = mz"
			'(wrImg_tmD (La1i wrImg_e314) wrImg_e476 (Tmul0 wrImg_nat4294967296)))
		(theorem F wrImg_e478 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfWord (bytes_cat (wr_header S) x_elf78 R) u20) (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd u20 u4)))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_plD wrImg_e456 wrImg_e477 (Tadd0 wrImg_nat64)))
		(theorem F wrImg_e479 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfQuad (bytes_cat (wr_header S) x_elf78 R) u20) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'wrImg_e478)
		(theorem F wrImg_e480 () #"u40 = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'mEqId)
		(theorem F wrImg_e481 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) u20) = u40)"
			'(wrImg_eqD wrImg_e479 (La1i wrImg_e480)))
		(theorem F wrImg_e482 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = x_entry) /\ ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) u20) = u40))"
			'(iand wrImg_e439 wrImg_e481))
		(theorem F wrImg_e483 () #"(Tb0 (Tb0 (Tb0 (Tb1 u2)))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))"
			'(Tb0eq wrImg_e363))
		(theorem F wrImg_nat40 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd0 wrImg_nat20))
		(theorem F wrImg_e485 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u2))))) = mz"
			'(wrImg_rd Lid wrImg_nat40 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat16 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat8) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat4 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e483))
		(theorem F wrImg_e486 () #"(ms (Tb0 (Tb0 (Tb0 (Tb1 u2))))) = (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e483) (Tsucb0 wrImg_nat20)))
		(theorem F wrImg_nat41 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd1 wrImg_nat20))
		(theorem F wrImg_e488 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) = mz"
			'(wrImg_rd Lid wrImg_nat41 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat17 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat8) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat5 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_left (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e486))
		(theorem F wrImg_e489 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb1 u2))))))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e488 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e490 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u2))))) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb1 u2)))))))) = mz"
			'(wrImg_plD wrImg_e485 wrImg_e489 (Tadd01 pZeroNat)))
		(theorem F wrImg_e491 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u2))))) = mz"
			'wrImg_e490)
		(theorem F wrImg_e492 ()
			#"(pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u2) = (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))"
			'(wrImg_pl wrImg_e483 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat20 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat10 pZeroNat) (Tb1eq (Tadd0 wrImg_nat10)))))))
		(theorem F wrImg_nat42 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd0 wrImg_nat21))
		(theorem F wrImg_e494 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u2)) = mz"
			'(wrImg_rd Lid wrImg_nat42 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat18 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat9) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat6 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_right pZeroNat (Tadd0 wrImg_nat6) (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e492))
		(theorem F wrImg_e495 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u2)) = (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e492) (Tsucb0 wrImg_nat21)))
		(theorem F wrImg_nat43 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd1 wrImg_nat21))
		(theorem F wrImg_e497 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat43 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat19 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat9) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat7 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e495))
		(theorem F wrImg_e498 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e497 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e499 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u2))))) = mz"
			'(wrImg_plD wrImg_e494 wrImg_e498 (Tadd01 pZeroNat)))
		(theorem F wrImg_e500 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u2)) = mz"
			'wrImg_e499)
		(theorem F wrImg_e501 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e500 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e502 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u2))))) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u2)))) = mz"
			'(wrImg_plD wrImg_e491 wrImg_e501 (Tadd01 pZeroNat)))
		(theorem F wrImg_e503 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u2))))) = mz"
			'wrImg_e502)
		(theorem F wrImg_e504 ()
			#"(pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4) = (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(wrImg_pl wrImg_e483 wrImg_e270
				(Teqtr (Taddb00 wrImg_nat20 wrImg_nat2)
					(Tb0eq
						(Teqtr (Taddb00 wrImg_nat10 wrImg_nat1)
							(Tb0eq (Teqtr (Taddb01 wrImg_nat5 pZeroNat) (Tb1eq (Tadd0 wrImg_nat5)))))))))
		(theorem F wrImg_e505 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4)) = mz"
			'(wrImg_rd Lid wrImg_nat44 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat20 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat10) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat8 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e504))
		(theorem F wrImg_e506 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4)) = (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e504) (Tsucb0 wrImg_nat22)))
		(theorem F wrImg_nat45 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(gd1 wrImg_nat22))
		(theorem F wrImg_e508 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4))) = mz"
			'(wrImg_rd Lid wrImg_nat45 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat21 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat10) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat9 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e506))
		(theorem F wrImg_e509 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e508 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e510 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4))))) = mz"
			'(wrImg_plD wrImg_e505 wrImg_e509 (Tadd01 pZeroNat)))
		(theorem F wrImg_e511 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4)) = mz"
			'wrImg_e510)
		(theorem F wrImg_e512 ()
			#"(pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4) u2) = (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(wrImg_pl wrImg_e504 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat22 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat11 pZeroNat) (Tb1eq (Tadd0 wrImg_nat11)))))))
		(theorem F wrImg_e513 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4) u2)) = mz"
			'(wrImg_rd Lid wrImg_nat46 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat22 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat11) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat10 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat4 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e512))
		(theorem F wrImg_e514 ()
			#"(ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4) u2)) = (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e512) (Tsucb0 wrImg_nat23)))
		(theorem F wrImg_e515 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat47 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_left
								(lit_right wrImg_nat23 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat11) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat11 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat5 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e514))
		(theorem F wrImg_e516 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e515 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e517 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4) u2))))) = mz"
			'(wrImg_plD wrImg_e513 wrImg_e516 (Tadd01 pZeroNat)))
		(theorem F wrImg_e518 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4) u2)) = mz"
			'wrImg_e517)
		(theorem F wrImg_e519 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4) u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e518 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e520 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4)) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4) u2)))) = mz"
			'(wrImg_plD wrImg_e511 wrImg_e519 (Tadd01 pZeroNat)))
		(theorem F wrImg_e521 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4)) = mz"
			'wrImg_e520)
		(theorem F wrImg_e522 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4))) = mz"
			'(wrImg_tmD (La1i wrImg_e314) wrImg_e521 (Tmul0 wrImg_nat4294967296)))
		(theorem F wrImg_e523 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u2))))) (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u2)))) u4)))) = mz"
			'(wrImg_plD wrImg_e503 wrImg_e522 (Tadd01 pZeroNat)))
		(theorem F wrImg_e524 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u2))))) = mz"
			'wrImg_e523)
		(theorem F wrImg_e525 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u2))))) = mz)"
			'(wrImg_eqD wrImg_e524 (La1i wrImg_e250)))
		(theorem F wrImg_e526 () #"(Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(Tb0eq wrImg_e386))
		(theorem F wrImg_e527 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) = mz"
			'(wrImg_rd Lid wrImg_nat48 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right pZeroNat (Tadd0 wrImg_nat48)
								(lit_left (lit_left (lit_left (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e526))
		(theorem F wrImg_e528 ()
			#"(ms (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) = (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e526) (Tsucb0 wrImg_nat24)))
		(theorem F wrImg_e529 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) = mz"
			'(wrImg_rd Lid wrImg_nat49 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat1
								(Teqtr (Taddb01 wrImg_nat24 pZeroNat) (Tb1eq (Tadd0 wrImg_nat24)))
								(lit_left (lit_left (lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e528))
		(theorem F wrImg_e530 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e529 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e531 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))))) = mz"
			'(wrImg_plD wrImg_e527 wrImg_e530 (Tadd01 pZeroNat)))
		(theorem F wrImg_e532 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) = mz"
			'wrImg_e531)
		(theorem F wrImg_e533 ()
			#"(pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))) u2) = (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(wrImg_pl wrImg_e526 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat24 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat12 pZeroNat) (Tb1eq (Tadd0 wrImg_nat12)))))))
		(theorem F wrImg_nat50 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 wrImg_nat25))
		(theorem F wrImg_e535 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))) u2)) = mz"
			'(wrImg_rd Lid wrImg_nat50 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat2
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat12 pZeroNat) (Tb1eq (Tadd0 wrImg_nat12)))))
								(lit_left (lit_left (lit_left (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e533))
		(theorem F wrImg_e536 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))) u2)) = (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e533) (Tsucb0 wrImg_nat25)))
		(theorem F wrImg_nat51 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd1 wrImg_nat25))
		(theorem F wrImg_e538 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat51 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat3
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat12 pZeroNat) (Tb1eq (Tadd0 wrImg_nat12)))))
								(lit_left (lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e536))
		(theorem F wrImg_e539 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e538 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e540 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))) u2))))) = mz"
			'(wrImg_plD wrImg_e535 wrImg_e539 (Tadd01 pZeroNat)))
		(theorem F wrImg_e541 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))) u2)) = mz"
			'wrImg_e540)
		(theorem F wrImg_e542 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))) u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e541 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e543 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))) u2)))) = mz"
			'(wrImg_plD wrImg_e532 wrImg_e542 (Tadd01 pZeroNat)))
		(theorem F wrImg_e544 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) = mz"
			'wrImg_e543)
		(theorem F wrImg_e545 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) = mz)"
			'(wrImg_eqD wrImg_e544 (La1i wrImg_e250)))
		(theorem F wrImg_e546 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u2))))) = mz) /\ ((x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) = mz))"
			'(iand wrImg_e525 wrImg_e545))
		(theorem F wrImg_e547 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = x_entry) /\ ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) u20) = u40)) /\ (((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u2))))) = mz) /\ ((x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) = mz)))"
			'(iand wrImg_e482 wrImg_e546))
		(theorem F wrImg_e548 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((((x_elfIdent (bytes_cat (wr_header S) x_elf78 R)) /\ ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) u10) = u2)) /\ (((x_elfMachine (bytes_cat (wr_header S) x_elf78 R)) = x_elf3e) /\ ((x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u2)))) = u1))) /\ ((((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u1))))) = x_entry) /\ ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) u20) = u40)) /\ (((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u2))))) = mz) /\ ((x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) = mz))))"
			'(iand wrImg_e384 wrImg_e547))
		(theorem F wrImg_e549 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfMain (bytes_cat (wr_header S) x_elf78 R))"
			'wrImg_e548)
		(theorem F wrImg_main ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_elfMain (bytes_cat (wr_header S) x_elf78 R)"
			'wrImg_e549)
		(theorem F wrImg_e551 () #"(Tb1 (Tb0 (Tb1 u1))) = (Tb1 (Tb0 (Tb1 (Tb1 mz))))"
			'(Tb1eq wrImg_e288))
		(theorem F wrImg_e552 () #"(Tb0 (Tb1 (Tb0 (Tb1 u1)))) = (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			'(Tb0eq wrImg_e551))
		(theorem F wrImg_e553 () #"(Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1))))) = (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(Tb0eq wrImg_e552))
		(theorem F wrImg_e554 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_rd Lid wrImg_nat52 wrImg_nat64
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat4
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 pZeroNat) (Tb1eq (Tadd0 wrImg_nat6)))))))
								(lit_left (lit_left (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e553))
		(theorem F wrImg_e555 ()
			#"(ms (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) = (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e553) (Tsucb0 wrImg_nat26)))
		(theorem F wrImg_nat53 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd1 wrImg_nat26))
		(theorem F wrImg_e557 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1))))))) = mz"
			'(wrImg_rd Lid wrImg_nat53 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat5
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 pZeroNat) (Tb1eq (Tadd0 wrImg_nat6)))))))
								(lit_left (lit_left (lit_left (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e555))
		(theorem F wrImg_e558 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e557 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e559 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1))))))))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_plD wrImg_e554 wrImg_e558 (Tadd0 wrImg_nat64)))
		(theorem F wrImg_e560 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'wrImg_e559)
		(theorem F wrImg_e561 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) = u40)"
			'(wrImg_eqD wrImg_e560 (La1i wrImg_e480)))
		(theorem F wrImg_e562 () #"(Tb1 (Tb1 (Tb0 (Tb1 u1)))) = (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))"
			'(Tb1eq wrImg_e551))
		(theorem F wrImg_e563 () #"(Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1))))) = (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(Tb0eq wrImg_e562))
		(theorem F wrImg_nat54 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd0 wrImg_nat27))
		(theorem F wrImg_e565 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(wrImg_rd Lid wrImg_nat54 wrImg_nat56
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat6
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 pZeroNat) (Tb1eq (Tadd0 wrImg_nat6)))))))
								(lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat6) (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e563))
		(theorem F wrImg_e566 ()
			#"(ms (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))) = (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e563) (Tsucb0 wrImg_nat27)))
		(theorem F wrImg_nat55 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz))))))"
			'(gd1 wrImg_nat27))
		(theorem F wrImg_e568 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1))))))) = mz"
			'(wrImg_rd Lid wrImg_nat55 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat7
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 pZeroNat) (Tb1eq (Tadd0 wrImg_nat6)))))))
								(lit_left (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e566))
		(theorem F wrImg_e569 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e568 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e570 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1))))))))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(wrImg_plD wrImg_e565 wrImg_e569 (Tadd0 wrImg_nat56)))
		(theorem F wrImg_e571 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'wrImg_e570)
		(theorem F wrImg_e572 () #"(Tb0 (Tb1 (Tb1 u1))) = (Tb0 (Tb1 (Tb1 (Tb1 mz))))"
			'(Tb0eq wrImg_e254))
		(theorem F wrImg_e573 () #"(Tb0 (Tb0 (Tb1 (Tb1 u1)))) = (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			'(Tb0eq wrImg_e572))
		(theorem F wrImg_e574 () #"x_elf1c = (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			'wrImg_e573)
		(theorem F wrImg_e575 () #"(Tb0 x_elf1c) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(Tb0eq wrImg_e574))
		(theorem F wrImg_e576 () #"x_elf38 = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'wrImg_e575)
		(theorem F wrImg_e577 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))) = x_elf38)"
			'(wrImg_eqD wrImg_e571 (La1i wrImg_e576)))
		(theorem F wrImg_e578 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) = u40) /\ ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))) = x_elf38))"
			'(iand wrImg_e561 wrImg_e577))
		(theorem F wrImg_e579 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) x_elf38) = (Tb1 mz)"
			'(wrImg_rd Lid wrImg_nat56 wrImg_nat1
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat8
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3)))))))))
								(lit_left (lit_left (lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e576))
		(theorem F wrImg_e580 () #"(ms x_elf38) = (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e576) (Tsucb0 wrImg_nat28)))
		(theorem F wrImg_nat57 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd1 wrImg_nat28))
		(theorem F wrImg_e582 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms x_elf38)) = mz"
			'(wrImg_rd Lid wrImg_nat57 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat9
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3)))))))))
								(lit_left (lit_left (lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e580))
		(theorem F wrImg_e583 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms x_elf38))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e582 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e584 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) x_elf38) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms x_elf38)))) = (Tb1 mz)"
			'(wrImg_plD wrImg_e579 wrImg_e583 (Tadd0 wrImg_nat1)))
		(theorem F wrImg_e585 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) x_elf38) = (Tb1 mz)"
			'wrImg_e584)
		(theorem F wrImg_e586 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) x_elf38) = u1)"
			'(wrImg_eqD wrImg_e585 (La1i wrImg_e252)))
		(theorem F wrImg_e587 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) = u40) /\ ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))) = x_elf38)) /\ ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) x_elf38) = u1))"
			'(iand wrImg_e578 wrImg_e586))
		(theorem F wrImg_e588 () #"(ms x_elf1c) = (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))"
			'(Teqtr (Tsuceq wrImg_e574) (Tsucb0 wrImg_nat14)))
		(theorem F wrImg_e589 () #"(Tb0 (ms x_elf1c)) = (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(Tb0eq wrImg_e588))
		(theorem F wrImg_nat58 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd0 wrImg_nat29))
		(theorem F wrImg_e591 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (ms x_elf1c))) = mz"
			'(wrImg_rd Lid wrImg_nat58 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat10
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3)))))))))
								(lit_left (lit_left (lit_right wrImg_nat4 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e589))
		(theorem F wrImg_e592 () #"(ms (Tb0 (ms x_elf1c))) = (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e589) (Tsucb0 wrImg_nat29)))
		(theorem F wrImg_e593 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (ms x_elf1c)))) = mz"
			'(wrImg_rd Lid wrImg_nat59 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat11
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3)))))))))
								(lit_left (lit_left (lit_right wrImg_nat5 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e592))
		(theorem F wrImg_e594 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (ms x_elf1c))))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e593 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e595 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (ms x_elf1c))) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (ms x_elf1c)))))) = mz"
			'(wrImg_plD wrImg_e591 wrImg_e594 (Tadd01 pZeroNat)))
		(theorem F wrImg_e596 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (ms x_elf1c))) = mz"
			'wrImg_e595)
		(theorem F wrImg_e597 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (ms x_elf1c))) = mz)"
			'(wrImg_eqD wrImg_e596 (La1i wrImg_e250)))
		(theorem F wrImg_e598 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 x_elfF))) = mz"
			'(wrImg_rd Lid wrImg_nat60 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat12
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat6) (Tb0eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3)))))))))
								(lit_left (lit_right pZeroNat (Tadd0 wrImg_nat12) (lit_left (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e433))
		(theorem F wrImg_e599 () #"(ms (Tb0 (Tb0 x_elfF))) = (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e433) (Tsucb0 wrImg_nat30)))
		(theorem F wrImg_nat61 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(gd1 wrImg_nat30))
		(theorem F wrImg_e601 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 x_elfF)))) = mz"
			'(wrImg_rd Lid wrImg_nat61 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat13
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat6) (Tb1eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3)))))))))
								(lit_left (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat6 pZeroNat) (Tb1eq (Tadd0 wrImg_nat6))) (lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e599))
		(theorem F wrImg_e602 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 x_elfF))))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e601 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e603 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 x_elfF))) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 x_elfF)))))) = mz"
			'(wrImg_plD wrImg_e598 wrImg_e602 (Tadd01 pZeroNat)))
		(theorem F wrImg_e604 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 x_elfF))) = mz"
			'wrImg_e603)
		(theorem F wrImg_e605 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 x_elfF))) = mz)"
			'(wrImg_eqD wrImg_e604 (La1i wrImg_e250)))
		(theorem F wrImg_e606 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) x_elf3e) = mz"
			'(wrImg_rd Lid wrImg_nat62 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat14
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat7) (Tb0eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3)))))))))
								(lit_left (lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))) (lit_left (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e360))
		(theorem F wrImg_e607 () #"(ms x_elf3e) = (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 mz))))))"
			'(Teqtr (Tsuceq wrImg_e360) (Tsucb0 wrImg_nat31)))
		(theorem F wrImg_e608 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms x_elf3e)) = mz"
			'(wrImg_rd Lid wrImg_nat63 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat15
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat7) (Tb1eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3)))))))))
								(lit_left (lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e607))
		(theorem F wrImg_e609 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms x_elf3e))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e608 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e610 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) x_elf3e) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms x_elf3e)))) = mz"
			'(wrImg_plD wrImg_e606 wrImg_e609 (Tadd01 pZeroNat)))
		(theorem F wrImg_e611 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) x_elf3e) = mz"
			'wrImg_e610)
		(theorem F wrImg_e612 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) x_elf3e) = mz)"
			'(wrImg_eqD wrImg_e611 (La1i wrImg_e250)))
		(theorem F wrImg_e613 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 x_elfF))) = mz) /\ ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) x_elf3e) = mz))"
			'(iand wrImg_e605 wrImg_e612))
		(theorem F wrImg_e614 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (ms x_elf1c))) = mz) /\ (((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 x_elfF))) = mz) /\ ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) x_elf3e) = mz)))"
			'(iand wrImg_e597 wrImg_e613))
		(theorem F wrImg_e615 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) = u40) /\ ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 u1)))))) = x_elf38)) /\ ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) x_elf38) = u1)) /\ (((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (ms x_elf1c))) = mz) /\ (((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 x_elfF))) = mz) /\ ((x_elfHalf (bytes_cat (wr_header S) x_elf78 R) x_elf3e) = mz))))"
			'(iand wrImg_e587 wrImg_e614))
		(theorem F wrImg_e616 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfTable (bytes_cat (wr_header S) x_elf78 R))"
			'wrImg_e615)
		(theorem F wrImg_table ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_elfTable (bytes_cat (wr_header S) x_elf78 R)"
			'wrImg_e616)
		(theorem F wrImg_e618 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) u40) = (Tb1 mz)"
			'(wrImg_rd Lid wrImg_nat64 wrImg_nat1
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat16
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat8) (Tb0eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_left (lit_right wrImg_nat4 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e480))
		(theorem F wrImg_e619 () #"(ms u40) = (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e480) (Tsucb0 wrImg_nat32)))
		(theorem F wrImg_nat65 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat32))
		(theorem F wrImg_e621 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms u40)) = mz"
			'(wrImg_rd Lid wrImg_nat65 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat17
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat8) (Tb1eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_left (lit_right wrImg_nat5 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_left (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e619))
		(theorem F wrImg_e622 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms u40))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e621 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e623 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) u40) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms u40)))) = (Tb1 mz)"
			'(wrImg_plD wrImg_e618 wrImg_e622 (Tadd0 wrImg_nat1)))
		(theorem F wrImg_e624 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) u40) = (Tb1 mz)"
			'wrImg_e623)
		(theorem F wrImg_e625 () #"(pAdd u40 u2) = (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e480 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat32 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat16 pZeroNat) (Tb1eq (Tadd0 wrImg_nat16)))))))
		(theorem F wrImg_nat66 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat33))
		(theorem F wrImg_e627 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd u40 u2)) = mz"
			'(wrImg_rd Lid wrImg_nat66 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat18
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat9) (Tb0eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_left (lit_right wrImg_nat6 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_right pZeroNat (Tadd0 wrImg_nat6) (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e625))
		(theorem F wrImg_e628 () #"(ms (pAdd u40 u2)) = (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e625) (Tsucb0 wrImg_nat33)))
		(theorem F wrImg_e629 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd u40 u2))) = mz"
			'(wrImg_rd Lid wrImg_nat67 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat19
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat9) (Tb1eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_left (lit_right wrImg_nat7 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e628))
		(theorem F wrImg_e630 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd u40 u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e629 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e631 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd u40 u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd u40 u2))))) = mz"
			'(wrImg_plD wrImg_e627 wrImg_e630 (Tadd01 pZeroNat)))
		(theorem F wrImg_e632 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd u40 u2)) = mz"
			'wrImg_e631)
		(theorem F wrImg_e633 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd u40 u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e632 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e634 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) u40) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd u40 u2)))) = (Tb1 mz)"
			'(wrImg_plD wrImg_e624 wrImg_e633 (Tadd0 wrImg_nat1)))
		(theorem F wrImg_e635 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) u40) = (Tb1 mz)"
			'wrImg_e634)
		(theorem F wrImg_e636 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfWord (bytes_cat (wr_header S) x_elf78 R) u40) = u1)"
			'(wrImg_eqD wrImg_e635 (La1i wrImg_e252)))
		(theorem F wrImg_e637 () #"(Tb0 (Tb0 (Tb1 u8))) = (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(Tb0eq wrImg_e264))
		(theorem F wrImg_nat68 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat34))
		(theorem F wrImg_e639 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u8)))) = (Tb1 (Tb0 (Tb1 mz)))"
			'(wrImg_rd Lid wrImg_nat68 wrImg_nat5
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat20
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat10) (Tb0eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_left (lit_right wrImg_nat8 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e637))
		(theorem F wrImg_e640 () #"(ms (Tb0 (Tb0 (Tb1 u8)))) = (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e637) (Tsucb0 wrImg_nat34)))
		(theorem F wrImg_e641 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb1 u8))))) = mz"
			'(wrImg_rd Lid wrImg_nat69 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat21
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat10) (Tb1eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_left (lit_right wrImg_nat9 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e640))
		(theorem F wrImg_e642 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb1 u8)))))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e641 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e643 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u8)))) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb1 u8))))))) = (Tb1 (Tb0 (Tb1 mz)))"
			'(wrImg_plD wrImg_e639 wrImg_e642 (Tadd0 wrImg_nat5)))
		(theorem F wrImg_e644 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u8)))) = (Tb1 (Tb0 (Tb1 mz)))"
			'wrImg_e643)
		(theorem F wrImg_e645 ()
			#"(pAdd (Tb0 (Tb0 (Tb1 u8))) u2) = (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e637 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat34 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat17 pZeroNat) (Tb1eq (Tadd0 wrImg_nat17)))))))
		(theorem F wrImg_e646 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb1 u8))) u2)) = mz"
			'(wrImg_rd Lid wrImg_nat70 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat22
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat11) (Tb0eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_left (lit_right wrImg_nat10 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat4 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e645))
		(theorem F wrImg_e647 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb1 u8))) u2)) = (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e645) (Tsucb0 wrImg_nat35)))
		(theorem F wrImg_nat71 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat35))
		(theorem F wrImg_e649 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb1 u8))) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat71 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat23
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat11) (Tb1eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_left (lit_right wrImg_nat11 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat5 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e647))
		(theorem F wrImg_e650 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb1 u8))) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e649 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e651 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb1 u8))) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb1 u8))) u2))))) = mz"
			'(wrImg_plD wrImg_e646 wrImg_e650 (Tadd01 pZeroNat)))
		(theorem F wrImg_e652 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb1 u8))) u2)) = mz"
			'wrImg_e651)
		(theorem F wrImg_e653 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb1 u8))) u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e652 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e654 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u8)))) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb1 u8))) u2)))) = (Tb1 (Tb0 (Tb1 mz)))"
			'(wrImg_plD wrImg_e644 wrImg_e653 (Tadd0 wrImg_nat5)))
		(theorem F wrImg_e655 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u8)))) = (Tb1 (Tb0 (Tb1 mz)))"
			'wrImg_e654)
		(theorem F wrImg_e656 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u8)))) = (Tb1 u2))"
			'(wrImg_eqD wrImg_e655 (La1i wrImg_e284)))
		(theorem F wrImg_e657 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((x_elfWord (bytes_cat (wr_header S) x_elf78 R) u40) = u1) /\ ((x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u8)))) = (Tb1 u2)))"
			'(iand wrImg_e636 wrImg_e656))
		(theorem F wrImg_e658 () #"(Tb0 (Tb0 (Tb1 u4))) = (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz))))))"
			'(Tb0eq wrImg_e350))
		(theorem F wrImg_e659 () #"(Tb0 (Tb0 (Tb0 (Tb1 u4)))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(Tb0eq wrImg_e658))
		(theorem F wrImg_nat72 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat36))
		(theorem F wrImg_e661 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u4))))) = mz"
			'(wrImg_rd Lid wrImg_nat72 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat24
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat12) (Tb0eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat6) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_right pZeroNat (Tadd0 wrImg_nat24) (lit_left (lit_left (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e659))
		(theorem F wrImg_e662 ()
			#"(ms (Tb0 (Tb0 (Tb0 (Tb1 u4))))) = (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e659) (Tsucb0 wrImg_nat36)))
		(theorem F wrImg_nat73 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat36))
		(theorem F wrImg_e664 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb1 u4)))))) = mz"
			'(wrImg_rd Lid wrImg_nat73 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat25
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat12) (Tb1eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat6) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat12 pZeroNat) (Tb1eq (Tadd0 wrImg_nat12))) (lit_left (lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e662))
		(theorem F wrImg_e665 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb1 u4))))))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e664 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e666 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u4))))) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb1 u4)))))))) = mz"
			'(wrImg_plD wrImg_e661 wrImg_e665 (Tadd01 pZeroNat)))
		(theorem F wrImg_e667 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u4))))) = mz"
			'wrImg_e666)
		(theorem F wrImg_e668 ()
			#"(pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u2) = (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e659 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat36 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat18 pZeroNat) (Tb1eq (Tadd0 wrImg_nat18)))))))
		(theorem F wrImg_nat74 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat37))
		(theorem F wrImg_e670 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u2)) = mz"
			'(wrImg_rd Lid wrImg_nat74 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat26
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat13) (Tb0eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat6) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 pZeroNat) (Tb1eq (Tadd0 wrImg_nat6))))) (lit_left (lit_left (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e668))
		(theorem F wrImg_e671 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u2)) = (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e668) (Tsucb0 wrImg_nat37)))
		(theorem F wrImg_nat75 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat37))
		(theorem F wrImg_e673 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat75 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat27
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat13) (Tb1eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat6) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 pZeroNat) (Tb1eq (Tadd0 wrImg_nat6))))) (lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e671))
		(theorem F wrImg_e674 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e673 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e675 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u2))))) = mz"
			'(wrImg_plD wrImg_e670 wrImg_e674 (Tadd01 pZeroNat)))
		(theorem F wrImg_e676 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u2)) = mz"
			'wrImg_e675)
		(theorem F wrImg_e677 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e676 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e678 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u4))))) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u2)))) = mz"
			'(wrImg_plD wrImg_e667 wrImg_e677 (Tadd01 pZeroNat)))
		(theorem F wrImg_e679 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u4))))) = mz"
			'wrImg_e678)
		(theorem F wrImg_e680 ()
			#"(pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4) = (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e659 wrImg_e270
				(Teqtr (Taddb00 wrImg_nat36 wrImg_nat2)
					(Tb0eq
						(Teqtr (Taddb00 wrImg_nat18 wrImg_nat1)
							(Tb0eq (Teqtr (Taddb01 wrImg_nat9 pZeroNat) (Tb1eq (Tadd0 wrImg_nat9)))))))))
		(theorem F wrImg_e681 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4)) = mz"
			'(wrImg_rd Lid wrImg_nat76 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat28
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat14) (Tb0eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat7) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat4 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))))) (lit_left (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e680))
		(theorem F wrImg_e682 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4)) = (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e680) (Tsucb0 wrImg_nat38)))
		(theorem F wrImg_nat77 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat38))
		(theorem F wrImg_e684 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4))) = mz"
			'(wrImg_rd Lid wrImg_nat77 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat29
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat14) (Tb1eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat7) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat5 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))))) (lit_left (lit_left (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e682))
		(theorem F wrImg_e685 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e684 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e686 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4))))) = mz"
			'(wrImg_plD wrImg_e681 wrImg_e685 (Tadd01 pZeroNat)))
		(theorem F wrImg_e687 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4)) = mz"
			'wrImg_e686)
		(theorem F wrImg_e688 ()
			#"(pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4) u2) = (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e680 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat38 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat19 pZeroNat) (Tb1eq (Tadd0 wrImg_nat19)))))))
		(theorem F wrImg_nat78 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat39))
		(theorem F wrImg_e690 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4) u2)) = mz"
			'(wrImg_rd Lid wrImg_nat78 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat30
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat15) (Tb0eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat7) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat6 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat6) (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e688))
		(theorem F wrImg_e691 ()
			#"(ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4) u2)) = (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e688) (Tsucb0 wrImg_nat39)))
		(theorem F wrImg_nat79 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat39))
		(theorem F wrImg_e693 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat79 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat31
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat15) (Tb1eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat7) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat7 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))))) (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e691))
		(theorem F wrImg_e694 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e693 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e695 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4) u2))))) = mz"
			'(wrImg_plD wrImg_e690 wrImg_e694 (Tadd01 pZeroNat)))
		(theorem F wrImg_e696 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4) u2)) = mz"
			'wrImg_e695)
		(theorem F wrImg_e697 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4) u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e696 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e698 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4)) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4) u2)))) = mz"
			'(wrImg_plD wrImg_e687 wrImg_e697 (Tadd01 pZeroNat)))
		(theorem F wrImg_e699 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4)) = mz"
			'wrImg_e698)
		(theorem F wrImg_e700 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4))) = mz"
			'(wrImg_tmD (La1i wrImg_e314) wrImg_e699 (Tmul0 wrImg_nat4294967296)))
		(theorem F wrImg_e701 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u4))))) (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 u4)))) u4)))) = mz"
			'(wrImg_plD wrImg_e679 wrImg_e700 (Tadd01 pZeroNat)))
		(theorem F wrImg_e702 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u4))))) = mz"
			'wrImg_e701)
		(theorem F wrImg_e703 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u4))))) = mz)"
			'(wrImg_eqD wrImg_e702 (La1i wrImg_e250)))
		(theorem F wrImg_e704 ()
			#"(Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(Tb0eq wrImg_e483))
		(theorem F wrImg_nat80 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat40))
		(theorem F wrImg_e706 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) = mz"
			'(wrImg_rd Lid wrImg_nat80 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat32
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat16) (Tb0eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat8) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat8 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_left (lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e704))
		(theorem F wrImg_e707 ()
			#"(ms (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) = (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e704) (Tsucb0 wrImg_nat40)))
		(theorem F wrImg_nat81 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat40))
		(theorem F wrImg_e709 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))))) = mz"
			'(wrImg_rd Lid wrImg_nat81 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat33
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat16) (Tb1eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat8) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat9 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_left (lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e707))
		(theorem F wrImg_e710 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e709 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e711 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))))))) = mz"
			'(wrImg_plD wrImg_e706 wrImg_e710 (Tadd01 pZeroNat)))
		(theorem F wrImg_e712 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) = mz"
			'wrImg_e711)
		(theorem F wrImg_e713 ()
			#"(pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u2) = (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e704 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat40 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat20 pZeroNat) (Tb1eq (Tadd0 wrImg_nat20)))))))
		(theorem F wrImg_nat82 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat41))
		(theorem F wrImg_e715 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u2)) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_rd Lid wrImg_nat82 wrImg_nat64
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat34
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat17) (Tb0eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat8) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat10 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_left (lit_right wrImg_nat4 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e713))
		(theorem F wrImg_e716 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u2)) = (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e713) (Tsucb0 wrImg_nat41)))
		(theorem F wrImg_nat83 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat41))
		(theorem F wrImg_e718 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat83 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat35
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat17) (Tb1eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat8) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat11 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_left (lit_right wrImg_nat5 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e716))
		(theorem F wrImg_e719 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e718 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e720 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u2))))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_plD wrImg_e715 wrImg_e719 (Tadd0 wrImg_nat64)))
		(theorem F wrImg_e721 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u2)) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'wrImg_e720)
		(theorem F wrImg_e722 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u2))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e721
				(Teqtr (Taddmul wrImg_nat32768 wrImg_nat32768 wrImg_nat64)
					(Tb0eq
						(Teqtr (Taddmul wrImg_nat16384 wrImg_nat16384 wrImg_nat64)
							(Tb0eq
								(Teqtr (Taddmul wrImg_nat8192 wrImg_nat8192 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat4096 wrImg_nat4096 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat2048 wrImg_nat2048 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat1024 wrImg_nat1024 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat512 wrImg_nat512 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat256 wrImg_nat256 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat128 wrImg_nat128 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat64 wrImg_nat64 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat32 wrImg_nat32 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat16 wrImg_nat16 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat8 wrImg_nat8 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat4 wrImg_nat4 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat2 wrImg_nat2 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat1 wrImg_nat1 wrImg_nat64) (Tb0eq (Teqtr (Tmuleq1 Tb10) (Tmul11 wrImg_nat64))))))))))))))))))))))))))))))))))))
		(theorem F wrImg_e723 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u2)))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'(wrImg_plD wrImg_e712 wrImg_e722 (Tadd01 wrImg_nat4194304)))
		(theorem F wrImg_e724 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'wrImg_e723)
		(theorem F wrImg_e725 ()
			#"(pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4) = (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e704 wrImg_e270
				(Teqtr (Taddb00 wrImg_nat40 wrImg_nat2)
					(Tb0eq
						(Teqtr (Taddb00 wrImg_nat20 wrImg_nat1)
							(Tb0eq (Teqtr (Taddb01 wrImg_nat10 pZeroNat) (Tb1eq (Tadd0 wrImg_nat10)))))))))
		(theorem F wrImg_nat84 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat42))
		(theorem F wrImg_e727 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4)) = mz"
			'(wrImg_rd Lid wrImg_nat84 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat36
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat18) (Tb0eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat9) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat12 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat6) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_right pZeroNat (Tadd0 wrImg_nat12) (lit_left (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e725))
		(theorem F wrImg_e728 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4)) = (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e725) (Tsucb0 wrImg_nat42)))
		(theorem F wrImg_nat85 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat42))
		(theorem F wrImg_e730 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4))) = mz"
			'(wrImg_rd Lid wrImg_nat85 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat37
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat18) (Tb1eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat9) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat13 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat6) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat6 pZeroNat) (Tb1eq (Tadd0 wrImg_nat6))) (lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e728))
		(theorem F wrImg_e731 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e730 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e732 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4))))) = mz"
			'(wrImg_plD wrImg_e727 wrImg_e731 (Tadd01 pZeroNat)))
		(theorem F wrImg_e733 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4)) = mz"
			'wrImg_e732)
		(theorem F wrImg_e734 ()
			#"(pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4) u2) = (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e725 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat42 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat21 pZeroNat) (Tb1eq (Tadd0 wrImg_nat21)))))))
		(theorem F wrImg_nat86 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat43))
		(theorem F wrImg_e736 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4) u2)) = mz"
			'(wrImg_rd Lid wrImg_nat86 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat38
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat19) (Tb0eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat9) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat14 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat7) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))) (lit_left (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e734))
		(theorem F wrImg_e737 ()
			#"(ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4) u2)) = (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e734) (Tsucb0 wrImg_nat43)))
		(theorem F wrImg_nat87 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat43))
		(theorem F wrImg_e739 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat87 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat39
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat19) (Tb1eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat9) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat15 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat7) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))))) (lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e737))
		(theorem F wrImg_e740 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e739 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e741 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4) u2))))) = mz"
			'(wrImg_plD wrImg_e736 wrImg_e740 (Tadd01 pZeroNat)))
		(theorem F wrImg_e742 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4) u2)) = mz"
			'wrImg_e741)
		(theorem F wrImg_e743 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4) u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e742 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e744 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4)) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4) u2)))) = mz"
			'(wrImg_plD wrImg_e733 wrImg_e743 (Tadd01 pZeroNat)))
		(theorem F wrImg_e745 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4)) = mz"
			'wrImg_e744)
		(theorem F wrImg_e746 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4))) = mz"
			'(wrImg_tmD (La1i wrImg_e314) wrImg_e745 (Tmul0 wrImg_nat4294967296)))
		(theorem F wrImg_e747 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2))))) u4)))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'(wrImg_plD wrImg_e724 wrImg_e746 (Tadd0 wrImg_nat4194304)))
		(theorem F wrImg_e748 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'wrImg_e747)
		(theorem F wrImg_e749 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) = u400000)"
			'(wrImg_eqD wrImg_e748 (La1i wrImg_e190)))
		(theorem F wrImg_e750 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u4))))) = mz) /\ ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) = u400000))"
			'(iand wrImg_e703 wrImg_e749))
		(theorem F wrImg_e751 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((((x_elfWord (bytes_cat (wr_header S) x_elf78 R) u40) = u1) /\ ((x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u8)))) = (Tb1 u2))) /\ (((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u4))))) = mz) /\ ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) = u400000)))"
			'(iand wrImg_e657 wrImg_e750))
		(theorem F wrImg_e752 () #"(Tb1 (Tb1 u2)) = (Tb1 (Tb1 (Tb0 (Tb1 mz))))"
			'(Tb1eq wrImg_e284))
		(theorem F wrImg_e753 () #"(Tb0 (Tb1 (Tb1 u2))) = (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))"
			'(Tb0eq wrImg_e752))
		(theorem F wrImg_e754 () #"(Tb0 (Tb0 (Tb1 (Tb1 u2)))) = (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz))))))"
			'(Tb0eq wrImg_e753))
		(theorem F wrImg_e755 ()
			#"(Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(Tb0eq wrImg_e754))
		(theorem F wrImg_nat88 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat44))
		(theorem F wrImg_e757 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2)))))) = mz"
			'(wrImg_rd Lid wrImg_nat88 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat40
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat20) (Tb0eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat10) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat16 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat8) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat4 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e755))
		(theorem F wrImg_e758 ()
			#"(ms (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2)))))) = (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e755) (Tsucb0 wrImg_nat44)))
		(theorem F wrImg_e759 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))))) = mz"
			'(wrImg_rd Lid wrImg_nat89 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat41
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat20) (Tb1eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat10) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat17 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat8) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat5 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_left (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e758))
		(theorem F wrImg_e760 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2)))))))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e759 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e761 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2)))))) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))))))) = mz"
			'(wrImg_plD wrImg_e757 wrImg_e760 (Tadd01 pZeroNat)))
		(theorem F wrImg_e762 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2)))))) = mz"
			'wrImg_e761)
		(theorem F wrImg_e763 ()
			#"(pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u2) = (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e755 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat44 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat22 pZeroNat) (Tb1eq (Tadd0 wrImg_nat22)))))))
		(theorem F wrImg_nat90 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat45))
		(theorem F wrImg_e765 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u2)) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_rd Lid wrImg_nat90 wrImg_nat64
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat42
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat21) (Tb0eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat10) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat18 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat9) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat6 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_right pZeroNat (Tadd0 wrImg_nat6) (lit_left (lit_left lit_hitOne)))))))))
				wrImg_e763))
		(theorem F wrImg_e766 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u2)) = (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e763) (Tsucb0 wrImg_nat45)))
		(theorem F wrImg_nat91 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd1 wrImg_nat45))
		(theorem F wrImg_e768 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat91 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat43
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat21) (Tb1eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat10) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat19 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat9) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat7 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))))) (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat3 pZeroNat) (Tb1eq (Tadd0 wrImg_nat3))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e766))
		(theorem F wrImg_e769 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e768 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e770 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u2))))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'(wrImg_plD wrImg_e765 wrImg_e769 (Tadd0 wrImg_nat64)))
		(theorem F wrImg_e771 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u2)) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))"
			'wrImg_e770)
		(theorem F wrImg_e772 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u2))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e771
				(Teqtr (Taddmul wrImg_nat32768 wrImg_nat32768 wrImg_nat64)
					(Tb0eq
						(Teqtr (Taddmul wrImg_nat16384 wrImg_nat16384 wrImg_nat64)
							(Tb0eq
								(Teqtr (Taddmul wrImg_nat8192 wrImg_nat8192 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat4096 wrImg_nat4096 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat2048 wrImg_nat2048 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat1024 wrImg_nat1024 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat512 wrImg_nat512 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat256 wrImg_nat256 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat128 wrImg_nat128 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat64 wrImg_nat64 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat32 wrImg_nat32 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat16 wrImg_nat16 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat8 wrImg_nat8 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat4 wrImg_nat4 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat2 wrImg_nat2 wrImg_nat64) (Tb0eq (Teqtr (Taddmul wrImg_nat1 wrImg_nat1 wrImg_nat64) (Tb0eq (Teqtr (Tmuleq1 Tb10) (Tmul11 wrImg_nat64))))))))))))))))))))))))))))))))))))
		(theorem F wrImg_e773 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2)))))) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u2)))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'(wrImg_plD wrImg_e762 wrImg_e772 (Tadd01 wrImg_nat4194304)))
		(theorem F wrImg_e774 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2)))))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'wrImg_e773)
		(theorem F wrImg_e775 ()
			#"(pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4) = (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e755 wrImg_e270
				(Teqtr (Taddb00 wrImg_nat44 wrImg_nat2)
					(Tb0eq
						(Teqtr (Taddb00 wrImg_nat22 wrImg_nat1)
							(Tb0eq (Teqtr (Taddb01 wrImg_nat11 pZeroNat) (Tb1eq (Tadd0 wrImg_nat11)))))))))
		(theorem F wrImg_e776 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4)) = mz"
			'(wrImg_rd Lid wrImg_nat92 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat44
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat22) (Tb0eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat11) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat20 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat10) (Tb0eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat8 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat4) (Tb0eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_left (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e775))
		(theorem F wrImg_e777 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4)) = (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e775) (Tsucb0 wrImg_nat46)))
		(theorem F wrImg_e778 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4))) = mz"
			'(wrImg_rd Lid wrImg_nat93 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat45
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat22) (Tb1eq (Teqtr (Taddb00 wrImg_nat12 wrImg_nat11) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat21 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat10) (Tb1eq (Teqtr (Taddb00 wrImg_nat6 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat9 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat4) (Tb1eq (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))))) (lit_right pZeroNat (Tadd0 wrImg_nat3) (lit_left lit_hitOne)))))))))
				wrImg_e777))
		(theorem F wrImg_e779 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e778 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e780 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4))))) = mz"
			'(wrImg_plD wrImg_e776 wrImg_e779 (Tadd01 pZeroNat)))
		(theorem F wrImg_e781 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4)) = mz"
			'wrImg_e780)
		(theorem F wrImg_e782 ()
			#"(pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4) u2) = (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e775 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat46 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat23 pZeroNat) (Tb1eq (Tadd0 wrImg_nat23)))))))
		(theorem F wrImg_nat94 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(gd0 wrImg_nat47))
		(theorem F wrImg_e784 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4) u2)) = mz"
			'(wrImg_rd Lid wrImg_nat94 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat46
								(Teqtr (Taddb00 wrImg_nat24 wrImg_nat23) (Tb0eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat11) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat22 (Teqtr (Taddb00 wrImg_nat12 wrImg_nat11) (Tb0eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat10 (Teqtr (Taddb00 wrImg_nat6 wrImg_nat5) (Tb0eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat4 (Teqtr (Taddb00 wrImg_nat3 wrImg_nat2) (Tb0eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 wrImg_nat1 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat1)) (Teqtr (Tsucb1 pZeroNat) (Tb0eq (Teqcom Tb10)))))) (lit_right pZeroNat (Tadd0 wrImg_nat1) (lit_left lit_hitOne))))))))))
				wrImg_e782))
		(theorem F wrImg_e785 ()
			#"(ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4) u2)) = (Tb1 (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e782) (Tsucb0 wrImg_nat47)))
		(theorem F wrImg_e786 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat95 pZeroNat
				(lit_left
					(lit_left
						(lit_left
							(lit_right wrImg_nat47
								(Teqtr (Taddb01 wrImg_nat24 wrImg_nat23) (Tb1eq (Teqtr (Taddb01 wrImg_nat12 wrImg_nat11) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))))))))))))
								(lit_right wrImg_nat23 (Teqtr (Taddb01 wrImg_nat12 wrImg_nat11) (Tb1eq (Teqtr (Taddb01 wrImg_nat6 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))))) (lit_right wrImg_nat11 (Teqtr (Taddb01 wrImg_nat6 wrImg_nat5) (Tb1eq (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))))) (lit_right wrImg_nat5 (Teqtr (Taddb01 wrImg_nat3 wrImg_nat2) (Tb1eq (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))))) (lit_right wrImg_nat2 (Teqtr (Taddb10 wrImg_nat1 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))))) (lit_right wrImg_nat1 (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10)))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))))))
				wrImg_e785))
		(theorem F wrImg_e787 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e786 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e788 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4) u2))))) = mz"
			'(wrImg_plD wrImg_e784 wrImg_e787 (Tadd01 pZeroNat)))
		(theorem F wrImg_e789 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4) u2)) = mz"
			'wrImg_e788)
		(theorem F wrImg_e790 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4) u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e789 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e791 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4)) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4) u2)))) = mz"
			'(wrImg_plD wrImg_e781 wrImg_e790 (Tadd01 pZeroNat)))
		(theorem F wrImg_e792 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4)) = mz"
			'wrImg_e791)
		(theorem F wrImg_e793 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4))) = mz"
			'(wrImg_tmD (La1i wrImg_e314) wrImg_e792 (Tmul0 wrImg_nat4294967296)))
		(theorem F wrImg_e794 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2)))))) (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2))))) u4)))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'(wrImg_plD wrImg_e774 wrImg_e793 (Tadd0 wrImg_nat4194304)))
		(theorem F wrImg_e795 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2)))))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))))))))))))"
			'wrImg_e794)
		(theorem F wrImg_e796 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2)))))) = u400000)"
			'(wrImg_eqD wrImg_e795 (La1i wrImg_e190)))
		(theorem F wrImg_e797 () #"(Tb0 x_elf38) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(Tb0eq wrImg_e576))
		(theorem F wrImg_nat112 () #"pNat (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd0 wrImg_nat56))
		(theorem F wrImg_e799 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 x_elf38)) = mz"
			'(wrImg_rd Lid wrImg_nat112 pZeroNat
				(lit_left
					(lit_right wrImg_nat8
						(Teqtr (Taddb00 wrImg_nat52 wrImg_nat4)
							(Tb0eq
								(Teqtr (Taddb00 wrImg_nat26 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat13 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat6 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat6)) (Tsucb0 wrImg_nat3))))))))))
						(lit_right pZeroNat (Tadd0 wrImg_nat8) (lit_left (lit_left (lit_left lit_hitOne))))))
				wrImg_e797))
		(theorem F wrImg_e800 () #"(ms (Tb0 x_elf38)) = (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e797) (Tsucb0 wrImg_nat56)))
		(theorem F wrImg_nat113 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd1 wrImg_nat56))
		(theorem F wrImg_e802 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 x_elf38))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))"
			'(wrImg_rd Lid wrImg_nat113 wrImg_nat16
				(lit_left
					(lit_right wrImg_nat9
						(Teqtr (Taddb01 wrImg_nat52 wrImg_nat4)
							(Tb1eq
								(Teqtr (Taddb00 wrImg_nat26 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat13 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat6 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat6)) (Tsucb0 wrImg_nat3))))))))))
						(lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat4 pZeroNat) (Tb1eq (Tadd0 wrImg_nat4)))
							(lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))
				wrImg_e800))
		(theorem F wrImg_e803 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 x_elf38)))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e802
				(Teqtr (Taddmul wrImg_nat128 wrImg_nat128 wrImg_nat16)
					(Tb0eq
						(Teqtr (Taddmul wrImg_nat64 wrImg_nat64 wrImg_nat16)
							(Tb0eq
								(Teqtr (Taddmul wrImg_nat32 wrImg_nat32 wrImg_nat16) (Tb0eq (Teqtr (Taddmul wrImg_nat16 wrImg_nat16 wrImg_nat16) (Tb0eq (Teqtr (Taddmul wrImg_nat8 wrImg_nat8 wrImg_nat16) (Tb0eq (Teqtr (Taddmul wrImg_nat4 wrImg_nat4 wrImg_nat16) (Tb0eq (Teqtr (Taddmul wrImg_nat2 wrImg_nat2 wrImg_nat16) (Tb0eq (Teqtr (Taddmul wrImg_nat1 wrImg_nat1 wrImg_nat16) (Tb0eq (Teqtr (Tmuleq1 Tb10) (Tmul11 wrImg_nat16))))))))))))))))))))
		(theorem F wrImg_e804 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 x_elf38)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 x_elf38))))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))"
			'(wrImg_plD wrImg_e799 wrImg_e803 (Tadd01 wrImg_nat4096)))
		(theorem F wrImg_e805 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 x_elf38)) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))"
			'wrImg_e804)
		(theorem F wrImg_e806 () #"(pAdd (Tb0 x_elf38) u2) = (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e797 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat56 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat28 pZeroNat) (Tb1eq (Tadd0 wrImg_nat28)))))))
		(theorem F wrImg_nat114 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd0 wrImg_nat57))
		(theorem F wrImg_e808 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 x_elf38) u2)) = mz"
			'(wrImg_rd Lid wrImg_nat114 pZeroNat
				(lit_left
					(lit_right wrImg_nat10
						(Teqtr (Taddb00 wrImg_nat52 wrImg_nat5)
							(Tb0eq
								(Teqtr (Taddb01 wrImg_nat26 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat13 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat6 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat6)) (Tsucb0 wrImg_nat3))))))))))
						(lit_right wrImg_nat2
							(Teqtr (Taddb00 wrImg_nat4 wrImg_nat1)
								(Tb0eq (Teqtr (Taddb01 wrImg_nat2 pZeroNat) (Tb1eq (Tadd0 wrImg_nat2)))))
							(lit_left (lit_right pZeroNat (Tadd0 wrImg_nat2) (lit_left lit_hitOne))))))
				wrImg_e806))
		(theorem F wrImg_e809 ()
			#"(ms (pAdd (Tb0 x_elf38) u2)) = (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e806) (Tsucb0 wrImg_nat57)))
		(theorem F wrImg_nat115 () #"pNat (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd1 wrImg_nat57))
		(theorem F wrImg_e811 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 x_elf38) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat115 pZeroNat
				(lit_left
					(lit_right wrImg_nat11
						(Teqtr (Taddb01 wrImg_nat52 wrImg_nat5)
							(Tb1eq
								(Teqtr (Taddb01 wrImg_nat26 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat13 wrImg_nat1) (Tb0eq (Teqtr (Taddb11 wrImg_nat6 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat6)) (Tsucb0 wrImg_nat3))))))))))
						(lit_right wrImg_nat3
							(Teqtr (Taddb01 wrImg_nat4 wrImg_nat1)
								(Tb1eq (Teqtr (Taddb01 wrImg_nat2 pZeroNat) (Tb1eq (Tadd0 wrImg_nat2)))))
							(lit_left
								(lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))
				wrImg_e809))
		(theorem F wrImg_e812 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 x_elf38) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e811 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e813 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 x_elf38) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 x_elf38) u2))))) = mz"
			'(wrImg_plD wrImg_e808 wrImg_e812 (Tadd01 pZeroNat)))
		(theorem F wrImg_e814 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 x_elf38) u2)) = mz"
			'wrImg_e813)
		(theorem F wrImg_e815 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 x_elf38) u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e814 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e816 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (Tb0 x_elf38)) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 x_elf38) u2)))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))"
			'(wrImg_plD wrImg_e805 wrImg_e815 (Tadd0 wrImg_nat4096)))
		(theorem F wrImg_e817 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 x_elf38)) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))"
			'wrImg_e816)
		(theorem F wrImg_e818 () #"(pAdd (Tb0 x_elf38) u4) = (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e797 wrImg_e270
				(Teqtr (Taddb00 wrImg_nat56 wrImg_nat2)
					(Tb0eq
						(Teqtr (Taddb00 wrImg_nat28 wrImg_nat1)
							(Tb0eq (Teqtr (Taddb01 wrImg_nat14 pZeroNat) (Tb1eq (Tadd0 wrImg_nat14)))))))))
		(theorem F wrImg_nat116 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd0 wrImg_nat58))
		(theorem F wrImg_e820 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 x_elf38) u4)) = mz"
			'(wrImg_rd Lid wrImg_nat116 pZeroNat
				(lit_left
					(lit_right wrImg_nat12
						(Teqtr (Taddb00 wrImg_nat52 wrImg_nat6)
							(Tb0eq
								(Teqtr (Taddb00 wrImg_nat26 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat13 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat6 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat6)) (Tsucb0 wrImg_nat3))))))))))
						(lit_right wrImg_nat4
							(Teqtr (Taddb00 wrImg_nat4 wrImg_nat2)
								(Tb0eq (Teqtr (Taddb00 wrImg_nat2 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1)))))))
							(lit_right pZeroNat (Tadd0 wrImg_nat4) (lit_left (lit_left lit_hitOne))))))
				wrImg_e818))
		(theorem F wrImg_e821 ()
			#"(ms (pAdd (Tb0 x_elf38) u4)) = (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e818) (Tsucb0 wrImg_nat58)))
		(theorem F wrImg_nat117 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd1 wrImg_nat58))
		(theorem F wrImg_e823 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 x_elf38) u4))) = mz"
			'(wrImg_rd Lid wrImg_nat117 pZeroNat
				(lit_left
					(lit_right wrImg_nat13
						(Teqtr (Taddb01 wrImg_nat52 wrImg_nat6)
							(Tb1eq
								(Teqtr (Taddb00 wrImg_nat26 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat13 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat6 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat6)) (Tsucb0 wrImg_nat3))))))))))
						(lit_right wrImg_nat5
							(Teqtr (Taddb01 wrImg_nat4 wrImg_nat2)
								(Tb1eq (Teqtr (Taddb00 wrImg_nat2 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1)))))))
							(lit_right wrImg_nat1
								(Teqtr (Taddb01 wrImg_nat2 pZeroNat) (Tb1eq (Tadd0 wrImg_nat2)))
								(lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne)))))) wrImg_e821))
		(theorem F wrImg_e824 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 x_elf38) u4)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e823 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e825 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 x_elf38) u4)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 x_elf38) u4))))) = mz"
			'(wrImg_plD wrImg_e820 wrImg_e824 (Tadd01 pZeroNat)))
		(theorem F wrImg_e826 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 x_elf38) u4)) = mz"
			'wrImg_e825)
		(theorem F wrImg_e827 ()
			#"(pAdd (pAdd (Tb0 x_elf38) u4) u2) = (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e818 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat58 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat29 pZeroNat) (Tb1eq (Tadd0 wrImg_nat29)))))))
		(theorem F wrImg_nat118 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(gd0 wrImg_nat59))
		(theorem F wrImg_e829 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 x_elf38) u4) u2)) = mz"
			'(wrImg_rd Lid wrImg_nat118 pZeroNat
				(lit_left
					(lit_right wrImg_nat14
						(Teqtr (Taddb00 wrImg_nat52 wrImg_nat7)
							(Tb0eq
								(Teqtr (Taddb01 wrImg_nat26 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat13 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat6 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat6)) (Tsucb0 wrImg_nat3))))))))))
						(lit_right wrImg_nat6
							(Teqtr (Taddb00 wrImg_nat4 wrImg_nat3)
								(Tb0eq (Teqtr (Taddb01 wrImg_nat2 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1)))))))
							(lit_right wrImg_nat2
								(Teqtr (Taddb00 wrImg_nat2 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1)))))
								(lit_right pZeroNat (Tadd0 wrImg_nat2) (lit_left lit_hitOne)))))) wrImg_e827))
		(theorem F wrImg_e830 ()
			#"(ms (pAdd (pAdd (Tb0 x_elf38) u4) u2)) = (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e827) (Tsucb0 wrImg_nat59)))
		(theorem F wrImg_e831 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 x_elf38) u4) u2))) = mz"
			'(wrImg_rd Lid wrImg_nat119 pZeroNat
				(lit_left
					(lit_right wrImg_nat15
						(Teqtr (Taddb01 wrImg_nat52 wrImg_nat7)
							(Tb1eq
								(Teqtr (Taddb01 wrImg_nat26 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat13 wrImg_nat1) (Tb1eq (Teqtr (Taddb11 wrImg_nat6 pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd0 wrImg_nat6)) (Tsucb0 wrImg_nat3))))))))))
						(lit_right wrImg_nat7
							(Teqtr (Taddb01 wrImg_nat4 wrImg_nat3)
								(Tb1eq (Teqtr (Taddb01 wrImg_nat2 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1)))))))
							(lit_right wrImg_nat3
								(Teqtr (Taddb01 wrImg_nat2 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1)))))
								(lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))
				wrImg_e830))
		(theorem F wrImg_e832 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 x_elf38) u4) u2)))) = mz"
			'(wrImg_tmD (La1i wrImg_e296) wrImg_e831 (Tmul0 wrImg_nat256)))
		(theorem F wrImg_e833 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 x_elf38) u4) u2)) (pMul u100 (x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 x_elf38) u4) u2))))) = mz"
			'(wrImg_plD wrImg_e829 wrImg_e832 (Tadd01 pZeroNat)))
		(theorem F wrImg_e834 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 x_elf38) u4) u2)) = mz"
			'wrImg_e833)
		(theorem F wrImg_e835 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 x_elf38) u4) u2))) = mz"
			'(wrImg_tmD (La1i wrImg_e302) wrImg_e834 (Tmul0 wrImg_nat65536)))
		(theorem F wrImg_e836 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 x_elf38) u4)) (pMul u10000 (x_elfHalf (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 x_elf38) u4) u2)))) = mz"
			'(wrImg_plD wrImg_e826 wrImg_e835 (Tadd01 pZeroNat)))
		(theorem F wrImg_e837 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 x_elf38) u4)) = mz"
			'wrImg_e836)
		(theorem F wrImg_e838 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 x_elf38) u4))) = mz"
			'(wrImg_tmD (La1i wrImg_e314) wrImg_e837 (Tmul0 wrImg_nat4294967296)))
		(theorem F wrImg_e839 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (pAdd (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 x_elf38)) (pMul u100000000 (x_elfWord (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 x_elf38) u4)))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))"
			'(wrImg_plD wrImg_e817 wrImg_e838 (Tadd0 wrImg_nat4096)))
		(theorem F wrImg_e840 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 x_elf38)) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))"
			'wrImg_e839)
		(theorem F wrImg_e841 ()
			#"u1000 = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz)))))))))))))"
			'mEqId)
		(theorem F wrImg_e842 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 x_elf38)) = u1000)"
			'(wrImg_eqD wrImg_e840 (La1i wrImg_e841)))
		(theorem F wrImg_e843 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2)))))) = u400000) /\ ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 x_elf38)) = u1000))"
			'(iand wrImg_e796 wrImg_e842))
		(theorem F wrImg_e844 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (((((x_elfWord (bytes_cat (wr_header S) x_elf78 R) u40) = u1) /\ ((x_elfWord (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb1 u8)))) = (Tb1 u2))) /\ (((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 u4))))) = mz) /\ ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u2)))))) = u400000))) /\ (((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 u2)))))) = u400000) /\ ((x_elfQuad (bytes_cat (wr_header S) x_elf78 R) (Tb0 x_elf38)) = u1000)))"
			'(iand wrImg_e751 wrImg_e843))
		(theorem F wrImg_e845 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> (x_elfSegment (bytes_cat (wr_header S) x_elf78 R))"
			'wrImg_e844)
		(theorem F wrImg_segment ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_elfSegment (bytes_cat (wr_header S) x_elf78 R)"
			'wrImg_e845)
		(theorem F wrImg_e847 ()
			#"(Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) = (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(Tb0eq wrImg_e526))
		(theorem F wrImg_filesz0 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) = (wr_lo S)"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat96 pTheNat
					(lit_left
						(lit_left
							(lit_right pZeroNat (Tadd0 wrImg_nat96)
								(lit_left (lit_left (lit_left lit_hitOne)))))) wrImg_e847)))
		(theorem F wrImg_e849 ()
			#"(ms (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) = (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e847) (Tsucb0 wrImg_nat48)))
		(theorem F wrImg_nat97 () #"pNat (Tb1 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 wrImg_nat48))
		(theorem F wrImg_filesz1 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1))))))) = (wr_lo (wr_hi S))"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat97 pTheNat
					(lit_left
						(lit_left
							(lit_right wrImg_nat1
								(Teqtr (Taddb01 wrImg_nat48 pZeroNat) (Tb1eq (Tadd0 wrImg_nat48)))
								(lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))
					wrImg_e849)))
		(theorem F wrImg_e852 ()
			#"(pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) u2) = (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e847 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat48 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat24 pZeroNat) (Tb1eq (Tadd0 wrImg_nat24)))))))
		(theorem F wrImg_nat98 () #"pNat (Tb0 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 wrImg_nat49))
		(theorem F wrImg_filesz2 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) u2) = (wr_lo (wr_hi (wr_hi S)))"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat98 pTheNat
					(lit_left
						(lit_left
							(lit_right wrImg_nat2
								(Teqtr (Taddb00 wrImg_nat48 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat24 pZeroNat) (Tb1eq (Tadd0 wrImg_nat24)))))
								(lit_left (lit_right pZeroNat (Tadd0 wrImg_nat2) (lit_left lit_hitOne))))))
					wrImg_e852)))
		(theorem F wrImg_e855 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) u2)) = (Tb1 (Tb1 (Tb0 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e852) (Tsucb0 wrImg_nat49)))
		(theorem F wrImg_filesz3 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) u2)) = (wr_lo (wr_hi (wr_hi (wr_hi S))))"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat99 pTheNat
					(lit_left
						(lit_left
							(lit_right wrImg_nat3
								(Teqtr (Taddb01 wrImg_nat48 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat24 pZeroNat) (Tb1eq (Tadd0 wrImg_nat24)))))
								(lit_left (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))
					wrImg_e855)))
		(theorem F wrImg_e857 ()
			#"(pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) u4) = (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e847 wrImg_e270
				(Teqtr (Taddb00 wrImg_nat48 wrImg_nat2)
					(Tb0eq
						(Teqtr (Taddb00 wrImg_nat24 wrImg_nat1)
							(Tb0eq (Teqtr (Taddb01 wrImg_nat12 pZeroNat) (Tb1eq (Tadd0 wrImg_nat12)))))))))
		(theorem F wrImg_nat100 () #"pNat (Tb0 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 wrImg_nat50))
		(theorem F wrImg_filesz4 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) u4) = (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi S)))))"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat100 pTheNat
					(lit_left
						(lit_left
							(lit_right wrImg_nat4
								(Teqtr (Taddb00 wrImg_nat48 wrImg_nat2) (Tb0eq (Teqtr (Taddb00 wrImg_nat24 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat12 pZeroNat) (Tb1eq (Tadd0 wrImg_nat12)))))))
								(lit_right pZeroNat (Tadd0 wrImg_nat4) (lit_left (lit_left lit_hitOne))))))
					wrImg_e857)))
		(theorem F wrImg_e860 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) u4)) = (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e857) (Tsucb0 wrImg_nat50)))
		(theorem F wrImg_nat101 () #"pNat (Tb1 (Tb0 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 wrImg_nat50))
		(theorem F wrImg_filesz5 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) u4)) = (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi S))))))"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat101 pTheNat
					(lit_left
						(lit_left
							(lit_right wrImg_nat5
								(Teqtr (Taddb01 wrImg_nat48 wrImg_nat2) (Tb1eq (Teqtr (Taddb00 wrImg_nat24 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat12 pZeroNat) (Tb1eq (Tadd0 wrImg_nat12)))))))
								(lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat2 pZeroNat) (Tb1eq (Tadd0 wrImg_nat2))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))
					wrImg_e860)))
		(theorem F wrImg_e863 ()
			#"(pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) u4) u2) = (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e857 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat50 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat25 pZeroNat) (Tb1eq (Tadd0 wrImg_nat25)))))))
		(theorem F wrImg_nat102 () #"pNat (Tb0 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 wrImg_nat51))
		(theorem F wrImg_filesz6 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) u4) u2) = (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi S)))))))"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat102 pTheNat
					(lit_left
						(lit_left
							(lit_right wrImg_nat6
								(Teqtr (Taddb00 wrImg_nat48 wrImg_nat3) (Tb0eq (Teqtr (Taddb01 wrImg_nat24 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat12 pZeroNat) (Tb1eq (Tadd0 wrImg_nat12)))))))
								(lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat2 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1))))) (lit_right pZeroNat (Tadd0 wrImg_nat2) (lit_left lit_hitOne))))))
					wrImg_e863)))
		(theorem F wrImg_e866 ()
			#"(ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) u4) u2)) = (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e863) (Tsucb0 wrImg_nat51)))
		(theorem F wrImg_nat103 () #"pNat (Tb1 (Tb1 (Tb1 (Tb0 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 wrImg_nat51))
		(theorem F wrImg_filesz7 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 u1)))))) u4) u2)) = (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi S)))))))"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat103 pTheNat
					(lit_left
						(lit_left
							(lit_right wrImg_nat7
								(Teqtr (Taddb01 wrImg_nat48 wrImg_nat3) (Tb1eq (Teqtr (Taddb01 wrImg_nat24 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat12 pZeroNat) (Tb1eq (Tadd0 wrImg_nat12)))))))
								(lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat2 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1))))) (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))
					wrImg_e866)))
		(theorem F wrImg_filesz ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_elfFilesz (bytes_cat (wr_header S) x_elf78 R) = pAdd (pAdd (pAdd (wr_lo S) (pMul u100 (wr_lo (wr_hi S)))) (pMul u10000 (pAdd (wr_lo (wr_hi (wr_hi S))) (pMul u100 (wr_lo (wr_hi (wr_hi (wr_hi S)))))))) (pMul u100000000 (pAdd (pAdd (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi S))))) (pMul u100 (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi S)))))))) (pMul u10000 (pAdd (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi S))))))) (pMul u100 (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi S))))))))))))"
			'(wrImg_quadD wrImg_filesz0 wrImg_filesz1 wrImg_filesz2 wrImg_filesz3 wrImg_filesz4 wrImg_filesz5
				wrImg_filesz6 wrImg_filesz7))
		(theorem F wrImg_e870 ()
			#"(Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) = (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(Tb0eq wrImg_e553))
		(theorem F wrImg_nat104 () #"pNat (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 wrImg_nat52))
		(theorem F wrImg_memsz0 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) = (wr_lo S)"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat104 pTheNat
					(lit_left
						(lit_right pZeroNat (Tadd0 wrImg_nat104)
							(lit_left (lit_left (lit_left (lit_left lit_hitOne)))))) wrImg_e870)))
		(theorem F wrImg_e873 ()
			#"(ms (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1))))))) = (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e870) (Tsucb0 wrImg_nat52)))
		(theorem F wrImg_nat105 () #"pNat (Tb1 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 wrImg_nat52))
		(theorem F wrImg_memsz1 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (ms (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1))))))) = (wr_lo (wr_hi S))"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat105 pTheNat
					(lit_left
						(lit_right wrImg_nat1
							(Teqtr (Taddb01 wrImg_nat52 pZeroNat) (Tb1eq (Tadd0 wrImg_nat52)))
							(lit_left (lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))
					wrImg_e873)))
		(theorem F wrImg_e876 ()
			#"(pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) u2) = (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e870 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat52 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat26 pZeroNat) (Tb1eq (Tadd0 wrImg_nat26)))))))
		(theorem F wrImg_nat106 () #"pNat (Tb0 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 wrImg_nat53))
		(theorem F wrImg_memsz2 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) u2) = (wr_lo (wr_hi (wr_hi S)))"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat106 pTheNat
					(lit_left
						(lit_right wrImg_nat2
							(Teqtr (Taddb00 wrImg_nat52 wrImg_nat1)
								(Tb0eq (Teqtr (Taddb01 wrImg_nat26 pZeroNat) (Tb1eq (Tadd0 wrImg_nat26)))))
							(lit_left (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat2) (lit_left lit_hitOne))))))
					wrImg_e876)))
		(theorem F wrImg_e879 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) u2)) = (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e876) (Tsucb0 wrImg_nat53)))
		(theorem F wrImg_nat107 () #"pNat (Tb1 (Tb1 (Tb0 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 wrImg_nat53))
		(theorem F wrImg_memsz3 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) u2)) = (wr_lo (wr_hi (wr_hi (wr_hi S))))"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat107 pTheNat
					(lit_left
						(lit_right wrImg_nat3
							(Teqtr (Taddb01 wrImg_nat52 wrImg_nat1)
								(Tb1eq (Teqtr (Taddb01 wrImg_nat26 pZeroNat) (Tb1eq (Tadd0 wrImg_nat26)))))
							(lit_left
								(lit_left (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))
					wrImg_e879)))
		(theorem F wrImg_e882 ()
			#"(pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) u4) = (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e870 wrImg_e270
				(Teqtr (Taddb00 wrImg_nat52 wrImg_nat2)
					(Tb0eq
						(Teqtr (Taddb00 wrImg_nat26 wrImg_nat1)
							(Tb0eq (Teqtr (Taddb01 wrImg_nat13 pZeroNat) (Tb1eq (Tadd0 wrImg_nat13)))))))))
		(theorem F wrImg_nat108 () #"pNat (Tb0 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 wrImg_nat54))
		(theorem F wrImg_memsz4 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) u4) = (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi S)))))"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat108 pTheNat
					(lit_left
						(lit_right wrImg_nat4
							(Teqtr (Taddb00 wrImg_nat52 wrImg_nat2)
								(Tb0eq (Teqtr (Taddb00 wrImg_nat26 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat13 pZeroNat) (Tb1eq (Tadd0 wrImg_nat13)))))))
							(lit_left (lit_right pZeroNat (Tadd0 wrImg_nat4) (lit_left (lit_left lit_hitOne))))))
					wrImg_e882)))
		(theorem F wrImg_e885 ()
			#"(ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) u4)) = (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e882) (Tsucb0 wrImg_nat54)))
		(theorem F wrImg_nat109 () #"pNat (Tb1 (Tb0 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 wrImg_nat54))
		(theorem F wrImg_memsz5 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) u4)) = (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi S))))))"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat109 pTheNat
					(lit_left
						(lit_right wrImg_nat5
							(Teqtr (Taddb01 wrImg_nat52 wrImg_nat2)
								(Tb1eq (Teqtr (Taddb00 wrImg_nat26 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat13 pZeroNat) (Tb1eq (Tadd0 wrImg_nat13)))))))
							(lit_left
								(lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat2 pZeroNat) (Tb1eq (Tadd0 wrImg_nat2))) (lit_left (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))
					wrImg_e885)))
		(theorem F wrImg_e888 ()
			#"(pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) u4) u2) = (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(wrImg_pl wrImg_e882 wrImg_e268
				(Teqtr (Taddb00 wrImg_nat54 wrImg_nat1)
					(Tb0eq (Teqtr (Taddb01 wrImg_nat27 pZeroNat) (Tb1eq (Tadd0 wrImg_nat27)))))))
		(theorem F wrImg_nat110 () #"pNat (Tb0 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd0 wrImg_nat55))
		(theorem F wrImg_memsz6 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) u4) u2) = (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi S)))))))"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat110 pTheNat
					(lit_left
						(lit_right wrImg_nat6
							(Teqtr (Taddb00 wrImg_nat52 wrImg_nat3)
								(Tb0eq (Teqtr (Taddb01 wrImg_nat26 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat13 pZeroNat) (Tb1eq (Tadd0 wrImg_nat13)))))))
							(lit_left
								(lit_right wrImg_nat2 (Teqtr (Taddb00 wrImg_nat2 wrImg_nat1) (Tb0eq (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1))))) (lit_right pZeroNat (Tadd0 wrImg_nat2) (lit_left lit_hitOne))))))
					wrImg_e888)))
		(theorem F wrImg_e891 ()
			#"(ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) u4) u2)) = (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(Teqtr (Tsuceq wrImg_e888) (Tsucb0 wrImg_nat55)))
		(theorem F wrImg_nat111 () #"pNat (Tb1 (Tb1 (Tb1 (Tb1 (Tb0 (Tb1 (Tb1 mz)))))))"
			'(gd1 wrImg_nat55))
		(theorem F wrImg_memsz7 ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_at (bytes_cat (wr_header S) x_elf78 R) (ms (pAdd (pAdd (Tb0 (Tb0 (Tb0 (Tb1 (Tb0 (Tb1 u1)))))) u4) u2)) = (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi S)))))))"
			(with-dummies (aux1)
				'(wrImg_rd Lid wrImg_nat111 pTheNat
					(lit_left
						(lit_right wrImg_nat7
							(Teqtr (Taddb01 wrImg_nat52 wrImg_nat3)
								(Tb1eq (Teqtr (Taddb01 wrImg_nat26 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat13 pZeroNat) (Tb1eq (Tadd0 wrImg_nat13)))))))
							(lit_left
								(lit_right wrImg_nat3 (Teqtr (Taddb01 wrImg_nat2 wrImg_nat1) (Tb1eq (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1))))) (lit_right wrImg_nat1 (Teqtr (Taddb01 wrImg_nat1 pZeroNat) (Tb1eq (Tadd0 wrImg_nat1))) (lit_right pZeroNat (Tadd0 wrImg_nat1) lit_hitOne))))))
					wrImg_e891)))
		(theorem F wrImg_memsz ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_elfMemsz (bytes_cat (wr_header S) x_elf78 R) = pAdd (pAdd (pAdd (wr_lo S) (pMul u100 (wr_lo (wr_hi S)))) (pMul u10000 (pAdd (wr_lo (wr_hi (wr_hi S))) (pMul u100 (wr_lo (wr_hi (wr_hi (wr_hi S)))))))) (pMul u100000000 (pAdd (pAdd (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi S))))) (pMul u100 (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi S)))))))) (pMul u10000 (pAdd (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi S))))))) (pMul u100 (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi S))))))))))))"
			'(wrImg_quadD wrImg_memsz0 wrImg_memsz1 wrImg_memsz2 wrImg_memsz3 wrImg_memsz4 wrImg_memsz5
				wrImg_memsz6 wrImg_memsz7))
		# generated by gen_image.py: end
		(theorem F wr_headerSeq ((S class)) #"pNat S -> paLT S word_mod64 -> bytes_seq (wr_header S) x_elf78"
			'(exp @ mpbid (La1i (xSqCong wrImg_sum120)) @ sylc bytes_catSeq
				(mpbid (La1i (xSqCong wrImg_sum104))
					(sylc bytes_catSeq (La1i wrImg_ehdrSeq) (sylc wr_le64Seq anl anr)))
				(mpbid (La1i (xSqCong wrImg_sum16))
					(sylc bytes_catSeq (sylc wr_le64Seq anl anr) (La1i wrImg_alignSeq)))))
		(theorem F wr_sizeNat ((T N D class)) #"pNat N -> pNat (wr_size T N D)"
			(with-dummies (aux1) '(sylc pAddNat (La1i x_elf78Nat) (sylc pAddNat wr_offNat (La1i pTheNat)))))
		(theorem F wrImg_okSize ((T V F N D class)) #"wr_ok T V F N D -> pNat (wr_size T N D)"
			(with-dummies (aux1) '(Lsyl wr_sizeNat (Lsyl anl anll))))
		(theorem F pub wr_imageSeq ((T V F N D class))
			#"wr_ok T V F N D -> bytes_seq (wr_image T V F N D) (wr_size T N D)"
			(with-dummies (aux1)
				'(sylc bytes_catSeq
					(sylc wr_headerSeq wrImg_okSize
						(Lmpd (La1i wrImg_ltSize) (sylc ordTrans wrImg_okSize anrr)))
					(sylc bytes_catSeq (Lmpd (La1i (orl mEqId)) (sylc wr_codeSeq anll (Lsyl anl anll))) anrl))))
		(theorem F wrImg_offPos ((T N class)) #"pNat N -> ~ N = mz -> paLT mz (wr_off T N)"
			'(exp @ !! opsUse d (sylc ordNonzero anl anr) @ mpbird
				(Lsyl ordLtCongR @ mEqTrd
					(mEqTrd
						(Lsyl wrImg_offCong @ opsSym @ mEqTrd
							(Lsyl Tsuceq (opsSym (Dadd01 (Lsyl indNatCv anrl))))
							(mEqTrd (opsSym (DaddS1 (La1i pZeroNat) (Lsyl indNatCv anrl))) anrr))
						(Lsyl wr_offSucc (Lsyl indNatCv anrl)))
					(Daddcom (Lsyl wr_offNat (Lsyl indNatCv anrl)) (La1i wr_insLenNat)))
				(bytes_catBoundA (Lsyl wr_offNat (Lsyl indNatCv anrl)) (La1i pZeroNat)
					(La1i (ordTrans pZeroNat wrImg_lt01 wr_insLenPos)))))
		(theorem F wrImg_range ((T V F N D class)) #"wr_ok T V F N D -> x_elfRange (wr_image T V F N D)"
			(with-dummies (aux1 aux2)
				'(iand
					(mpbird (Lsyl ordLtCongR (Lsyl x_seqLength wr_imageSeq)) @ Lsyl
						(bi1i (word_ltCongL (Tadd0 x_elf78Nat))) @ bytes_shiftLt (La1i x_elf78Nat)
						(La1i pZeroNat) @ bytes_catBoundA (La1i pTheNat) (La1i pZeroNat) @ sylc wrImg_offPos
						(Lsyl anl anll) anlr)
					(orld @ mpbird (Lsyl word_ltCongL (Taddeq2d (Lsyl x_seqLength wr_imageSeq))) @ Lmpd
						(La1i wrImg_ltAddr)
						(sylc ordTrans (sylc pAddNat (La1i tu400000) wrImg_okSize)
							(bytes_shiftLt (La1i tu400000) wrImg_okSize anrr))))))
		(theorem F wrImg_le64
			((M S A class)
				(h
					#"bytes_seq M S -> A = pAdd (pAdd (pAdd (wr_lo S) (pMul u100 (wr_lo (wr_hi S)))) (pMul u10000 (pAdd (wr_lo (wr_hi (wr_hi S))) (pMul u100 (wr_lo (wr_hi (wr_hi (wr_hi S)))))))) (pMul u100000000 (pAdd (pAdd (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi S))))) (pMul u100 (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi S)))))))) (pMul u10000 (pAdd (wr_lo (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi S))))))) (pMul u100 (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi (wr_hi S))))))))))))"))
			#"bytes_seq M S -> A = S"
			(with-dummies (aux1 aux2 aux3 aux4 aux5 aux6 aux7 aux8)
				'(mEqTrd h @ mEqTrd
					(La1i (wr_quad pTheNat pTheNat pTheNat pTheNat pTheNat pTheNat pTheNat pTheNat)) @ Lsyl
					wr_le64Value xSqNat)))
		(theorem F wrImg_extent ((S R class))
			#"bytes_seq (bytes_cat (wr_header S) x_elf78 R) S -> x_elfFilesz (bytes_cat (wr_header S) x_elf78 R) = x_len (bytes_cat (wr_header S) x_elf78 R) /\ x_elfMemsz (bytes_cat (wr_header S) x_elf78 R) = x_len (bytes_cat (wr_header S) x_elf78 R)"
			'(iand (wrImg_eqD (wrImg_le64 wrImg_filesz) x_seqLength)
				(wrImg_eqD (wrImg_le64 wrImg_memsz) x_seqLength)))
		(theorem F pub wr_imageElf ((T V F N D class)) #"wr_ok T V F N D -> x_elf (wr_image T V F N D)"
			'(Lmpd (Lsyl anr (Lsyl wrImg_extent wr_imageSeq)) @ Lmpd
				(Lsyl anl (Lsyl wrImg_extent wr_imageSeq)) @ Lmpd (Lsyl wrImg_segment wr_imageSeq) @ Lmpd
				(Lsyl wrImg_table wr_imageSeq) @ Lmpd (Lsyl wrImg_main wr_imageSeq) @ Lmpd wrImg_range @ Lmpd
				(Lsyl x_seqView wr_imageSeq) (La1i x_elfRecognize)))))
