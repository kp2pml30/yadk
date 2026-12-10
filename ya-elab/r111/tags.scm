# Transpiled from tags.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (r111 tags)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (r111 yair word) F) yair/word:))
	(export F)
	(begin
		(define F (unit "tags.mm1"))
		(import-unit F yair/word:F)
		(frozen F "out/frozen/r111-ring.mmu" "../work/R0.2c/transport/ring.mm0")
		(set-option F extra-args refine-extra-args)
		(frozen F "out/frozen/r111-graph.mmu" "../work/R0.2c/word/graph.mm0")
		(set-option F extra-args refine-extra-args)
		(theorem F word_setOfNat ((A class) (bound x set) (h #"pNat A")) #"E. x x = A"
			'(!! eximi x anr h))
		(theorem F word_neSucc ((A B class) (ha #"pNat A") (hb #"pNat B") (ne #"~ A = B")) #"~ ms A = ms B"
			'(mtbir (pPeano2 ha hb) ne))
		(theorem F pub word_tag0Nat () #"pNat cz"
			(fresh 'pZeroNat))
		(theorem F pub word_tag0Set ((bound x set)) #"E. x x = cz"
			(fresh '(word_setOfNat word_tag0Nat)))
		(theorem F pub word_tag1Nat () #"pNat c1"
			(fresh '(pSuccNat word_tag0Nat)))
		(theorem F pub word_tag1Set ((bound x set)) #"E. x x = c1"
			(fresh '(word_setOfNat word_tag1Nat)))
		(theorem F pub word_tag2Nat () #"pNat c2"
			(fresh '(pSuccNat word_tag1Nat)))
		(theorem F pub word_tag2Set ((bound x set)) #"E. x x = c2"
			(fresh '(word_setOfNat word_tag2Nat)))
		(theorem F pub word_tag3Nat () #"pNat c3"
			(fresh '(pSuccNat word_tag2Nat)))
		(theorem F pub word_tag3Set ((bound x set)) #"E. x x = c3"
			(fresh '(word_setOfNat word_tag3Nat)))
		(theorem F pub word_tag4Nat () #"pNat c4"
			(fresh '(pSuccNat word_tag3Nat)))
		(theorem F pub word_tag4Set ((bound x set)) #"E. x x = c4"
			(fresh '(word_setOfNat word_tag4Nat)))
		(theorem F pub word_tag5Nat () #"pNat c5"
			(fresh '(pSuccNat word_tag4Nat)))
		(theorem F pub word_tag5Set ((bound x set)) #"E. x x = c5"
			(fresh '(word_setOfNat word_tag5Nat)))
		(theorem F pub word_tag6Nat () #"pNat c6"
			(fresh '(pSuccNat word_tag5Nat)))
		(theorem F pub word_tag6Set ((bound x set)) #"E. x x = c6"
			(fresh '(word_setOfNat word_tag6Nat)))
		(theorem F pub word_tag7Nat () #"pNat c7"
			(fresh '(pSuccNat word_tag6Nat)))
		(theorem F pub word_tag7Set ((bound x set)) #"E. x x = c7"
			(fresh '(word_setOfNat word_tag7Nat)))
		(theorem F pub word_tag8Nat () #"pNat c8"
			(fresh '(pSuccNat word_tag7Nat)))
		(theorem F pub word_tag8Set ((bound x set)) #"E. x x = c8"
			(fresh '(word_setOfNat word_tag8Nat)))
		(def F local word_tag9 () class #"cS c8")
		(theorem F word_tag9Nat () #"pNat word_tag9"
			(fresh '(pSuccNat word_tag8Nat)))
		(def F local word_tag10 () class #"cS word_tag9")
		(theorem F word_tag10Nat () #"pNat word_tag10"
			(fresh '(pSuccNat word_tag9Nat)))
		(def F local word_tag11 () class #"cS word_tag10")
		(theorem F word_tag11Nat () #"pNat word_tag11"
			(fresh '(pSuccNat word_tag10Nat)))
		(def F local word_tag12 () class #"cS word_tag11")
		(theorem F word_tag12Nat () #"pNat word_tag12"
			(fresh '(pSuccNat word_tag11Nat)))
		(def F local word_tag13 () class #"cS word_tag12")
		(theorem F word_tag13Nat () #"pNat word_tag13"
			(fresh '(pSuccNat word_tag12Nat)))
		(def F local word_tag14 () class #"cS word_tag13")
		(theorem F word_tag14Nat () #"pNat word_tag14"
			(fresh '(pSuccNat word_tag13Nat)))
		(def F local word_tag15 () class #"cS word_tag14")
		(theorem F word_tag15Nat () #"pNat word_tag15"
			(fresh '(pSuccNat word_tag14Nat)))
		(def F local word_tag16 () class #"cS word_tag15")
		(theorem F word_tag16Nat () #"pNat word_tag16"
			(fresh '(pSuccNat word_tag15Nat)))
		(def F local word_tag17 () class #"cS word_tag16")
		(theorem F word_tag17Nat () #"pNat word_tag17"
			(fresh '(pSuccNat word_tag16Nat)))
		(def F local word_tag18 () class #"cS word_tag17")
		(theorem F word_tag18Nat () #"pNat word_tag18"
			(fresh '(pSuccNat word_tag17Nat)))
		(def F local word_tag19 () class #"cS word_tag18")
		(theorem F word_tag19Nat () #"pNat word_tag19"
			(fresh '(pSuccNat word_tag18Nat)))
		(def F local word_tag20 () class #"cS word_tag19")
		(theorem F word_tag20Nat () #"pNat word_tag20"
			(fresh '(pSuccNat word_tag19Nat)))
		(def F local word_tag21 () class #"cS word_tag20")
		(theorem F word_tag21Nat () #"pNat word_tag21"
			(fresh '(pSuccNat word_tag20Nat)))
		(def F local word_tag22 () class #"cS word_tag21")
		(theorem F word_tag22Nat () #"pNat word_tag22"
			(fresh '(pSuccNat word_tag21Nat)))
		(def F local word_tag23 () class #"cS word_tag22")
		(theorem F word_tag23Nat () #"pNat word_tag23"
			(fresh '(pSuccNat word_tag22Nat)))
		(def F local word_tag24 () class #"cS word_tag23")
		(theorem F word_tag24Nat () #"pNat word_tag24"
			(fresh '(pSuccNat word_tag23Nat)))
		(def F local word_tag25 () class #"cS word_tag24")
		(theorem F word_tag25Nat () #"pNat word_tag25"
			(fresh '(pSuccNat word_tag24Nat)))
		(def F local word_tag26 () class #"cS word_tag25")
		(theorem F word_tag26Nat () #"pNat word_tag26"
			(fresh '(pSuccNat word_tag25Nat)))
		(def F local word_tag27 () class #"cS word_tag26")
		(theorem F word_tag27Nat () #"pNat word_tag27"
			(fresh '(pSuccNat word_tag26Nat)))
		(def F local word_tag28 () class #"cS word_tag27")
		(theorem F word_tag28Nat () #"pNat word_tag28"
			(fresh '(pSuccNat word_tag27Nat)))
		(def F local word_tag29 () class #"cS word_tag28")
		(theorem F word_tag29Nat () #"pNat word_tag29"
			(fresh '(pSuccNat word_tag28Nat)))
		(def F local word_tag30 () class #"cS word_tag29")
		(theorem F word_tag30Nat () #"pNat word_tag30"
			(fresh '(pSuccNat word_tag29Nat)))
		(def F local word_tag31 () class #"cS word_tag30")
		(theorem F word_tag31Nat () #"pNat word_tag31"
			(fresh '(pSuccNat word_tag30Nat)))
		(def F local word_tag32 () class #"cS word_tag31")
		(theorem F word_tag32Nat () #"pNat word_tag32"
			(fresh '(pSuccNat word_tag31Nat)))
		(def F local word_tag33 () class #"cS word_tag32")
		(theorem F word_tag33Nat () #"pNat word_tag33"
			(fresh '(pSuccNat word_tag32Nat)))
		(def F local word_tag34 () class #"cS word_tag33")
		(theorem F word_tag34Nat () #"pNat word_tag34"
			(fresh '(pSuccNat word_tag33Nat)))
		(def F local word_tag35 () class #"cS word_tag34")
		(theorem F word_tag35Nat () #"pNat word_tag35"
			(fresh '(pSuccNat word_tag34Nat)))
		(def F local word_tag36 () class #"cS word_tag35")
		(theorem F word_tag36Nat () #"pNat word_tag36"
			(fresh '(pSuccNat word_tag35Nat)))
		(def F local word_tag37 () class #"cS word_tag36")
		(theorem F word_tag37Nat () #"pNat word_tag37"
			(fresh '(pSuccNat word_tag36Nat)))
		(def F local word_tag38 () class #"cS word_tag37")
		(theorem F word_tag38Nat () #"pNat word_tag38"
			(fresh '(pSuccNat word_tag37Nat)))
		(def F local word_tag39 () class #"cS word_tag38")
		(theorem F word_tag39Nat () #"pNat word_tag39"
			(fresh '(pSuccNat word_tag38Nat)))
		(def F local word_tag40 () class #"cS word_tag39")
		(theorem F word_tag40Nat () #"pNat word_tag40"
			(fresh '(pSuccNat word_tag39Nat)))
		(def F local word_tag41 () class #"cS word_tag40")
		(theorem F word_tag41Nat () #"pNat word_tag41"
			(fresh '(pSuccNat word_tag40Nat)))
		(def F local word_tag42 () class #"cS word_tag41")
		(theorem F word_tag42Nat () #"pNat word_tag42"
			(fresh '(pSuccNat word_tag41Nat)))
		(def F local word_tag43 () class #"cS word_tag42")
		(theorem F word_tag43Nat () #"pNat word_tag43"
			(fresh '(pSuccNat word_tag42Nat)))
		(def F local word_tag44 () class #"cS word_tag43")
		(theorem F word_tag44Nat () #"pNat word_tag44"
			(fresh '(pSuccNat word_tag43Nat)))
		(def F local word_tag45 () class #"cS word_tag44")
		(theorem F word_tag45Nat () #"pNat word_tag45"
			(fresh '(pSuccNat word_tag44Nat)))
		(def F local word_tag46 () class #"cS word_tag45")
		(theorem F word_tag46Nat () #"pNat word_tag46"
			(fresh '(pSuccNat word_tag45Nat)))
		(def F local word_tag47 () class #"cS word_tag46")
		(theorem F word_tag47Nat () #"pNat word_tag47"
			(fresh '(pSuccNat word_tag46Nat)))
		(def F local word_tag48 () class #"cS word_tag47")
		(theorem F word_tag48Nat () #"pNat word_tag48"
			(fresh '(pSuccNat word_tag47Nat)))
		(def F local word_tag49 () class #"cS word_tag48")
		(theorem F word_tag49Nat () #"pNat word_tag49"
			(fresh '(pSuccNat word_tag48Nat)))
		(def F local word_tag50 () class #"cS word_tag49")
		(theorem F word_tag50Nat () #"pNat word_tag50"
			(fresh '(pSuccNat word_tag49Nat)))
		(def F local word_tag51 () class #"cS word_tag50")
		(theorem F word_tag51Nat () #"pNat word_tag51"
			(fresh '(pSuccNat word_tag50Nat)))
		(def F local word_tag52 () class #"cS word_tag51")
		(theorem F word_tag52Nat () #"pNat word_tag52"
			(fresh '(pSuccNat word_tag51Nat)))
		(def F local word_tag53 () class #"cS word_tag52")
		(theorem F word_tag53Nat () #"pNat word_tag53"
			(fresh '(pSuccNat word_tag52Nat)))
		(def F local word_tag54 () class #"cS word_tag53")
		(theorem F word_tag54Nat () #"pNat word_tag54"
			(fresh '(pSuccNat word_tag53Nat)))
		(def F local word_tag55 () class #"cS word_tag54")
		(theorem F word_tag55Nat () #"pNat word_tag55"
			(fresh '(pSuccNat word_tag54Nat)))
		(def F local word_tag56 () class #"cS word_tag55")
		(theorem F word_tag56Nat () #"pNat word_tag56"
			(fresh '(pSuccNat word_tag55Nat)))
		(def F local word_tag57 () class #"cS word_tag56")
		(theorem F word_tag57Nat () #"pNat word_tag57"
			(fresh '(pSuccNat word_tag56Nat)))
		(def F local word_tag58 () class #"cS word_tag57")
		(theorem F word_tag58Nat () #"pNat word_tag58"
			(fresh '(pSuccNat word_tag57Nat)))
		(def F local word_tag59 () class #"cS word_tag58")
		(theorem F word_tag59Nat () #"pNat word_tag59"
			(fresh '(pSuccNat word_tag58Nat)))
		(def F local word_tag60 () class #"cS word_tag59")
		(theorem F word_tag60Nat () #"pNat word_tag60"
			(fresh '(pSuccNat word_tag59Nat)))
		(def F local word_tag61 () class #"cS word_tag60")
		(theorem F word_tag61Nat () #"pNat word_tag61"
			(fresh '(pSuccNat word_tag60Nat)))
		(def F local word_tag62 () class #"cS word_tag61")
		(theorem F word_tag62Nat () #"pNat word_tag62"
			(fresh '(pSuccNat word_tag61Nat)))
		(def F local word_tag63 () class #"cS word_tag62")
		(theorem F word_tag63Nat () #"pNat word_tag63"
			(fresh '(pSuccNat word_tag62Nat)))
		(theorem F pub word_tag64Nat () #"pNat c64"
			(fresh '(pSuccNat word_tag63Nat)))
		(theorem F pub word_tag64Set ((bound x set)) #"E. x x = c64"
			(fresh '(word_setOfNat word_tag64Nat)))
		(theorem F pub word_width0Ne1 () #"~ cz = c1"
			(fresh '(mt gSym (pPeano1 word_tag0Nat))))
		(theorem F pub word_width0Ne2 () #"~ cz = c2"
			(fresh '(mt gSym (pPeano1 word_tag1Nat))))
		(theorem F pub word_width0Ne3 () #"~ cz = c3"
			(fresh '(mt gSym (pPeano1 word_tag2Nat))))
		(theorem F pub word_width0Ne4 () #"~ cz = c4"
			(fresh '(mt gSym (pPeano1 word_tag3Nat))))
		(theorem F pub word_width0Ne5 () #"~ cz = c5"
			(fresh '(mt gSym (pPeano1 word_tag4Nat))))
		(theorem F pub word_width0Ne6 () #"~ cz = c6"
			(fresh '(mt gSym (pPeano1 word_tag5Nat))))
		(theorem F pub word_width0Ne7 () #"~ cz = c7"
			(fresh '(mt gSym (pPeano1 word_tag6Nat))))
		(theorem F pub word_width0Ne8 () #"~ cz = c8"
			(fresh '(mt gSym (pPeano1 word_tag7Nat))))
		(theorem F pub word_width1Ne2 () #"~ c1 = c2"
			(fresh '(word_neSucc word_tag0Nat word_tag1Nat (mt gSym (pPeano1 word_tag0Nat)))))
		(theorem F pub word_width1Ne3 () #"~ c1 = c3"
			(fresh '(word_neSucc word_tag0Nat word_tag2Nat (mt gSym (pPeano1 word_tag1Nat)))))
		(theorem F pub word_width1Ne4 () #"~ c1 = c4"
			(fresh '(word_neSucc word_tag0Nat word_tag3Nat (mt gSym (pPeano1 word_tag2Nat)))))
		(theorem F pub word_width1Ne5 () #"~ c1 = c5"
			(fresh '(word_neSucc word_tag0Nat word_tag4Nat (mt gSym (pPeano1 word_tag3Nat)))))
		(theorem F pub word_width1Ne6 () #"~ c1 = c6"
			(fresh '(word_neSucc word_tag0Nat word_tag5Nat (mt gSym (pPeano1 word_tag4Nat)))))
		(theorem F pub word_width1Ne7 () #"~ c1 = c7"
			(fresh '(word_neSucc word_tag0Nat word_tag6Nat (mt gSym (pPeano1 word_tag5Nat)))))
		(theorem F pub word_width1Ne8 () #"~ c1 = c8"
			(fresh '(word_neSucc word_tag0Nat word_tag7Nat (mt gSym (pPeano1 word_tag6Nat)))))
		(theorem F pub word_width1Ne64 () #"~ c1 = c64"
			(fresh '(word_neSucc word_tag0Nat word_tag63Nat (mt gSym (pPeano1 word_tag62Nat)))))
		(theorem F pub word_width2Ne3 () #"~ c2 = c3"
			(fresh
				'(word_neSucc word_tag1Nat word_tag2Nat
					(word_neSucc word_tag0Nat word_tag1Nat (mt gSym (pPeano1 word_tag0Nat))))))
		(theorem F pub word_width2Ne4 () #"~ c2 = c4"
			(fresh
				'(word_neSucc word_tag1Nat word_tag3Nat
					(word_neSucc word_tag0Nat word_tag2Nat (mt gSym (pPeano1 word_tag1Nat))))))
		(theorem F pub word_width2Ne5 () #"~ c2 = c5"
			(fresh
				'(word_neSucc word_tag1Nat word_tag4Nat
					(word_neSucc word_tag0Nat word_tag3Nat (mt gSym (pPeano1 word_tag2Nat))))))
		(theorem F pub word_width2Ne6 () #"~ c2 = c6"
			(fresh
				'(word_neSucc word_tag1Nat word_tag5Nat
					(word_neSucc word_tag0Nat word_tag4Nat (mt gSym (pPeano1 word_tag3Nat))))))
		(theorem F pub word_width2Ne7 () #"~ c2 = c7"
			(fresh
				'(word_neSucc word_tag1Nat word_tag6Nat
					(word_neSucc word_tag0Nat word_tag5Nat (mt gSym (pPeano1 word_tag4Nat))))))
		(theorem F pub word_width2Ne8 () #"~ c2 = c8"
			(fresh
				'(word_neSucc word_tag1Nat word_tag7Nat
					(word_neSucc word_tag0Nat word_tag6Nat (mt gSym (pPeano1 word_tag5Nat))))))
		(theorem F pub word_width3Ne4 () #"~ c3 = c4"
			(fresh
				'(word_neSucc word_tag2Nat word_tag3Nat
					(word_neSucc word_tag1Nat word_tag2Nat
						(word_neSucc word_tag0Nat word_tag1Nat (mt gSym (pPeano1 word_tag0Nat)))))))
		(theorem F pub word_width3Ne5 () #"~ c3 = c5"
			(fresh
				'(word_neSucc word_tag2Nat word_tag4Nat
					(word_neSucc word_tag1Nat word_tag3Nat
						(word_neSucc word_tag0Nat word_tag2Nat (mt gSym (pPeano1 word_tag1Nat)))))))
		(theorem F pub word_width3Ne6 () #"~ c3 = c6"
			(fresh
				'(word_neSucc word_tag2Nat word_tag5Nat
					(word_neSucc word_tag1Nat word_tag4Nat
						(word_neSucc word_tag0Nat word_tag3Nat (mt gSym (pPeano1 word_tag2Nat)))))))
		(theorem F pub word_width3Ne7 () #"~ c3 = c7"
			(fresh
				'(word_neSucc word_tag2Nat word_tag6Nat
					(word_neSucc word_tag1Nat word_tag5Nat
						(word_neSucc word_tag0Nat word_tag4Nat (mt gSym (pPeano1 word_tag3Nat)))))))
		(theorem F pub word_width3Ne8 () #"~ c3 = c8"
			(fresh
				'(word_neSucc word_tag2Nat word_tag7Nat
					(word_neSucc word_tag1Nat word_tag6Nat
						(word_neSucc word_tag0Nat word_tag5Nat (mt gSym (pPeano1 word_tag4Nat)))))))
		(theorem F pub word_width4Ne5 () #"~ c4 = c5"
			(fresh
				'(word_neSucc word_tag3Nat word_tag4Nat
					(word_neSucc word_tag2Nat word_tag3Nat
						(word_neSucc word_tag1Nat word_tag2Nat
							(word_neSucc word_tag0Nat word_tag1Nat (mt gSym (pPeano1 word_tag0Nat))))))))
		(theorem F pub word_width4Ne6 () #"~ c4 = c6"
			(fresh
				'(word_neSucc word_tag3Nat word_tag5Nat
					(word_neSucc word_tag2Nat word_tag4Nat
						(word_neSucc word_tag1Nat word_tag3Nat
							(word_neSucc word_tag0Nat word_tag2Nat (mt gSym (pPeano1 word_tag1Nat))))))))
		(theorem F pub word_width4Ne7 () #"~ c4 = c7"
			(fresh
				'(word_neSucc word_tag3Nat word_tag6Nat
					(word_neSucc word_tag2Nat word_tag5Nat
						(word_neSucc word_tag1Nat word_tag4Nat
							(word_neSucc word_tag0Nat word_tag3Nat (mt gSym (pPeano1 word_tag2Nat))))))))
		(theorem F pub word_width4Ne8 () #"~ c4 = c8"
			(fresh
				'(word_neSucc word_tag3Nat word_tag7Nat
					(word_neSucc word_tag2Nat word_tag6Nat
						(word_neSucc word_tag1Nat word_tag5Nat
							(word_neSucc word_tag0Nat word_tag4Nat (mt gSym (pPeano1 word_tag3Nat))))))))
		(theorem F pub word_width5Ne6 () #"~ c5 = c6"
			(fresh
				'(word_neSucc word_tag4Nat word_tag5Nat
					(word_neSucc word_tag3Nat word_tag4Nat
						(word_neSucc word_tag2Nat word_tag3Nat
							(word_neSucc word_tag1Nat word_tag2Nat
								(word_neSucc word_tag0Nat word_tag1Nat (mt gSym (pPeano1 word_tag0Nat)))))))))
		(theorem F pub word_width5Ne7 () #"~ c5 = c7"
			(fresh
				'(word_neSucc word_tag4Nat word_tag6Nat
					(word_neSucc word_tag3Nat word_tag5Nat
						(word_neSucc word_tag2Nat word_tag4Nat
							(word_neSucc word_tag1Nat word_tag3Nat
								(word_neSucc word_tag0Nat word_tag2Nat (mt gSym (pPeano1 word_tag1Nat)))))))))
		(theorem F pub word_width5Ne8 () #"~ c5 = c8"
			(fresh
				'(word_neSucc word_tag4Nat word_tag7Nat
					(word_neSucc word_tag3Nat word_tag6Nat
						(word_neSucc word_tag2Nat word_tag5Nat
							(word_neSucc word_tag1Nat word_tag4Nat
								(word_neSucc word_tag0Nat word_tag3Nat (mt gSym (pPeano1 word_tag2Nat)))))))))
		(theorem F pub word_width6Ne7 () #"~ c6 = c7"
			(fresh
				'(word_neSucc word_tag5Nat word_tag6Nat
					(word_neSucc word_tag4Nat word_tag5Nat
						(word_neSucc word_tag3Nat word_tag4Nat
							(word_neSucc word_tag2Nat word_tag3Nat
								(word_neSucc word_tag1Nat word_tag2Nat
									(word_neSucc word_tag0Nat word_tag1Nat (mt gSym (pPeano1 word_tag0Nat))))))))))
		(theorem F pub word_width6Ne8 () #"~ c6 = c8"
			(fresh
				'(word_neSucc word_tag5Nat word_tag7Nat
					(word_neSucc word_tag4Nat word_tag6Nat
						(word_neSucc word_tag3Nat word_tag5Nat
							(word_neSucc word_tag2Nat word_tag4Nat
								(word_neSucc word_tag1Nat word_tag3Nat
									(word_neSucc word_tag0Nat word_tag2Nat (mt gSym (pPeano1 word_tag1Nat))))))))))
		(theorem F pub word_width7Ne8 () #"~ c7 = c8"
			(fresh
				'(word_neSucc word_tag6Nat word_tag7Nat
					(word_neSucc word_tag5Nat word_tag6Nat
						(word_neSucc word_tag4Nat word_tag5Nat
							(word_neSucc word_tag3Nat word_tag4Nat
								(word_neSucc word_tag2Nat word_tag3Nat
									(word_neSucc word_tag1Nat word_tag2Nat
										(word_neSucc word_tag0Nat word_tag1Nat
											(mt gSym (pPeano1 word_tag0Nat)))))))))))
		(theorem F pub word_width8Ne64 () #"~ c8 = c64"
			(fresh
				'(word_neSucc word_tag7Nat word_tag63Nat
					(word_neSucc word_tag6Nat word_tag62Nat
						(word_neSucc word_tag5Nat word_tag61Nat
							(word_neSucc word_tag4Nat word_tag60Nat
								(word_neSucc word_tag3Nat word_tag59Nat
									(word_neSucc word_tag2Nat word_tag58Nat
										(word_neSucc word_tag1Nat word_tag57Nat
											(word_neSucc word_tag0Nat word_tag56Nat
												(mt gSym (pPeano1 word_tag55Nat))))))))))))))
