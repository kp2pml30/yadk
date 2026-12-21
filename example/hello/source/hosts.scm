# Transpiled once from R2.3.2-hello/source/hosts.mm1 at ef2e09789300; this is the source
(define-library (example hello source hosts)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (example hello source imageLiterals) F) example/hello/source/imageLiterals:)
		(prefix (only (model linux host contract) F) model/linux/host/contract:))
	(export F)
	(begin
		(define F (unit "example/hello/source/hosts"))
		(import-unit F example/hello/source/imageLiterals:F)
		(import-unit F model/linux/host/contract:F)
		(theorem F out_lt5_12 () #"paLT img_5 img_12"
			'(gLt imgLit_nat6
				(Teqtr (Taddeq1 (Teqtr (Tsucb1 imgLit_nat2) (Tb0eq (Tsucb0 imgLit_nat1))))
					(Teqtr (Taddb00 imgLit_nat3 imgLit_nat3)
						(Tb0eq
							(Teqtr (Taddb11 imgLit_nat1 imgLit_nat1)
								(Tb0eq (Teqtr (Tsuceq (Teqtr (Taddb11 pZeroNat pZeroNat) (Tb0eq (Teqtr (Tsuceq (Tadd01 pZeroNat)) (Teqcom Tb10))))) (Tsucb0 imgLit_nat1)))))))))
		(theorem F pub out_fits5 () #"sys_fits img_5"
			'(ian imgNat5 (ordTrans imgNat5 out_lt5_12 (anr sys_fits12))))
		(theorem F out_natSet ((A class) (bound n set) (h #"pNat A")) #"E. n n = A"
			'(!! eximi n anr h))
		(theorem F pub out_set0 ((bound n set)) #"E. n n = mz"
			'(!! out_natSet n pZeroNat))
		(theorem F pub out_set5 ((bound n set)) #"E. n n = img_5"
			'(!! out_natSet n imgNat5))
		(theorem F pub out_set12 ((bound n set)) #"E. n n = img_12"
			'(!! out_natSet n imgNat12))
		(theorem F out_seqCong ((B M N class)) #"M = N -> (bytes_seq B M <-> bytes_seq B N)"
			(with-dummies (aux1 aux2)
				'(aneq1d @ aneqd (aneqd (aneq1d bNatCong) (!! aleqd i @ imeq1d lit_belowLen))
					(!! aleqd i @ !! aleqd b @ imeq2d @ aneq1d lit_belowLen))))
		(theorem F out_responseAt ((B M N R D class) (h #"sys_response B N R D"))
			#"M = N -> sys_response B M R D"
			'(mpbird
				(aneqd (aneqd out_seqCong (aneqd bNatCong word_ltCongL))
					(oreq1d @ aneq1d @ aneq2d @ oreqd bEq2 ordLtCongR)) (La1i h)))
		(theorem F pub out_helloFull ((n set)) #"n = img_12 -> sys_response img_hello n img_12 img_hello"
			'(out_responseAt (sys_fullExact img_helloSeq sys_fits12)))
		(theorem F pub out_helloZero ((n set)) #"n = img_12 -> sys_response img_hello n mz bytes_empty"
			'(out_responseAt (sys_zeroExact img_helloSeq sys_fits12)))
		(theorem F pub out_helloEintr ((n set))
			#"n = img_12 -> sys_response img_hello n sys_eintr bytes_empty"
			'(out_responseAt (sys_errorEintr img_helloSeq sys_fits12)))
		(theorem F pub out_helloShort ((n set))
			#"n = img_12 -> sys_response img_hello n img_5 (bytes_slice img_hello mz img_5)"
			'(out_responseAt (sys_short img_helloSeq sys_fits12 imgNat5 out_lt5_12)))
		(theorem F pub out_headFull ((n set)) #"n = img_5 -> sys_response img_head n img_5 img_head"
			'(out_responseAt (sys_fullExact img_headSeq out_fits5)))
		(theorem F pub out_tailFull ((n set)) #"n = img_5 -> sys_response img_tail n img_5 img_tail"
			'(out_responseAt (sys_fullExact img_tailSeq out_fits5)))))
