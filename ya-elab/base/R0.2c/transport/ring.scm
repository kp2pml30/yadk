# Transpiled from R0.2c/transport/ring.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (base R0.2c transport ring)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (base R0.2c transport base) F) R0.2c/transport/base:)
		(prefix (only (base R0.2c logic ind) F) R0.2c/logic/ind:))
	(export F)
	(begin
		(define F (unit "R0.2c/transport/ring.mm1"))
		(import-unit F R0.2c/transport/base:F)
		(import-unit F R0.2c/logic/ind:F)
		(theorem F Dadd02 ((G wff) (A class) (ha #"G -> pNat A")) #"G -> ((pAdd A mz) = A)"
			'(Lsyl (! pAdd0 A) ha))
		(theorem F pub Tadd02 ((A class) (ha #"pNat A")) #"((pAdd A mz) = A)"
			'(ax_mp tru (! Dadd02 (wtru) A (La1i ha))))
		(theorem F Dadd01 ((G wff) (A class) (ha #"G -> pNat A")) #"G -> ((pAdd mz A) = A)"
			(let* ((xx (mm1-dummy 'xx 'set)) (yy (mm1-dummy 'yy 'set)))
				(refine
					`(Lmpd ha
						(! interpIndD ,xx ,yy G A (wceq (pAdd (mz) (cv ,xx)) (cv ,xx))
							(wceq (pAdd (mz) (mz)) (mz)) (wceq (pAdd (mz) A) A)
							(wceq (pAdd (mz) (cv ,yy)) (cv ,yy))
							(wceq (pAdd (mz) (ms (cv ,yy))) (ms (cv ,yy)))
							(! Teqeqd (wceq (cv ,xx) (mz)) (pAdd (mz) (cv ,xx)) (pAdd (mz) (mz)) (cv ,xx) (mz)
								(! Taddeq2 (mz) (cv ,xx) (mz)) (! Lid (wceq (cv ,xx) (mz))))
							(! Teqeqd (wceq (cv ,xx) A) (pAdd (mz) (cv ,xx)) (pAdd (mz) A) (cv ,xx) A
								(! Taddeq2 (mz) (cv ,xx) A) (! Lid (wceq (cv ,xx) A)))
							(! Teqeqd (wceq (cv ,xx) (cv ,yy)) (pAdd (mz) (cv ,xx)) (pAdd (mz) (cv ,yy))
								(cv ,xx) (cv ,yy) (! Taddeq2 (mz) (cv ,xx) (cv ,yy))
								(! Lid (wceq (cv ,xx) (cv ,yy))))
							(! Teqeqd (wceq (cv ,xx) (ms (cv ,yy))) (pAdd (mz) (cv ,xx))
								(pAdd (mz) (ms (cv ,yy))) (cv ,xx) (ms (cv ,yy))
								(! Taddeq2 (mz) (cv ,xx) (ms (cv ,yy))) (! Lid (wceq (cv ,xx) (ms (cv ,yy)))))
							(Lsyl (! pAdd0 (mz)) (La1i pZeroNat))
							(! Hsyl5eq (wa G (pNat (cv ,yy))) (wceq (pAdd (mz) (cv ,yy)) (cv ,yy))
								(pAdd (mz) (ms (cv ,yy))) (ms (pAdd (mz) (cv ,yy))) (ms (cv ,yy))
								(sylc (! pAddS (mz) (cv ,yy)) (La1i pZeroNat) anr)
								(La1i (! Tsuceq (pAdd (mz) (cv ,yy)) (cv ,yy)))))))))
		(theorem F pub Tadd01 ((A class) (ha #"pNat A")) #"((pAdd mz A) = A)"
			'(ax_mp tru (! Dadd01 (wtru) A (La1i ha))))
		(theorem F DaddS2 ((G wff) (A B class) (ha #"G -> pNat A") (hb #"G -> pNat B"))
			#"G -> ((pAdd A (ms B)) = (ms (pAdd A B)))"
			'(sylc (! pAddS A B) ha hb))
		(theorem F pub TaddS2 ((A B class) (ha #"pNat A") (hb #"pNat B"))
			#"((pAdd A (ms B)) = (ms (pAdd A B)))"
			'(ax_mp tru (! DaddS2 (wtru) A B (La1i ha) (La1i hb))))
		(theorem F DaddS1 ((G wff) (A B class) (ha #"G -> pNat A") (hb #"G -> pNat B"))
			#"G -> ((pAdd (ms A) B) = (ms (pAdd A B)))"
			(let* ((xx (mm1-dummy 'xx 'set)) (yy (mm1-dummy 'yy 'set)))
				(refine
					`(Lmpd hb
						(! interpIndD ,xx ,yy G B (wceq (pAdd (ms A) (cv ,xx)) (ms (pAdd A (cv ,xx))))
							(wceq (pAdd (ms A) (mz)) (ms (pAdd A (mz))))
							(wceq (pAdd (ms A) B) (ms (pAdd A B)))
							(wceq (pAdd (ms A) (cv ,yy)) (ms (pAdd A (cv ,yy))))
							(wceq (pAdd (ms A) (ms (cv ,yy))) (ms (pAdd A (ms (cv ,yy)))))
							(! Teqeqd (wceq (cv ,xx) (mz)) (pAdd (ms A) (cv ,xx)) (pAdd (ms A) (mz))
								(ms (pAdd A (cv ,xx))) (ms (pAdd A (mz))) (! Taddeq2 (ms A) (cv ,xx) (mz))
								(! Tsuceqd (wceq (cv ,xx) (mz)) (pAdd A (cv ,xx)) (pAdd A (mz))
									(! Taddeq2 A (cv ,xx) (mz))))
							(! Teqeqd (wceq (cv ,xx) B) (pAdd (ms A) (cv ,xx)) (pAdd (ms A) B)
								(ms (pAdd A (cv ,xx))) (ms (pAdd A B)) (! Taddeq2 (ms A) (cv ,xx) B)
								(! Tsuceqd (wceq (cv ,xx) B) (pAdd A (cv ,xx)) (pAdd A B)
									(! Taddeq2 A (cv ,xx) B)))
							(! Teqeqd (wceq (cv ,xx) (cv ,yy)) (pAdd (ms A) (cv ,xx)) (pAdd (ms A) (cv ,yy))
								(ms (pAdd A (cv ,xx))) (ms (pAdd A (cv ,yy)))
								(! Taddeq2 (ms A) (cv ,xx) (cv ,yy))
								(! Tsuceqd (wceq (cv ,xx) (cv ,yy)) (pAdd A (cv ,xx)) (pAdd A (cv ,yy))
									(! Taddeq2 A (cv ,xx) (cv ,yy))))
							(! Teqeqd (wceq (cv ,xx) (ms (cv ,yy))) (pAdd (ms A) (cv ,xx))
								(pAdd (ms A) (ms (cv ,yy))) (ms (pAdd A (cv ,xx))) (ms (pAdd A (ms (cv ,yy))))
								(! Taddeq2 (ms A) (cv ,xx) (ms (cv ,yy)))
								(! Tsuceqd (wceq (cv ,xx) (ms (cv ,yy))) (pAdd A (cv ,xx))
									(pAdd A (ms (cv ,yy))) (! Taddeq2 A (cv ,xx) (ms (cv ,yy)))))
							(Lmpd (Lmpd (Lsyl (! pAdd0 A) ha) (La1i (! Tsuceq (pAdd A (mz)) A)))
								(Lmpd (Lsyl (! pAdd0 (ms A)) (Lsyl pSuccNat ha))
									(La1i (! Teqtr4 (pAdd (ms A) (mz)) (ms A) (ms (pAdd A (mz)))))))
							(! Hsyl5eq (wa G (pNat (cv ,yy)))
								(wceq (pAdd (ms A) (cv ,yy)) (ms (pAdd A (cv ,yy))))
								(pAdd (ms A) (ms (cv ,yy))) (ms (pAdd (ms A) (cv ,yy)))
								(ms (pAdd A (ms (cv ,yy))))
								(sylc (! pAddS (ms A) (cv ,yy)) (Lsyl pSuccNat (anwl ha)) anr)
								(! Hsuceqd (wa G (pNat (cv ,yy)))
									(wceq (pAdd (ms A) (cv ,yy)) (ms (pAdd A (cv ,yy))))
									(pAdd (ms A) (cv ,yy)) (pAdd A (ms (cv ,yy)))
									(! Hsyl6eqr (wa G (pNat (cv ,yy)))
										(wceq (pAdd (ms A) (cv ,yy)) (ms (pAdd A (cv ,yy))))
										(pAdd (ms A) (cv ,yy)) (ms (pAdd A (cv ,yy))) (pAdd A (ms (cv ,yy)))
										(sylc (! pAddS A (cv ,yy)) (anwl ha) anr)
										(La1i (! Lid (wceq (pAdd (ms A) (cv ,yy)) (ms (pAdd A (cv ,yy))))))))))))))
		(theorem F pub TaddS1 ((A B class) (ha #"pNat A") (hb #"pNat B"))
			#"((pAdd (ms A) B) = (ms (pAdd A B)))"
			'(ax_mp tru (! DaddS1 (wtru) A B (La1i ha) (La1i hb))))
		(theorem F DaddSass ((G wff) (A B class) (ha #"G -> pNat A") (hb #"G -> pNat B"))
			#"G -> ((pAdd (ms A) B) = (pAdd A (ms B)))"
			'(Lmpd (! DaddS2 G A B ha hb)
				(Lmpd (! DaddS1 G A B ha hb) (La1i (! Teqtr4 (pAdd (ms A) B) (ms (pAdd A B)) (pAdd A (ms B)))))))
		(theorem F pub TaddSass ((A B class) (ha #"pNat A") (hb #"pNat B"))
			#"((pAdd (ms A) B) = (pAdd A (ms B)))"
			'(ax_mp tru (! DaddSass (wtru) A B (La1i ha) (La1i hb))))
		(theorem F Dadd12 ((G wff) (A class) (ha #"G -> pNat A")) #"G -> ((pAdd A (ms mz)) = (ms A))"
			'(Lmpd (Lmpd (Lsyl (! pAdd0 A) ha) (La1i (! Tsuceq (pAdd A (mz)) A)))
				(Lmpd (sylc (! pAddS A (mz)) ha (La1i pZeroNat))
					(La1i (! Teqtr (pAdd A (ms (mz))) (ms (pAdd A (mz))) (ms A))))))
		(theorem F pub Tadd12 ((A class) (ha #"pNat A")) #"((pAdd A (ms mz)) = (ms A))"
			'(ax_mp tru (! Dadd12 (wtru) A (La1i ha))))
		(theorem F Dadd11 ((G wff) (A class) (ha #"G -> pNat A")) #"G -> ((pAdd (ms mz) A) = (ms A))"
			'(Lmpd (Lmpd (! Dadd01 G A ha) (La1i (! Tsuceq (pAdd (mz) A) A)))
				(Lmpd (! DaddS1 G (mz) A (La1i pZeroNat) ha)
					(La1i (! Teqtr (pAdd (ms (mz)) A) (ms (pAdd (mz) A)) (ms A))))))
		(theorem F pub Tadd11 ((A class) (ha #"pNat A")) #"((pAdd (ms mz) A) = (ms A))"
			'(ax_mp tru (! Dadd11 (wtru) A (La1i ha))))
		(theorem F Dadd22 ((G wff) (A class) (ha #"G -> pNat A"))
			#"G -> ((pAdd A (ms (ms mz))) = (ms (ms A)))"
			'(Lmpd (Lmpd (! Dadd12 G A ha) (La1i (! Tsuceq (pAdd A (ms (mz))) (ms A))))
				(Lmpd (sylc (! pAddS A (ms (mz))) ha (Lsyl pSuccNat (La1i pZeroNat)))
					(La1i (! Teqtr (pAdd A (ms (ms (mz)))) (ms (pAdd A (ms (mz)))) (ms (ms A)))))))
		(theorem F pub Tadd22 ((A class) (ha #"pNat A")) #"((pAdd A (ms (ms mz))) = (ms (ms A)))"
			'(ax_mp tru (! Dadd22 (wtru) A (La1i ha))))
		(theorem F Daddcom ((G wff) (A B class) (ha #"G -> pNat A") (hb #"G -> pNat B"))
			#"G -> ((pAdd A B) = (pAdd B A))"
			(let* ((xx (mm1-dummy 'xx 'set)) (yy (mm1-dummy 'yy 'set)))
				(refine
					`(Lmpd hb
						(! interpIndD ,xx ,yy G B (wceq (pAdd A (cv ,xx)) (pAdd (cv ,xx) A))
							(wceq (pAdd A (mz)) (pAdd (mz) A)) (wceq (pAdd A B) (pAdd B A))
							(wceq (pAdd A (cv ,yy)) (pAdd (cv ,yy) A))
							(wceq (pAdd A (ms (cv ,yy))) (pAdd (ms (cv ,yy)) A))
							(! Teqeqd (wceq (cv ,xx) (mz)) (pAdd A (cv ,xx)) (pAdd A (mz)) (pAdd (cv ,xx) A)
								(pAdd (mz) A) (! Taddeq2 A (cv ,xx) (mz)) (! Taddeq1 (cv ,xx) (mz) A))
							(! Teqeqd (wceq (cv ,xx) B) (pAdd A (cv ,xx)) (pAdd A B) (pAdd (cv ,xx) A)
								(pAdd B A) (! Taddeq2 A (cv ,xx) B) (! Taddeq1 (cv ,xx) B A))
							(! Teqeqd (wceq (cv ,xx) (cv ,yy)) (pAdd A (cv ,xx)) (pAdd A (cv ,yy))
								(pAdd (cv ,xx) A) (pAdd (cv ,yy) A) (! Taddeq2 A (cv ,xx) (cv ,yy))
								(! Taddeq1 (cv ,xx) (cv ,yy) A))
							(! Teqeqd (wceq (cv ,xx) (ms (cv ,yy))) (pAdd A (cv ,xx)) (pAdd A (ms (cv ,yy)))
								(pAdd (cv ,xx) A) (pAdd (ms (cv ,yy)) A) (! Taddeq2 A (cv ,xx) (ms (cv ,yy)))
								(! Taddeq1 (cv ,xx) (ms (cv ,yy)) A))
							(Lmpd (! Dadd01 G A ha)
								(Lmpd (Lsyl (! pAdd0 A) ha) (La1i (! Teqtr4 (pAdd A (mz)) A (pAdd (mz) A)))))
							(! Heqtr4g (wa G (pNat (cv ,yy))) (wceq (pAdd A (cv ,yy)) (pAdd (cv ,yy) A))
								(ms (pAdd A (cv ,yy))) (ms (pAdd (cv ,yy) A)) (pAdd A (ms (cv ,yy)))
								(pAdd (ms (cv ,yy)) A) (sylc (! pAddS A (cv ,yy)) (anwl ha) anr)
								(! DaddS1 (wa G (pNat (cv ,yy))) (cv ,yy) A anr (anwl ha))
								(La1i (! Tsuceq (pAdd A (cv ,yy)) (pAdd (cv ,yy) A)))))))))
		(theorem F pub Taddcom ((A B class) (ha #"pNat A") (hb #"pNat B")) #"((pAdd A B) = (pAdd B A))"
			'(ax_mp tru (! Daddcom (wtru) A B (La1i ha) (La1i hb))))
		(theorem F Daddass ((G wff) (A B C class) (ha #"G -> pNat A") (hb #"G -> pNat B") (hc #"G -> pNat C"))
			#"G -> ((pAdd (pAdd A B) C) = (pAdd A (pAdd B C)))"
			(let* ((xx (mm1-dummy 'xx 'set)) (yy (mm1-dummy 'yy 'set)))
				(refine
					`(Lmpd hc
						(! interpIndD ,xx ,yy G C (wceq (pAdd (pAdd A B) (cv ,xx)) (pAdd A (pAdd B (cv ,xx))))
							(wceq (pAdd (pAdd A B) (mz)) (pAdd A (pAdd B (mz))))
							(wceq (pAdd (pAdd A B) C) (pAdd A (pAdd B C)))
							(wceq (pAdd (pAdd A B) (cv ,yy)) (pAdd A (pAdd B (cv ,yy))))
							(wceq (pAdd (pAdd A B) (ms (cv ,yy))) (pAdd A (pAdd B (ms (cv ,yy)))))
							(! Teqeqd (wceq (cv ,xx) (mz)) (pAdd (pAdd A B) (cv ,xx)) (pAdd (pAdd A B) (mz))
								(pAdd A (pAdd B (cv ,xx))) (pAdd A (pAdd B (mz)))
								(! Taddeq2 (pAdd A B) (cv ,xx) (mz))
								(! Taddeq2d (wceq (cv ,xx) (mz)) A (pAdd B (cv ,xx)) (pAdd B (mz))
									(! Taddeq2 B (cv ,xx) (mz))))
							(! Teqeqd (wceq (cv ,xx) C) (pAdd (pAdd A B) (cv ,xx)) (pAdd (pAdd A B) C)
								(pAdd A (pAdd B (cv ,xx))) (pAdd A (pAdd B C))
								(! Taddeq2 (pAdd A B) (cv ,xx) C)
								(! Taddeq2d (wceq (cv ,xx) C) A (pAdd B (cv ,xx)) (pAdd B C)
									(! Taddeq2 B (cv ,xx) C)))
							(! Teqeqd (wceq (cv ,xx) (cv ,yy)) (pAdd (pAdd A B) (cv ,xx))
								(pAdd (pAdd A B) (cv ,yy)) (pAdd A (pAdd B (cv ,xx)))
								(pAdd A (pAdd B (cv ,yy))) (! Taddeq2 (pAdd A B) (cv ,xx) (cv ,yy))
								(! Taddeq2d (wceq (cv ,xx) (cv ,yy)) A (pAdd B (cv ,xx)) (pAdd B (cv ,yy))
									(! Taddeq2 B (cv ,xx) (cv ,yy))))
							(! Teqeqd (wceq (cv ,xx) (ms (cv ,yy))) (pAdd (pAdd A B) (cv ,xx))
								(pAdd (pAdd A B) (ms (cv ,yy))) (pAdd A (pAdd B (cv ,xx)))
								(pAdd A (pAdd B (ms (cv ,yy)))) (! Taddeq2 (pAdd A B) (cv ,xx) (ms (cv ,yy)))
								(! Taddeq2d (wceq (cv ,xx) (ms (cv ,yy))) A (pAdd B (cv ,xx))
									(pAdd B (ms (cv ,yy))) (! Taddeq2 B (cv ,xx) (ms (cv ,yy)))))
							(Lmpd (Lmpd (Lsyl (! pAdd0 B) hb) (La1i (! Taddeq2 A (pAdd B (mz)) B)))
								(Lmpd (Lsyl (! pAdd0 (pAdd A B)) (sylc pAddNat ha hb))
									(La1i (! Teqtr4 (pAdd (pAdd A B) (mz)) (pAdd A B) (pAdd A (pAdd B (mz)))))))
							(! Heqtr4g (wa G (pNat (cv ,yy)))
								(wceq (pAdd (pAdd A B) (cv ,yy)) (pAdd A (pAdd B (cv ,yy))))
								(ms (pAdd (pAdd A B) (cv ,yy))) (ms (pAdd A (pAdd B (cv ,yy))))
								(pAdd (pAdd A B) (ms (cv ,yy))) (pAdd A (pAdd B (ms (cv ,yy))))
								(sylc (! pAddS (pAdd A B) (cv ,yy)) (sylc pAddNat (anwl ha) (anwl hb)) anr)
								(Lmpd
									(sylc (! pAddS A (pAdd B (cv ,yy))) (anwl ha) (sylc pAddNat (anwl hb) anr))
									(Lmpd
										(Lmpd (sylc (! pAddS B (cv ,yy)) (anwl hb) anr)
											(La1i (! Taddeq2 A (pAdd B (ms (cv ,yy))) (ms (pAdd B (cv ,yy))))))
										(La1i
											(! Teqtr (pAdd A (pAdd B (ms (cv ,yy))))
												(pAdd A (ms (pAdd B (cv ,yy))))
												(ms (pAdd A (pAdd B (cv ,yy))))))))
								(La1i (! Tsuceq (pAdd (pAdd A B) (cv ,yy)) (pAdd A (pAdd B (cv ,yy)))))))))))
		(theorem F pub Taddass ((A B C class) (ha #"pNat A") (hb #"pNat B") (hc #"pNat C"))
			#"((pAdd (pAdd A B) C) = (pAdd A (pAdd B C)))"
			'(ax_mp tru (! Daddass (wtru) A B C (La1i ha) (La1i hb) (La1i hc))))
		(theorem F Daddlass
			((G wff) (A B C class) (ha #"G -> pNat A") (hb #"G -> pNat B") (hc #"G -> pNat C"))
			#"G -> ((pAdd A (pAdd B C)) = (pAdd B (pAdd A C)))"
			'(Lmpd
				(Lmpd (! Daddass G B A C hb ha hc)
					(Lmpd (Lmpd (! Daddcom G A B ha hb) (La1i (! Taddeq1 (pAdd A B) (pAdd B A) C)))
						(La1i (! Teqtr (pAdd (pAdd A B) C) (pAdd (pAdd B A) C) (pAdd B (pAdd A C))))))
				(Lmpd (! Daddass G A B C ha hb hc)
					(La1i (! Teqtr3 (pAdd A (pAdd B C)) (pAdd (pAdd A B) C) (pAdd B (pAdd A C)))))))
		(theorem F pub Taddlass ((A B C class) (ha #"pNat A") (hb #"pNat B") (hc #"pNat C"))
			#"((pAdd A (pAdd B C)) = (pAdd B (pAdd A C)))"
			'(ax_mp tru (! Daddlass (wtru) A B C (La1i ha) (La1i hb) (La1i hc))))
		(theorem F Daddrass
			((G wff) (A B C class) (ha #"G -> pNat A") (hb #"G -> pNat B") (hc #"G -> pNat C"))
			#"G -> ((pAdd (pAdd A B) C) = (pAdd (pAdd A C) B))"
			'(Lmpd
				(Lmpd (! Daddass G A C B ha hc hb)
					(Lmpd (Lmpd (! Daddcom G B C hb hc) (La1i (! Taddeq2 A (pAdd B C) (pAdd C B))))
						(La1i (! Teqtr4 (pAdd A (pAdd B C)) (pAdd A (pAdd C B)) (pAdd (pAdd A C) B)))))
				(Lmpd (! Daddass G A B C ha hb hc)
					(La1i (! Teqtr (pAdd (pAdd A B) C) (pAdd A (pAdd B C)) (pAdd (pAdd A C) B))))))
		(theorem F pub Taddrass ((A B C class) (ha #"pNat A") (hb #"pNat B") (hc #"pNat C"))
			#"((pAdd (pAdd A B) C) = (pAdd (pAdd A C) B))"
			'(ax_mp tru (! Daddrass (wtru) A B C (La1i ha) (La1i hb) (La1i hc))))
		(theorem F Dadd4
			((G wff) (A B C D class) (ha #"G -> pNat A") (hb #"G -> pNat B") (hc #"G -> pNat C")
				(hd #"G -> pNat D"))
			#"G -> ((pAdd (pAdd A B) (pAdd C D)) = (pAdd (pAdd A C) (pAdd B D)))"
			'(Lmpd
				(Lmpd (! Daddass G (pAdd A C) B D (sylc pAddNat ha hc) hb hd)
					(Lmpd
						(Lmpd (! Daddrass G A B C ha hb hc)
							(La1i (! Taddeq1 (pAdd (pAdd A B) C) (pAdd (pAdd A C) B) D)))
						(La1i
							(! Teqtr (pAdd (pAdd (pAdd A B) C) D) (pAdd (pAdd (pAdd A C) B) D)
								(pAdd (pAdd A C) (pAdd B D))))))
				(Lmpd (! Daddass G (pAdd A B) C D (sylc pAddNat ha hb) hc hd)
					(La1i
						(! Teqtr3 (pAdd (pAdd A B) (pAdd C D)) (pAdd (pAdd (pAdd A B) C) D)
							(pAdd (pAdd A C) (pAdd B D)))))))
		(theorem F pub Tadd4 ((A B C D class) (ha #"pNat A") (hb #"pNat B") (hc #"pNat C") (hd #"pNat D"))
			#"((pAdd (pAdd A B) (pAdd C D)) = (pAdd (pAdd A C) (pAdd B D)))"
			'(ax_mp tru (! Dadd4 (wtru) A B C D (La1i ha) (La1i hb) (La1i hc) (La1i hd))))
		(theorem F Dmul02 ((G wff) (A class) (ha #"G -> pNat A")) #"G -> ((pMul A mz) = mz)"
			'(Lsyl (! pMul0 A) ha))
		(theorem F pub Tmul02 ((A class) (ha #"pNat A")) #"((pMul A mz) = mz)"
			'(ax_mp tru (! Dmul02 (wtru) A (La1i ha))))
		(theorem F Dmul01 ((G wff) (A class) (ha #"G -> pNat A")) #"G -> ((pMul mz A) = mz)"
			(let* ((xx (mm1-dummy 'xx 'set)) (yy (mm1-dummy 'yy 'set)))
				(refine
					`(Lmpd ha
						(! interpIndD ,xx ,yy G A (wceq (pMul (mz) (cv ,xx)) (mz))
							(wceq (pMul (mz) (mz)) (mz)) (wceq (pMul (mz) A) (mz))
							(wceq (pMul (mz) (cv ,yy)) (mz)) (wceq (pMul (mz) (ms (cv ,yy))) (mz))
							(! Teqeq1d (wceq (cv ,xx) (mz)) (pMul (mz) (cv ,xx)) (pMul (mz) (mz)) (mz)
								(! Tmuleq2 (mz) (cv ,xx) (mz)))
							(! Teqeq1d (wceq (cv ,xx) A) (pMul (mz) (cv ,xx)) (pMul (mz) A) (mz)
								(! Tmuleq2 (mz) (cv ,xx) A))
							(! Teqeq1d (wceq (cv ,xx) (cv ,yy)) (pMul (mz) (cv ,xx)) (pMul (mz) (cv ,yy)) (mz)
								(! Tmuleq2 (mz) (cv ,xx) (cv ,yy)))
							(! Teqeq1d (wceq (cv ,xx) (ms (cv ,yy))) (pMul (mz) (cv ,xx))
								(pMul (mz) (ms (cv ,yy))) (mz) (! Tmuleq2 (mz) (cv ,xx) (ms (cv ,yy))))
							(Lsyl (! pMul0 (mz)) (La1i pZeroNat))
							(! Hsyl5eq (wa G (pNat (cv ,yy))) (wceq (pMul (mz) (cv ,yy)) (mz))
								(pMul (mz) (ms (cv ,yy))) (pMul (mz) (cv ,yy)) (mz)
								(Lmpd (Lsyl (! pAdd0 (pMul (mz) (cv ,yy))) (sylc pMulNat (La1i pZeroNat) anr))
									(Lmpd (sylc (! pMulS (mz) (cv ,yy)) (La1i pZeroNat) anr)
										(La1i
											(! Teqtr (pMul (mz) (ms (cv ,yy)))
												(pAdd (pMul (mz) (cv ,yy)) (mz)) (pMul (mz) (cv ,yy))))))
								(La1i (! Lid (wceq (pMul (mz) (cv ,yy)) (mz))))))))))
		(theorem F pub Tmul01 ((A class) (ha #"pNat A")) #"((pMul mz A) = mz)"
			'(ax_mp tru (! Dmul01 (wtru) A (La1i ha))))
		(theorem F DmulS2 ((G wff) (A B class) (ha #"G -> pNat A") (hb #"G -> pNat B"))
			#"G -> ((pMul A (ms B)) = (pAdd (pMul A B) A))"
			'(sylc (! pMulS A B) ha hb))
		(theorem F pub TmulS2 ((A B class) (ha #"pNat A") (hb #"pNat B"))
			#"((pMul A (ms B)) = (pAdd (pMul A B) A))"
			'(ax_mp tru (! DmulS2 (wtru) A B (La1i ha) (La1i hb))))
		(theorem F DmulS1 ((G wff) (A B class) (ha #"G -> pNat A") (hb #"G -> pNat B"))
			#"G -> ((pMul (ms A) B) = (pAdd (pMul A B) B))"
			(let* ((xx (mm1-dummy 'xx 'set)) (yy (mm1-dummy 'yy 'set)))
				(refine
					`(Lmpd hb
						(! interpIndD ,xx ,yy G B
							(wceq (pMul (ms A) (cv ,xx)) (pAdd (pMul A (cv ,xx)) (cv ,xx)))
							(wceq (pMul (ms A) (mz)) (pAdd (pMul A (mz)) (mz)))
							(wceq (pMul (ms A) B) (pAdd (pMul A B) B))
							(wceq (pMul (ms A) (cv ,yy)) (pAdd (pMul A (cv ,yy)) (cv ,yy)))
							(wceq (pMul (ms A) (ms (cv ,yy))) (pAdd (pMul A (ms (cv ,yy))) (ms (cv ,yy))))
							(! Teqeqd (wceq (cv ,xx) (mz)) (pMul (ms A) (cv ,xx)) (pMul (ms A) (mz))
								(pAdd (pMul A (cv ,xx)) (cv ,xx)) (pAdd (pMul A (mz)) (mz))
								(! Tmuleq2 (ms A) (cv ,xx) (mz))
								(! Taddeqd (wceq (cv ,xx) (mz)) (pMul A (cv ,xx)) (pMul A (mz)) (cv ,xx) (mz)
									(! Tmuleq2 A (cv ,xx) (mz)) (! Lid (wceq (cv ,xx) (mz)))))
							(! Teqeqd (wceq (cv ,xx) B) (pMul (ms A) (cv ,xx)) (pMul (ms A) B)
								(pAdd (pMul A (cv ,xx)) (cv ,xx)) (pAdd (pMul A B) B)
								(! Tmuleq2 (ms A) (cv ,xx) B)
								(! Taddeqd (wceq (cv ,xx) B) (pMul A (cv ,xx)) (pMul A B) (cv ,xx) B
									(! Tmuleq2 A (cv ,xx) B) (! Lid (wceq (cv ,xx) B))))
							(! Teqeqd (wceq (cv ,xx) (cv ,yy)) (pMul (ms A) (cv ,xx)) (pMul (ms A) (cv ,yy))
								(pAdd (pMul A (cv ,xx)) (cv ,xx)) (pAdd (pMul A (cv ,yy)) (cv ,yy))
								(! Tmuleq2 (ms A) (cv ,xx) (cv ,yy))
								(! Taddeqd (wceq (cv ,xx) (cv ,yy)) (pMul A (cv ,xx)) (pMul A (cv ,yy))
									(cv ,xx) (cv ,yy) (! Tmuleq2 A (cv ,xx) (cv ,yy))
									(! Lid (wceq (cv ,xx) (cv ,yy)))))
							(! Teqeqd (wceq (cv ,xx) (ms (cv ,yy))) (pMul (ms A) (cv ,xx))
								(pMul (ms A) (ms (cv ,yy))) (pAdd (pMul A (cv ,xx)) (cv ,xx))
								(pAdd (pMul A (ms (cv ,yy))) (ms (cv ,yy)))
								(! Tmuleq2 (ms A) (cv ,xx) (ms (cv ,yy)))
								(! Taddeqd (wceq (cv ,xx) (ms (cv ,yy))) (pMul A (cv ,xx))
									(pMul A (ms (cv ,yy))) (cv ,xx) (ms (cv ,yy))
									(! Tmuleq2 A (cv ,xx) (ms (cv ,yy))) (! Lid (wceq (cv ,xx) (ms (cv ,yy))))))
							(Lmpd
								(Lmpd (Lsyl (! pMul0 A) ha)
									(Lmpd (Lsyl (! pAdd0 (pMul A (mz))) (sylc pMulNat ha (La1i pZeroNat)))
										(La1i (! Teqtr (pAdd (pMul A (mz)) (mz)) (pMul A (mz)) (mz)))))
								(Lmpd (Lsyl (! pMul0 (ms A)) (Lsyl pSuccNat ha))
									(La1i (! Teqtr4 (pMul (ms A) (mz)) (mz) (pAdd (pMul A (mz)) (mz))))))
							(! Heqtr4g (wa G (pNat (cv ,yy)))
								(wceq (pMul (ms A) (cv ,yy)) (pAdd (pMul A (cv ,yy)) (cv ,yy)))
								(pAdd (pMul (ms A) (cv ,yy)) (ms A))
								(pAdd (pAdd (pMul A (cv ,yy)) (cv ,yy)) (ms A)) (pMul (ms A) (ms (cv ,yy)))
								(pAdd (pMul A (ms (cv ,yy))) (ms (cv ,yy)))
								(sylc (! pMulS (ms A) (cv ,yy)) (Lsyl pSuccNat (anwl ha)) anr)
								(Lmpd
									(Lmpd
										(Lmpd
											(sylc (! pAddS (pAdd (pMul A (cv ,yy)) (cv ,yy)) A)
												(sylc pAddNat (sylc pMulNat (anwl ha) anr) anr) (anwl ha))
											(Lmpd
												(Lmpd
													(! Daddrass (wa G (pNat (cv ,yy))) (pMul A (cv ,yy)) A
														(cv ,yy) (sylc pMulNat (anwl ha) anr) (anwl ha) anr)
													(La1i
														(! Tsuceq (pAdd (pAdd (pMul A (cv ,yy)) A) (cv ,yy))
															(pAdd (pAdd (pMul A (cv ,yy)) (cv ,yy)) A))))
												(La1i
													(! Teqtr4 (ms (pAdd (pAdd (pMul A (cv ,yy)) A) (cv ,yy)))
														(ms (pAdd (pAdd (pMul A (cv ,yy)) (cv ,yy)) A))
														(pAdd (pAdd (pMul A (cv ,yy)) (cv ,yy)) (ms A))))))
										(Lmpd
											(sylc (! pAddS (pAdd (pMul A (cv ,yy)) A) (cv ,yy))
												(sylc pAddNat (sylc pMulNat (anwl ha) anr) (anwl ha)) anr)
											(La1i
												(! Teqtr (pAdd (pAdd (pMul A (cv ,yy)) A) (ms (cv ,yy)))
													(ms (pAdd (pAdd (pMul A (cv ,yy)) A) (cv ,yy)))
													(pAdd (pAdd (pMul A (cv ,yy)) (cv ,yy)) (ms A))))))
									(Lmpd
										(Lmpd (sylc (! pMulS A (cv ,yy)) (anwl ha) anr)
											(La1i
												(! Taddeq1 (pMul A (ms (cv ,yy))) (pAdd (pMul A (cv ,yy)) A)
													(ms (cv ,yy)))))
										(La1i
											(! Teqtr (pAdd (pMul A (ms (cv ,yy))) (ms (cv ,yy)))
												(pAdd (pAdd (pMul A (cv ,yy)) A) (ms (cv ,yy)))
												(pAdd (pAdd (pMul A (cv ,yy)) (cv ,yy)) (ms A))))))
								(La1i
									(! Taddeq1 (pMul (ms A) (cv ,yy)) (pAdd (pMul A (cv ,yy)) (cv ,yy)) (ms A)))))))))
		(theorem F pub TmulS1 ((A B class) (ha #"pNat A") (hb #"pNat B"))
			#"((pMul (ms A) B) = (pAdd (pMul A B) B))"
			'(ax_mp tru (! DmulS1 (wtru) A B (La1i ha) (La1i hb))))
		(theorem F Dmulcom ((G wff) (A B class) (ha #"G -> pNat A") (hb #"G -> pNat B"))
			#"G -> ((pMul A B) = (pMul B A))"
			(let* ((xx (mm1-dummy 'xx 'set)) (yy (mm1-dummy 'yy 'set)))
				(refine
					`(Lmpd hb
						(! interpIndD ,xx ,yy G B (wceq (pMul A (cv ,xx)) (pMul (cv ,xx) A))
							(wceq (pMul A (mz)) (pMul (mz) A)) (wceq (pMul A B) (pMul B A))
							(wceq (pMul A (cv ,yy)) (pMul (cv ,yy) A))
							(wceq (pMul A (ms (cv ,yy))) (pMul (ms (cv ,yy)) A))
							(! Teqeqd (wceq (cv ,xx) (mz)) (pMul A (cv ,xx)) (pMul A (mz)) (pMul (cv ,xx) A)
								(pMul (mz) A) (! Tmuleq2 A (cv ,xx) (mz)) (! Tmuleq1 (cv ,xx) (mz) A))
							(! Teqeqd (wceq (cv ,xx) B) (pMul A (cv ,xx)) (pMul A B) (pMul (cv ,xx) A)
								(pMul B A) (! Tmuleq2 A (cv ,xx) B) (! Tmuleq1 (cv ,xx) B A))
							(! Teqeqd (wceq (cv ,xx) (cv ,yy)) (pMul A (cv ,xx)) (pMul A (cv ,yy))
								(pMul (cv ,xx) A) (pMul (cv ,yy) A) (! Tmuleq2 A (cv ,xx) (cv ,yy))
								(! Tmuleq1 (cv ,xx) (cv ,yy) A))
							(! Teqeqd (wceq (cv ,xx) (ms (cv ,yy))) (pMul A (cv ,xx)) (pMul A (ms (cv ,yy)))
								(pMul (cv ,xx) A) (pMul (ms (cv ,yy)) A) (! Tmuleq2 A (cv ,xx) (ms (cv ,yy)))
								(! Tmuleq1 (cv ,xx) (ms (cv ,yy)) A))
							(Lmpd (! Dmul01 G A ha)
								(Lmpd (Lsyl (! pMul0 A) ha) (La1i (! Teqtr4 (pMul A (mz)) (mz) (pMul (mz) A)))))
							(! Heqtr4g (wa G (pNat (cv ,yy))) (wceq (pMul A (cv ,yy)) (pMul (cv ,yy) A))
								(pAdd (pMul A (cv ,yy)) A) (pAdd (pMul (cv ,yy) A) A) (pMul A (ms (cv ,yy)))
								(pMul (ms (cv ,yy)) A) (sylc (! pMulS A (cv ,yy)) (anwl ha) anr)
								(! DmulS1 (wa G (pNat (cv ,yy))) (cv ,yy) A anr (anwl ha))
								(La1i (! Taddeq1 (pMul A (cv ,yy)) (pMul (cv ,yy) A) A))))))))
		(theorem F pub Tmulcom ((A B class) (ha #"pNat A") (hb #"pNat B")) #"((pMul A B) = (pMul B A))"
			'(ax_mp tru (! Dmulcom (wtru) A B (La1i ha) (La1i hb))))
		(theorem F Dmul12 ((G wff) (A class) (ha #"G -> pNat A")) #"G -> ((pMul A (ms mz)) = A)"
			'(Lmpd
				(Lmpd (! Dadd01 G A ha)
					(Lmpd (Lmpd (Lsyl (! pMul0 A) ha) (La1i (! Taddeq1 (pMul A (mz)) (mz) A)))
						(La1i (! Teqtr (pAdd (pMul A (mz)) A) (pAdd (mz) A) A))))
				(Lmpd (sylc (! pMulS A (mz)) ha (La1i pZeroNat))
					(La1i (! Teqtr (pMul A (ms (mz))) (pAdd (pMul A (mz)) A) A)))))
		(theorem F pub Tmul12 ((A class) (ha #"pNat A")) #"((pMul A (ms mz)) = A)"
			'(ax_mp tru (! Dmul12 (wtru) A (La1i ha))))
		(theorem F Dmul11 ((G wff) (A class) (ha #"G -> pNat A")) #"G -> ((pMul (ms mz) A) = A)"
			'(Lmpd (! Dmul12 G A ha)
				(Lmpd (! Dmulcom G (ms (mz)) A (Lsyl pSuccNat (La1i pZeroNat)) ha)
					(La1i (! Teqtr (pMul (ms (mz)) A) (pMul A (ms (mz))) A)))))
		(theorem F pub Tmul11 ((A class) (ha #"pNat A")) #"((pMul (ms mz) A) = A)"
			'(ax_mp tru (! Dmul11 (wtru) A (La1i ha))))
		(theorem F Dmul22 ((G wff) (A class) (ha #"G -> pNat A")) #"G -> ((pMul A (ms (ms mz))) = (pAdd A A))"
			'(Lmpd (Lmpd (! Dmul12 G A ha) (La1i (! Taddeq1 (pMul A (ms (mz))) A A)))
				(Lmpd (! DmulS2 G A (ms (mz)) ha (Lsyl pSuccNat (La1i pZeroNat)))
					(La1i (! Teqtr (pMul A (ms (ms (mz)))) (pAdd (pMul A (ms (mz))) A) (pAdd A A))))))
		(theorem F pub Tmul22 ((A class) (ha #"pNat A")) #"((pMul A (ms (ms mz))) = (pAdd A A))"
			'(ax_mp tru (! Dmul22 (wtru) A (La1i ha))))
		(theorem F Dmul21 ((G wff) (A class) (ha #"G -> pNat A")) #"G -> ((pMul (ms (ms mz)) A) = (pAdd A A))"
			'(Lmpd (! Dmul22 G A ha)
				(Lmpd (! Dmulcom G (ms (ms (mz))) A (Lsyl pSuccNat (Lsyl pSuccNat (La1i pZeroNat))) ha)
					(La1i (! Teqtr (pMul (ms (ms (mz))) A) (pMul A (ms (ms (mz)))) (pAdd A A))))))
		(theorem F pub Tmul21 ((A class) (ha #"pNat A")) #"((pMul (ms (ms mz)) A) = (pAdd A A))"
			'(ax_mp tru (! Dmul21 (wtru) A (La1i ha))))
		(theorem F Dmuladd ((G wff) (A B C class) (ha #"G -> pNat A") (hb #"G -> pNat B") (hc #"G -> pNat C"))
			#"G -> ((pMul A (pAdd B C)) = (pAdd (pMul A B) (pMul A C)))"
			(let* ((xx (mm1-dummy 'xx 'set)) (yy (mm1-dummy 'yy 'set)))
				(refine
					`(Lmpd hc
						(! interpIndD ,xx ,yy G C
							(wceq (pMul A (pAdd B (cv ,xx))) (pAdd (pMul A B) (pMul A (cv ,xx))))
							(wceq (pMul A (pAdd B (mz))) (pAdd (pMul A B) (pMul A (mz))))
							(wceq (pMul A (pAdd B C)) (pAdd (pMul A B) (pMul A C)))
							(wceq (pMul A (pAdd B (cv ,yy))) (pAdd (pMul A B) (pMul A (cv ,yy))))
							(wceq (pMul A (pAdd B (ms (cv ,yy)))) (pAdd (pMul A B) (pMul A (ms (cv ,yy)))))
							(! Teqeqd (wceq (cv ,xx) (mz)) (pMul A (pAdd B (cv ,xx))) (pMul A (pAdd B (mz)))
								(pAdd (pMul A B) (pMul A (cv ,xx))) (pAdd (pMul A B) (pMul A (mz)))
								(! Tmuleq2d (wceq (cv ,xx) (mz)) A (pAdd B (cv ,xx)) (pAdd B (mz))
									(! Taddeq2 B (cv ,xx) (mz)))
								(! Taddeq2d (wceq (cv ,xx) (mz)) (pMul A B) (pMul A (cv ,xx)) (pMul A (mz))
									(! Tmuleq2 A (cv ,xx) (mz))))
							(! Teqeqd (wceq (cv ,xx) C) (pMul A (pAdd B (cv ,xx))) (pMul A (pAdd B C))
								(pAdd (pMul A B) (pMul A (cv ,xx))) (pAdd (pMul A B) (pMul A C))
								(! Tmuleq2d (wceq (cv ,xx) C) A (pAdd B (cv ,xx)) (pAdd B C)
									(! Taddeq2 B (cv ,xx) C))
								(! Taddeq2d (wceq (cv ,xx) C) (pMul A B) (pMul A (cv ,xx)) (pMul A C)
									(! Tmuleq2 A (cv ,xx) C)))
							(! Teqeqd (wceq (cv ,xx) (cv ,yy)) (pMul A (pAdd B (cv ,xx)))
								(pMul A (pAdd B (cv ,yy))) (pAdd (pMul A B) (pMul A (cv ,xx)))
								(pAdd (pMul A B) (pMul A (cv ,yy)))
								(! Tmuleq2d (wceq (cv ,xx) (cv ,yy)) A (pAdd B (cv ,xx)) (pAdd B (cv ,yy))
									(! Taddeq2 B (cv ,xx) (cv ,yy)))
								(! Taddeq2d (wceq (cv ,xx) (cv ,yy)) (pMul A B) (pMul A (cv ,xx))
									(pMul A (cv ,yy)) (! Tmuleq2 A (cv ,xx) (cv ,yy))))
							(! Teqeqd (wceq (cv ,xx) (ms (cv ,yy))) (pMul A (pAdd B (cv ,xx)))
								(pMul A (pAdd B (ms (cv ,yy)))) (pAdd (pMul A B) (pMul A (cv ,xx)))
								(pAdd (pMul A B) (pMul A (ms (cv ,yy))))
								(! Tmuleq2d (wceq (cv ,xx) (ms (cv ,yy))) A (pAdd B (cv ,xx))
									(pAdd B (ms (cv ,yy))) (! Taddeq2 B (cv ,xx) (ms (cv ,yy))))
								(! Taddeq2d (wceq (cv ,xx) (ms (cv ,yy))) (pMul A B) (pMul A (cv ,xx))
									(pMul A (ms (cv ,yy))) (! Tmuleq2 A (cv ,xx) (ms (cv ,yy)))))
							(Lmpd
								(Lmpd (Lsyl (! pAdd0 (pMul A B)) (sylc pMulNat ha hb))
									(Lmpd
										(Lmpd (Lsyl (! pMul0 A) ha)
											(La1i (! Taddeq2 (pMul A B) (pMul A (mz)) (mz))))
										(La1i
											(! Teqtr (pAdd (pMul A B) (pMul A (mz))) (pAdd (pMul A B) (mz))
												(pMul A B)))))
								(Lmpd (Lmpd (Lsyl (! pAdd0 B) hb) (La1i (! Tmuleq2 A (pAdd B (mz)) B)))
									(La1i
										(! Teqtr4 (pMul A (pAdd B (mz))) (pMul A B)
											(pAdd (pMul A B) (pMul A (mz)))))))
							(! Heqtr4g (wa G (pNat (cv ,yy)))
								(wceq (pMul A (pAdd B (cv ,yy))) (pAdd (pMul A B) (pMul A (cv ,yy))))
								(pAdd (pMul A (pAdd B (cv ,yy))) A)
								(pAdd (pAdd (pMul A B) (pMul A (cv ,yy))) A) (pMul A (pAdd B (ms (cv ,yy))))
								(pAdd (pMul A B) (pMul A (ms (cv ,yy))))
								(Lmpd
									(sylc (! pMulS A (pAdd B (cv ,yy))) (anwl ha) (sylc pAddNat (anwl hb) anr))
									(Lmpd
										(Lmpd (sylc (! pAddS B (cv ,yy)) (anwl hb) anr)
											(La1i (! Tmuleq2 A (pAdd B (ms (cv ,yy))) (ms (pAdd B (cv ,yy))))))
										(La1i
											(! Teqtr (pMul A (pAdd B (ms (cv ,yy))))
												(pMul A (ms (pAdd B (cv ,yy))))
												(pAdd (pMul A (pAdd B (cv ,yy))) A)))))
								(Lmpd
									(! Daddass (wa G (pNat (cv ,yy))) (pMul A B) (pMul A (cv ,yy)) A
										(sylc pMulNat (anwl ha) (anwl hb)) (sylc pMulNat (anwl ha) anr)
										(anwl ha))
									(Lmpd
										(Lmpd (sylc (! pMulS A (cv ,yy)) (anwl ha) anr)
											(La1i
												(! Taddeq2 (pMul A B) (pMul A (ms (cv ,yy)))
													(pAdd (pMul A (cv ,yy)) A))))
										(La1i
											(! Teqtr4 (pAdd (pMul A B) (pMul A (ms (cv ,yy))))
												(pAdd (pMul A B) (pAdd (pMul A (cv ,yy)) A))
												(pAdd (pAdd (pMul A B) (pMul A (cv ,yy))) A)))))
								(La1i
									(! Taddeq1 (pMul A (pAdd B (cv ,yy))) (pAdd (pMul A B) (pMul A (cv ,yy)))
										A))))))))
		(theorem F pub Tmuladd ((A B C class) (ha #"pNat A") (hb #"pNat B") (hc #"pNat C"))
			#"((pMul A (pAdd B C)) = (pAdd (pMul A B) (pMul A C)))"
			'(ax_mp tru (! Dmuladd (wtru) A B C (La1i ha) (La1i hb) (La1i hc))))
		(theorem F Daddmul ((G wff) (A B C class) (ha #"G -> pNat A") (hb #"G -> pNat B") (hc #"G -> pNat C"))
			#"G -> ((pMul (pAdd A B) C) = (pAdd (pMul A C) (pMul B C)))"
			'(Lmpd
				(Lmpd
					(Lmpd (! Dmulcom G C B hc hb)
						(Lmpd (! Dmulcom G C A hc ha)
							(La1i (! pAddEq (pMul C A) (pMul A C) (pMul C B) (pMul B C)))))
					(Lmpd (! Dmuladd G C A B hc ha hb)
						(La1i
							(! Teqtr (pMul C (pAdd A B)) (pAdd (pMul C A) (pMul C B))
								(pAdd (pMul A C) (pMul B C))))))
				(Lmpd (! Dmulcom G (pAdd A B) C (sylc pAddNat ha hb) hc)
					(La1i (! Teqtr (pMul (pAdd A B) C) (pMul C (pAdd A B)) (pAdd (pMul A C) (pMul B C)))))))
		(theorem F pub Taddmul ((A B C class) (ha #"pNat A") (hb #"pNat B") (hc #"pNat C"))
			#"((pMul (pAdd A B) C) = (pAdd (pMul A C) (pMul B C)))"
			'(ax_mp tru (! Daddmul (wtru) A B C (La1i ha) (La1i hb) (La1i hc))))
		(theorem F Dmulass ((G wff) (A B C class) (ha #"G -> pNat A") (hb #"G -> pNat B") (hc #"G -> pNat C"))
			#"G -> ((pMul (pMul A B) C) = (pMul A (pMul B C)))"
			(let* ((xx (mm1-dummy 'xx 'set)) (yy (mm1-dummy 'yy 'set)))
				(refine
					`(Lmpd hc
						(! interpIndD ,xx ,yy G C (wceq (pMul (pMul A B) (cv ,xx)) (pMul A (pMul B (cv ,xx))))
							(wceq (pMul (pMul A B) (mz)) (pMul A (pMul B (mz))))
							(wceq (pMul (pMul A B) C) (pMul A (pMul B C)))
							(wceq (pMul (pMul A B) (cv ,yy)) (pMul A (pMul B (cv ,yy))))
							(wceq (pMul (pMul A B) (ms (cv ,yy))) (pMul A (pMul B (ms (cv ,yy)))))
							(! Teqeqd (wceq (cv ,xx) (mz)) (pMul (pMul A B) (cv ,xx)) (pMul (pMul A B) (mz))
								(pMul A (pMul B (cv ,xx))) (pMul A (pMul B (mz)))
								(! Tmuleq2 (pMul A B) (cv ,xx) (mz))
								(! Tmuleq2d (wceq (cv ,xx) (mz)) A (pMul B (cv ,xx)) (pMul B (mz))
									(! Tmuleq2 B (cv ,xx) (mz))))
							(! Teqeqd (wceq (cv ,xx) C) (pMul (pMul A B) (cv ,xx)) (pMul (pMul A B) C)
								(pMul A (pMul B (cv ,xx))) (pMul A (pMul B C))
								(! Tmuleq2 (pMul A B) (cv ,xx) C)
								(! Tmuleq2d (wceq (cv ,xx) C) A (pMul B (cv ,xx)) (pMul B C)
									(! Tmuleq2 B (cv ,xx) C)))
							(! Teqeqd (wceq (cv ,xx) (cv ,yy)) (pMul (pMul A B) (cv ,xx))
								(pMul (pMul A B) (cv ,yy)) (pMul A (pMul B (cv ,xx)))
								(pMul A (pMul B (cv ,yy))) (! Tmuleq2 (pMul A B) (cv ,xx) (cv ,yy))
								(! Tmuleq2d (wceq (cv ,xx) (cv ,yy)) A (pMul B (cv ,xx)) (pMul B (cv ,yy))
									(! Tmuleq2 B (cv ,xx) (cv ,yy))))
							(! Teqeqd (wceq (cv ,xx) (ms (cv ,yy))) (pMul (pMul A B) (cv ,xx))
								(pMul (pMul A B) (ms (cv ,yy))) (pMul A (pMul B (cv ,xx)))
								(pMul A (pMul B (ms (cv ,yy)))) (! Tmuleq2 (pMul A B) (cv ,xx) (ms (cv ,yy)))
								(! Tmuleq2d (wceq (cv ,xx) (ms (cv ,yy))) A (pMul B (cv ,xx))
									(pMul B (ms (cv ,yy))) (! Tmuleq2 B (cv ,xx) (ms (cv ,yy)))))
							(Lmpd
								(Lmpd (Lsyl (! pMul0 A) ha)
									(Lmpd (Lmpd (Lsyl (! pMul0 B) hb) (La1i (! Tmuleq2 A (pMul B (mz)) (mz))))
										(La1i (! Teqtr (pMul A (pMul B (mz))) (pMul A (mz)) (mz)))))
								(Lmpd (Lsyl (! pMul0 (pMul A B)) (sylc pMulNat ha hb))
									(La1i (! Teqtr4 (pMul (pMul A B) (mz)) (mz) (pMul A (pMul B (mz)))))))
							(! Heqtr4g (wa G (pNat (cv ,yy)))
								(wceq (pMul (pMul A B) (cv ,yy)) (pMul A (pMul B (cv ,yy))))
								(pAdd (pMul (pMul A B) (cv ,yy)) (pMul A B))
								(pAdd (pMul A (pMul B (cv ,yy))) (pMul A B)) (pMul (pMul A B) (ms (cv ,yy)))
								(pMul A (pMul B (ms (cv ,yy))))
								(sylc (! pMulS (pMul A B) (cv ,yy)) (sylc pMulNat (anwl ha) (anwl hb)) anr)
								(Lmpd
									(! Dmuladd (wa G (pNat (cv ,yy))) A (pMul B (cv ,yy)) B (anwl ha)
										(sylc pMulNat (anwl hb) anr) (anwl hb))
									(Lmpd
										(Lmpd (sylc (! pMulS B (cv ,yy)) (anwl hb) anr)
											(La1i
												(! Tmuleq2 A (pMul B (ms (cv ,yy))) (pAdd (pMul B (cv ,yy)) B))))
										(La1i
											(! Teqtr (pMul A (pMul B (ms (cv ,yy))))
												(pMul A (pAdd (pMul B (cv ,yy)) B))
												(pAdd (pMul A (pMul B (cv ,yy))) (pMul A B))))))
								(La1i
									(! Taddeq1 (pMul (pMul A B) (cv ,yy)) (pMul A (pMul B (cv ,yy)))
										(pMul A B)))))))))
		(theorem F pub Tmulass ((A B C class) (ha #"pNat A") (hb #"pNat B") (hc #"pNat C"))
			#"((pMul (pMul A B) C) = (pMul A (pMul B C)))"
			'(ax_mp tru (! Dmulass (wtru) A B C (La1i ha) (La1i hb) (La1i hc))))
		(theorem F Dmullass
			((G wff) (A B C class) (ha #"G -> pNat A") (hb #"G -> pNat B") (hc #"G -> pNat C"))
			#"G -> ((pMul A (pMul B C)) = (pMul B (pMul A C)))"
			'(Lmpd
				(Lmpd (! Dmulass G B A C hb ha hc)
					(Lmpd (Lmpd (! Dmulcom G A B ha hb) (La1i (! Tmuleq1 (pMul A B) (pMul B A) C)))
						(La1i (! Teqtr (pMul (pMul A B) C) (pMul (pMul B A) C) (pMul B (pMul A C))))))
				(Lmpd (! Dmulass G A B C ha hb hc)
					(La1i (! Teqtr3 (pMul A (pMul B C)) (pMul (pMul A B) C) (pMul B (pMul A C)))))))
		(theorem F pub Tmullass ((A B C class) (ha #"pNat A") (hb #"pNat B") (hc #"pNat C"))
			#"((pMul A (pMul B C)) = (pMul B (pMul A C)))"
			'(ax_mp tru (! Dmullass (wtru) A B C (La1i ha) (La1i hb) (La1i hc))))
		(theorem F Dmulrass
			((G wff) (A B C class) (ha #"G -> pNat A") (hb #"G -> pNat B") (hc #"G -> pNat C"))
			#"G -> ((pMul (pMul A B) C) = (pMul (pMul A C) B))"
			'(Lmpd
				(Lmpd (! Dmulass G A C B ha hc hb)
					(Lmpd (Lmpd (! Dmulcom G B C hb hc) (La1i (! Tmuleq2 A (pMul B C) (pMul C B))))
						(La1i (! Teqtr4 (pMul A (pMul B C)) (pMul A (pMul C B)) (pMul (pMul A C) B)))))
				(Lmpd (! Dmulass G A B C ha hb hc)
					(La1i (! Teqtr (pMul (pMul A B) C) (pMul A (pMul B C)) (pMul (pMul A C) B))))))
		(theorem F pub Tmulrass ((A B C class) (ha #"pNat A") (hb #"pNat B") (hc #"pNat C"))
			#"((pMul (pMul A B) C) = (pMul (pMul A C) B))"
			'(ax_mp tru (! Dmulrass (wtru) A B C (La1i ha) (La1i hb) (La1i hc))))
		(theorem F Db00 ((G wff)) #"G -> ((Tb0 mz) = mz)"
			'(Lsyl (! pAdd0 (mz)) (La1i pZeroNat)))
		(theorem F pub Tb00 () #"((Tb0 mz) = mz)"
			'(ax_mp tru (! Db00 (wtru))))
		(theorem F Db10 ((G wff)) #"G -> ((Tb1 mz) = (ms mz))"
			'(Lmpd (! Db00 G) (La1i (! Tsuceq (Tb0 (mz)) (mz)))))
		(theorem F pub Tb10 () #"((Tb1 mz) = (ms mz))"
			'(ax_mp tru (! Db10 (wtru))))
		(theorem F Db0mul21 ((G wff) (N class) (hn #"G -> pNat N")) #"G -> ((pMul (ms (ms mz)) N) = (Tb0 N))"
			'(! Dmul21 G N hn))
		(theorem F pub Tb0mul21 ((N class) (hn #"pNat N")) #"((pMul (ms (ms mz)) N) = (Tb0 N))"
			'(ax_mp tru (! Db0mul21 (wtru) N (La1i hn))))
		(theorem F Db0mul22 ((G wff) (N class) (hn #"G -> pNat N")) #"G -> ((pMul N (ms (ms mz))) = (Tb0 N))"
			'(! Dmul22 G N hn))
		(theorem F pub Tb0mul22 ((N class) (hn #"pNat N")) #"((pMul N (ms (ms mz))) = (Tb0 N))"
			'(ax_mp tru (! Db0mul22 (wtru) N (La1i hn))))
		(theorem F Db1mul21 ((G wff) (N class) (hn #"G -> pNat N"))
			#"G -> ((pAdd (pMul (ms (ms mz)) N) (ms mz)) = (Tb1 N))"
			'(Lmpd (! Dadd12 G (Tb0 N) (Lsyl Tb0Nat hn))
				(Lmpd (Lmpd (! Db0mul21 G N hn) (La1i (! Taddeq1 (pMul (ms (ms (mz))) N) (Tb0 N) (ms (mz)))))
					(La1i (! Teqtr (pAdd (pMul (ms (ms (mz))) N) (ms (mz))) (pAdd (Tb0 N) (ms (mz))) (Tb1 N))))))
		(theorem F pub Tb1mul21 ((N class) (hn #"pNat N")) #"((pAdd (pMul (ms (ms mz)) N) (ms mz)) = (Tb1 N))"
			'(ax_mp tru (! Db1mul21 (wtru) N (La1i hn))))
		(theorem F Dsucb0 ((G wff) (A class) (ha #"G -> pNat A")) #"G -> ((ms (Tb0 A)) = (Tb1 A))"
			'(Lmpd ha (a1d (La1i (! mEqId (ms (Tb0 A)))))))
		(theorem F pub Tsucb0 ((A class) (ha #"pNat A")) #"((ms (Tb0 A)) = (Tb1 A))"
			'(ax_mp tru (! Dsucb0 (wtru) A (La1i ha))))
		(theorem F Dsucb1 ((G wff) (A class) (ha #"G -> pNat A")) #"G -> ((ms (Tb1 A)) = (Tb0 (ms A)))"
			'(Lmpd (Lmpd (sylc (! pAddS A A) ha ha) (La1i (! Tsuceq (pAdd A (ms A)) (Tb1 A))))
				(Lmpd (! DaddS1 G A (ms A) ha (Lsyl pSuccNat ha))
					(La1i (! Teqtr2 (Tb0 (ms A)) (ms (pAdd A (ms A))) (ms (Tb1 A)))))))
		(theorem F pub Tsucb1 ((A class) (ha #"pNat A")) #"((ms (Tb1 A)) = (Tb0 (ms A)))"
			'(ax_mp tru (! Dsucb1 (wtru) A (La1i ha))))
		(theorem F Daddb00 ((G wff) (A B class) (ha #"G -> pNat A") (hb #"G -> pNat B"))
			#"G -> ((pAdd (Tb0 A) (Tb0 B)) = (Tb0 (pAdd A B)))"
			'(! Dadd4 G A A B B ha ha hb hb))
		(theorem F pub Taddb00 ((A B class) (ha #"pNat A") (hb #"pNat B"))
			#"((pAdd (Tb0 A) (Tb0 B)) = (Tb0 (pAdd A B)))"
			'(ax_mp tru (! Daddb00 (wtru) A B (La1i ha) (La1i hb))))
		(theorem F Daddb01 ((G wff) (A B class) (ha #"G -> pNat A") (hb #"G -> pNat B"))
			#"G -> ((pAdd (Tb0 A) (Tb1 B)) = (Tb1 (pAdd A B)))"
			'(Lmpd (Lmpd (! Daddb00 G A B ha hb) (La1i (! Tsuceq (pAdd (Tb0 A) (Tb0 B)) (Tb0 (pAdd A B)))))
				(Lmpd (sylc (! pAddS (Tb0 A) (Tb0 B)) (Lsyl Tb0Nat ha) (Lsyl Tb0Nat hb))
					(La1i (! Teqtr (pAdd (Tb0 A) (Tb1 B)) (ms (pAdd (Tb0 A) (Tb0 B))) (Tb1 (pAdd A B)))))))
		(theorem F pub Taddb01 ((A B class) (ha #"pNat A") (hb #"pNat B"))
			#"((pAdd (Tb0 A) (Tb1 B)) = (Tb1 (pAdd A B)))"
			'(ax_mp tru (! Daddb01 (wtru) A B (La1i ha) (La1i hb))))
		(theorem F Daddb10 ((G wff) (A B class) (ha #"G -> pNat A") (hb #"G -> pNat B"))
			#"G -> ((pAdd (Tb1 A) (Tb0 B)) = (Tb1 (pAdd A B)))"
			'(Lmpd
				(Lmpd (Lmpd (! Daddcom G B A hb ha) (La1i (! Tb1eq (pAdd B A) (pAdd A B))))
					(Lmpd (! Daddb01 G B A hb ha)
						(La1i (! Teqtr (pAdd (Tb0 B) (Tb1 A)) (Tb1 (pAdd B A)) (Tb1 (pAdd A B))))))
				(Lmpd (! Daddcom G (Tb1 A) (Tb0 B) (Lsyl pSuccNat (Lsyl Tb0Nat ha)) (Lsyl Tb0Nat hb))
					(La1i (! Teqtr (pAdd (Tb1 A) (Tb0 B)) (pAdd (Tb0 B) (Tb1 A)) (Tb1 (pAdd A B)))))))
		(theorem F pub Taddb10 ((A B class) (ha #"pNat A") (hb #"pNat B"))
			#"((pAdd (Tb1 A) (Tb0 B)) = (Tb1 (pAdd A B)))"
			'(ax_mp tru (! Daddb10 (wtru) A B (La1i ha) (La1i hb))))
		(theorem F Daddb11 ((G wff) (A B class) (ha #"G -> pNat A") (hb #"G -> pNat B"))
			#"G -> ((pAdd (Tb1 A) (Tb1 B)) = (Tb0 (ms (pAdd A B))))"
			'(Lmpd
				(Lmpd (! Dsucb1 G (pAdd A B) (sylc pAddNat ha hb))
					(Lmpd
						(Lmpd (! Daddb10 G A B ha hb)
							(La1i (! Tsuceq (pAdd (Tb1 A) (Tb0 B)) (Tb1 (pAdd A B)))))
						(La1i
							(! Teqtr (ms (pAdd (Tb1 A) (Tb0 B))) (ms (Tb1 (pAdd A B))) (Tb0 (ms (pAdd A B)))))))
				(Lmpd (sylc (! pAddS (Tb1 A) (Tb0 B)) (Lsyl pSuccNat (Lsyl Tb0Nat ha)) (Lsyl Tb0Nat hb))
					(La1i (! Teqtr (pAdd (Tb1 A) (Tb1 B)) (ms (pAdd (Tb1 A) (Tb0 B))) (Tb0 (ms (pAdd A B))))))))
		(theorem F pub Taddb11 ((A B class) (ha #"pNat A") (hb #"pNat B"))
			#"((pAdd (Tb1 A) (Tb1 B)) = (Tb0 (ms (pAdd A B))))"
			'(ax_mp tru (! Daddb11 (wtru) A B (La1i ha) (La1i hb))))))
