# What the 2 plainest events are on Linux
(define-library (frontend lisp source linux-example)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(frontend sx text terms)
		(only (frontend sx source tac) tset meet clashed)
		(only (frontend lisp source steps) wits)
		(prefix (only (frontend lisp source linux) F) frontend/lisp/source/linux:))
	(export F)
	(begin
		(define F (unit "frontend/lisp/source/linux-example"))
		(import-unit F frontend/lisp/source/linux:F)
		(theorem F pub lke_ok ((C G H class)) #"lk_event C lm_ok G H <-> H = pr (linux_amd64_exitEvent mz) G"
			(let ((other (λ (names event) (el-ex names (leaf (clashed (meet '(0 . 0) event (fst (fst 'anr)))))))))
				(with-dummies (d1 d2 d3 d4 d5 d6)
					`(ibii
						,(el 'Lid
							(el-or
								(list (leaf (snd 'anr)) (other '(m g) '(1 . m)) (other '(n m g) '(4 . 0)) (other '(s t g) '(2 s . t))
									(other '(s n r) '(3 . s)) (other '(n r) '(5 . 0)))))
						,(nth-or 0 6 `(iand ,refl Lid))))))
		(theorem F pub lke_error ((C class) (g set)) #"lk_event C (lm_err bytes_empty) g (pr (linux_amd64_exitEvent u1) g)"
			(with-dummies (d1 d2 d3 d4)
				`(ax_mp tru
					,(wits `((m ,(num-set 0)) (h xSetS) (t ,(num-set 0)) (j xSetS) (x ,(tset '(0 . g))) (y ,(tset '(0 . g))))
						(nth-or 1 6
							(ex '(m h)
								`(iand
									(iand (sylc xPairEq ,refl ,(sym (at 6 1)))
										,(ex '(t j)
											`(iand
												,(ex '(x y)
													`(iand (iand ,(at 6 5) ,(tr (at 6 6) `(sylc xPairEq ,(sym (at 6 3)) ,(sym (at 6 4))))) (Lsyl ioR0 ,(to (at 6 6) (at 6 5)))))
												(orld (iand ,(to (at 6 3) (at 6 1)) ,(to (at 6 2) (at 6 4)))))))
									(sylc xPairEq ,refl ,(sym (at 6 2))))))))))))
