# Transpiled once from R3.1.3/backend/isaDecode.mm1 at 53d8059; this is the source
(define-library (backend amd64 layout isaDecode)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (backend amd64 layout isa) F) backend/amd64/layout/isa:)
		(only (backend amd64 layout isa) p4-len p4-ops)
		(only (backend amd64 block xsLib) xs-range)
		(only (model amd64 mem sem) bkM-nat bkM-ne bkM-pj bkM-tgt))
	(export F p4-target p4-noOld p4-nos p4-slots p4-diff p4-branch p4-project p4-inject p4-decode)
	(begin
		(define F (unit "backend/amd64/layout/isaDecode"))
		(import-unit F backend/amd64/layout/isa:F)
		(define (p4-target xs)
			(let* ((n (p4-len xs)))
				(map
					(lambda (i)
						(let* ((b (mm1-nth i xs))) (list b 1 (list 'bkM_rgC (bkM-nat b) (bkM-pj (+ i 1) n)))))
					(xs-range 0 n))))
		(define (p4-noOld k)
			(mm1-lazy (refine (list 'inotda (list 'imp (bkM-tgt (p4-target (mm1-nth k p4-ops)) 0 #false))))))
		(define p4-nos '(p4_noOldLoad8 p4_noOldStore8 p4_noOldZx8 p4_noOldShl32 p4_noOldLoad64 p4_noOldStore64))
		(define p4-slots '(p4_slotLoad8 p4_slotStore8 p4_slotZx8 p4_slotShl32 p4_slotLoad64 p4_slotStore64))
		(define p4-last (- (length p4-ops) 1))
		(define (p4-diff a b i) (if (= (mm1-nth i a) (mm1-nth i b)) (p4-diff a b (+ i 1)) i))
		(define (p4-branch k j)
			(if (= k j) '(ax_1 anr)
				(let* ((a (mm1-nth k p4-ops)) (b (mm1-nth j p4-ops)))
					(let* ((i (p4-diff a b 0)))
						(list 'exp
							(list 'sylc 'absurd (list 'La1i (bkM-ne (mm1-nth i a) (mm1-nth i b)))
								(list 'bkM_atFun (list 'Lsyl (bkM-pj (+ i 1) (p4-len a)) 'anl) (list 'Lsyl (bkM-pj (+ i 1) (p4-len b)) '(Lsyl anl anr)))))))))
		(define (p4-project k)
			(list 'eord (list 'exp (list 'sylc 'absurd (list 'Lsyl (mm1-nth k p4-nos) 'anl) 'anr))
				(let rows ((j 0))
					(if (= j p4-last) (p4-branch k j) (list 'eord (p4-branch k j) (rows (+ j 1)))))))
		(define (p4-inject k p)
			(list 'orrd
				(let rows ((j 0))
					(cond
						((= j p4-last) p)
						((= j k) (list 'orld p))
						(else (list 'orrd (rows (+ j 1))))))))
		(define (p4-decode k)
			(mm1-lazy
				(refine
					(list 'Lsyl (list 'ibid (p4-project k) (list 'exp (p4-inject k 'Lid)))
						(mm1-nth k p4-slots)))))
		(theorem F p4_noOldLoad8 ((M P R N S W class)) #"p4_opLoad8 M P -> ~ a64_ins M P R N S W"
			(mm1-proof (p4-noOld 0)))
		(theorem F p4_noOldStore8 ((M P R N S W class)) #"p4_opStore8 M P -> ~ a64_ins M P R N S W"
			(mm1-proof (p4-noOld 1)))
		(theorem F p4_noOldZx8 ((M P R N S W class)) #"p4_opZx8 M P -> ~ a64_ins M P R N S W"
			(mm1-proof (p4-noOld 2)))
		(theorem F p4_noOldShl32 ((M P R N S W class)) #"p4_opShl32 M P -> ~ a64_ins M P R N S W"
			(mm1-proof (p4-noOld 3)))
		(theorem F p4_noOldLoad64 ((M P R N S W class)) #"p4_opLoad64 M P -> ~ a64_ins M P R N S W"
			(mm1-proof (p4-noOld 4)))
		(theorem F p4_noOldStore64 ((M P R N S W class)) #"p4_opStore64 M P -> ~ a64_ins M P R N S W"
			(mm1-proof (p4-noOld 5)))
		(theorem F pub p4_decLoad8 ((M P R N S W class))
			#"bk_slot M P p4_eLoad8 -> (p4_ins M P R N S W <-> p4_fxLoad8 M P R N S W)"
			(mm1-proof (p4-decode 0)))
		(theorem F pub p4_decStore8 ((M P R N S W class))
			#"bk_slot M P p4_eStore8 -> (p4_ins M P R N S W <-> p4_fxStore8 M P R N S W)"
			(mm1-proof (p4-decode 1)))
		(theorem F pub p4_decZx8 ((M P R N S W class))
			#"bk_slot M P p4_eZx8 -> (p4_ins M P R N S W <-> p4_fxZx8 M P R N S W)"
			(mm1-proof (p4-decode 2)))
		(theorem F pub p4_decShl32 ((M P R N S W class))
			#"bk_slot M P p4_eShl32 -> (p4_ins M P R N S W <-> p4_fxShl32 M P R N S W)"
			(mm1-proof (p4-decode 3)))
		(theorem F pub p4_decLoad64 ((M P R N S W class))
			#"bk_slot M P p4_eLoad64 -> (p4_ins M P R N S W <-> p4_fxLoad64 M P R N S W)"
			(mm1-proof (p4-decode 4)))
		(theorem F pub p4_decStore64 ((M P R N S W class))
			#"bk_slot M P p4_eStore64 -> (p4_ins M P R N S W <-> p4_fxStore64 M P R N S W)"
			(mm1-proof (p4-decode 5)))))
