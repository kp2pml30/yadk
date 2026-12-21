# The little-endian writers' `sxc_wrOct` premises discharged by `sxa_wrLoV`, `sxa_wrHiV`: `sx_isNat` premises only
(define-library (bootstrap sx-compiler bridge emitw)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(only (bootstrap sx-compiler decode bytes) sxb-proj sxb-exps)
		(prefix (only (bootstrap sx-compiler bridge emitv) F) bootstrap/sx-compiler/bridge/emitv:)
		(prefix (only (bootstrap sx-compiler decode nat w3) F) bootstrap/sx-compiler/decode/nat/w3:))
	(export F)
	(begin
		(define F (unit "bootstrap/sx-compiler/bridge/emitw"))
		(import-unit F bootstrap/sx-compiler/bridge/emitv:F)
		(import-unit F bootstrap/sx-compiler/decode/nat/w3:F)
		(theorem F pub sxc_wrOctV ((X class)) #"sx_isNat X -> sxc_wrOct X" '(iand sxa_wrLoV sxa_wrHiV))
		# T applied to the proofs PS of its premises, in their context
		(define (app t ps) (fold (λ (acc p) `(Lmpd ,p ,acc)) `(La1i ,t) ps))
		# `sxc_wrOct (c_wr_hi^k X)` for k below K, TP proving `sx_isNat X`
		(define (octs tp k)
			(let loop ((j 0) (tp tp)) (if (= j k) '() (cons `(Lsyl sxc_wrOctV ,tp) (loop (+ j 1) `(Lsyl c_wr_hiTy ,tp))))))
		# the proof of T's conclusion from N `sx_isNat` premises, PRE the proofs before the octets of premise X
		(define (disch t n pre x k) (sxb-exps (- n 1) (app t (append pre (octs (sxb-proj x n) k)))))
		(define (ps n) (let loop ((j 1)) (if (> j n) '() (cons (sxb-proj j n) (loop (+ j 1))))))
		(theorem F pub sxc_wr_le64 ((X class)) #"sx_isNat X -> sxb_bytes (c_wr_le64 X) = wr_le64 (natv X)"
			(disch 'sxc_wr_le64W 1 (ps 1) 1 7))
		(theorem F pub sxc_bk_le32 ((X class)) #"sx_isNat X -> sxb_bytes (c_bk_le32 X) = bk_le32 (natv X)"
			(disch 'sxc_bk_le32W 1 (ps 1) 1 4))
		(theorem F pub sxc_wr_encMov ((I X class)) #"sx_isNat I -> sx_isNat X -> sxb_bytes (c_wr_encMov I X) = wr_encMov (natv I) (natv X)"
			(disch 'sxc_wr_encMovW 2 (ps 2) 2 7))
		(theorem F pub sxc_wr_header ((S class)) #"sx_isNat S -> sxb_bytes (c_wr_header S) = wr_header (natv S)"
			(disch 'sxc_wr_headerW 1 (ps 1) 1 7))
		(theorem F pub sxc_bk_eMovI ((G X class)) #"sx_isNat G -> sx_isNat X -> sxb_bytes (c_bk_eMovI G X) = bk_eMovI (natv G) (natv X)"
			(disch 'sxc_bk_eMovIW 2 (ps 2) 2 7))
		(theorem F pub sxc_bk_eAbs ((O G A class))
			#"sx_isNat O -> sx_isNat G -> sx_isNat A -> sxb_bytes (c_bk_eAbs O G A) = bk_eAbs (natv O) (natv G) (natv A)"
			(disch 'sxc_bk_eAbsW 3 (ps 3) 3 4))
		(theorem F pub sxc_bk_eLd ((G A class)) #"sx_isNat G -> sx_isNat A -> sxb_bytes (c_bk_eLd G A) = bk_eLd (natv G) (natv A)"
			(disch 'sxc_bk_eLdW 2 (ps 2) 2 4))
		(theorem F pub sxc_bk_eSt ((G A class)) #"sx_isNat G -> sx_isNat A -> sxb_bytes (c_bk_eSt G A) = bk_eSt (natv G) (natv A)"
			(disch 'sxc_bk_eStW 2 (ps 2) 2 4))))
