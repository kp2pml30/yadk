# A program of the bottom subset to the octets of a WASM module for a WASIp1 host

(define-library (backend wasm image)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(backend amd64-bootstrap ins) (backend amd64-bootstrap select) (backend amd64-bootstrap image) (backend wasm code)
		(backend wasm module) (backend wasm select))
	(export sx-bw-image bw-image)
	(begin
		(define-sx sx-bw-image (sx-bw-select)
			# -- What it takes: as the backend for amd64, but with the read and the write of WASIp1 for those of Linux

			(define-fn (bw-fits-op (f BOp) (n Nat) (e (List Bind))) Bool
				(match f
					((or ('bFdRead y z w) ('bFdWrite y z w)) (bool-and (ab-name y) (bool-and (ab-name z) (ab-name w))))
					((or ('bRead _ _ _) ('bWrite _ _ _)) 'False)
					(_ (ab-fits-op f n e))))
			(define-fn (bw-fits (t BTerm) (n Nat) (e (List Bind))) Bool
				(match t
					(('bLet x f k) (if (bool-and (ab-name x) (bw-fits-op f n e)) (bw-fits k n `(Cons (bind ,x ,(ab-ty f e)) ,e)) 'False))
					(('bDo g i) (if (bw-fits-op g n e) (bw-fits i n e) 'False))
					(('bBranch c u v) (if (ab-name c) (if (bw-fits u n e) (bw-fits v n e) 'False) 'False))
					(('bJump l xs) (bool-and (nat-lt l n) (ab-args xs)))
					(('bJumpInd v ys) (bool-and (ab-name v) (ab-args ys)))
					(('bExit c) (ab-name c))))
			(define-fn (bw-fits-all (bs (List BBlock)) (n Nat)) Bool
				(match bs ('Nil 'True) (('Cons ('bBlock ts t) r) (if (bw-fits t n (ab-params ts 1)) (bw-fits-all r n) 'False))))

			# the most parameters of a block or arguments of an indirect jump
			(define-fn (bw-max (x Nat) (y Nat)) Nat (if (nat-lt x y) y x))
			(define-fn (bw-most-in (t BTerm)) Nat
				(match t
					((or ('bLet _ _ k) ('bDo _ k)) (bw-most-in k))
					(('bBranch _ u v) (bw-max (bw-most-in u) (bw-most-in v)))
					(('bJumpInd _ ys) (list-len ys))
					((or ('bJump _ _) ('bExit _)) 0)))
			(define-fn (bw-most (bs (List BBlock))) Nat
				(match bs ('Nil 0) (('Cons ('bBlock ts t) r) (bw-max (list-len ts) (bw-max (bw-most-in t) (bw-most r))))))
			# the octets, unless there are too many for their number to have 32 bits
			(define-fn (bw-file (m Nat) (fs (List WFunc))) (Option (List Nat))
				(match (bw-valid m fs)
					('False 'None)
					('True (let ((o (bw-octets m fs))) (if (nat-lt (list-len o) #x100000000) `(Some ,o) 'None)))))
			(define-fn (bw-image (bs (List BBlock))) (Option (List Nat))
				(match (bool-and (ab-start bs) (bw-fits-all bs (list-len bs)))
					('False 'None)
					('True (bw-file (nat-inc (bw-most bs)) (bw-compile bs))))))))
