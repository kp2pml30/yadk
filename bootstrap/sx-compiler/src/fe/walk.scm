# The worklist of R3.1.3 `top/defs`: the blocks of a module, `r34_blocks`

(define-library (bootstrap sx-compiler src fe walk)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (bootstrap sx-compiler src yair) (bootstrap sx-compiler src fe wasm) (bootstrap sx-compiler src fe tmpl)
		(bootstrap sx-compiler src fe front))
	(export sx-fe-walk r34-s1 r34-s2 r34-s3 r34-s4 r34-push r34-blk r34-seen r34-B r34-W r34-I
		r34-next r34-z0 r34-done code-size funcs-size r34-fuel r34-iter r34-fin r34-entry r34-blocks)
	(begin
		(define-sx sx-fe-walk (sx-fe-front)
			# `r34_st B W I`: `ir_pair B (ir_pair W I)`
			(define-type State (or ('st (IrList (Block CodeVal)) (IrList Code) Nat)))
			# successor slots of `c`; one that does not apply repeats the rest, and the rest of empty code is empty
			(define-fn (r34-s1 (c Code)) Code (match c ('CNil 'CNil) (('CCons _ r) r)))
			(define-fn (r34-s2 (c Code)) Code
				(match c ((or ('CCons ('Block _ b) _) ('CCons ('Loop _ b) _)) b) (_ (r34-s1 c))))
			(define-fn (r34-s3 (c Code)) Code
				(match c (('CCons ('BrIf d) r) (fe-brCode d r)) (_ (r34-s1 c))))
			(define-fn (r34-s4 (c Code)) Code
				(match c (('CCons ('Br d) _) (match d ('Z (r34-s1 c)) (_ (fe-brCode (nat-pred d) 'CNil)))) (_ (r34-s1 c))))
			(define-fn (r34-push (c Code) (w (IrList Code))) (IrList Code)
				`(pair ,(r34-s1 c) (pair ,(r34-s2 c) (pair ,(r34-s3 c) (pair ,(r34-s4 c) ,w)))))
			(define-fn (r34-blk (m Module) (c Code)) (Block CodeVal) `(block (vCode ,c) ,(fe-S0) ,(fe-tmpl m c)))
			# some block of `b` has code value `c`
			(define-fn (r34-seen (b (IrList (Block CodeVal))) (c Code)) Bool
				(match b
					('nil 'False)
					(('pair ('block v _ _) rest) (if (sx-equal? v `(vCode ,c)) 'True (r34-seen rest c)))))
			(define-fn (r34-B (u State)) (IrList (Block CodeVal)) (match u (('st b _ _) b)))
			(define-fn (r34-W (u State)) (IrList Code) (match u (('st _ w _) w)))
			(define-fn (r34-I (u State)) Nat (match u (('st _ _ i) i)))
			# an empty worklist takes the body of function `I`, or stays when there is none; otherwise the top code is
			# dropped if it has a block, else its block is emitted and its successors are pushed
			(define-fn (r34-next (m Module) (u State)) State
				(match (r34-W u)
					('nil
						(if (nat-lt (r34-I u) (seq-len (mod-funcs m)))
							(match (fe-fn m (r34-I u))
								(('Some f) `(st ,(r34-B u) (pair ,(fn-body f) nil) ,(nat-inc (r34-I u))))
								('None u))
							u))
					(('pair c w)
						(if (r34-seen (r34-B u) c)
							`(st ,(r34-B u) ,w ,(r34-I u))
							`(st (pair ,(r34-blk m c) ,(r34-B u)) ,(r34-push c w) ,(r34-I u))))))
			(define-fn (r34-z0) State
				`(st (pair (block ,(fe-aZf) ,(fe-sZf) ,(fe-tZf))
						(pair (block ,(fe-aCp) ,(fe-sCp) ,(fe-tCp)) (pair (block ,(fe-aRet) ,(fe-S0) ,(fe-tHRet)) nil)))
					(pair ,(fe-cInvoke) (pair CNil (pair ,(fe-cRet) nil)))
					0))
			(define-fn (r34-done (m Module) (u State)) Bool
				(match (r34-W u)
					('nil (match (nat-lt (r34-I u) (seq-len (mod-funcs m))) ('True 'False) ('False 'True)))
					(('pair _ _) 'False)))
			# suffixes of `c`, nested bodies and the `br` codes a `br` or `br_if` adds: a bound on its reachable codes
			(define-fn (code-size (c Code)) Nat
				(match c
					('CNil 1)
					# the match on i heads the arm: a recursive call's argument is no value bound inside a leaf
					(('CCons i r)
						(match i
							((or ('Block _ b) ('Loop _ b)) (nat-add (nat-inc (code-size r)) (code-size b)))
							(('Br d) (nat-add (nat-inc (code-size r)) d))
							(('BrIf d) (nat-add (nat-inc (code-size r)) (nat-inc d)))
							(_ (nat-add (nat-inc (code-size r)) 0))))))
			(define-fn (funcs-size (fs (Seq Func))) Nat
				(match fs ('SNil 0) (('SCons f r) (nat-add (code-size (fn-body f)) (funcs-size r)))))
			# steps to the stop: each function body loaded once, each code popped once, a code emitted at most once and
			# pushing 4; `D` reachable codes, the 3 roots among them
			(define-fn (r34-fuel (m Module)) Nat
				(let* ((nf (seq-len (mod-funcs m))) (d (nat-add 3 (funcs-size (mod-funcs m)))))
					(nat-add (nat-add (nat-dbl nf) 3) (nat-mul 4 d))))
			# `r34-next` applied up to `f` times, stopping early at a stop, which `r34-next` keeps anyway
			(define-fn (r34-iter (m Module) (f Nat) (u State)) State
				(if (r34-done m u)
					u
					(match f
						('Z u)
						(_ (r34-iter m (nat-pred f) (r34-next m u))))))
			# `r34_fin`: the stop reached from `r34_z0`; `None` if the fuel runs out
			(define-fn (r34-fin (m Module)) (Option State)
				(let ((u (r34-iter m (r34-fuel m) (r34-z0)))) (if (r34-done m u) `(Some ,u) 'None)))
			(define-fn (r34-entry (m Module)) (Block CodeVal)
				`(block ,(fe-aEntry) ,(fe-S0) ,(if (fits m) (fe-tInvoke) (fe-tTrap))))
			# the entry, the reachable code blocks in reverse visiting order, the other helpers
			(define-fn (r34-blocks (m Module)) (Option (IrList (Block CodeVal)))
				(match (r34-fin m)
					(('Some u) `(Some (pair ,(r34-entry m) ,(r34-B u))))
					('None 'None))))))
