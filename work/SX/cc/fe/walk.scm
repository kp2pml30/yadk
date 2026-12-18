# The worklist of R3.1.3 `top/defs`: the blocks of a module, `r34_blocks`

(define-library (SX cc fe walk)
	(import (owl toplevel) (SX lisp sx) (SX lisp nat) (SX cc base) (SX cc yair) (SX cc fe wasm) (SX cc fe tmpl)
		(SX cc fe front))
	(export sx-fe-walk valty-eq seq-eq code-eq r34-s1 r34-s2 r34-s3 r34-s4 r34-push r34-blk r34-seen r34-B r34-W r34-I
		r34-next r34-z0 r34-done code-size funcs-size r34-fuel r34-iter r34-fin r34-entry r34-blocks)
	(begin
		(define-sx sx-fe-walk (sx-fe-front)
			# `r34_st B W I`: `ir_pair B (ir_pair W I)`
			(define-type State (or ('st (IrList (Block CodeVal)) (IrList Code) Nat)))
			(define-fn (valty-eq (a ValTy) (b ValTy)) Bool
				(match a
					('I32 (match b ('I32 'True) ('I64 'False)))
					('I64 (match b ('I64 'True) ('I32 'False)))))
			(define-fn (seq-eq (eq (-> t t Bool)) (a (Seq t)) (b (Seq t))) Bool
				(match a
					('SNil (match b ('SNil 'True) (('SCons _ _) 'False)))
					(('SCons x r) (match b ('SNil 'False) (('SCons y s) (if (eq x y) (seq-eq eq r s) 'False))))))
			# `a = b` on code lists, the instruction compared inline
			(define-fn (code-eq (a Code) (b Code)) Bool
				(match a
					('CNil (match b ('CNil 'True) (('CCons _ _) 'False)))
					(('CCons i r)
						(match b
							('CNil 'False)
							(('CCons j s)
								(if
									(match i
										(('C32 x) (match j (('C32 y) (nat-eq x y)) (_ 'False)))
										(('C64 x) (match j (('C64 y) (nat-eq x y)) (_ 'False)))
										('A32 (match j ('A32 'True) (_ 'False)))
										('A64 (match j ('A64 'True) (_ 'False)))
										('S32 (match j ('S32 'True) (_ 'False)))
										('S64 (match j ('S64 'True) (_ 'False)))
										('E32 (match j ('E32 'True) (_ 'False)))
										('E64 (match j ('E64 'True) (_ 'False)))
										('Z32 (match j ('Z32 'True) (_ 'False)))
										('Z64 (match j ('Z64 'True) (_ 'False)))
										(('Get x) (match j (('Get y) (nat-eq x y)) (_ 'False)))
										(('Set x) (match j (('Set y) (nat-eq x y)) (_ 'False)))
										(('Block rs x)
											(match j (('Block ss y) (if (seq-eq valty-eq rs ss) (code-eq x y) 'False)) (_ 'False)))
										(('Loop rs x)
											(match j (('Loop ss y) (if (seq-eq valty-eq rs ss) (code-eq x y) 'False)) (_ 'False)))
										(('Br x) (match j (('Br y) (nat-eq x y)) (_ 'False)))
										(('BrIf x) (match j (('BrIf y) (nat-eq x y)) (_ 'False)))
										(('Call x) (match j (('Call y) (nat-eq x y)) (_ 'False)))
										('Ret (match j ('Ret 'True) (_ 'False)))
										(('Load x o)
											(match j (('Load y p) (if (nat-eq x y) (nat-eq o p) 'False)) (_ 'False)))
										(('Store x o)
											(match j (('Store y p) (if (nat-eq x y) (nat-eq o p) 'False)) (_ 'False)))
										('Size (match j ('Size 'True) (_ 'False))))
									(code-eq r s)
									'False))))))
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
			# some block of `b` has code value `c`; a helper's is never a code list
			(define-fn (r34-seen (b (IrList (Block CodeVal))) (c Code)) Bool
				(match b
					('nil 'False)
					(('pair ('block v _ _) rest)
						(match v
							(('vCode d) (if (code-eq d c) 'True (r34-seen rest c)))
							(('vHelper _) (r34-seen rest c))))))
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
					(('CCons i r)
						(nat-add (nat-inc (code-size r))
							(match i
								((or ('Block _ b) ('Loop _ b)) (code-size b))
								(('Br d) d)
								(('BrIf d) (nat-inc d))
								(_ 0))))))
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
						(('B0 n) (r34-iter m n (r34-iter m n u)))
						(('B1 n) (r34-iter m n (r34-iter m n (r34-next m u)))))))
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
