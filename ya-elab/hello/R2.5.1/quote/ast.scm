# Transpiled from R2.5.1/quote/ast.mm1 by tools/mm1-transpile (ELABORATOR.md E12): regenerate, do not edit
(define-library (hello R2.5.1 quote ast)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (hello R2.5.1 quote pair) F) R2.5.1/quote/pair:))
	(export F)
	(begin
		(define F (unit "R2.5.1/quote/ast.mm1"))
		(import-unit F R2.5.1/quote/pair:F)
		# Statement list: `quote_cons` of a statement and the rest, ending in `quote_nil`
		(def F quote_nil () class #"mz")
		(def F quote_cons ((W L class)) class #"quote_pair W L")
		# Operands: a literal value, or a reference to the `let` named `I`
		(def F quote_lit ((V class)) class #"quote_pair mz V")
		(def F quote_ref ((I class)) class #"quote_pair (Tb1 mz) I")
		# Types by width: `(bv 1)` and `(bv 64)`
		(def F quote_tyBit () class #"Tb1 mz")
		(def F quote_tyWord () class #"Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb0 (Tb1 mz))))))")
		# `let I: T = V`; bindings are a finite set built by `quote_let`
		(def F quote_bind ((I T V class)) class #"quote_pair I (quote_pair T V)")
		(def F quote_noLets () class #"mz")
		(def F quote_let ((G B class) (dummy x set)) class #"{x | x ec. G \/ x = B}")
		# Statement `O(H, A, N)`; op tag 0 is `sys_write1`, any other tag is unsupported
		(def F quote_opWrite () class #"mz")
		(def F quote_stmt ((O H A N class)) class #"quote_pair O (quote_pair H (quote_pair A N))")
		(def F quote_write1 ((H A N class)) class #"quote_stmt quote_opWrite H A N")
		# A literal of type `T`: 0 or 1 for `(bv 1)`, below 2^64 for `(bv 64)`
		(def F quote_typed ((T V class)) wff
			#"pNat V /\ ((T = quote_tyBit /\ (V = mz \/ V = Tb1 mz)) \/ (T = quote_tyWord /\ paLT V word_mod64))")
		# Operand `X` read at type `T` under bindings `G` has value `v`
		(def F quote_val ((G X T class) (v set) (dummy i set)) wff
			#"quote_typed T v /\ (X = quote_lit v \/ E. i (X = quote_ref i /\ quote_bind i T v e. G))")
		# Every binding is a typed literal and binding names are unique
		(def F quote_letsOk ((G class) (dummy b c i t v y z set)) wff
			#"A. b (b ec. G -> E. i E. t E. v (b = quote_bind i t v /\ quote_typed t v)) /\ A. b A. c A. i A. y A. z (b ec. G -> c ec. G -> b = quote_pair i y -> c = quote_pair i z -> b =s c)")
		# The slice `[a, a + n)` is inside data `D`, which is below 2^64 octets, and `n` fits one Linux write
		(def F quote_span ((D class) (a n set) (dummy k set)) wff
			#"E. k (bytes_seq D k /\ paLT k word_mod64 /\ (pAdd a n = k \/ paLT (pAdd a n) k)) /\ sys_fits n")
		# `sys_write1` on memory `M` with word offset and count in range
		(def F quote_stmtOk ((M D G class) (w set) (dummy a h n x y set)) wff
			#"E. h E. x E. y E. a E. n (w = quote_write1 h x y /\ h = M /\ quote_val G x quote_tyWord a /\ quote_val G y quote_tyWord n /\ quote_span D a n)")
		(def F quote_accStep ((M D G class) (dummy u v w set)) class
			#"relationClass u v (E. w (zOp w v u /\ quote_stmtOk M D G w))")
		# `v` is reachable from `z` in finitely many `R` steps
		(def F quote_reach ((z set) (R class) (v set) (dummy n set)) wff
			#"E. n (finiteNat n /\ foldVal z R n v)")
		# Every statement of list `L` is accepted, and `L` ends in `quote_nil`
		(def F quote_listAccepted ((M D G L class) (dummy l v set)) wff
			#"E. l E. v (l = L /\ quote_reach l (quote_accStep M D G) v /\ zEmpty v)")
		# Validation of block `(M, D, G, L, X)`: memory name `M` with initial octets `D` below 2^64 in length,
		# bindings `G`, statements `L` and exit operand `X` of type `(bv 1)`
		(def F quote_accepted ((M D G L X class) (dummy b k set)) wff
			#"quote_isSet M /\ E. k (bytes_seq D k /\ paLT k word_mod64) /\ quote_letsOk G /\ quote_listAccepted M D G L /\ E. b quote_val G X quote_tyBit b")
		# One returning `sys_write1` of statement `w` on world `s`, handle `h`, memory `d`: trace `t` starts
		# with its event, which host `Hc` admits, and continues with `t2`
		(def F quote_exec ((Hc M G class) (s h d w t t2 set) (dummy a e k l n r x y set)) wff
			#"E. k E. x E. y (w = quote_write1 k x y /\ (k = M /\ E. a (quote_val G x quote_tyWord a /\ E. n (quote_val G y quote_tyWord n /\ E. r E. l E. e (sys_write1 s h a n s (bytes_slice d a n) r l e /\ e ec. Hc /\ zOp e t2 t)))))")
		(def F quote_runStep ((Hc M G class) (s h d set) (dummy l l2 t t2 u v w set)) class
			#"relationClass u v (E. l E. t E. l2 E. t2 E. w (zOp l t u /\ zOp l2 t2 v /\ zOp w l2 l /\ quote_exec Hc M G s h d w t t2))")
		# Statement list `l` consumes trace `tr` in order, leaving no statement and no event (`z` empty), then
		# the block exits with bit `b` as outcome `o`
		(def F quote_runList ((Hc M G class) (s h d l tr o b set) (dummy u v z set)) wff
			#"E. u E. v E. z (zOp l tr u /\ quote_reach u (quote_runStep Hc M G s h d) v /\ zOp z z v /\ src_exit o b z)")
		# Labelled run of block `(M, D, G, L, X)` under host `Hc` from world `s` whose handle `h` holds `D`
		(def F quote_run ((Hc M D G L X class) (s h tr o set) (dummy b d l set)) wff
			#"E. d E. b E. l (d = D /\ sys_mem s h d /\ quote_val G X quote_tyBit b /\ l = L /\ quote_runList Hc M G s h d l tr o b)")
		# World `s` holds the initial octets `D` at handle `h`
		(def F quote_world ((D class) (s h set) (dummy d set)) wff #"E. d (d = D /\ sys_mem s h d)")
		# Host that answers every request of octets `bytes_slice d a n` with an admissible event in `Hc`
		(def F quote_host ((Hc class) (dummy a d e l n r set)) wff
			#"A. d A. a A. n (bytes_seq (bytes_slice d a n) n -> sys_fits n -> E. r E. l E. e (sys_response (bytes_slice d a n) n r l /\ sys_writeEvent c1 (bytes_slice d a n) r l e /\ e ec. Hc))")
		# The unrestricted host: every admissible response
		(def F quote_anyHost () class #"yAnyT")))
