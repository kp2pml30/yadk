# Transpiled once from R2.3.4/yair/irDefs.mm1 at 2e9842bb916d; this is the source
(define-library (R2.3.4 yair irDefs)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.3 yair store) F) R2.3.3/yair/store:)
		(prefix (only (R2.3.3 yair table) F) R2.3.3/yair/table:)
		(prefix (only (R2.3.3 yair progress) F) R2.3.3/yair/progress:)
		(prefix (only (R0.2b machine bridge) F) R0.2b/machine/bridge:))
	(export F)
	(begin
		(define F (unit "R2.3.4/yair/irDefs"))
		(import-unit F R2.3.3/yair/store:F)
		(import-unit F R2.3.3/yair/table:F)
		(import-unit F R2.3.3/yair/progress:F)
		(import-unit F R0.2b/machine/bridge:F)
		# Program terms as data. `ir_pair` is the Kuratowski pair as a class term; for set components it is `zOp`
		(def F ir_pair ((A B class) (dummy x y set)) class
			#"{x | A. y (y es. x <-> y = A) \/ A. y (y es. x <-> (y = A \/ y = B))}")
		(def F ir_isSet ((A class) (dummy a set)) wff #"E. a a = A")
		# Unary numerals for tags, width codes and de Bruijn indices; lists are `ir_pair` chains ending in `cz`
		(def F ir_s ((A class)) class #"ir_pair cz A")
		(def F ir_n1 () class #"ir_s cz")
		(def F ir_n2 () class #"ir_s ir_n1")
		(def F ir_n3 () class #"ir_s ir_n2")
		(def F ir_n4 () class #"ir_s ir_n3")
		(def F ir_n5 () class #"ir_s ir_n4")
		(def F ir_n6 () class #"ir_s ir_n5")
		(def F ir_n7 () class #"ir_s ir_n6")
		(def F ir_n8 () class #"ir_s ir_n7")
		(def F ir_n9 () class #"ir_s ir_n8")
		(def F ir_n10 () class #"ir_s ir_n9")
		(def F ir_n11 () class #"ir_s ir_n10")
		(def F ir_n12 () class #"ir_s ir_n11")
		(def F ir_n13 () class #"ir_s ir_n12")
		(def F ir_n14 () class #"ir_s ir_n13")
		(def F ir_n15 () class #"ir_s ir_n14")
		# Types. Words exist at the widths of the word model: 1, 8 and 64 bits
		(def F ir_w1 () class #"cz")
		(def F ir_w8 () class #"ir_n1")
		(def F ir_w64 () class #"ir_n2")
		(def F ir_tWord ((W class)) class #"ir_pair cz W")
		# `code` of signature `S`, a list of types; the world cell of an entry is not part of `S`
		(def F ir_tCode ((S class)) class #"ir_pair ir_n1 S")
		(def F ir_tMem ((W class)) class #"ir_pair ir_n2 W")
		(def F ir_tTable ((W E class)) class #"ir_pair ir_n3 (ir_pair W E)")
		# `any`: a value is the pair of the static type given to `to-any` and the payload
		(def F ir_tAny () class #"ir_pair ir_n4 cz")
		# The opaque types an `any` can come from; words and `any` itself are not among them
		(def F ir_opq ((T class) (dummy e s w set)) wff
			#"E. s T = ir_tCode s \/ E. w T = ir_tMem w \/ E. w E. e T = ir_tTable w e")
		# Code. Operands are de Bruijn indices into the environment: the entry, then each result in front
		(def F ir_op ((F A K class)) class #"ir_pair cz (ir_pair F (ir_pair A K))")
		(def F ir_eff ((F A K class)) class #"ir_pair ir_n1 (ir_pair F (ir_pair A K))")
		(def F ir_br ((I B C class)) class #"ir_pair ir_n2 (ir_pair I (ir_pair B C))")
		# `jump-indirect` and `jump` through an `addr` result; arguments are listed last first
		(def F ir_jmp ((I A class)) class #"ir_pair ir_n3 (ir_pair I A)")
		(def F ir_exit ((I class)) class #"ir_pair ir_n4 I")
		# Consumers of an evaluated argument list, used only in the argument phase of the machines
		(def F ir_kOp ((F K class)) class #"ir_pair cz (ir_pair F K)")
		(def F ir_kEff ((F K class)) class #"ir_pair ir_n1 (ir_pair F K)")
		(def F ir_kJmp ((I class)) class #"ir_pair ir_n2 I")
		# A block: code value, signature, body. A program is a class of blocks
		(def F ir_block ((v S B class)) class #"ir_pair v (ir_pair S B)")
		# Operation catalog. Arguments are pushed in order, so the list holds the last argument first
		(def F ir_fConst1 ((L class)) class #"ir_pair cz L")
		(def F ir_fConst64 ((L class)) class #"ir_pair ir_n1 L")
		(def F ir_fEq64 () class #"ir_pair ir_n2 cz")
		(def F ir_fAdd64 () class #"ir_pair ir_n3 cz")
		(def F ir_fSub64 () class #"ir_pair ir_n4 cz")
		(def F ir_fZext8 () class #"ir_pair ir_n5 cz")
		# One octet through a memory with 64-bit addresses: arguments memory, address
		(def F ir_fLoad8 () class #"ir_pair ir_n6 cz")
		# Table read with a 64-bit index: arguments table, index; the element type is `E`
		(def F ir_fGet ((E class)) class #"ir_pair ir_n7 E")
		# `addr b`: the code value `v` of a block with signature `S`
		(def F ir_fAddr ((v S class)) class #"ir_pair ir_n8 (ir_pair v S)")
		# Declared handles of the module
		(def F ir_fMem ((h class)) class #"ir_pair ir_n9 h")
		(def F ir_fTable ((h E class)) class #"ir_pair ir_n10 (ir_pair h E)")
		# Unsigned `a < b` of two 64-bit words as the 1-bit word 1 or 0: arguments `a`, `b`
		(def F ir_fLtu64 () class #"ir_pair ir_n11 cz")
		# The low octet of a 64-bit word
		(def F ir_fTrunc8 () class #"ir_pair ir_n12 cz")
		# `to-any` of a value of the opaque type `T`, or of an `any`
		(def F ir_fToAny ((T class)) class #"ir_pair ir_n13 T")
		# `is T`: the 1-bit word 1 iff the `any` came from a value of type `T`
		(def F ir_fIs ((T class)) class #"ir_pair ir_n14 T")
		# `cast T`: the payload of an `any`; the guard, so the obligation, is that it came from type `T`
		(def F ir_fCast ((T class)) class #"ir_pair ir_n15 T")
		# Effects: arguments memory, address, octet; table, index, element
		(def F ir_eStore8 () class #"ir_pair cz cz")
		(def F ir_eSet ((E class)) class #"ir_pair ir_n1 E")
		(def F ir_l1 ((A class)) class #"ir_pair A cz")
		(def F ir_l2 ((A B class)) class #"ir_pair A (ir_pair B cz)")
		(def F ir_l3 ((A B C class)) class #"ir_pair A (ir_pair B (ir_pair C cz))")
		# Static signature of an operation: argument types `q` (last first) and result type `r`
		(def F ir_opTy ((P class) (f q r set) (dummy b e l s v set)) wff
			#"E. l (f = ir_fConst1 l /\ q = cz /\ r = ir_tWord ir_w1) \/ E. l (f = ir_fConst64 l /\ q = cz /\ r = ir_tWord ir_w64) \/ (f = ir_fEq64 /\ q = ir_l2 (ir_tWord ir_w64) (ir_tWord ir_w64) /\ r = ir_tWord ir_w1) \/ (f = ir_fAdd64 /\ q = ir_l2 (ir_tWord ir_w64) (ir_tWord ir_w64) /\ r = ir_tWord ir_w64) \/ (f = ir_fSub64 /\ q = ir_l2 (ir_tWord ir_w64) (ir_tWord ir_w64) /\ r = ir_tWord ir_w64) \/ (f = ir_fZext8 /\ q = ir_l1 (ir_tWord ir_w8) /\ r = ir_tWord ir_w64) \/ (f = ir_fLoad8 /\ q = ir_l2 (ir_tWord ir_w64) (ir_tMem ir_w64) /\ r = ir_tWord ir_w8) \/ E. e (f = ir_fGet e /\ q = ir_l2 (ir_tWord ir_w64) (ir_tTable ir_w64 e) /\ r = e) \/ E. v E. s (f = ir_fAddr v s /\ q = cz /\ r = ir_tCode s /\ E. b ir_block v s b e. P) \/ E. v (f = ir_fMem v /\ q = cz /\ r = ir_tMem ir_w64) \/ E. v E. e (f = ir_fTable v e /\ q = cz /\ r = ir_tTable ir_w64 e) \/ (f = ir_fLtu64 /\ q = ir_l2 (ir_tWord ir_w64) (ir_tWord ir_w64) /\ r = ir_tWord ir_w1) \/ (f = ir_fTrunc8 /\ q = ir_l1 (ir_tWord ir_w64) /\ r = ir_tWord ir_w8) \/ E. l (f = ir_fToAny l /\ q = ir_l1 l /\ r = ir_tAny /\ (ir_opq l \/ l = ir_tAny)) \/ E. l (f = ir_fIs l /\ q = ir_l1 ir_tAny /\ r = ir_tWord ir_w1 /\ ir_opq l) \/ E. l (f = ir_fCast l /\ q = ir_l1 ir_tAny /\ r = l /\ ir_opq l)")
		(def F ir_effTy ((f q set) (dummy e set)) wff
			#"(f = ir_eStore8 /\ q = ir_l3 (ir_tWord ir_w8) (ir_tWord ir_w64) (ir_tMem ir_w64)) \/ E. e (f = ir_eSet e /\ q = ir_l3 e (ir_tWord ir_w64) (ir_tTable ir_w64 e))")
		# Values of `any`: an opaque type paired with a value of that type
		(def F ir_anyVal ((P class) (x set) (dummy b e s w set)) wff
			#"E. e E. w (x = ir_pair e w /\ ir_opq e /\ A. s (e = ir_tCode s -> E. b ir_block w s b e. P))")
		# Values of a type; a code value has the type of every signature of a block at that value
		(def F ir_val ((V P class) (t x set) (dummy b e s w set)) wff
			#"(t = ir_tWord ir_w1 /\ wW V c1 x) \/ (t = ir_tWord ir_w8 /\ wW V c8 x) \/ (t = ir_tWord ir_w64 /\ wW V c64 x) \/ E. s (t = ir_tCode s /\ E. b ir_block x s b e. P) \/ E. w t = ir_tMem w \/ E. w E. e t = ir_tTable w e \/ (t = ir_tAny /\ ir_anyVal P x)")
		# Result typing of an operation, checked at run time: a result outside its declared type is UB
		(def F ir_gate ((V P class) (f x set) (dummy q r set)) wff
			#"A. q A. r (ir_opTy P f q r -> ir_val V P r x)")
		# `x` is `to-any` with type operand `T` of `a`: `a` itself if `T` is `any`, else the pair of `T` and `a`
		(def F ir_wrap ((T class) (a x set)) wff #"T = ir_tAny /\ x = a \/ ~ T = ir_tAny /\ x = ir_pair T a")
		# Operation semantics over the evaluated arguments `q`, which end in the current world
		(def F ir_opG ((V class) (f q set) (dummy a b k l w set)) wff
			#"E. l E. w (f = ir_fConst1 l /\ q = ir_l1 w) \/ E. l E. w (f = ir_fConst64 l /\ q = ir_l1 w) \/ E. b E. a E. w (q = ir_l3 b a w /\ (f = ir_fEq64 \/ f = ir_fAdd64 \/ f = ir_fSub64) /\ wW V c64 a /\ wW V c64 b) \/ E. a E. w (f = ir_fZext8 /\ q = ir_l2 a w /\ wW V c8 a) \/ E. b E. a E. w (f = ir_fLoad8 /\ q = ir_l3 b a w /\ E. k (wNum V c64 c1 k /\ state_readable V c64 w a b k)) \/ E. l E. b E. a E. w (f = ir_fGet l /\ q = ir_l3 b a w /\ wW V c64 b) \/ E. l E. a E. w (f = ir_fAddr l a /\ q = ir_l1 w) \/ E. l E. w (f = ir_fMem l /\ q = ir_l1 w) \/ E. l E. a E. w (f = ir_fTable l a /\ q = ir_l1 w) \/ E. b E. a E. w (f = ir_fLtu64 /\ q = ir_l3 b a w /\ (wW V c64 a /\ wW V c64 b)) \/ E. a E. w (f = ir_fTrunc8 /\ q = ir_l2 a w /\ wW V c64 a) \/ E. l E. a E. w (f = ir_fToAny l /\ q = ir_l2 a w) \/ E. l E. a E. w (f = ir_fIs l /\ q = ir_l2 a w) \/ E. l E. a E. w (f = ir_fCast l /\ q = ir_l2 a w /\ E. b a = ir_pair l b)")
		(def F ir_opR ((V class) (f q x set) (dummy a b e k l w set)) wff
			#"E. l E. w (f = ir_fConst1 l /\ q = ir_l1 w /\ wNum V c1 l x) \/ E. l E. w (f = ir_fConst64 l /\ q = ir_l1 w /\ wNum V c64 l x) \/ E. b E. a E. w (q = ir_l3 b a w /\ (f = ir_fEq64 /\ (a =s b /\ wNum V c1 c1 x \/ ~ a =s b /\ wNum V c1 cz x) \/ f = ir_fAdd64 /\ wAdd V c64 a b x \/ f = ir_fSub64 /\ wSub V c64 a b x)) \/ E. a E. w (f = ir_fZext8 /\ q = ir_l2 a w /\ wZext V c8 c64 a x) \/ E. b E. a E. w (f = ir_fLoad8 /\ q = ir_l3 b a w /\ E. k (wNum V c64 c1 k /\ state_loadV V c64 c8 w a b k x)) \/ E. e E. b E. a E. w (f = ir_fGet e /\ q = ir_l3 b a w /\ table_cell w a b x) \/ E. l E. a E. w (f = ir_fAddr l a /\ q = ir_l1 w /\ x =s l) \/ E. l E. w (f = ir_fMem l /\ q = ir_l1 w /\ x =s l) \/ E. l E. a E. w (f = ir_fTable l a /\ q = ir_l1 w /\ x =s l) \/ E. b E. a E. w (f = ir_fLtu64 /\ q = ir_l3 b a w /\ (wLt V c64 a b /\ wNum V c1 c1 x \/ ~ wLt V c64 a b /\ wNum V c1 cz x)) \/ E. a E. w (f = ir_fTrunc8 /\ q = ir_l2 a w /\ E. k (wNum V c64 cz k /\ wByte V c64 a k x)) \/ E. l E. a E. w (f = ir_fToAny l /\ q = ir_l2 a w /\ ir_wrap l a x) \/ E. l E. a E. w (f = ir_fIs l /\ q = ir_l2 a w /\ (E. b a = ir_pair l b /\ wNum V c1 c1 x \/ ~ E. b a = ir_pair l b /\ wNum V c1 cz x)) \/ E. l E. a E. w (f = ir_fCast l /\ q = ir_l2 a w /\ a = ir_pair l x)")
		(def F ir_effG ((V P class) (f q set) (dummy a b c e k u w set)) wff
			#"E. c E. b E. a E. w (f = ir_eStore8 /\ q = ir_pair c (ir_l3 b a w) /\ E. k (wNum V c64 c1 k /\ state_readable V c64 w a b k) /\ wW V c8 c) \/ E. e E. c E. b E. a E. w (f = ir_eSet e /\ q = ir_pair c (ir_l3 b a w) /\ wW V c64 b /\ ir_val V P e c /\ E. u (table_cell w a b u /\ ir_val V P e u))")
		(def F ir_effR ((V class) (f q d set) (dummy a b c e k w set)) wff
			#"E. c E. b E. a E. w (f = ir_eStore8 /\ q = ir_pair c (ir_l3 b a w) /\ E. k (wNum V c64 c1 k /\ store_update V c64 c8 w a b k c d)) \/ E. e E. c E. b E. a E. w (f = ir_eSet e /\ q = ir_pair c (ir_l3 b a w) /\ table_update w a b c d)")
		# Walks: a step formula as a program whose jumps are the steps, so that `yReach` is its reachability
		(def F ir_rel ((bound c d set) (R (wff c d)) (dummy o t set)) class
			#"{t | A. c A. o (zOp c o t -> E. d (yJc o d /\ R))}")
		# Lookup of index `i` in the list `g`
		(def F ir_lkStep ((c d set) (dummy g h i j x set)) wff
			#"E. i E. g E. j E. h E. x (zOp i g c /\ zOp j h d /\ i = ir_s j /\ zOp x h g)")
		(def F ir_lkW ((dummy c d set)) class #"ir_rel c d (ir_lkStep c d)")
		(def F ir_look ((g i x set) (dummy c d h y z set)) wff
			#"E. c E. d E. z E. h E. y (zOp i g c /\ zEmpty z /\ zOp x h y /\ zOp z y d /\ yReach ir_lkW c d)")
		# `l` lists values of the types in `L`, followed by exactly one world cell
		(def F ir_tyStep ((V P class) (c d set) (dummy a b l m t x set)) wff
			#"E. a E. b E. x E. l E. t E. m (zOp a b c /\ zOp x l a /\ zOp t m b /\ ir_val V P t x /\ zOp l m d)")
		(def F ir_tyW ((V P class) (dummy c d set)) class #"ir_rel c d (ir_tyStep V P c d)")
		(def F ir_typed ((V P class) (l L set) (dummy c d n s y z set)) wff
			#"E. c E. d E. s E. n E. y E. z (zOp l L c /\ zOp s n y /\ zEmpty n /\ zEmpty z /\ zOp y z d /\ yReach (ir_tyW V P) c d)")
		# The last cell of an entry is its world
		(def F ir_tailStep ((c d set) (dummy x set)) wff #"E. x zOp x d c /\ ~ zEmpty d")
		(def F ir_tailW ((dummy c d set)) class #"ir_rel c d (ir_tailStep c d)")
		(def F ir_last ((e w set) (dummy d n set)) wff
			#"E. d E. n (zOp w n d /\ zEmpty n /\ yReach ir_tailW e d)")
		# Machine state: phase (empty: code, singleton: argument phase), code, environment, world, argument list
		(def F ir_state ((p b g w q s set) (dummy x y z set)) wff
			#"E. x E. y E. z (zOp w q x /\ zOp g x y /\ zOp b y z /\ zOp p z s)")
		(def F ir_step ((V P class) (s d set) (dummy a b c f g h i k m n p q u v w x y z set)) wff
			#"E. p E. b E. g E. w E. q (ir_state p b g w q s /\ ( zEmpty p /\ E. f E. a E. k E. y E. c E. m E. n (yT1 y /\ zEmpty n /\ zOp w n m /\ ir_state y c g w m d /\ (b = ir_op f a k /\ c = ir_pair a (ir_kOp f k) \/ b = ir_eff f a k /\ c = ir_pair a (ir_kEff f k) \/ b = ir_jmp f a /\ c = ir_pair a (ir_kJmp f))) \/ yT1 p /\ E. i E. a E. k E. x E. c E. m (b = ir_pair (ir_pair i a) k /\ ir_look g i x /\ c = ir_pair a k /\ zOp x q m /\ ir_state p c g w m d) \/ yT1 p /\ E. f E. k (b = ir_pair cz (ir_kOp f k) /\ ir_opG V f q /\ E. x (ir_opR V f q x /\ ir_gate V P f x /\ E. z E. h E. n (zEmpty z /\ zOp x g h /\ zEmpty n /\ ir_state z k h w n d))) \/ yT1 p /\ E. f E. k (b = ir_pair cz (ir_kEff f k) /\ ir_effG V P f q /\ E. u (ir_effR V f q u /\ E. z E. n (zEmpty z /\ zEmpty n /\ ir_state z k g u n d))) \/ zEmpty p /\ E. i E. a E. k E. v (b = ir_br i a k /\ ir_look g i v /\ (wNum V c1 c1 v /\ ir_state p a g w q d \/ wNum V c1 cz v /\ ir_state p k g w q d))))")
		# Outcomes that end the block: UB of an operation or branch, a jump, an exit
		(def F ir_term ((V P class) (s o set) (dummy a b f g i k p q u v w x set)) wff
			#"E. p E. b E. g E. w E. q (ir_state p b g w q s /\ ( yT1 p /\ E. f E. k (b = ir_pair cz (ir_kOp f k) /\ ~ (ir_opG V f q /\ E. x (ir_opR V f q x /\ ir_gate V P f x)) /\ yU o) \/ yT1 p /\ E. f E. k (b = ir_pair cz (ir_kEff f k) /\ ~ (ir_effG V P f q /\ E. u ir_effR V f q u) /\ yU o) \/ zEmpty p /\ E. i E. a E. k E. v (b = ir_br i a k /\ ir_look g i v /\ ~ wNum V c1 c1 v /\ ~ wNum V c1 cz v /\ yU o) \/ yT1 p /\ E. i E. v (b = ir_pair cz (ir_kJmp i) /\ ir_look g i v /\ yJmp o v q) \/ zEmpty p /\ E. i E. v (b = ir_exit i /\ ir_look g i v /\ yExit V o v)))")
		(def F ir_int ((V P class) (dummy d s set)) class #"ir_rel s d (ir_step V P s d)")
		(def F ir_out ((V P class) (s o set) (dummy d set)) wff
			#"E. d (yReach (ir_int V P) s d /\ ir_term V P d o)")
		# A block runs on the entries of its signature, with the entry as environment and its last cell as world
		(def F ir_start ((b e s set) (dummy n w z set)) wff
			#"E. z E. w E. n (zEmpty z /\ zEmpty n /\ ir_last e w /\ ir_state z b e w n s)")
		(def F ir_den ((V P class) (dummy b c e o q s t v set)) class
			#"{t | A. c A. o (zOp c o t -> E. v E. e (zOp v e c /\ E. q E. b (ir_block v q b e. P /\ ir_typed V P e q /\ E. s (ir_start b e s /\ ir_out V P s o))))}")
		(def F ir_ent ((V P class) (dummy b c e q v set)) class
			#"{c | E. v E. e (zOp v e c /\ E. q E. b (ir_block v q b e. P /\ ir_typed V P e q))}")
		(def F ir_dom ((P class) (dummy b q v set)) class #"{v | E. q E. b ir_block v q b e. P}")
		# Validation: the type machine runs every block on its signature and never gets stuck. It uses no word structure
		(def F ir_tstate ((p b g q s set) (dummy x y set)) wff
			#"E. x E. y (zOp g q x /\ zOp b x y /\ zOp p y s)")
		(def F ir_tstep ((P class) (s d set) (dummy a b c f g h i k n p q r t y z set)) wff
			#"E. p E. b E. g E. q (ir_tstate p b g q s /\ ( zEmpty p /\ E. f E. a E. k E. y E. c E. n (yT1 y /\ zEmpty n /\ ir_tstate y c g n d /\ (b = ir_op f a k /\ c = ir_pair a (ir_kOp f k) \/ b = ir_eff f a k /\ c = ir_pair a (ir_kEff f k) \/ b = ir_jmp f a /\ c = ir_pair a (ir_kJmp f))) \/ yT1 p /\ E. i E. a E. k E. t E. c E. n (b = ir_pair (ir_pair i a) k /\ ir_look g i t /\ c = ir_pair a k /\ zOp t q n /\ ir_tstate p c g n d) \/ yT1 p /\ E. f E. k (b = ir_pair cz (ir_kOp f k) /\ E. r (ir_opTy P f q r /\ E. z E. h E. n (zEmpty z /\ zOp r g h /\ zEmpty n /\ ir_tstate z k h n d))) \/ yT1 p /\ E. f E. k (b = ir_pair cz (ir_kEff f k) /\ ir_effTy f q /\ E. z E. n (zEmpty z /\ zEmpty n /\ ir_tstate z k g n d)) \/ zEmpty p /\ E. i E. a E. k E. t (b = ir_br i a k /\ t = ir_tWord ir_w1 /\ ir_look g i t /\ (ir_tstate p a g q d \/ ir_tstate p k g q d))))")
		(def F ir_tdone ((s set) (dummy b g i p q t set)) wff
			#"E. p E. b E. g E. q (ir_tstate p b g q s /\ ( yT1 p /\ E. i E. t (b = ir_pair cz (ir_kJmp i) /\ t = ir_tCode q /\ ir_look g i t) \/ zEmpty p /\ E. i E. t (b = ir_exit i /\ t = ir_tWord ir_w1 /\ ir_look g i t)))")
		(def F ir_tW ((P class) (dummy d s set)) class #"ir_rel s d (ir_tstep P s d)")
		(def F ir_valid ((P class) (dummy b d n q s v y z set)) wff
			#"A. v A. q A. b (ir_block v q b e. P -> A. s A. z A. n (zEmpty z -> zEmpty n -> ir_tstate z b q n s -> A. d (yReach (ir_tW P) s d -> E. y ir_tstep P d y \/ ir_tdone d)))")
		# The executed program: the denotation of a validated program; a rejected program has no execution
		(def F ir_machine ((V P class) (dummy t set)) class #"{t | ir_valid P /\ t ec. ir_den V P}")))
