# Transpiled once from R2.3.2/yair/wide.mm1 at 579be78a9941; this is the source
(define-library (R2.3.2 yair wide)
	(import (owl toplevel)
		(core file)
		(core mm1)
		(prefix (only (R2.3.2 yair state) F) R2.3.2/yair/state:)
		(prefix (only (R2.3.2 yair word2) F) R2.3.2/yair/word2:))
	(export F)
	(begin
		(define F (unit "R2.3.2/yair/wide"))
		(import-unit F R2.3.2/yair/state:F)
		(import-unit F R2.3.2/yair/word2:F)
		(def F wide_octet ((V N class) (m a i b set) (dummy q set)) wff
			#"E. q (wAdd V N a i q /\ yOctet m q b)")
		(theorem F wide_span
			((bound a i q set) (V N class) (k set) (hw #"wLawAddW V N") (hi #"word_addInverse V N"))
			#"wLt V N i k -> wAdd V N a i q -> yInSpan V N a k q"
			(fresh
				'(exp @ iand (Lsyl (eal @ eal @ eal hw) anr) @ !! put d @ exp @ iand
					(mpbird (Lsyl wSubCong3 anl) (Lsyl (eal @ eal @ eal hi) anrr))
					(mpbird (Lsyl wLtCong1 anl) anrl))))
		(theorem F wide_covered
			((bound a i q set) (V N class) (m k set) (hw #"wLawAddW V N") (hi #"word_addInverse V N"))
			#"yReadable V N m a k /\ wLt V N i k -> wAdd V N a i q -> yMapped V m q"
			'(exp @ sylc readAt anll (sylc (wide_span hw hi) anlr anr)))
		(theorem F wide_all
			((bound i b a k set) (V N class) (m set) (ht #"wLawAddT V N") (hl #"wLawLtW V N")
				(hw #"wLawAddW V N") (hi #"word_addInverse V N"))
			#"wW V N a -> yReadable V N m a k -> A. i (wLt V N i k -> E. b (wide_octet V N m a i b /\ wW V c8 b))"
			(fresh
				'(exp @ !! iald i @ exp @ Lmpd (sylc (eal @ eal ht) anll (Lsyl (eal @ eal hl) anr)) @ Lcom12 @
					!! eex q @ Lcom12 @ exp @ Lmpd (sylc (wide_covered hw hi) (iand (Lsyl anlr anl) anlr) anr)
					@ !! eximd b @ exp @ iand (Lsyl (!! iex q) (iand anlr anrl)) anrr)))
		(theorem F wide_reorder ((bound q b set) (V N W class) (m a i x set))
			#"(E. b (wide_octet V N m a i b /\ wByte V W x i b)) -> E. q E. b (wAdd V N a i q /\ yOctet m q b /\ wByte V W x i b)"
			(fresh '(Lsyl excom @ !! eximi b @ impcom @ !! eximd q @ exp @ iand anr anl)))
		(theorem F pub wide_loadExists
			((bound k a i b x set) (V N W K class) (m set)
				(hp #"word_pack V N W K i b (wide_octet V N m a i b)") (ht #"wLawAddT V N")
				(hl #"wLawLtW V N") (hw #"wLawAddW V N") (hi #"word_addInverse V N"))
			#"wNum V N K k -> wW V N a -> yReadable V N m a k -> E. x yLoadV V N W m a k x"
			(fresh
				'(exp @ exp @ Lmpd (sylc (eal hp) anll (sylc (wide_all ht hl hw hi) anlr anr)) @ !! eximd x @
					La1i @ anim2 @ !! alimi i @ imim2i wide_reorder)))
		(theorem F wide_loadOf ((bound m set) (V N W class) (s h a k x set))
			#"state_mem s h m -> yLoadV V N W m a k x -> state_loadV V N W s h a k x"
			'(exp @ Lsyl (!! iex m) Lid))
		(theorem F pub wide_stateLoadExists
			((bound m k a i b x set) (V N W K class) (s h set)
				(hp #"A. m word_pack V N W K i b (wide_octet V N m a i b)") (ht #"wLawAddT V N")
				(hl #"wLawLtW V N") (hw #"wLawAddW V N") (hi #"word_addInverse V N"))
			#"wNum V N K k -> wW V N a -> state_readable V N s h a k -> E. x state_loadV V N W s h a k x"
			(fresh
				'(exp @ Lcom12 @ !! eex m @ Lcom12 @ exp @ Lmpd
					(Lmpd anrr @ Lmpd anlr @ Lsyl (wide_loadExists (eal hp) ht hl hw hi) anll) @ !! eximd x @
					exp @ sylc wide_loadOf (Lsyl anrl anl) anr)))))
