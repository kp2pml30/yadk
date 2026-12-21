# Transpiled once from R2.3.4/yair/wordAny.mm1 at 2e9842bb916d; this is the source
(define-library (model yair any wordAny)
	(import (owl toplevel)
		(core file)
		(prefix (only (model yair any irAny) F) model/yair/any/irAny:)
		(prefix (only (model yair word-model laws laws) F) model/yair/word-model/laws/laws:))
	(export F)
	(begin
		(define F (unit "model/yair/any/wordAny"))
		(import-unit F model/yair/any/irAny:F)
		(import-unit F model/yair/word-model/laws/laws:F)
		(theorem F wa_one () #"wLawNum word_V c1 c1"
			'(anri @ anli @ anli word_sumLaws))
		(theorem F wa_zero () #"wLawNum word_V c1 cz"
			'(anri @ anli @ anli @ anli word_sumLaws))
		(theorem F wa_bool () #"wLawBool word_V"
			'(anri @ anli word_sumLaws))
		# `is T` in the word model is the 1-bit word 1 exactly when the `any` came from type `T`
		(theorem F pub word_isOne ((bound x b set) (T class) (f q a w set))
			#"ir_isSet T -> f = ir_fIs T -> q = ir_l2 a w -> ir_opR word_V f q x -> (wNum word_V c1 c1 x <-> E. b a = ir_pair T b)"
			'(ir_isOne wa_bool))
		# `is T` in the word model yields a 1-bit word
		(theorem F pub word_isWord ((bound x set) (T class) (f q a w set))
			#"ir_isSet T -> f = ir_fIs T -> q = ir_l2 a w -> ir_opR word_V f q x -> wW word_V c1 x"
			'(ir_isWord wa_one wa_zero))
		# `is T` in the word model has a result on any argument
		(theorem F pub word_isTotal ((bound x set) (T class) (f q a w set))
			#"ir_isSet T -> f = ir_fIs T -> q = ir_l2 a w -> E. x ir_opR word_V f q x"
			'(ir_isTotal wa_one wa_zero))
		# Checked cast in the word model: where `is T` gave 1, the guard of `cast T` holds
		(theorem F pub word_isCast ((bound x set) (T class) (f g q r a w u set))
			#"ir_isSet T -> f = ir_fIs T -> q = ir_l2 a w -> ir_opR word_V f q x -> wNum word_V c1 c1 x -> g = ir_fCast T -> r = ir_l2 a u -> ir_opG word_V g r"
			'(ir_isCast wa_bool))
		# `is T (to-any v)` in the word model is 1 iff `T` is the type given to `to-any`
		(theorem F pub word_isToAny ((bound x set) (T U class) (f g q r v w a u set))
			#"ir_isSet T -> ir_isSet U -> ir_opq U -> f = ir_fToAny U -> q = ir_l2 v w -> ir_opR word_V f q a -> g = ir_fIs T -> r = ir_l2 a u -> ir_opR word_V g r x -> (wNum word_V c1 c1 x <-> T = U)"
			'(ir_isToAny wa_bool))))
