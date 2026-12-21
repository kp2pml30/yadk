# The hello compiler's theorems on the two quotes (ELABORATOR.md E8.7): the ELF defs and theorems of
# images.mm0, values of the generator (example hello gen) made from the environment; this is the source.
# A run with --param octet|table|swap mutates the generator (the hello gate's negative controls)
(define-library (example hello images)
	(import (owl toplevel)
		(core file)
		(only (example hello gen) images)
		(prefix (only (example hello helloVals) F) example/hello/helloVals:)
		(prefix (only (example hello twoVals) F) example/hello/twoVals:))
	(export F)
	(begin
		(define F (unit "example/hello/images"))
		(import-unit F example/hello/helloVals:F)
		(import-unit F example/hello/twoVals:F)
		# per quote: its name, the prefix of its AST defs, its data def and that def's length lemma, the
		# prefix of its lowered-table lemmas, the ELF def to make and the lemma that the quote is accepted
		(define quotes
			'((hello "quote_hello" lit_data lit_data_seq "cpH" cp_helloElf lw_helloOk)
				(two "quote_swap" quote_swapData quote_swapSeq "cpS" cp_twoElf lw_swapOk)))
		(generate F (λ (env mutation) (images env quotes mutation)))))
