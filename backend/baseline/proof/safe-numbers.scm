# The blocks of walk-numbers.scm need nothing but what holds at their start, and leave the same of the next ones
(define-library (backend baseline proof safe-numbers)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof safe) safe-blocks decls-text)
		(prefix (only (backend baseline proof invariant) F) backend/baseline/proof/invariant:)
		(prefix (only (backend baseline proof walk-numbers) F) backend/baseline/proof/walk-numbers:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/safe-numbers"))
		(import-unit F backend/baseline/proof/invariant:F)
		(import-unit F backend/baseline/proof/walk-numbers:F)
		(define waiting
			'(copy_45 copy_54 copy_85 copy sink_add_106 sink_add_112 sink_add_83 sink_add_88 sink_add_97 sink_addr sink_and_62 sink_and_71 sink_and_84 sink_and_93 sink_ashr_111
				sink_ashr_116 sink_ashr_131 sink_ashr_137 sink_const sink_divide_150 sink_divide_183 sink_divide_196 sink_divide_209 sink_divide_218 sink_divide_signed_180
				sink_divide_signed_185 sink_divide_signed_214 sink_divide_signed_223 sink_divide_signed_229 sink_less_135 sink_less_144 sink_less_153 sink_less_159 sink_lshr_102
				sink_lshr_133 sink_lshr_89 sink_mul_109 sink_mul_114 sink_mul_123 sink_mul_132 sink_mul_138 sink_or_62 sink_or_71 sink_or_84 sink_or_93 sink_sext_48 sink_sext_53
				sink_sext sink_shift_by_122 sink_shift_by_132 sink_shift_by_174 sink_shift_by_211 sink_shift_by_217 sink_shl_108 sink_shl_113 sink_shl_122 sink_shl_150 sink_sub_106
				sink_sub_112 sink_sub_83 sink_sub_88 sink_sub_97 sink_trunc_52 sink_trunc_57 sink_trunc_66 sink_trunc sink_xor_103 sink_xor_116 sink_xor_125 sink_xor_90))
		(define F (safe-blocks F (get backend/baseline/proof/walk-numbers:F 'decls '()) waiting))
		(define mm0 (decls-text F '("invariant.mm0" "walk-numbers.mm0") "Written by `../tests/safe.sh`: the rows for constants, arithmetic, shifts and comparisons"))))
