# What the rows of rank 0 for constants, arithmetic, shifts, comparisons and widths do
(define-library (backend baseline proof walk-numbers)
	(import (owl toplevel)
		(core file)
		(only (backend baseline proof walk) walks walk-specs walk-theorems walks-text)
		(only (backend baseline proof rank-0) rank-0 rank-0-blocks)
		(prefix (only (backend baseline proof calls) F) backend/baseline/proof/calls:)
		(prefix (only (backend baseline proof octets) F) backend/baseline/proof/octets:)
		(prefix (only (backend baseline proof code) F) backend/baseline/proof/code:))
	(export F mm0)
	(begin
		(define F (unit "backend/baseline/proof/walk-numbers"))
		(import-unit F backend/baseline/proof/calls:F)
		(import-unit F backend/baseline/proof/octets:F)
		(import-unit F backend/baseline/proof/code:F)
		(define groups
			'(("Written by `../tests/walks.sh` from walk-numbers.scm\n--| Constants, addresses of blocks, and an item without code"
					"sink-const" "sink-const+39" "sink-addr" "sink-addr+32" "sink-forget")
				("Sums, differences and products"
					"sink-add" "sink-add+112" "sink-add+106" "sink-add+97" "sink-add+88" "sink-add+83" "sink-add+78" "sink-sub" "sink-sub+112" "sink-sub+106" "sink-sub+97"
					"sink-sub+88" "sink-sub+83" "sink-sub+78" "sink-mul" "sink-mul+138" "sink-mul+132" "sink-mul+123" "sink-mul+114" "sink-mul+109" "sink-mul+104")
				("Quotients and rests"
					"sink-divide" "sink-divide+218" "sink-divide+209" "sink-divide+196" "sink-divide+183" "sink-divide+170" "sink-divide+150" "sink-divide+145" "sink-divide-signed"
					"sink-divide-signed+229" "sink-divide-signed+223" "sink-divide-signed+214" "sink-divide-signed+205" "sink-divide-signed+185" "sink-divide-signed+180"
					"sink-divide-signed+175")
				("Bit by bit"
					"sink-and" "sink-and+93" "sink-and+84" "sink-and+71" "sink-and+62" "sink-and+57" "sink-or" "sink-or+93" "sink-or+84" "sink-or+71" "sink-or+62" "sink-or+57"
					"sink-xor" "sink-xor+125" "sink-xor+116" "sink-xor+103" "sink-xor+90" "sink-xor+85")
				("Shifts by a name and by a number"
					"sink-shift-by" "sink-shift-by+217" "sink-shift-by+211" "sink-shift-by+202" "sink-shift-by+174" "sink-shift-by+152" "sink-shift-by+165" "sink-shift-by+143"
					"sink-shift-by+140" "sink-shift-by+132" "sink-shift-by+127" "sink-shift-by+122" "sink-shift-by+117" "sink-ashr" "sink-ashr+137" "sink-ashr+131" "sink-ashr+122"
					"sink-ashr+116" "sink-ashr+111" "sink-ashr+106" "sink-shl" "sink-shl+150" "sink-shl+122" "sink-shl+113" "sink-shl+108" "sink-shl+103" "sink-shl+144"
					"sink-lshr" "sink-lshr+133" "sink-lshr+102" "sink-lshr+89" "sink-lshr+84" "sink-lshr+128")
				("Comparisons"
					"sink-compare" "sink-less" "sink-less+159" "sink-less+153" "sink-less+144" "sink-less+135" "sink-less+130")
				("Other widths, and words as addresses of blocks"
					"sink-sext" "sink-sext+53" "sink-sext+48" "sink-sext+43" "sink-zext" "sink-to-word" "sink-to-code" "copy" "copy+85" "copy+54" "copy+45" "copy+40" "copy+80"
					"sink-trunc" "sink-trunc+66" "sink-trunc+57" "sink-trunc+52" "sink-trunc+47")))
		(define F (walks F "ywu" (walk-specs "yw" rank-0 rank-0-blocks groups)))
		(define mm0 (walks-text F '("calls.mm0" "octets.mm0" "code.mm0") (walk-theorems "yw" groups)))))
