# Digits

Arithmetic of natural numbers of any size on spans (`docs/spec/yair/span.yamd`), so on octets of objects and of raw memory alike: `digits.myair`, macros for M-YAIR.
Nothing is allocated and no sign is known here; who uses it brings the memory. The integers of the Lisp do (`frontend/lisp/lower/bigint.myair`)

- A number is a span of digits of 32 bits, each in 8 octets, the lowest one first. A digit is always below 2^32; zeros at the end are allowed
- `copy-digits`, `turn-digits` (each digit becomes what it lacks to ones), `count-digits` (without the zeros at the end), `compare-digits`
- `add-digits`, which subtracts as well, `add-digit`, `multiply-digits`, `divide-digits`, `shift-digits-left`, `shift-digits-right`
- A result that isn't in memory, such as a carry, gets the name that is given for it, for the item behind that name
- The steps are linear in the count of digits, for a product in both counts multiplied, for a quotient in those of the quotient and of the divisor
- Nothing checks the counts that the comments ask for. All this is tested (`tests/check.sh`) and not proved
