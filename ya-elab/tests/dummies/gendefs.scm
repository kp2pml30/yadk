# generated defs with dummies: a dummy bound in the value is accepted; dummies.sh puts bad ones at BAD
(import (core file) (core main))

(define F (proof-file "tests/dummies/gendefs.mm0"))
(delimiter F #"(" #")")
(sort F wff provable)
(sort F ord free)
(sort F set)
(sort F nm strict)
(term F al ((bound x set) (p (wff x))) wff)
(term F el ((a set) (b set)) wff)
(term F nmw ((n nm)) wff)
(generate F (λ (env m) '((pub (def ex () (wff ()) ((x set)) (al x (el x x))) #f))))
# BAD

(define main (proof-main F))
