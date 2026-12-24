# The compiler as 1 program of SX for each target: the octets of a core text to those of an ELF or of a module. RUN is runtime.yair
# for the target and ROOM what `cg-program` takes; whole-text.scm puts both in
# The functions `lc-same-..` are `sx-equal?` at 1 type each, as the text of an SX program has no `sx-equal?`

(define-library (frontend lisp self whole)
	(import (owl toplevel) (bootstrap sx lang sx) (bootstrap sx lang nat) (bootstrap sx-compiler src base) (model yair bottom syntax)
		(model yair object syntax) (frontend lisp push datum) (frontend lisp push text) (frontend lisp lower lower)
		(backend collector lower) (backend amd64-baseline image) (backend wasm image))
	(export sx-lisp-bottom sx-lisp-amd64 sx-lisp-wasm lc-amd64 lc-wasm)
	(begin
		(define-sx sx-lisp-bottom (lisp-text lisp-lower sx-collector-lower)
			(define-type LcOut (or ('ok (List Nat)) 'LcRefused))
			(define-fn (lc-bottom (run (List OBlock)) (room Room) (text (List Nat))) (Option (List BBlock))
				(match (lps-text text)
					(('Some q) (match (lz-lower run q) (('Some os) (cg-program room os)) ('None 'None)))
					('None 'None)))

			(define-fn (lc-same-nats (a (List Nat)) (b (List Nat))) Bool
				(match a
					('Nil (match b ('Nil 'True) (_ 'False)))
					(('Cons x r) (match b (('Cons y s) (if (nat-eq x y) (lc-same-nats r s) 'False)) (_ 'False)))))
			(define-fn (lc-same-datum (a LDatum) (b LDatum)) Bool
				(match a
					('ldNil (match b ('ldNil 'True) (_ 'False)))
					('ldTrue (match b ('ldTrue 'True) (_ 'False)))
					('ldFalse (match b ('ldFalse 'True) (_ 'False)))
					(('ldInt x) (match b (('ldInt y) (nat-eq x y)) (_ 'False)))
					(('ldNeg x) (match b (('ldNeg y) (nat-eq x y)) (_ 'False)))
					(('ldSym v) (match b (('ldSym w) (lc-same-nats v w)) (_ 'False)))
					(('ldBytes v) (match b (('ldBytes w) (lc-same-nats v w)) (_ 'False)))
					(('ldTyped v c) (match b (('ldTyped w d) (if (lc-same-nats v w) (lc-same-datum c d) 'False)) (_ 'False)))
					(('ldPair c r) (match b (('ldPair d s) (if (lc-same-datum c d) (lc-same-datum r s) 'False)) (_ 'False)))))
			(define-fn (lc-same-const (a LConst) (b LConst)) Bool
				(match a
					(('lvDatum c) (match b (('lvDatum d) (lc-same-datum c d)) (_ 'False)))
					(('lvPrim x) (match b (('lvPrim y) (nat-eq x y)) (_ 'False)))))
			(define-fn (lc-same-type (a OTy) (b OTy)) Bool
				(match a
					('oAny (match b ('oAny 'True) (_ 'False)))
					(('oBv x) (match b (('oBv y) (nat-eq x y)) (_ 'False)))
					(('oCodeOf r) (match b (('oCodeOf s) (lc-same-types r s)) (_ 'False)))))
			(define-fn (lc-same-types (a (List OTy)) (b (List OTy))) Bool
				(match a
					('Nil (match b ('Nil 'True) (_ 'False)))
					(('Cons t r) (match b (('Cons u s) (if (lc-same-type t u) (lc-same-types r s) 'False)) (_ 'False)))))
			(define-fn (lc-same-pair (a Pair) (b Pair)) Bool
				(match a (('pair t u) (match b (('pair v w) (if (lc-same-types t v) (lc-same-types u w) 'False)))))))
		(define-sx sx-lisp-amd64 (sx-lisp-bottom sx-bl-image)
			(define-fn (lc-amd64 (run (List OBlock)) (room Room) (text (List Nat))) LcOut
				(match (lc-bottom run room text)
					(('Some bs) (match (bl-image bs) (('Some elf) `(ok ,elf)) ('None 'LcRefused)))
					('None 'LcRefused))))
		(define-sx sx-lisp-wasm (sx-lisp-bottom sx-bw-image)
			(define-fn (lc-wasm (run (List OBlock)) (room Room) (text (List Nat))) LcOut
				(match (lc-bottom run room text)
					(('Some bs) (match (bw-image bs) (('Some file) `(ok ,file)) ('None 'LcRefused)))
					('None 'LcRefused))))))
