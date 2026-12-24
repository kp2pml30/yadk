# What the compiler makes: `amd64`, an ELF for Linux, or `wasm`, a module for WASIp1. Both have the collector. On amd64 its
# halves are 64 GiB each, of which only what is used takes memory, but a limit on addresses (`ulimit -v`) refuses them. On WASM they are
# just under 2 GiB, as they are in 4 GiB with the module's first MiB and the buffer of the runtime

(define-library (frontend lisp self target)
	(import (owl toplevel) (bootstrap sx lang sx) (only (backend amd64-baseline image) sx-bl-image bl-image)
		(only (backend wasm image) sx-bw-image bw-image))
	(export target-room target-runtime target-backend)
	(begin
		(define (by-target target amd64 wasm)
			(case target ((amd64) amd64) ((wasm) wasm) (else (error "self: no backend for" target))))
		# for `cg-program`: words of blocks are below the first number, the second is the octets of a half
		(define (target-room target)
			(cons 'room (map number->nat (append (by-target target '(#x10000000 #x1000000000) '(#x100000 #x7FE00000)) '(#x4000000 1)))))
		# the calls of WASIp1 for those of Linux
		(define (wasip1 t)
			(cond ((pair? t) (cons (wasip1 (car t)) (wasip1 (cdr t)))) ((eq? t 'bRead) 'bFdRead) ((eq? t 'bWrite) 'bFdWrite) (else t)))
		(define (target-runtime target blocks) (by-target target blocks (wasip1 blocks)))
		# (PROGRAM NAME FUNCTION)
		(define (target-backend target)
			(by-target target (list sx-bl-image 'bl-image bl-image) (list sx-bw-image 'bw-image bw-image)))))
