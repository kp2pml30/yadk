;; stdin to stdout, with 2 buffers and an empty one for each call, and the number of octets as the status, modulo 100
(module
	(import "wasi_snapshot_preview1" "fd_read" (func $read (param i32 i32 i32 i32) (result i32)))
	(import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
	(import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
	(memory (export "memory") 3)
	(func (export "_start") (local $n i32) (local $all i32) (local $done i32)
		(loop $next
			(i32.store (i32.const 0) (i32.const 7))
			(i32.store (i32.const 4) (i32.const 0))
			(i32.store (i32.const 8) (i32.const 1024))
			(i32.store (i32.const 12) (i32.const 100000))
			(if (call $read (i32.const 0) (i32.const 0) (i32.const 2) (i32.const 64)) (then (unreachable)))
			(local.set $n (i32.load (i32.const 64)))
			(if (local.get $n)
				(then
					(local.set $all (i32.add (local.get $all) (local.get $n)))
					;; the first octet, nothing, then the rest
					(i32.store (i32.const 16) (i32.const 1024))
					(i32.store (i32.const 20) (i32.const 1))
					(i32.store (i32.const 24) (i32.const 5))
					(i32.store (i32.const 28) (i32.const 0))
					(i32.store (i32.const 32) (i32.const 1025))
					(i32.store (i32.const 36) (i32.sub (local.get $n) (i32.const 1)))
					(if (call $write (i32.const 1) (i32.const 16) (i32.const 3) (i32.const 64)) (then (unreachable)))
					;; a call may write less than all
					(local.set $done (i32.load (i32.const 64)))
					(block $written (loop $rest
						(br_if $written (i32.eq (local.get $done) (local.get $n)))
						(i32.store (i32.const 16) (i32.add (i32.const 1024) (local.get $done)))
						(i32.store (i32.const 20) (i32.sub (local.get $n) (local.get $done)))
						(if (call $write (i32.const 1) (i32.const 16) (i32.const 1) (i32.const 64)) (then (unreachable)))
						(local.set $done (i32.add (local.get $done) (i32.load (i32.const 64))))
						(br $rest)))
					(br $next))))
		(call $exit (i32.rem_u (local.get $all) (i32.const 100)))))
