;; Writes its arguments, each with its octet 0 behind it, and ends with 3
(module
	(import "wasi_snapshot_preview1" "args_sizes_get" (func $sizes (param i32 i32) (result i32)))
	(import "wasi_snapshot_preview1" "args_get" (func $args (param i32 i32) (result i32)))
	(import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
	(import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
	(memory (export "memory") 1)
	(func (export "_start") (local $i i32) (local $at i32) (local $to i32)
		(drop (call $sizes (i32.const 0) (i32.const 4)))
		(drop (call $args (i32.const 1024) (i32.const 8192)))
		;; behind the last address is the end of the octets, so each argument is 1 buffer from its address to the next one
		(i32.store (i32.add (i32.const 1024) (i32.shl (i32.load (i32.const 0)) (i32.const 2))) (i32.add (i32.const 8192) (i32.load (i32.const 4))))
		(loop $each
			(local.set $at (i32.load (i32.add (i32.const 1024) (i32.shl (local.get $i) (i32.const 2)))))
			(local.set $to (i32.load (i32.add (i32.const 1028) (i32.shl (local.get $i) (i32.const 2)))))
			(i32.store (i32.add (i32.const 2048) (i32.shl (local.get $i) (i32.const 3))) (local.get $at))
			(i32.store (i32.add (i32.const 2052) (i32.shl (local.get $i) (i32.const 3))) (i32.sub (local.get $to) (local.get $at)))
			(br_if $each (i32.lt_u (local.tee $i (i32.add (local.get $i) (i32.const 1))) (i32.load (i32.const 0)))))
		(drop (call $write (i32.const 1) (i32.const 2048) (i32.load (i32.const 0)) (i32.const 8)))
		;; what isn't in the memory is a fault
		(if (i32.ne (call $args (i32.const 65532) (i32.const 8192)) (i32.const 21)) (then (unreachable)))
		(if (i32.ne (call $args (i32.const 1024) (i32.const 65535)) (i32.const 21)) (then (unreachable)))
		(if (i32.ne (call $sizes (i32.const 65533) (i32.const 0)) (i32.const 21)) (then (unreachable)))
		(call $exit (i32.const 3))))
