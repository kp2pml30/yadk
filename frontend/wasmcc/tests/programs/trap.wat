;; What was written before a trap is there
(module
	(import "wasi_snapshot_preview1" "fd_write" (func $write (param i32 i32 i32 i32) (result i32)))
	(memory (export "memory") 1)
	(data (i32.const 8) "before\n")
	(func (export "_start")
		(i32.store (i32.const 0) (i32.const 8))
		(i32.store (i32.const 4) (i32.const 7))
		(drop (call $write (i32.const 1) (i32.const 0) (i32.const 1) (i32.const 100)))
		(drop (i32.load (i32.const -1)))))
