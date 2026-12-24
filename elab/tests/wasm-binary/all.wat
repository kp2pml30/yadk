(module
  (type $io (func (param i32 i32 i32 i32) (result i32)))
  (type $exit (func (param i32)))
  (type $start (func))
  (type $block (func (param i64 i64)))
  (import "wasi_snapshot_preview1" "fd_read" (func $read (type $io)))
  (import "wasi_snapshot_preview1" "fd_write" (func $write (type $io)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $exit (type $exit)))
  (table 4 funcref)
  (memory 1)
  (export "memory" (memory 0))
  (export "_start" (func $main))
  (export "table" (table 0))
  (elem (i32.const 1) func $main $jump $ops)
  ;; copies 1 octet from stdin to stdout, then exits with 0
  (func $main (type $start) (local i32 i64)
    i32.const 0  i32.const 8  i32.store
    i32.const 0  i32.const 1  i32.store offset=4
    i32.const 0  i32.const 0  i32.const 1  i32.const 16  call $read
    i32.eqz
    if
      i32.const 1  i32.const 0  i32.const 1  i32.const 16  call $write
      if  i32.const 1  call $exit  else  end
    else
      i32.const 1  call $exit
    end
    i64.const 7  i64.const -9223372036854775808  return_call $jump)
  (func $jump (type $block) (local i64 i64 i32)
    local.get 1  i64.const 0  i64.lt_s
    if  i32.const 0  call $exit  else  unreachable  end
    local.get 0  local.get 1  i32.const 3  return_call_indirect (type $block))
  (func $ops (type $block) (local i32)
    i32.const -1  memory.grow  i64.extend_i32_u  local.set 0
    local.get 0  i32.wrap_i64  local.set 2
    local.get 2  i64.load  local.get 2  i64.load8_u offset=4294967295  i64.add
    i64.const 63  i64.sub  i64.const 64  i64.and  i64.const -64  i64.or  i64.const -65  i64.shl
    i64.const 300  i64.shr_u  i64.eqz
    if  i32.const 2147483647  i32.load align=1  i32.const -2147483648  i32.rotr  call $exit  else  end
    local.get 2  local.get 0  i64.store offset=8 align=4
    local.get 2  local.get 0  i64.store8)
  ;; every operator of both widths, on the stack behind `unreachable`
  (func (type $start) (local i32 i64)
    unreachable
    i32.eq i32.ne i32.lt_s i32.lt_u i32.gt_s i32.gt_u i32.le_s i32.le_u i32.ge_s i32.ge_u
    i32.add i32.sub i32.mul i32.div_s i32.div_u i32.rem_s i32.rem_u i32.and i32.or i32.xor
    i32.shl i32.shr_s i32.shr_u i32.rotl i32.rotr  local.set 0  unreachable
    i64.add i64.sub i64.mul i64.div_s i64.div_u i64.rem_s i64.rem_u i64.and i64.or i64.xor
    i64.shl i64.shr_s i64.shr_u i64.rotl i64.rotr  local.set 1
    unreachable i64.eq  unreachable i64.ne  unreachable i64.lt_s  unreachable i64.lt_u  unreachable i64.gt_s
    unreachable i64.gt_u  unreachable i64.le_s  unreachable i64.le_u  unreachable i64.ge_s  unreachable i64.ge_u
    unreachable)
)
