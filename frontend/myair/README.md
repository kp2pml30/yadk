# M-YAIR

Macros over the text of YAIR (`docs/spec/bootstrap.yamd`, M-YAIR). `ya-elab -I elab -I . frontend/myair/main.scm FILE ...` writes
the program in the FILEs, one behind the other, as YAIR text to stdout. The macros are not trusted: a program means what comes out, and that is what is checked and proved.
All of YAIR's text can be used too and comes out unchanged. What is wrong in a use is refused with file and line.

## Programs

- `(define NAME N)`: a number. Numbers known here: numerals, such names, `(size S)`, `(offset S F)`, `(chars "TEXT")` for up to 8 octets, the first one the lowest, and `+ - * << >>` of them
- `(struct NAME FIELD ...)`, or `(struct (NAME START) FIELD ...)` for fields from the offset START on. FIELD is NAME with 8
  octets or (NAME OCTETS); only fields of 1 or 8 octets can be read and written
- `(macro (NAME ARG ...) TEMPLATE)`: for expressions and items. It uses only macros before it. What the template sets itself, a `let`, a
  loop or its parameters, is its own everywhere in it, also in front of the `let`, unless the name is an ARG. A `define`d number in it is that number
  everywhere. Its other free names are those of the place of use. An ARG that stands twice in it is evaluated twice
- `(block NAME (PARAM ...) ITEM ...)`: PARAM is (NAME TYPE), or NAME for a word
- `(stable-names)`, anywhere in the FILEs: made blocks (`BLOCK+N`, and `BLOCK-LOOP+N` for the loop of a macro) are counted on their own,
  so that another expression or `let` in BLOCK doesn't change their names. Without it the values of BLOCK count too; that numbering goes
  once the proof of the baseline has moved over

## Expressions

They stand wherever YAIR has a name. Each part becomes a `let` with a name of its own (`t+1`); a number becomes a constant with
the width that its place needs, 64 if nothing says so, and 1 constant serves all later uses in the block

- `(+ X Y ...)`, `(- X Y)`, `(* X N)` with a power of 2, `(<< X N)`, `(>> X N)`, `(mask N X)` for the lowest N bits
  The width of the result is that of the operand: a field of 1 octet is `(bv 8)` and needs `(int_zext 64 X)` before it is shifted into a
  word. A shift by the width or more is refused in `<<`, `>>` and `*`
- `(= X Y) (!= X Y) (< X Y) (<= X Y) (> X Y) (>= X Y) (not X)`: 1 bit, without signs. As a condition the negated ones swap the arms
- `(int_not X)`: each bit of X the other way round, by `int_xor`; X has 32 or 64 bits
- `(field P S F)`: the address of a field; `(element P S I)`: that of element I of an array; `(get P S F)`: the value of a field
- `(if C X Y)`
- every op of YAIR with a value, its operands expressions again

## Spans

The dialect `span` of `docs/spec/yair/span.yamd`, lowered here: 1 name for an owner, a start and a length, so that 1 block works on octets of objects and of raw
memory. `(span)` and `(span-pinned)` are types of parameters, also in `(code ...)`; a span stands for an argument, in a `let` and as a parameter of a loop. A
program with them has `(dialect span)`

- `(any-span V A N)`: N octets of the object V from A on, a `(span)`. `(mem_raw_span A N)`: N octets from the address A on, a `(span-pinned)`
- `(span_sub S I N)`, `(span_unpin S)`: spans again
- `(span_behind S T)`: 1 if S and T have the same owner and S starts behind the start of T, else 0. It says in which order to copy from T to S
- `(span_len S)`, `(span_load BITS AL S I)`, and as an item `(span_store BITS AL S I X)`, with 8 or 64 BITS. AL is 1, 2, 4 or 8: the address is a multiple of it. Nothing checks I and AL
- An access of raw memory may say its alignment too, `(mem_raw_load A K AL na)` and `(mem_raw_store A K AL X na)`; without AL it is 1. The text that comes out has none
- An access of raw memory with another order than `na` is atomic: `(mem_raw_load A K O)` with `rlx` or `acq` for O, `(mem_raw_store A K X O)` with `rlx` or `rel`. K is 1, 2, 4 or 8, and A a multiple of K, so AL can only be K
- Updates give the K octets that were at A, for O one of `rlx`, `acq`, `rel`, `acq_rel`: `(mem_raw_exchange A K X O)`, `(mem_raw_fetchAdd A K X O)`, `(mem_raw_fetchAnd A K X O)`, `(mem_raw_fetchOr A K X O)`, and
  `(mem_raw_cas A K OLD NEW O F)`, which stores NEW if they were OLD, with the order F, `rlx` or `acq`, if not. `(mem_raw_fence O)` is an item, with `acq`, `rel`, `acq_rel` or `sc`. `get` and `set` have no order: `(mem_raw_load (field P S F) 8 acq)`.
  Only the baseline compiler takes updates, fences and orders other than `na`, through `backend/baseline/tests/seal.scm`
- A span is 3 values in the output, with names that a program can't use. The start of a `(span)` counts from the address of its owner, so for an object it has `any-octets-start` in it. The owner of raw
  memory is `(ref_empty)`, whose address and `any-octets-start` are 0, so `(any-span (ref_empty) A N)` is raw memory from the address A on. The accesses are `span-read-octets` and `span-write-octets` in the output, at owner + start + I for both. Only the baseline compiler takes them, through
  `backend/baseline/tests/seal.scm`
- An `if` can't give a span, and a call of a procedure can't keep one

## Items

- `(let NAME X)`, `(set P S F X)`, every op without a value
- `(if C ITEM [ITEM])`, `(when C ITEM ...)`, `(unless C ITEM ...)`, `(begin ITEM ...)`, `(branch C (ITEM ...) (ITEM ...))`. An arm
  that doesn't end in a jump goes on behind the item. If both do, what follows is a block of its own, `BLOCK+N`, with the names it uses
  as parameters. A name set in an arm isn't known behind it
- `(loop NAME (PARAM ...) ITEM ...)`: a block NAME. PARAM is (X FIRST), a value of the state, or X, a name from outside that keeps its
  value but gets its place among the parameters here. The other names from outside that it uses follow behind these; constants are
  made again instead. `(NAME NEXT ...)` is the next round, also from inside a loop in it. A body that comes to its end leaves the loop.
  Nothing outside of it can jump to it, and it can't have the name of a macro or of a word of M-YAIR
- `(invariant ...)` as the first item of a loop has no meaning yet, the notes have it with the parameters
- `(local ITEM ...)`: the same as `begin`, but the names it sets aren't known behind it
- `(jump B (X ...))`, `(jump-indirect X (X ...))`, `(ref-plain-new X Y (B (X ...)) (B (X ...)))`, `(linux_amd64_exit X)`, `(wasip1_proc_exit X)` end a body
- Klasses: `(ref-plain-klass-new X Y (B (X ...)) (B (X ...)))` makes a plain Klass for X slots and Y octets, `(ref-plain-new-with-klass K (B (X ...)) (B (X ...)))` an object of the plain Klass K, with targets
  as those of `ref-plain-new`. `(any-klass V)`, `(ref-plain-klass-klass)`, `(any-is-code V)` with 1 bit and `(klass-flags K)` with 3 are expressions. `ref_new` and `to-any` are other names of `ref-plain-new` and `code-to-any`, and
  what the output has for them, as YAIR's reader knows only these. Only the baseline compiler takes the other ones, through `backend/baseline/tests/seal.scm`
- `(ref_unsealers U (B ...))` is a form of the program: the blocks B may unseal for the list U. `(ref_seal U O (B (X ...)) (B (X ...)))` makes a sealed object with the
  object O in it, and `(ref_unseal U V (B (X ...)) (B (X ...)))` takes it out again, in a block of U or one made of it. The 1st target gets the object in front of its
  names; the 2nd one is for no memory, or for whatever V is that `(ref_seal U ...)` did not make. The output has `(ref_sealed U V O)`, which marks the new object V,
  and `ref_unseal`, and a block U that is only there for its address. YAIR does not have them yet: only the baseline compiler takes them, through
  `backend/baseline/tests/seal.scm`
- The dialect `smallint`: `(smallint_wrap X)` is the number X of 30 bits as an `any`, without memory. `(let (OK X) (smallint_unwrap V))` sets 2 names: whether the `any` V is such a
  number, 1 bit, and the number, or 0 if it is none; with `_` for X it isn't computed. The output has an op for each, `smallint_is` and `smallint_value`. Only the baseline compiler takes them, through
  `backend/baseline/tests/seal.scm`
- The dialect `float`: ops on words of 32 or 64 bits that hold the bits of a float, each with the meaning that WASM 1.0 gives it. `(float_F X Y)` for `add`, `sub`, `mul`, `div`, `min`, `max`, and with
  1 bit as the result `eq`, `ne`, `lt`, `gt`, `le`, `ge`; `(float_F X)` for `sqrt`, `ceil`, `floor`, `trunc`, `nearest`. `(float_from_signed N X)` and `(float_from_unsigned N X)` make a float of N bits of an integer,
  `(float_to_signed N X)` and `(float_to_unsigned N X)` an integer of N bits, rounded to 0, only of a float where that fits, and `(float_resize N X)` a float of the other width. Only the baseline compiler
  takes them, through `backend/baseline/tests/seal.scm`
- The dialect `wasip1`: `(wasip1_F X ...)` for the functions `F` of the host in `expand.scm`, with their operands as words and the errno as the result, and
  `(wasm_grow X)`, the address of X new octets or one from 2^47 on. YAIR has no such dialect yet: only the baseline compiler takes it, through
  `backend/baseline/tests/host.scm`

`main.scm --notes FILE ...` writes what a script or a proof needs to know instead, 1 form in a line: each defined number, the offsets and widths of each
structure, the blocks of each table, the parameters of each loop, the frames, and the name, rank and numbers of pushes of each lowering.

## Tables

- `(code-table T (N BLOCK) ...)`: entries for the numbers from 0 on, none missing, all blocks with the same parameters. `(size T)` is the
  number of entries, each has 8 octets
- `(fill-table T P)` writes the table to the address P
- `(dispatch T P I (X ...))` jumps to entry I of the table at P. Whether I is below `(size T)` is not checked

## Procedures

- `(procedure NAME (S F) RESULT (A PARAM ...) ITEM ...)`: RESULT is a type or `none`. A is the address of a structure S, and the field F of it
  is the frame, which belongs to this procedure only
- `(return)` or `(return X)`: from every place of the procedure, also inside a loop
- `(call NAME (A X ...))` as an item, or `(let Y (call NAME (A X ...)))`. The frame takes the address to return to and each name that is still
  needed behind the call, 8 octets each; if it is too small, the refusal says what it needs. No objects can be kept
- A procedure that can come to a call of itself is refused, also through other blocks and tables

## Lowerings

- `(lowering NAME RANK (PARAM ...) FIRST ITEMS LAST)`: a block with the item FIRST, then the pushes, then the item LAST. ITEMS is
  `(PUSH ...)` or `(if C ITEMS ITEMS)`. The pushes run from the last one to the first, so the first one is on top of the stack
- A PUSH is an item, normally a use of a macro. It has to push exactly 1 item and counts as 1, which isn't checked; the names it sets are its own. `(macro (NAME ARG ...) (items PUSH ...))`
  stands for several and counts as these
