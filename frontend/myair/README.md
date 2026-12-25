# M-YAIR

Macros over the text of YAIR (`docs/spec/bootstrap.yamd`, M-YAIR). `ya-elab -I elab -I . frontend/myair/main.scm FILE ...` writes
the program in the FILEs, one behind the other, as YAIR text to stdout. The macros are not trusted: a program means what comes out, and that is what is checked and proved.
All of YAIR's text can be used too and comes out unchanged. What is wrong in a use is refused with file and line.

## Programs

- `(define NAME N)`: a number. Numbers known here: numerals, such names, `(size S)`, `(offset S F)`, and `+ - * << >>` of them
- `(struct NAME FIELD ...)`, or `(struct (NAME START) FIELD ...)` for fields from the offset START on. FIELD is NAME with 8
  octets or (NAME OCTETS); only fields of 1 or 8 octets can be read and written
- `(macro (NAME ARG ...) TEMPLATE)`: for expressions and items. It uses only macros before it. What the template sets itself, a `let`, a
  loop or its parameters, is its own everywhere in it, also in front of the `let`, unless the name is an ARG. A `define`d number in it is that number
  everywhere. Its other free names are those of the place of use. An ARG that stands twice in it is evaluated twice
- `(block NAME (PARAM ...) ITEM ...)`: PARAM is (NAME TYPE), or NAME for a word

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
- `(jump B (X ...))`, `(jump-indirect X (X ...))`, `(ref_new X Y (B (X ...)) (B (X ...)))`, `(linux_amd64_exit X)` end a body

`main.scm --notes FILE ...` writes what a script or a proof needs to know instead, 1 form in a line: the offsets and widths of each
structure, the parameters of each loop, the frames, the name, rank and numbers of pushes of each lowering, the numbers of open enums with
the rows of their tables, and for each block of the output its place there, `(block NAME N)`.

## Tables

- `(code-table T (N BLOCK) ...)`: entries for the numbers from 0 on, none missing, all blocks with the same parameters. `(size T)` is the
  number of entries, each has 8 octets
- `(fill-table T P)` writes the table to the address P
- `(dispatch T P I (X ...))` jumps to entry I of the table at P. Whether I is below `(size T)` is not checked

## Open Declarations

Several files add their parts to 1 enum, structure or table, and M-YAIR gives out the numbers:

	# core.myair
	(open-enum op) (open-struct state) (open-table rows op)
	(extend op end)
	(extend rows (end row-end))
	(block row-end (a v) (linux_amd64_exit (get a state.int total)))
	# int.myair
	(extend op number (add 2))
	(extend state (int total (seen 1)))
	(extend rows (number row-number) (add row-add))
	(block row-number (a v) (set a state.int total v) (jump row-add (a op.add)))
	(block row-add (a v) (set a state.int total (+ (get a state.int total) v)) (jump row-end (a v)))

- `(open-enum E)`, `(extend E MEMBER ...)`: MEMBER is NAME, or (NAME N) for a number that others rely on. It is the number `E.NAME`. The
  numbers go from 0 to `(size E)` - 1: those that aren't fixed get what the fixed ones leave, in the order of the text. A name or a number
  given twice, and a fixed number from `(size E)` on, which would leave a gap, are refused
- `(open-struct S)`, `(extend S (SECTION FIELD ...) ...)`: a section belongs to 1 component and is the structure `S.SECTION`, so there are
  `(get P S.SECTION F)`, `(size S.SECTION)` and frames `(S.SECTION F)`, where P is the address of the whole S. Sections lie in the order of the
  text, and each starts at a multiple of 8, whatever is in front of it. In a section nothing is aligned, as in every structure. The fields of S
  are its sections: `(field P S SECTION)`, but `get`, `set` and frames take only a field of a section. `(size S)` is a multiple of 8
- `(open-table T E)`, `(extend T (MEMBER BLOCK) ...)`: a code table with 1 row for each member of the open enum E, whose name stands there
  without `E.`. A row that is missing is refused at the place of the member

No name that a program gives has a dot, so `op.add` and `state.int` are never those of something else. Everything comes from the order of the
files and the text in them. What sees what:

- Bodies of blocks, and the frames of procedures, see all parts, also those behind them. A part may stand in front of its `open-` form
- Numbers outside of bodies, in a `define` or the octets of a field, see the members and the sizes of all open enums and tables, but of an
  open structure only the sections in front, and S itself only behind its last part. A `code-table` or a `struct` has to stand in front
- The N of a member sees only the `define`s in front that are made of numerals and such names

There is no form with which a component says that it needs another one: a member, a section, a block or a macro that isn't there is refused at
its use, and so is an `extend` of what isn't open.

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
