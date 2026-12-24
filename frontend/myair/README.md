# M-YAIR

Macros over the text of YAIR (`docs/spec/bootstrap.yamd`, M-YAIR). `ya-elab -I elab -I . frontend/myair/main.scm FILE` writes
YAIR text to stdout. The macros are not trusted: a program means what comes out, and that is what is checked and proved.
All of YAIR's text can be used too and comes out unchanged. What is wrong in a use is refused with file and line.

## Programs

- `(define NAME N)`: a number. Numbers known here: numerals, such names, `(size S)`, `(offset S F)`, and `+ - * << >>` of them
- `(struct NAME FIELD ...)`, or `(struct (NAME START) FIELD ...)` for fields from the offset START on. FIELD is NAME with 8
  octets or (NAME OCTETS); only fields of 1 or 8 octets can be read and written
- `(macro (NAME ARG ...) TEMPLATE)`: for expressions and items. It uses only macros before it. It isn't hygienic: a name in the
  template is one of the place of use
- `(block NAME (PARAM ...) ITEM ...)`: PARAM is (NAME TYPE), or NAME for a word

## Expressions

They stand wherever YAIR has a name. Each part becomes a `let` with a name of its own (`t+1`); a number becomes a constant with
the width that its place needs, 64 if nothing says so, and 1 constant serves all later uses in the block

- `(+ X Y ...)`, `(- X Y)`, `(* X N)` with a power of 2, `(<< X N)`, `(>> X N)`, `(mask N X)` for the lowest N bits
- `(= X Y) (!= X Y) (< X Y) (<= X Y) (> X Y) (>= X Y) (not X)`: 1 bit, without signs. As a condition the negated ones swap the arms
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
  made again instead. `(NAME NEXT ...)` is the next round, also from inside a loop in it. A body that comes to its end leaves the loop
- `(invariant ...)` as the first item of a loop has no meaning yet, `notes-of` hands it on with the parameters
- `(jump B (X ...))`, `(jump-indirect X (X ...))`, `(ref_new X Y (B (X ...)) (B (X ...)))`, `(linux_amd64_exit X)` end a body

`expand-program` in `expand.scm` also gives what a proof needs to know: the offsets and widths of each structure and the
parameters of each loop.
