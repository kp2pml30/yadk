"""Proof-erased SSA source; names are local to a block or its branch."""

RET = (64,)
BLOCKS = {
    "asum": (
        (("p", 64), ("n", 64), ("acc", 64), ("ret", RET)),
        (
            ("zero", "const", 64, 0),
            ("done", "int_eq", 64, "n", "zero"),
            ("branch", "done", (("indirect", "ret", "acc"),), (
                ("x", "load", 64, 1, "heap", "p"),
                ("wide", "int_zext", 8, 64, "x"),
                ("acc2", "int_add", 64, "acc", "wide"),
                ("one", "const", 64, 1),
                ("p2", "int_add", 64, "p", "one"),
                ("n2", "int_sub", 64, "n", "one"),
                ("direct", "asum", "p2", "n2", "acc2", "ret"),
            )),
        ),
    ),
    "aret": ((("r", 64),), (("z", "const", 1, 0), ("exit", "z"))),
}
