# YADK Runtime Exception

Version 1.0, 2026-12-28

This is an additional permission under section 7 of the GNU General Public License, version 3 ("GPLv3"). It applies to all of YADK
that is under GPLv3

## Definitions

- **Compiler**: a program of YADK, or one based on it, that translates or links other programs, and any program compiled from it
- **Output**: what a Compiler makes from its input
- **Runtime Code**: the parts of YADK that a Compiler puts into its Output or that a program needs to run, in any form: runtimes,
	garbage collectors, libraries for compiled programs, expanded macros and templates of code

## Permission

You may use, copy, modify and convey Output, with the Runtime Code in it, under terms of your choice. GPLv3 doesn't apply to Output
merely because it contains Runtime Code, or because a Compiler made it

## Limits

- Runtime Code apart from Output stays under GPLv3, and so do the Compilers themselves
- Output made from an input that is under GPLv3, such as YADK itself, stays under GPLv3 as far as that input requires it
- Parts of YADK under other licenses keep them. Their texts are in this folder

If you modify YADK, you may extend this permission to your version, but you don't have to. If you don't, delete this statement from it
