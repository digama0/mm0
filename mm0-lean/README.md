# `mm0-lean`

This directory has two unrelated parts:

* `src/` is a Lean 4 port of the MM0/MM1 compiler in [`mm0-hs`](../mm0-hs).
* `mm0/` and `x86/` are Lean 3 files. This is not a particular product, but rather a collection of scratch files and formalizations at different levels of interest.

# The compiler

`mm0-lean compile` elaborates `.mm0`, `.mm1` and `.mmu` files, and writes `.mmb` and `.mmu` files. It accepts the same files as [`mm0-rs`](../mm0-rs) and prints the same messages, which is checked by `just test` and `just test-examples`.

    lake build
    .lake/build/bin/mm0-lean compile ../examples/peano.mm1 peano.mmb

The version of Lean is in `lean-toolchain`. The library `lean-nonempty` has to be next to this repository, in `../../lean-nonempty`.

Importing `.mmb` files is not supported.

MMC programs are parsed and type checked with the same messages as in `mm0-rs`, except for labeled blocks and a few rare constructs. Only a part of MMC can be compiled, which is enough for [`hello_mmc.mm1`](../examples/hello_mmc.mm1): procedures without parameters and results, whose body consists of values that can be computed by the compiler, constant arrays of bytes, `sys_write`, and calls of other procedures. The generated program and the theorem about it are the same as those of `mm0-rs`. For anything else there is an error that says what is not supported.

`mm0-lean server` is a language server, which uses the message types of Lean's own server (`Lean.Data.Lsp`). It has diagnostics, hover, go to definition, document symbols and completion. Changed files are elaborated again together with the open files that import them, and imports see the text in the editor.

## The core of MM0

`src/MM0/Core/` is a definition of MM0 in about 2000 lines, with examples and proofs, for readers who want to know what MM0 is and not how a compiler works. It has two parts, which can be read in this order, and examples:

`Spec/` is what an `.mm0` file says. This is the part that has to be read and trusted.

1. `Sort`: sorts and their modifiers. There is a type for each use of a sort: `BoundSort` (not `strict`), `DummySort` (also not `free`), `TermSort` (not `pure`) and `ProvableSort`.
2. `Context`: the arguments of a declaration, variables as de Bruijn indices, and sets of variables.
3. `Expr`: terms and expressions. The type of an expression has its sort, so incorrect expressions cannot be written down.
4. `Statement`: definitions, and what axioms and theorems say.
5. `Theory`: what has been declared, and when a new declaration is valid.
6. `Spec`: a specification is a list of valid statements. Everything in it is declared before it is used, and every name is new.

`Proof/` is why it is true.

1. `Subst`: substitution, and disjoint variable conditions.
2. `Provable`: the rules of proofs. `Proves E A` says that the theorem `A` follows from the theory `E`.
3. `Implements`: proving everything in a specification in order, without other sorts, terms or axioms.
4. `Extend`: what was proved stays true when more is declared.
5. `Substitution`: the variables in a proof can be replaced by expressions.
6. `Axioms`: theorems and lemmas are never needed in a proof. Everything follows from the axioms and definitions.
7. `Model`: a meaning for sorts and terms.
8. `Soundness`: if the axioms and definitions are valid in a model, then everything that can be proved is valid.

`Example/` has a directory for each example:

* `Logic`: a small logic. `Spec` is the specification, `Proof` proves it, and `Model` shows that its axioms do not contradict each other. `Spec` can be read right after `Spec/`.
* `Rename`: a specification that needs a local definition, because definitions can rename bound variables. `Proof` is the proof with the definition, and `NoProof` shows that there is none without it.

An `.mm1` file is a program that makes these things, so there is nothing about MM1 here.

### How the compiler uses it

The compiler works with expressions and proofs that can be incorrect, since lisp code can make them, and that share subexpressions. `Env/Check` and `Env/Verify` turn a declaration into the core language, or report an error:

* `Env/Typed`: names as sorts and terms of the core language
* `Env/Compare`: decides if two expressions are equal, with a proof
* `Env/Development`: the declarations of a file, with a proof that they implement a specification
* `Env/Check`: checks statements and definitions
* `Env/Verify`: checks proofs, and adds the declaration to the `Development`

The main result is `Development.implements`. It says that `D.spec` is implemented by `D.theory`: everything that the compiler accepted follows from the specification `D.spec`. This specification is what the file says to its readers: the sorts, terms and axioms, and the public definitions and theorems. It is made from the file, and comparing it with an `.mm0` file is the job of `mm0-c`.

Nothing is assumed silently:

* A theorem is an axiom of `D.spec` if its proof is missing (`sorry`, or a theorem in an `.mm0` file), or if it has too many variables. A definition without a value is a term.
* `mm0-rs` allows the same variable for two dummy variables when a definition is unfolded, if they are only used once. This is not sound, and MM0 does not allow it. A theorem that needs this is accepted like in `mm0-rs`, but it is also an axiom of `D.spec`.
* If something public uses a local definition, then `D.spec` has the local definitions too, since it cannot be read without them.
* If imported files declare different things with the same name, then there is an error, and `isJustified` is false. In that case there is no claim.

## Design

Incorrect data is ruled out by types where possible:

* `Ir n` is compiled lisp code with `n` local variables, which are de Bruijn indices in `Fin n`. Closures have exactly as many values as their code expects.
* `ExprNode n` and `ProofNode hyps n` can only refer to the first `n` elements of the heap, and in a `Heap` every element only refers to earlier ones. So expressions with sharing are never cyclic, and always have a value.
* `Exp procs n` is an MMC expression with `n` variables in scope, which can call the first `procs` procedures. In a `Program` every procedure only calls earlier ones.
* `Telescope args bound` are the arguments of a declaration. The dependencies of an argument can only be bound variables before it.

The files are in `src/MM0/`:

| directory | |
| --------- | - |
| `Syntax/` | positions, and the syntax of files; the parser uses `Std.Internal.Parsec`, and tokens are a `String.Slice` of the file |
| `Core/` | the definition of MM0, see above |
| `Env/` | expressions and proofs, declarations and notations, reading math formulas, and checking declarations before they are added |
| `Print/` | printing math formulas, declarations and errors |
| `Lisp/` | lisp values, compiling lisp to `Ir`, and running it |
| `Elab/` | elaborating terms, proofs and statements |
| `Convert/` | proof files: `.mmu` and `.mmb` |
| `Mmc/` | the MMC compiler: `Parser` resolves names, `Unify` and `Check` are the type checker, `X86` generates machine code, and `Logic`, `Rules` and `Prove` prove that it is correct |
| `Server/` | the language server |
| `Driver/` | loading files, and the command line |

# The Lean 3 files

## Compilation

The `mm0-lean` directory is a lean 3 package with a `leanpkg.toml` file, so it should work out of the box to run `lean --make` in the subdirectory.

## Points of interest

* `mm0/set` is a framework for translating theorems from [`set.mm`](https://github.com/metamath/set.mm/) into lean.
  * [`mm0/set/basic.lean`](mm0/set/basic.lean) is the initial file, which contains lean definitions replacing all the metamath axioms (mostly "definition axioms").
  * `mm0/set/set.lean` through `mm0/set/set6.lean` are autogenerated files, produced by translating `set.mm` to MM0, and from there to Lean, using `mm0-hs` as follows:

        stack exec -- mm0-hs from-mm set.mm -f dirith,elnnne0 -o out.mm0 out.mmu
        stack exec -- mm0-hs to-lean out.mmu -a .basic -c 2000 -n mm -o mm0-lean/mm0/set/set.lean

    * The `-f dirith,elnnne0` says we are interested in the theorems `dirith` and `elnnne0` and their dependents (which is significantly less than all of `set.mm`, and generally preferred if you have a particular goal theorem).
    * The `-c 2000` controls how many theorems appear in each lean file, because lean tends to choke on very large files.

  * [`mm0/set/post.lean`](mm0/set/post.lean) is a manually written postprocessing file, that imports the autogenerated theorems and relates Metamath notions to Lean notions, so that one can obtain a native-Lean statement rather than a deep embedded Metamath statement in Lean. Currently, we are demonstrating this by proving theorem `dirith'` (Dirichlet's theorem), which uses only Lean definitions but is processed from the analogous MM theorem `dirith`.

* [`mm0/meta/basic.lean`](mm0/meta/basic.lean) and [`mm0/meta/meta.lean`](mm0/meta/meta.lean) are an experimental framework for being able to write MM0 theorems by syntactic restriction of lean theorems, and [`mm0/set.lean`](mm0/set.lean) is a demonstration.

* [`mm0/mm0b.lean`](mm0/mm0b.lean) is a formalization of the MMB operational semantics in lean.

* [`mm0/fol.lean`](mm0/fol.lean) is a syntactic model of MM0/ZFC in Lean using deep embedding to schemes in FOL in the language of ZFC. This is WIP but proves soundness of MM0 with `set.mm` axioms.

* `x86/` contains a number of experimental formalizations relating to verified compilation down to a model of `x86-64`.

* [`x86/x86.lean`](x86/x86.lean) is a formalization of the full `x86` model that is of interest for the MM0 bootstrapping project. It is parallel to [`examples/x86.mm0`](../examples/x86.mm0).
* [`x86/lemmas.lean`](x86/lemmas.lean) proves some facts about the model, in particular determinism of the decoder.

* [`x86/assembly.lean`](x86/assembly.lean) formalizes an initial assembly pass to make labels symbolic and remove explicit reference to the PC.

* [`x86/matching.lean`](x86/matching.lean) and [`x86/separation.lean`](x86/separation.lean) are two competing formalizations for higher level constructs, based on matching logic (see [K framework](http://www.kframework.org/index.php/Main_Page)) and separation logic (see [Iris](https://iris-project.org/) et al.) respectively.
