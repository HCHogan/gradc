# gradc

A Lean 4 formalisation working towards a core calculus for Dependent Haskell
with both linear and dependent types: GraD's graded dependent types, System
DC's explicit coercions and GHC's multiplicities. The plan, the rules and the
choices behind them are in [docs/design.md](docs/design.md).

Status: stages 1 (GraD) and 2 (conversion) are proved. Weakening,
substitution, regularity, preservation and progress hold for any conversion
relation with the laws the GraD artifact assumes, and β-conversion has those
laws, by Church–Rosser; an executable reference in `ref/` tests the rules
with QuickCheck. Next is stage 3, explicit coercions.

## Building

With [elan](https://github.com/leanprover/elan):

```
lake build
```

`scripts/check-axioms` is what CI runs: the build with warnings as errors, so
a `sorry` fails it, and no axiom declared in the library.

The reference checker and its property tests, with Nix:

```
nix build .#checks.aarch64-darwin.ref   # or x86_64-linux, aarch64-linux
nix develop -c bash -c 'cd ref && cabal test'
```

## Layout

- `Gradc/Fin.lean`: `scons`, extending a map out of `Fin n`
- `Gradc/Grade.lean`: preordered semirings and grade vectors
- `Gradc/Grade/Lin.lean`: the linearity semiring `{0, 1, ω}`
- `Gradc/Syntax.lean`: terms, well-scoped de Bruijn
- `Gradc/Subst.lean`: renaming, substitution and the σ-calculus laws
- `Gradc/Context.lean`: contexts as telescopes
- `Gradc/Step.lean`: reduction and values
- `Gradc/Conv.lean`: the laws stage 1 assumes of conversion
- `Gradc/Beta.lean`: β-conversion
- `Gradc/Typing.lean`: the typing rules
- `Gradc/Examples.lean`: example derivations
- `Gradc/Meta/Basic.lean`: grade-vector and substitution lemmas for the proofs
- `Gradc/Meta/Subst.lean`: weakening and substitution
- `Gradc/Meta/Inversion.lean`: inversion of typing
- `Gradc/Meta/Preservation.lean`: regularity and preservation
- `Gradc/Meta/Progress.lean`: canonical forms and progress
- `Gradc/Meta/Par.lean`: parallel reduction and its confluence
- `Gradc/Meta/Beta.lean`: β-conversion has the laws stage 1 assumes
- `ref/`: the Haskell reference checker and its property tests
