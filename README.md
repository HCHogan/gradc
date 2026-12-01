# gradc

A Lean 4 formalisation working towards a core calculus for Dependent Haskell
with both linear and dependent types: GraD's graded dependent types, System
DC's explicit coercions and GHC's multiplicities. The plan, the rules and the
choices behind them are in [docs/design.md](docs/design.md).

Status: stage 1 (GraD). Grades, syntax, binders, reduction and the typing
rules are in Lean, and an executable reference in `ref/` tests the rules with
QuickCheck; the proofs are next.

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
- `Gradc/Typing.lean`: the typing rules
- `Gradc/Examples.lean`: example derivations
- `ref/`: the Haskell reference checker and its property tests
