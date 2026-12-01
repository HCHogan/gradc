# gradc

A Lean 4 formalisation working towards a core calculus for Dependent Haskell
with both linear and dependent types: GraD's graded dependent types, System
DC's explicit coercions and GHC's multiplicities. The plan, the rules and the
choices behind them are in [docs/design.md](docs/design.md).

Status: stage 1 (GraD). Grades, syntax and the binder infrastructure are in;
the typing rules and their proofs are next.

## Building

With [elan](https://github.com/leanprover/elan):

```
lake build
```

`scripts/check-axioms` is what CI runs: the build with warnings as errors, so
a `sorry` fails it, and no axiom declared in the library.

## Layout

- `Gradc/Fin.lean`: `scons`, extending a map out of `Fin n`
- `Gradc/Grade.lean`: preordered semirings and grade vectors
- `Gradc/Grade/Lin.lean`: the linearity semiring `{0, 1, ω}`
- `Gradc/Syntax.lean`: terms, well-scoped de Bruijn
- `Gradc/Subst.lean`: renaming, substitution and the σ-calculus laws
